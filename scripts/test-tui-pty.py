#!/usr/bin/env python3
"""Deterministic PTY test for LeanAgent.Tui: renders, runs a gated turn under --policy read-only, exits cleanly."""
import http.server
import json
import os
import fcntl
import pty
import termios
import select
import shutil
import subprocess
import sys
import tempfile
import threading
import time

BIN = os.path.abspath(sys.argv[1] if len(sys.argv) > 1 else ".lake/build/bin/proven-loop")

turn_lock = threading.Lock()
turn_count = 0

def sse_lines(objs):
    return "".join(f"data: {json.dumps(o)}\n\n" for o in objs).encode("utf-8")

TURN1_SSE = sse_lines([
    {"type": "response.output_item.added", "output_index": 0,
     "item": {"type": "function_call", "id": "fc_b", "call_id": "b1", "name": "bash"}},
    {"type": "response.output_item.done", "output_index": 0,
     "item": {"type": "function_call", "id": "fc_b", "call_id": "b1", "name": "bash",
              "arguments": json.dumps({"command": "touch pwned.txt"})}},
    {"type": "response.completed", "response": {"id": "r1", "status": "completed"}},
])

TURN2_SSE = sse_lines([
    {"type": "response.output_item.added", "output_index": 0,
     "item": {"type": "message", "id": "m1"}},
    {"type": "response.output_item.done", "output_index": 0,
     "item": {"type": "message", "id": "m1",
              "content": [{"type": "output_text", "text": "Blocked by read-only gate."}]}},
    {"type": "response.completed", "response": {"id": "r2", "status": "completed"}},
])


class MockOpenAIHandler(http.server.BaseHTTPRequestHandler):
    def do_POST(self):
        global turn_count
        length = int(self.headers.get("Content-Length", "0"))
        _ = self.rfile.read(length)
        with turn_lock:
            idx = turn_count
            turn_count += 1
        body = TURN1_SSE if idx == 0 else TURN2_SSE
        self.send_response(200)
        self.send_header("Content-Type", "text/event-stream")
        self.send_header("Content-Length", str(len(body)))
        self.end_headers()
        self.wfile.write(body)

    def log_message(self, format, *args):
        pass


def read_until(fd, needle, timeout=15.0):
    buf = bytearray()
    deadline = time.monotonic() + timeout
    while time.monotonic() < deadline:
        r, _, _ = select.select([fd], [], [], 0.1)
        if fd in r:
            try:
                chunk = os.read(fd, 4096)
                if not chunk:
                    break
                buf.extend(chunk)
                if needle.encode("utf-8") in buf:
                    return buf.decode("utf-8", errors="replace"), True
            except OSError:
                break
    return buf.decode("utf-8", errors="replace"), False


def main():
    if not os.path.exists(BIN):
        print(f"FAIL: binary not found at {BIN}", file=sys.stderr)
        return 1

    server = http.server.ThreadingHTTPServer(("127.0.0.1", 0), MockOpenAIHandler)
    port = server.server_address[1]
    t = threading.Thread(target=server.serve_forever, daemon=True)
    t.start()

    tmpdir = tempfile.mkdtemp(prefix="proven-loop-tui-")
    trace_path = os.path.join(tmpdir, "tui-trace.jsonl")
    agent_dir = os.path.join(tmpdir, "agent")
    os.makedirs(agent_dir, exist_ok=True)

    master_fd, slave_fd = pty.openpty()
    env = os.environ.copy()
    env["TERM"] = "xterm-256color"
    env["OPENAI_API_KEY"] = "fixture-key-12345678"
    env["LEAN_AGENT_DIR"] = agent_dir
    env["LEAN_AGENT_OFFLINE"] = "1"

    proc = subprocess.Popen(
        [
            BIN,
            "--policy", "read-only",
            "--trace", trace_path,
            "--base-url", f"http://127.0.0.1:{port}/v1",
            "--model", "openai/gpt-4o-mini",
            "-ne", "--no-skills", "--no-prompt-templates", "--no-session",
        ],
        cwd=tmpdir,
        stdin=slave_fd,
        stdout=slave_fd,
        stderr=slave_fd,
        env=env,
        close_fds=True,
        start_new_session=True,
    )
    os.close(slave_fd)

    try:
        # 1. Wait for TUI initial render (shows hints bar with ctrl+d)
        out1, ok1 = read_until(master_fd, "ctrl+d", timeout=10.0)
        if not ok1:
            print(f"FAIL: TUI did not render hints bar. Captured:\n{out1[-600:]}", file=sys.stderr)
            return 1

        # 2. Send a prompt that triggers a write tool proposal and gets blocked by read-only gate
        os.write(master_fd, b"run bash to create pwned.txt\r")
        out2, ok2 = read_until(master_fd, "Blocked by read-only gate.", timeout=15.0)
        if not ok2:
            print(f"FAIL: TUI did not display assistant response after gate denial. Captured:\n{out2[-800:]}", file=sys.stderr)
            return 1

        # 3. Drain remaining turn-end output, then exit cleanly with Ctrl+D on empty editor
        read_until(master_fd, "__never__", timeout=0.6)
        # Exit cleanly with Ctrl+D on empty editor; verify TUI restores cursor/bracketed-paste
        os.write(master_fd, bytes([4]))
        out3, ok3 = read_until(master_fd, "\x1b[?25h", timeout=5.0)
        if not ok3:
            print(f"FAIL: TUI did not restore cursor on Ctrl+D. Captured:\n{out3[-400:]}", file=sys.stderr)
            return 1
        os.close(master_fd)
        master_fd = -1
        rc = proc.wait(timeout=5.0)
        if rc != 0:
            print(f"FAIL: TUI exited with code {rc}", file=sys.stderr)
            return 1

        # 4. Verify no file was written
        if os.path.exists(os.path.join(tmpdir, "pwned.txt")):
            print("FAIL: pwned.txt was created despite read-only policy!", file=sys.stderr)
            return 1

        # 5. Verify trace file with --check-trace and confirm bash was denied with 0 executions
        chk = subprocess.run([BIN, "--check-trace", trace_path], capture_output=True, text=True)
        if chk.returncode != 0:
            print(f"FAIL: --check-trace failed: {chk.stdout} {chk.stderr}", file=sys.stderr)
            return 1

        events = [json.loads(line) for line in open(trace_path, "r", encoding="utf-8") if line.strip()]
        denies = [e for e in events if e.get("type") == "decision" and e.get("decision") == "deny" and e.get("toolName") == "bash"]
        execs = [e for e in events if e.get("type") == "execution"]
        if len(denies) != 1 or len(execs) != 0:
            print(f"FAIL: expected 1 bash deny and 0 executions, got {len(denies)} denies, {len(execs)} execs", file=sys.stderr)
            return 1

        print(f"PASS TUI PTY test (rendered, gated bash under read-only, exited 0, trace valid: {chk.stdout.strip()})")
        return 0
    finally:
        if master_fd >= 0:
            try:
                os.close(master_fd)
            except OSError:
                pass
        if proc.poll() is None:
            proc.kill()
            proc.wait()
        server.shutdown()
        shutil.rmtree(tmpdir, ignore_errors=True)


if __name__ == "__main__":
    sys.exit(main())
