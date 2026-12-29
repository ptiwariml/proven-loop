export const title = "proven-loop agent control flow";

export const colors = {
  start: "tan",
  loop: "blue",
  gate: "purple",
  exec: "teal",
  stop: "orange",
};

export const state = (v) => {
  switch (v.phase) {
    case "idle":
      return "Idle";
    case "stop_check":
      return "Checking stop bounds";
    case "wait_model":
      return "Waiting on model";
    case "gate":
      return "Gating tool call";
    case "rewrite_gate":
      return "Re-gating rewritten call";
    case "execute":
      return "Executing allowed call";
    case "record_turn":
      return "Recording turn and trace";
    case "stopped":
      if (v.stopReason === "completed") return "Stopped: completed";
      if (v.stopReason === "provider_error" || v.stopReason === "aborted") {
        return "Stopped: error or abort";
      }
      return "Stopped: bound reached";
    default:
      return v.phase;
  }
};

export const group = (v) => {
  switch (v.phase) {
    case "idle":
      return "start";
    case "stop_check":
    case "wait_model":
    case "record_turn":
      return "loop";
    case "gate":
    case "rewrite_gate":
      return "gate";
    case "execute":
      return "exec";
    case "stopped":
      return "stop";
    default:
      return "loop";
  }
};

export const step = (action, from, to) => {
  switch (action) {
    case "StartRun":
      return "start run";
    case "StopCheckPass":
      return "within bounds";
    case "StopByMaxSteps":
      return "max steps reached";
    case "StopByPatience":
      return "patience limit reached";
    case "StopByBudgetOrTime":
      return "budget or wall time reached";
    case "ModelCompletes":
      return "model finishes with no tool calls";
    case "ModelErrorsOrAborts":
      return "provider error or abort";
    case "ModelProposesCall":
      return "model proposes tool call";
    case "ExtensionRewritesCall":
      return "extension rewrites arguments";
    case "GateAllows":
      return "gate allows call";
    case "GateDenies":
      return "gate denies write [read-only]";
    case "ExecuteAllowed":
      return "run tool with allow proof";
    case "RecordTurnSuccess":
      return "advance counters [reset patience]";
    case "RecordTurnFailure":
      return "advance counters [increment patience]";
    case "Done":
      return null;
    default:
      return action;
  }
};
