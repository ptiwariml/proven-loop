export const title = "Proven Loop runtime statechart";

export const colors = {
  Setup: "blue",
  Loop: "teal",
  Gate: "orange",
  Execution: "purple",
  Terminal: "tan",
};

export const state = (v) => {
  switch (v.phase) {
    case "init":
      return "Start";
    case "stop_check":
      return "Check stop bounds";
    case "model":
      return "Stream model turn";
    case "fail_truncated":
      return "Fail truncated calls";
    case "prepare":
      return "Prepare batch call";
    case "gate":
      return v.rewritten ? "Gate rewritten call" : "Gate proposed call";
    case "execute_parallel":
      return "Execute allowed batch";
    case "record_turn":
      return "Record turn counters";
    case "stopped":
      return v.stopReason === "completed" ? "Stopped (completed)" : "Stopped (bound or error)";
    default:
      return v.phase;
  }
};

export const group = (v) => {
  switch (v.phase) {
    case "init":
      return "Setup";
    case "stop_check":
    case "model":
    case "record_turn":
      return "Loop";
    case "fail_truncated":
    case "prepare":
    case "gate":
      return "Gate";
    case "execute_parallel":
      return "Execution";
    case "stopped":
      return "Terminal";
    default:
      return undefined;
  }
};

export const step = (action, from, to) => {
  switch (action) {
    case "StartRun":
      return "begin run";
    case "StopCheckPass":
      return "bounds within limit";
    case "StopByMaxSteps":
      return "max steps reached";
    case "StopByPatience":
      return "patience limit reached";
    case "StopByBudgetOrTime":
      return "budget or wall time reached";
    case "ModelCompletes":
      return "model finishes without tools";
    case "ModelErrorsOrAborts":
      return "provider error or abort";
    case "ModelTruncates":
      return "response hit length limit";
    case "FailTruncatedCalls":
      return "fail calls without executing";
    case "ModelProposesBatch":
      return "model proposes tool batch";
    case "PrepareNextCall":
      return "prepare next call";
    case "ExtensionRewritesCall":
      return "extension rewrites arguments";
    case "GateAllows":
      return to.phase === "execute_parallel"
        ? "gate allows last call"
        : "gate allows call (more in batch)";
    case "GateDenies":
      if (to.phase === "prepare") return "gate denies write (more in batch)";
      if (to.phase === "execute_parallel") return "gate denies write (run allowed)";
      return "gate denies all calls";
    case "ExecuteParallelStep":
      return to.phase === "record_turn"
        ? "parallel batch finishes"
        : null;
    case "RecordTurnSuccess":
      return "turn succeeded";
    case "RecordTurnFailure":
      return "turn failed or denied";
    case "Done":
      return null;
    default:
      return action;
  }
};
