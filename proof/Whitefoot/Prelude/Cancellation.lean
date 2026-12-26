/-!
# The cancellation functions of `std::time`, by their bodies

Appendix B gives `std::time`'s eight cancellation functions bodies [PRE-2],
so a call of one is a call of a function with a body and no host call. This
module holds the text of the bodies and of the structs they form, which the
syntax check compares with the appendix's. Linking it with a program's text,
so that the model runs a call of one, is #1896's.
-/

namespace Kernel.Prelude

/-- The three structs, as the module's record declares them. -/
def cancellationTypeLines : List String := [
  "public opaque struct CancelSource {",
  "  state: Shared<CancelState>;",
  "}",
  "",
  "public opaque struct CancelWatch {",
  "  state: SharedRead<CancelState>;",
  "}",
  "",
  "public opaque nocopy struct CancelState {",
  "  public fired: Bool;",
  "}"]

-- spec PRE-2 a8a79c88b5cdfc86
-- spec PRE-2 1f0231ca2b81cba3
-- spec PRE-2 260016489be319ac
-- spec PRE-2 b158a9476f1cf191
-- spec PRE-2 c00755fce35efced
-- spec PRE-2 9de26c6d6e10a6e1
-- spec PRE-2 4b4924e86d0f6541
-- spec PRE-2 03896b159d53113d
-- spec PRE-2 ac0398801fa69252
-- spec PRE-2 0b3e040d50ddaaaa
-- spec PRE-2 396bf36c1649e51f
-- spec PRE-2 1276cd51d1827db0
-- spec PRE-2 5cb7263e607d34b1
-- spec PRE-2 57063eaa5858d8df
-- spec PRE-2 1058463a3a53d13f
-- spec PRE-2 7ae18a6c3cd923c5
-- spec PRE-2 c3b09517ceb25730
-- spec PRE-2 b6072bf7b7d139c4
-- spec PRE-2 f414c7368cf38941
-- spec PRE-2 bd7693f121705d76
-- spec PRE-2 07ca9d707d13cd6a
-- spec PRE-2 32284f4b9f5a312c
-- spec PRE-2 cb8edeaa93705012
-- spec PRE-2 aae08cd32212bb40
-- spec PRE-2 5398e02c5c8325e3
/-- The eight functions with their bodies. They hold what the appendix says
of a cancellation state beside them: `cancel_fire` alone writes `fired`, no
function returns a `CancelState`, and none calls a host function. -/
def cancellationLines : List String := [
  "fn cancel_state(watch: &CancelWatch) -> result: SharedRead<CancelState> reads(watch) {",
  "  return shared_read_share::<CancelState>(shared: &watch^.state);",
  "}",
  "",
  "fn cancel_source() -> result: CancelSource pure {",
  "  let unfired = False();",
  "  let fresh = CancelState(fired: unfired);",
  "  let made = shared_new::<CancelState>(value: move fresh);",
  "  return CancelSource(state: move made);",
  "}",
  "",
  "fn cancel_share(source: &CancelSource) -> result: CancelSource reads(source) {",
  "  let further = shared_share::<CancelState>(shared: &source^.state);",
  "  return CancelSource(state: move further);",
  "}",
  "",
  "fn cancel_watch(source: &CancelSource) -> result: CancelWatch reads(source) {",
  "  let view = shared_read::<CancelState>(shared: &source^.state);",
  "  return CancelWatch(state: move view);",
  "}",
  "",
  "fn cancel_fire(source: &CancelSource) -> result: unit reads(source) waits {",
  "  atomic state = &source^.state {",
  "    set state^.fired = True();",
  "  }",
  "  return unit;",
  "}",
  "",
  "fn cancel_never() -> result: CancelWatch pure {",
  "  let source = cancel_source();",
  "  let watch = cancel_watch(source: &source);",
  "  return move watch;",
  "}",
  "",
  "fn close_cancel_source(source: CancelSource) -> result: unit pure {",
  "  return unit;",
  "}",
  "",
  "fn close_cancel_watch(watch: CancelWatch) -> result: unit pure {",
  "  return unit;",
  "}"]

end Kernel.Prelude
