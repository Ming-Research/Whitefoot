module

public import Whitefoot.Prelude.LinkedSource
public import Whitefoot.Prelude.Read

/-!
# The functions of `std::time` with bodies: cancellation and the comparisons of instants

Appendix B gives bodies to `std::time`'s eight cancellation functions and to the
two that compare instants [PRE-2], so a call of one is a call of a function with
a body and no host call. This module holds the bodies' text and links it with a
program's: the program's paths to these declarations and the names the bodies
use become one name each, the declarations' full path, and the bodies' functions
follow the program's own. A program's own function `cancel_source` keeps its
name, so the two are apart.

The syntax check compares the text with the appendix.
-/

@[expose] public section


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
-- spec PRE-2 99681beef65378e7
/-- The eight functions with their bodies. They hold what the appendix says
of a live object: only `cancel_fire` writes its flag. A last close can
transfer the state for reuse. Observing true implies an earlier firing
only when the object started false, as `cancel_source` initializes it. -/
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

/-- The struct the comparisons read, as the module's record declares it. -/
def instantTypeLines : List String := [
  "public opaque struct Instant {",
  "  ticks: u64;",
  "}"]

-- spec PRE-2 70984d5e23d3f85c
-- spec PRE-2 7e3527266156b9a5
-- spec PRE-2 68d20c023b51b19b
-- spec PRE-2 5c16fda7363f2a5f
-- spec PRE-2 5c4cd6f74b516ada
/-- The two functions that compare instants, with their bodies. -/
def instantLines : List String := [
  "fn nanoseconds_from(earlier: Instant, later: Instant) -> result: u64 pure repeatable {",
  "  return later.ticks -sat earlier.ticks;",
  "}",
  "",
  "fn instant_reached(deadline: Instant, instant: Instant) -> result: Bool pure repeatable {",
  "  return instant.ticks >= deadline.ticks;",
  "}"]

/-- The implementation record beside time/module.wfm in the standard
library. Include it in the build input before resolving any calls, so the
module reader sees the calls inside the bodies too [PRE-2, MOD-2]. -/
def timeImplementation (stdRoot : Modules.DirId) : Modules.FileId × String :=
  ((stdRoot ++ ["time"], "time.wf"),
    String.intercalate "\n" (instantLines ++ [""] ++ cancellationLines) ++ "\n")

def cancellationPath (name : String) : String := "std::time::" ++ name

def cancelTy (name : String) : Ty := .named (.host (cancellationPath name)) [] [] []

/-- The instances of the prelude's functions that the bodies call, in the
order of the calls. -/
def cancellationInstances : List (String × List Ty × List CArg) :=
  ["shared_read_share", "shared_new", "shared_share", "shared_read"].map (·, [cancelTy "CancelState"], [])

/-- The bindings of the bodies that hold a handle where their scope ends, each
a function, the binding and its declared type. Every other binding of a type
that holds one is moved out before. -/
def cancellationOwners : List (String × String × Ty) := [
  (cancellationPath "close_cancel_source", "source", cancelTy "CancelSource"),
  (cancellationPath "close_cancel_watch", "watch", cancelTy "CancelWatch"),
  (cancellationPath "cancel_never", binderName "source" [0], cancelTy "CancelSource")]

/-- The rows' parameters with the releases the bodies owe: a scope end
releases each of `owners` it ends, by the walk of its declared type [STOR-3]. -/
def withCancellationReleases (tc : TypeCells Ty) (prm : RowParams)
    (owners : List (String × String × Ty) := cancellationOwners) : RowParams :=
  { prm with
    release := fun pt act gone =>
      ((owners.filter fun (f, x, _) => f == pt.fn && gone.contains x).map fun (_, x, t) =>
        (Place.binding act x, releaseWalk tc t)) ++ prm.release pt act gone }

/-! ## Linking -/

mutual
def mapLeaves (f : Tok → Tok) : Tree → Tree
  | .leaf t => .leaf (f t)
  | .node p ks => .node p (mapLeavesList f ks)

def mapLeavesList (f : Tok → Tok) : List Tree → List Tree
  | [] => []
  | k :: ks => mapLeaves f k :: mapLeavesList f ks
end

/-- The one token that stands for a written path of a declaration of `std::time`
`x`: `std::time::x`, or `x` below a module alias of the program [MOD-4, MOD-5].
A lone name is no such path; where it is an alias of a function or a type, the
alias's own target is replaced. -/
def cancellationToken (program : Source) (names : List String) (path : List Tok) : Option Tok :=
  match path, path.getLast?, program.expand ((path.map (·.text)).filter (· != "::")) with
  | root :: _ :: _, some x, ["std", "time", name] =>
    if names.contains name then some { x with text := cancellationPath name, start := root.start } else none
  | _, _, _ => none

mutual
/-- A program's tree with every path to a declaration of `names` as one
name: a callee's, a type's and an alias's target. -/
def namePaths (program : Source) (names : List String) : Tree → Tree
  | .leaf t => .leaf t
  | .node p ks =>
    let written := match p with
      | "callee" | "type_path" => cancellationToken program names (Tree.tokensList ks)
      | "alias_decl" => cancellationToken program names ((Tree.tokensList (ks.drop 3)).dropLast)
      | _ => none
    match p, written with
    | "type_path", some t => .leaf t
    | "alias_decl", some t => .node p (ks.take 3 ++ .leaf t :: ks.drop (ks.length - 1))
    | _, some t => .node p [.leaf t]
    | _, none => .node p (namePathsList program names ks)

def namePathsList (program : Source) (names : List String) : List Tree → List Tree
  | [] => []
  | k :: ks => namePaths program names k :: namePathsList program names ks
end

-- spec PRE-2 0e4c285804271309
/-- The program derivation tree with the declarations of `lines` after its
own, where it names one of them, and as it is where it names none. Their
tokens lie after the program's, so one offset still names one token. -/
def withBodies (lines : List String) (program : Tree) : Option Tree := do
  let library ← parseFence lines
  let read := readSource library
  let names := read.structs.map (·.1) ++ read.fns.map (·.name)
  let named := namePaths (readSource program) names program
  if named.tokens.all fun t => !(names.map cancellationPath).contains t.text then return program
  let past := program.tokens.foldl (fun n t => max n t.stop) 0 + 1
  return .node program.prod (named.kids ++ library.kids.map (mapLeaves fun t =>
    { t with text := if names.contains t.text then cancellationPath t.text else t.text,
             start := t.start + past, stop := t.stop + past }))

/-- The program with the cancellation declarations, where it names one. -/
def withCancellation (program : Tree) : Option Tree :=
  withBodies (cancellationTypeLines ++ "" :: cancellationLines) program

/-- The program with `Instant` and the functions that compare two instants,
where it names one. -/
def withInstants (program : Tree) : Option Tree :=
  withBodies (instantTypeLines ++ "" :: instantLines) program

/-- Whether a source holds the cancellation functions. -/
def holdsCancellation (src : Source) : Bool := (src.fn? (cancellationPath "cancel_source")).isSome

end Kernel.Prelude
