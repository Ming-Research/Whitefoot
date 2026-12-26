import Whitefoot.Prelude.LinkedSource
import Whitefoot.Prelude.Read

/-!
# The cancellation functions of `std::time`, by their bodies

Appendix B gives `std::time`'s eight cancellation functions bodies [PRE-2],
so a call of one is a call of a function with a body and no host call. This
module holds the bodies' text and links it with a program's: the program's
paths to the module's cancellation declarations and the names the bodies use
become one name each, the declarations' full path, and the bodies' functions
follow the program's own. A program's own function `cancel_source` keeps its
name, so the two are apart.

The syntax check compares the text with the appendix.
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

/-- The eight functions with their bodies. -/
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

private def cancellationPath (name : String) : String := "std::time::" ++ name

private def cancelTy (name : String) : Ty := .named (.host (cancellationPath name)) [] [] []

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
private def mapLeaves (f : Tok → Tok) : Tree → Tree
  | .leaf t => .leaf (f t)
  | .node p ks => .node p (mapLeavesList f ks)

private def mapLeavesList (f : Tok → Tok) : List Tree → List Tree
  | [] => []
  | k :: ks => mapLeaves f k :: mapLeavesList f ks
end

/-- The one token that stands for a written path `std::time::x` of a
cancellation declaration `x`. -/
private def cancellationToken (names : List String) (path : List Tok) : Option Tok :=
  match path with
  | [root, _, inner, _, x] =>
    if root.text == "std" && inner.text == "time" && names.contains x.text then
      some { x with text := cancellationPath x.text, start := root.start }
    else none
  | _ => none

mutual
/-- A program's tree with every path to a cancellation declaration as one
name: a callee's, a type's and an alias's target. -/
private def namePaths (names : List String) : Tree → Tree
  | .leaf t => .leaf t
  | .node p ks =>
    let written := match p with
      | "callee" | "type_path" => cancellationToken names (Tree.tokensList ks)
      | "alias_decl" => cancellationToken names ((Tree.tokensList (ks.drop 3)).dropLast)
      | _ => none
    match p, written with
    | "type_path", some t => .leaf t
    | "alias_decl", some t => .node p (ks.take 3 ++ .leaf t :: ks.drop (ks.length - 1))
    | _, some t => .node p [.leaf t]
    | _, none => .node p (namePathsList names ks)

private def namePathsList (names : List String) : List Tree → List Tree
  | [] => []
  | k :: ks => namePaths names k :: namePathsList names ks
end

/-- The program derivation tree with the cancellation declarations after its
own, where it names one of them, and as it is where it names none. Their
tokens lie after the program's, so one offset still names one token. -/
def withCancellation (program : Tree) : Option Tree := do
  let library ← parseFence (cancellationTypeLines ++ "" :: cancellationLines)
  let read := readSource library
  let names := read.structs.map (·.1) ++ read.fns.map (·.name)
  let named := namePaths names program
  if named.tokens.all fun t => !(names.map cancellationPath).contains t.text then return program
  let past := program.tokens.foldl (fun n t => max n t.stop) 0 + 1
  return .node program.prod (named.kids ++ library.kids.map (mapLeaves fun t =>
    { t with text := if names.contains t.text then cancellationPath t.text else t.text,
             start := t.start + past, stop := t.stop + past }))

/-- Whether a source holds the cancellation functions. -/
def holdsCancellation (src : Source) : Bool := (src.fn? (cancellationPath "cancel_source")).isSome

end Kernel.Prelude
