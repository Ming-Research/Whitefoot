import Fixtures.Calls
import Fixtures.EntryReturnInstances
import Fixtures.OwnershipCases
import Fixtures.SelectedReferences

/-!
# A reference passed beside an argument that takes a part of its target

`set x.inner = g(old: move x.inner, r: r)` where `r` refers to `x`: the
target's old value enters `g` by value, so on entry `x.inner` holds none, while
`g`'s row reads `r.label` alone. REF-2 keeps `r`, which selects neither the
taken part nor a place below it, OP-12 asks only that `g`'s row write, move out
of or free no prefix of the target, and EFF-5 compares the consumption of
`x.inner` with `r.label`, a sibling field. In `peek(r: r, owner: move x)` the
reference selects a part of the argument that is moved whole, and the row does
not mention it.
-/

namespace TakenParts

open Kernel

/-! ## The whole programs, and what their callees find on entry -/

def outerDecl := "nocopy struct Inner {\n  value: u64;\n  mark: u64;\n}\n\n" ++
  "nocopy struct Outer {\n  label: u64;\n  inner: Inner;\n}\n\n" ++
  "fn make_outer(first: u64) -> made: Outer pure {\n" ++
  "  let made_inner = Inner(value: first, mark: 4_u64);\n  return Outer(label: 7_u64, inner: move made_inner);\n}\n\n"

def renewDecl := "fn renew(old: Inner, r: &Outer) -> made: Inner reads(r.label) {\n" ++
  "  let n = r^.label;\n  return move old;\n}\n\n"

/-- The update takes `x.inner` while `r`, which refers to `x`, is passed. -/
def partTaken := DeclaredPlaces.program (outerDecl ++ renewDecl)
  ["  let x = make_outer(first: 5_u64);", "  let r = &x;", "  set x.inner = renew(old: move x.inner, r: r);",
   "  let k = x.inner.value;"]

def peekDecl := "fn peek(r: &Inner, owner: Outer) -> got: u64 pure {\n  let n = owner.label;\n  return n;\n}\n\n"

/-- The call takes `x`, a part of which `r` refers to. -/
def ownerTaken := DeclaredPlaces.program (outerDecl ++ peekDecl)
  ["  let x = make_outer(first: 5_u64);", "  let r = &x.inner;", "  let k = peek(r: r, owner: move x);"]

/-- For each parameter of `fn` at its entry points of the run, whether
`EntryArrival` holds of it (`paramB`), and for a reference whether its whole
referent has a value of its type. -/
def entered (fn text : String) : Except String (List (String × Bool × Option Bool)) := do
  let r ← SelectedReferences.followRun DeclaredPlaces.params text
  return r.carries.flatMap fun k =>
    match StatementInstances.atPoint k.prev with
    | none => []
    | some f =>
      if f.point.fn != fn then [] else
      let a := r.read k f
      match SymCode.into r.sym (SPt.of f.point) with
      | .entry sig => sig.params.map fun (x, ty, isRef) =>
          (x, EntryReturnInstances.paramB sig a x ty isRef,
            if !isRef then none else
              some ((a.place x).any fun p => (a.store.get? p).any fun h => (a.place (referentName x)).any fun q =>
                ((ArrivalMoments.tracedOf r.d).referent ty).any fun rty =>
                  captureTyped (ArrivalMoments.tracedOf r.d) rty (sig.ranges.lookup x) a.entry q h))
      | _ => []

def shown {α : Type} [Repr α] : Except String α → String
  | .ok x => s!"{repr x}"
  | .error e => s!"error: {e}"

/-! ## Chapter 7 -/

open OwnFixture in
/-- `partTaken` lowered, its callee's row reading `reads`. -/
def updateBeside (named : List (StepR T)) (reads : List RowStep) : Lowered :=
  { prog := [{
      locals := [("x", "Outer", .own), ("r", if named.isEmpty then "Outer" else "Inner", .ref), ("seen", "u64", .own)],
      nodes := [
        nd [.init "x" (.leaf (lit (strct [strct [u 1], u 2])))] [1],
        nd [.formRef "r" (at_ "x" named)] [2],
        nd [.update (at_ "x" [.field 0]) 1 [.ref (via "r")] []] [3],
        nd [.init "seen" (.leaf (bare (at_ "x" [.field 1])))] [4],
        nd [.scopeExit [["x", "r", "seen"]]] [5],
        nd [retStatus 0] []] },
    { params := [("old", "Inner", .own), ("r", if named.isEmpty then "Outer" else "Inner", .ref)],
      locals := [("n", "u64", .own)], result := some "Inner", row := [rowReads "r" reads],
      nodes := [
        nd [.init "n" (.leaf (bare (via "r" (if named.isEmpty then [.field 1] else [.field 0]))))] [1],
        nd [.scopeExit [["n", "r"]]] [2],
        nd [.ret (some (.leaf (mv (B "old")))) none] []] }] }

open OwnFixture in
/-- `ownerTaken` lowered. -/
def peekBeside : Lowered :=
  { prog := [{
      locals := [("x", "Outer", .own), ("r", "Inner", .ref), ("k", "u64", .own)],
      nodes := [
        nd [.init "x" (.leaf (lit (strct [strct [u 1], u 2])))] [1],
        nd [.formRef "r" (at_ "x" [.field 0])] [2],
        nd [.call 1 [.ref (via "r"), .own (mv (B "x"))] [] (some "k") false] [3],
        nd [.scopeExit [["x", "r", "k"]]] [4],
        nd [retStatus 0] []] },
    { params := [("r", "Inner", .ref), ("owner", "Outer", .own)], locals := [("n", "u64", .own)],
      result := some "u64",
      nodes := [
        nd [.init "n" (.leaf (bare (at_ "owner" [.field 1])))] [1],
        nd [.scopeExit [["r", "owner"]]] [2],
        nd [.ret (some (.leaf (bare (B "n")))) none] []] }] }

open OwnFixture in
def judged (low : Lowered) : String :=
  let r := checkRun low
  s!"rejected by {(checkOwnership cells low.pr low.prog).map (·.rule)}, " ++
    s!"arguments apart {programArgsApart cells low.pr low.prog}, ended {r.machine.ended.isSome}, exit {r.exit}, " ++
    s!"findings {r.findings.take 4}"

/-! ## Chapters 9 and 14 -/

open Probe.Calls in
/-- EFF-5 of `renew`'s call, its row reading `steps` of `r`. -/
def renewApart (steps : List RStep) : Bool :=
  (eff5Check (overlapAt []) (bnd [valP "old" .record, refP "r"] [ent .reads "r" steps])
    { callee := "renew",
      args := [.byValue true (some (loc "x" [.field "inner"])) [] "x", .ref [loc "x"]] }).isNone

open Probe.Calls in
def peekApart : Bool :=
  (eff5Check (overlapAt []) (bnd [refP "r", valP "owner" .record] [])
    { callee := "peek",
      args := [.ref [loc "x" [.field "inner"]], .byValue true (some (loc "x")) [] "x"] }).isNone

#eval show IO Unit from throw (IO.userError ("\n".intercalate [
  s!"run: {DeclaredPlaces.problems "part taken" partTaken}, {DeclaredPlaces.problems "owner taken" ownerTaken}",
  s!"code: {DeclaredPlaces.unfinished "part taken" partTaken}, {DeclaredPlaces.unfinished "owner taken" ownerTaken}",
  s!"renew: {shown (entered "renew" partTaken)}",
  s!"peek: {shown (entered "peek" ownerTaken)}",
  s!"chapter 7, renew: {judged (updateBeside [] [.field 1])}",
  s!"chapter 7, renew reads all: {judged (updateBeside [] [])}",
  s!"chapter 7, r at the target: {judged (updateBeside [.field 0] [])}",
  s!"chapter 7, peek: {judged peekBeside}",
  s!"EFF-5: label {renewApart [.field "label"]}, inner {renewApart [.field "inner"]}, all {renewApart []}, peek {peekApart}"]))

end TakenParts
