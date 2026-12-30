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

`OwnershipPremises` leaves both calls out today: its `coarseCallsOk` counts
each reference parameter as read whole. #2047 removes that and goes on to use
these two programs.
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

/-- At the entry of `fn` in the run, each parameter with whether what
`EntryArrival` asks of it holds (`paramB`). -/
def entered (fn text : String) : Except String (List (String × Bool)) := do
  let r ← SelectedReferences.followRun DeclaredPlaces.params text
  let .entry sig := SymCode.into r.sym { fn, pos := [], tag := "entry" } | .error s!"no entry of {fn}"
  let some a := r.carries.findSome? fun k =>
    (StatementInstances.atPoint k.prev).bind fun f => if f.point.fn == fn then some (r.read k f) else none
    | .error s!"{fn} is not entered"
  return sig.params.map fun (x, ty, isRef) => (x, EntryReturnInstances.paramB sig a x ty isRef)

/-- Whether `entered` gives this. -/
def enters (fn text : String) (params : List (String × Bool)) : Bool :=
  match entered fn text with
  | .ok found => found == params
  | .error _ => false

-- The symbolic code goes on past both calls, and what it says of each
-- callee's entry is false there: the reference's referent has a part, or is
-- a part, that holds no value.
#guard DeclaredPlaces.unfinished "part taken" partTaken == []
#guard DeclaredPlaces.unfinished "owner taken" ownerTaken == []
#guard !(DeclaredPlaces.problems "part taken" partTaken).isEmpty
#guard !(DeclaredPlaces.problems "owner taken" ownerTaken).isEmpty
#guard enters "renew" partTaken [("old", true), ("r", false)]
#guard enters "peek" ownerTaken [("r", false), ("owner", true)]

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
      locals := [("n", "u64", .own)], results := ["Inner"], row := [rowReads "r" reads],
      nodes := [
        nd [.init "n" (.leaf (bare (via "r" (if named.isEmpty then [.field 1] else [.field 0]))))] [1],
        nd [.scopeExit [["n", "r"]]] [2],
        nd [.ret [.leaf (mv (B "old"))] none] []] }] }

open OwnFixture in
/-- `ownerTaken` lowered. -/
def peekBeside : Lowered :=
  { prog := [{
      locals := [("x", "Outer", .own), ("r", "Inner", .ref), ("k", "u64", .own)],
      nodes := [
        nd [.init "x" (.leaf (lit (strct [strct [u 1], u 2])))] [1],
        nd [.formRef "r" (at_ "x" [.field 0])] [2],
        nd [.call 1 [.ref (via "r"), .own (mv (B "x"))] [] ["k"] false] [3],
        nd [.scopeExit [["x", "r", "k"]]] [4],
        nd [retStatus 0] []] },
    { params := [("r", "Inner", .ref), ("owner", "Outer", .own)], locals := [("n", "u64", .own)],
      results := ["u64"],
      nodes := [
        nd [.init "n" (.leaf (bare (at_ "owner" [.field 1])))] [1],
        nd [.scopeExit [["r", "owner"]]] [2],
        nd [.ret [.leaf (bare (B "n"))] none] []] }] }

open OwnFixture in
/-- The rules by which chapter 7 rejects a program. -/
def rejectedBy (low : Lowered) : List String := (checkOwnership cells low.pr low.prog).map (·.rule)

-- Chapter 7 accepts both. A reference to the target itself ends with it.
#guard rejectedBy (updateBeside [] [.field 1]) == []
#guard rejectedBy peekBeside == []
#guard rejectedBy (updateBeside [.field 0] []) == ["REF-2"]

/-! ## Chapter 9

The fixture's paths call the taken part `left` and the other `right`. -/

open Probe.Calls in
/-- `renew`'s boundary, its row reading `steps` of `r`. -/
def renewBoundary (steps : List RStep) : Boundary FTy Clause :=
  bnd [valP "old" .record, refP "r"] [ent .reads "r" steps]

open Probe.Calls in
def renewCall : CallSite :=
  { callee := "renew", args := [.byValue true (some (loc "x" [.field "left"])) [] "x", .ref [loc "x"]] }

open Probe.Calls in
def peekCall : CallSite :=
  { callee := "peek", args := [.ref [loc "x" [.field "left"]], .byValue true (some (loc "x")) [] "x"] }

open Probe.Calls in
def peekBoundary : Boundary FTy Clause := bnd [refP "r", valP "owner" .record] []

-- EFF-5 clause 2 compares the taken part with what the row reads: the other
-- field is apart from it, the part itself and the whole are not.
#guard (eff5Check (Probe.Calls.overlapAt []) (renewBoundary [.field "right"]) renewCall).isNone
#guard (eff5Check (Probe.Calls.overlapAt []) (renewBoundary [.field "left"]) renewCall).isSome
#guard (eff5Check (Probe.Calls.overlapAt []) (renewBoundary []) renewCall).isSome
#guard (eff5Check (Probe.Calls.overlapAt []) peekBoundary peekCall).isNone

open Probe.Calls in
/-- The selected element is identical. Only the source of the inner
offset changes. Both range endpoints belong to the first argument. -/
private def borrowBeside (inner : CodePath) : CallSite :=
  { callee := "look"
    args := [.ref [loc "v" [.range "lo" "hi", .index "k"]],
      .byValue true (some (loc "s" [.field "token"])) [] "token"]
    borrowOffsets := [(0, loc "s" [.field "lo"]), (0, loc "s" [.field "hi"]), (0, inner)] }

open Probe.Calls in
private def lookBoundary : Boundary FTy Clause :=
  bnd [refP "at", valP "token" .record] [ent .reads "at" []]

open Probe.Calls in
#guard (eff5Check (overlapAt []) lookBoundary (borrowBeside (loc "s" [.field "k"]))).isNone

open Probe.Calls in
#guard
  let inner := loc "s" [.field "token", .field "number"]
  eff5Check (overlapAt []) lookBoundary (borrowBeside inner) ==
    some ⟨{ write := false, path := inner }, { write := true, path := loc "s" [.field "token"] }⟩

/-! ## The limit of what is proved

The proofs take a program whose calls hold apart from a consumed argument each
other reference's whole target (`wholeCallOk`, of `coarseCallsOk` in
`ViewPremises`), which neither call does. Without that limit (#1891), the
statement of an entry (`EntryArrival`) may ask for no value at a part the call
took that the row and the contract do not name. -/

#guard !wholeCallOk (renewBoundary [.field "right"]) (Probe.Calls.overlapAt []) renewCall
#guard !wholeCallOk peekBoundary (Probe.Calls.overlapAt []) peekCall
#guard !programArgsApart OwnFixture.cells (updateBeside [] [.field 1]).pr (updateBeside [] [.field 1]).prog
#guard !programArgsApart OwnFixture.cells peekBeside.pr peekBeside.prog

end TakenParts
