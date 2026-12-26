import Whitefoot.TypingStatements
import Fixtures.RowsRealized
import Fixtures.KernelRfl

/-!
# The operand of a match and of a `propagate` is of its node's type

The clause `operands` of `SourceTyped` ties two views at a point that
dispatches: the walk of the operand (`operandWalk`), over what chapter 7's node
of the point reads, ends in the type chapter 9's node dispatches on. The first
concurrent case has no such point, so the clause is shown here
(`Operand`, `operands_typed`) at the three of the source of
`RowsRealized.lean`, whose nodes are realized with the operand the walk
follows (`sourceOperand`):

- `propagate read(flag: flag)`, which takes the call's result;
- the match on the result of `run`;
- `match k +wrap 1_u8`, whose operand applies an operation to a binding.

The bodies are chapter 7's view of the source along the execution its run
takes, written by hand: `main` takes the failure arm. A match consumes the same
scrutinee in either arm. The kinds come from the bodies' declarations, through
`nodeTape`. Where a read gives another type, the clause fails (`refused`).
-/

namespace Probe.DispatchTyped

open Kernel Probe.Calls Probe.RowsRealized

/-! ## The types -/

/-- The types of the source: `u8`, and `Res`, an enum of two variants that each
hold a `u8` and that has no copy. -/
def cells : TypeCells FTy where
  copy
    | .u8 | .u64 => true
    | _ => false
  dropStatus _ := .allowed
  fields _ := []
  variants
    | .result ok err => [[ok], [err]]
    | _ => []
  elem _ := none
  window _ := false
  subscript _ := ⟨true, false, fun _ _ i => i⟩
  rangeKind _ := none
  pageSize _ := 1
  segmentExtent _ _ _ := none
  segmented _ := false
  handle _ := false
  primitive
    | .u8 | .u64 => true
    | _ => false
  scalar
    | .u8, v => v.isInt 8 false
    | .u64, v => v.isInt 64 false
    | _, _ => false
  releaseAction _ := false
  word := .u64
  size _ := none
  noValue _ := false

/-- The types the walk reads of the source: `+wrap` takes two `u8`s. -/
def types : SourceTypes FTy where
  literal
    | .int 8 false _ => some .u8
    | .int 64 false _ => some .u64
    | _ => none
  truth := .color
  row
    | "+wrap", [], [.u8, .u8] => some .u8
    | _, _, _ => none
  construction _ := none
  runs _ _ := none

/-! ## Chapter 7's view -/

def whole (x : String) : RPlace FTy := ⟨.binding x, []⟩
def copied (x : String) : Leaf FTy := .use (whole x) .bare
def moved (x : String) : Leaf FTy := .use (whole x) .move

/-- Each binding of an edge in a scope of its own, the last declared first. -/
def leave (xs : List String) : Ev FTy := .scopeExit (xs.map fun x => [x])

/-- The binding of `main`, the results the two calls hand back, and the
returned values' bindings. -/
def k : String := binderName "k" [0]
def fromRun : String := hiddenName "result" [1]
def fromRead : String := hiddenName "result" [0]
def n : String := binderName "n" [0]
def kept : String := hiddenName "ret0" [1]

/-- `main`: 2 is the match on the result of `run`, in its failure arm, and 3
the match on `k +wrap 1_u8`, which reads `k`. -/
def mainBody : Body FTy where
  locals := [(k, .u8, .own), (fromRun, resT, .own), (kept, .u8, .own)]
  result := some .u8
  nodes := [
    { evs := [.init k (.leaf (.lit (.int 8 false 7)))], succ := [1] },
    { evs := [.call 1 [.own (copied k), .own (copied k)] [] (some fromRun) false], succ := [2] },
    { evs := [.select (moved fromRun) 1 [] [0], .scopeExit []], succ := [3] },
    { evs := [.read (whole k)], succ := [4] },
    { evs := [.init kept (.leaf (copied k)), leave [k]], succ := [5] },
    { evs := [.ret (some (.leaf (copied kept))) none] }]

/-- `run`: 1 is the forwarding construct, where it goes on. -/
def runBody : Body FTy where
  params := [("flag", .u8, .own), ("buf", .u8, .own)]
  locals := [(fromRead, resT, .own), (n, .u8, .own), (kept, resT, .own)]
  result := some resT
  nodes := [
    { evs := [.call 2 [.own (copied "flag")] [] (some fromRead) false], succ := [1] },
    { evs := [.select (moved fromRead) 0 [(n, 0)] [], .scopeExit []], succ := [2] },
    { evs := [.init kept (.agg false 0 [copied n]), leave [n, "buf", "flag"]], succ := [3] },
    { evs := [.ret (some (.leaf (moved kept))) none] }]

def readBody : Body FTy where
  params := [("flag", .u8, .own)]
  locals := [(kept, resT, .own)]
  result := some resT
  nodes := [
    { evs := [.init kept (.agg false 1 [copied "flag"]), leave ["flag"]], succ := [1] },
    { evs := [.ret (some (.leaf (moved kept))) none] }]

def bodies : OwnProgram FTy := [mainBody, runBody, readBody]

def noFacts : Nat → Nat → Query FTy → Bool := fun _ _ _ => false

-- Chapter 7 accepts the bodies, so a node's state is that of a program it
-- judges.
#guard accepted cells noFacts bodies

/-! ## The points that dispatch -/

def propagatePt : SourcePt := ⟨"run", [0], 1, none⟩
def resultPt : SourcePt := ⟨"main", [1], 1, none⟩
def sumPt : SourcePt := ⟨"main", [1, 1, 0], 0, none⟩

def nodeOf (pt : SourcePt) : Option (Nat × Nat) :=
  if pt = propagatePt then some (1, 1) else if pt = resultPt then some (0, 2) else if pt = sumPt then some (0, 3)
  else none

/-- What the walk of the operand ends in over what the point's node reads. -/
def handed (kw : KeyWidths) (pt : SourcePt) : Option (Kind FTy) :=
  match nodeOf pt with
  | none => none
  | some (fn, j) =>
    match nodeAt? cells bodies noFacts fn j with
    | none => none
    | some (c, a, node) =>
      match StateT.run (operandWalk types cells siteCode pt) (nodeTape kw c (types.runs fn) a node) with
      | .ok (κ, _) => some κ
      | .error _ => none

/-- The type chapter 9's node at a point dispatches on. -/
def dispatchedOn (pt : SourcePt) : Option FTy :=
  match real.site pt with
  | none => none
  | some (name, i) =>
    match prog.fn? name with
    | none => none
    | some f =>
      match f.body with
      | none => none
      | some b => operandType (b.node i)

/-- What the clause `operands` says of the walk's end over a tape. -/
def Ends (pt : SourcePt) (t : FTy) (tape : Tape FTy) : Prop :=
  match StateT.run (operandWalk types cells siteCode pt) tape with
  | .ok (κ, _) => κ = .value t
  | .error e => e = .stops

/-- The clause `operands` of `SourceTyped` at one point. -/
def Operand (pt : SourcePt) : Prop :=
  ∀ (fn j : Nat) (c : Ctx FTy) (a : AState FTy) (node : Node FTy) (kw : KeyWidths) (name : String) (i : Nat)
    (f : Fn FTy Clause) (b : BodyView FTy) (t : FTy),
    nodeOf pt = some (fn, j) → nodeAt? cells bodies noFacts fn j = some (c, a, node) →
    real.site pt = some (name, i) → prog.fn? name = some f → f.body = some b → i ≠ b.normalExit → i ≠ b.returnSink →
    operandType (b.node i) = some t → Ends pt t (nodeTape kw c (types.runs fn) a node)

/-- The clause holds where the walk ends in the type of the node, and so with a
value and not with another part's text. -/
theorem operand_of {pt : SourcePt} {t : FTy} (ends : ∀ kw, handed kw pt = some (.value t))
    (view : dispatchedOn pt = some t) : Operand pt := by
  intro fn j c a node kw name i f b u point there site found body _ _ is
  have ends := ends kw
  unfold handed at ends
  rw [point] at ends
  dsimp only at ends
  rw [there] at ends
  dsimp only at ends
  unfold dispatchedOn at view
  rw [site] at view
  dsimp only at view
  rw [found] at view
  dsimp only at view
  rw [body] at view
  dsimp only at view
  rw [is] at view
  cases view
  unfold Ends
  cases run : StateT.run (operandWalk types cells siteCode pt) (nodeTape kw c (types.runs fn) a node) with
  | error e =>
    rw [run] at ends
    cases ends
  | ok r =>
    obtain ⟨κ, rest⟩ := r
    rw [run] at ends
    exact Option.some.inj ends

/-- At each of the three points the walk ends in the type of chapter 9's node,
which gives the point one. -/
theorem propagate_ends (kw : KeyWidths) : handed kw propagatePt = some (.value resT) := by kernel_rfl
theorem result_ends (kw : KeyWidths) : handed kw resultPt = some (.value resT) := by kernel_rfl
theorem sum_ends (kw : KeyWidths) : handed kw sumPt = some (.value .u8) := by kernel_rfl

theorem propagate_view : dispatchedOn propagatePt = some resT := by kernel_rfl
theorem result_view : dispatchedOn resultPt = some resT := by kernel_rfl
theorem sum_view : dispatchedOn sumPt = some .u8 := by kernel_rfl

/-- The clause `operands` at the `propagate`, at the match on a call's result
and at the match on an expression. -/
theorem operands_typed : Operand propagatePt ∧ Operand resultPt ∧ Operand sumPt :=
  ⟨operand_of propagate_ends propagate_view, operand_of result_ends result_view, operand_of sum_ends sum_view⟩

/-! ## A read of another type -/

/-- One read, which gives a `u64`. -/
def wrong : Tape FTy := [some (.value .u64)]

theorem propagate_wrong : StateT.run (operandWalk types cells siteCode propagatePt) wrong = .ok (.value .u64, []) := by
  kernel_rfl
theorem result_wrong : StateT.run (operandWalk types cells siteCode resultPt) wrong = .ok (.value .u64, []) := by
  kernel_rfl
theorem sum_wrong : StateT.run (operandWalk types cells siteCode sumPt) wrong = .error .fault := by kernel_rfl

/-- The clause fails at each point where its read gives a `u64`: the two that
take a result hand on a value of the wrong type, and `+wrap` takes no `u64`
beside a `u8`. -/
theorem refused : ¬ Ends propagatePt resT wrong ∧ ¬ Ends resultPt resT wrong ∧ ¬ Ends sumPt .u8 wrong := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · unfold Ends at h
    rw [propagate_wrong] at h
    cases h
  · unfold Ends at h
    rw [result_wrong] at h
    cases h
  · unfold Ends at h
    rw [sum_wrong] at h
    cases h

end Probe.DispatchTyped
