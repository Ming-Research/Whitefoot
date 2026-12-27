import Whitefoot.DescribeProof.Forms.ValueMatched

/-!
# A match on a value a call returned (part L8, #2122)

A match whose scrutinee is a call goes on at its phase 1. Its row takes the
value out of the slot the return put it in, and dispatches on it as a match on a
held value does (`value_dispatched`). From there on the row's store has nothing
in the slot, which no act names.
-/

namespace Kernel

namespace FormsProof

open DescribeProof DescribeProof.Formed StateProof.Extend StateProof.ValueActs

/-- The slot of a result is not the binding the acts keep a scrutinee in. -/
theorem slot_scrutinee (pos : SPos) : hiddenName "result" pos ≠ binderName "%scrutinee" pos := by
  intro same
  have parts : ∀ w : String, (binderName w pos).toList = w.toList ++ ("@".toList ++ (toString pos).toList) := by
    intro w
    rw [binderName, String.toList_append, String.toList_append, List.append_assoc]
  have same : (binderName ("#" ++ "result") pos).toList = (binderName "%scrutinee" pos).toList :=
    congrArg String.toList same
  rw [parts ("#" ++ "result"), parts "%scrutinee",
    show ("#" ++ "result").toList = '#' :: "result".toList by decide +kernel,
    show "%scrutinee".toList = '%' :: "scrutinee".toList by decide +kernel, List.cons_append, List.cons_append] at same
  exact absurd (List.cons.inj same).1 (by decide)

section Shape

variable {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {fn : SourceFn} {name : String}
  {pos : SPos} {caller : Option ActId} {rd : ActReads σ} {fuel : Nat} {act : ActId} {pi : PosInfo}

/-- The edges of a match at its phase 1: the value is the call's result. -/
theorem resumed_edges {s : Tree} (test : (testKind? s).getD s.prod = "match_stmt") :
    stmtEdges prm sp src fn ⟨name, pos, 1, caller⟩ s rd fuel =
      armedEdges fn ⟨name, pos, 1, caller⟩ s (takenNames prm src fn.name s pos) (followingWith fn.body pos) []
        (armedSteps prm src s pos (fun tag => s!"{pos}.{1} {tag}") [] s!"{pos}.0 {"result"}"
          (some (.value (binderName "%scrutinee" pos) s!"{pos}.0 {"result"}"))) := by
  simp only [stmtEdges, early1, test, ↓reduceIte]
  rfl

/-- The row of a match at its phase 1. -/
theorem match_after_row (kind : pi.stmt.prod = "match_stmt") :
    ∃ copy, stmtRow (fun q _ => q) prm src posInfo ⟨name, pos, 1, caller⟩ act fn pi =
      takeOne (Place.binding act (hiddenName "result" pos)) copy
        (dispatched prm src act fn ⟨name, pos, 1, caller⟩ pi.stmt (takenNames prm src name pi.stmt pos) pi.next none) := by
  refine ⟨?_, ?_⟩
  rotate_left
  · simp only [stmtRow, early1, kind, Nat.reduceBEq, BEq.rfl, Bool.false_eq_true, ↓reduceIte]
    rfl

/-- The row of a binding whose initializer is such a match. -/
theorem value_match_after_row (kind : pi.stmt.prod = "let_stmt") (bound : formOf pi.stmt = none) {w : Tree}
    (form : valueForm? pi.stmt = some w) (test : w.prod = "value_match") :
    ∃ copy, stmtRow (fun q _ => q) prm src posInfo ⟨name, pos, 1, caller⟩ act fn pi =
      takeOne (Place.binding act (hiddenName "result" pos)) copy
        (dispatched prm src act fn ⟨name, pos, 1, caller⟩ pi.stmt (takenNames prm src name pi.stmt pos) pi.next none) := by
  have other : ("value_match" == "value_if") = false := by decide
  refine ⟨?_, ?_⟩
  rotate_left
  · simp only [stmtRow, early1, kind, bound, form, test, other, Nat.reduceBEq, BEq.rfl, Bool.false_eq_true, ↓reduceIte]
    rfl

end Shape

section Resumed

variable {R : Reader} {src : SourceProgram} {env : Env} {entryStart : EntryStart} {m : Machine SourcePt}
  {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {st0 : State (R.setting src)} {inputs held : SValuation → Prop}
  {a : ArrivalAt (R.setting src)} {strand : Strand SourcePt} {fn : SourceFn} {pi : PosInfo}
  {rd : ActReads (R.setting src)} {fuel : Nat} {written : Tree → Tree} {name : String} {pos : SPos}
  {caller : Option ActId} {acc : List RowEvent}

/-- A match whose scrutinee's value a call returned goes on by the edge of its
arm.

- `free`, `unnamed`: the slot is the row's own.
- `slot`, `typed`: it holds the value the acts call the call's result, of the
  type `ty`.
- `spares`, `vacant`: as for `value_dispatched`. -/
theorem match_after_takes
    (row : AtRow R src env entryStart m prior s f st0 strand fn ⟨name, pos, 1, caller⟩ pi rd fuel written)
    (history : ReadsTrace (R.setting src) (R.history src))
    (self : pi.stmt.stmt = pi.stmt) (loops : pi.stmt.prod ≠ "for_stmt") (holds : pi.stmt.prod ≠ "atomic_stmt")
    (test : (testKind? pi.stmt).getD pi.stmt.prod = "match_stmt")
    (steps : ∃ copy, stmtRow (fun q _ => q) (R.params src) (R.source src) posInfo ⟨name, pos, 1, caller⟩ f.readAct fn
      pi = takeOne (Place.binding f.readAct (hiddenName "result" pos)) copy
        (dispatched (R.params src) (R.source src) f.readAct fn ⟨name, pos, 1, caller⟩ pi.stmt
          (takenNames (R.params src) (R.source src) name pi.stmt pos) pi.next none))
    {ty : (R.setting src).Ty} (type : st0.tyOf (st0.canon s!"{pos}.0 {"result"}") = some ty)
    (free : SlotFree R src m f strand (hiddenName "result" pos))
    (unnamed : ∀ r ∈ st0.roots, r.1 ≠ hiddenName "result" pos)
    (slot : ∀ h, a.store.get? (Place.binding f.readAct (hiddenName "result" pos)) = some h → ∀ w, held w →
      CoversUnder (R.setting src) st0 a w →
        contentIn (evalAll (R.setting src) w st0) (st0.canon s!"{pos}.0 {"result"}") = some h)
    (typed : ∀ v, a.store.get? (Place.binding f.readAct (hiddenName "result" pos)) = some (.owned v) →
      (R.setting src).typed v ty = true)
    (fits : ∀ v, (R.setting src).typed v ty = true →
      SelectsArm (R.setting src) (R.params src) (R.source src) (armsOf pi.stmt) ty v)
    (arms : ArmsRead (R.setting src) (R.params src) (R.source src) (armsOf pi.stmt) ty)
    (full : ∀ v, (R.setting src).typed v ty = true → ∀ heap tag parts, v = .agg heap tag parts →
      ∀ step i, StepsTo (R.setting src) ty v step i → ∃ u, (partsOf v)[i]? = some (some u))
    (spares : Spares st0 f.readAct a (scrutineeName pos))
    (vacant : ∀ row t acc, RowPrefix strand.reach (Code.rowAt (R.code src) f.point f.act) m.store row t acc →
      ∀ h, t.root? (.binding f.readAct (scrutineeName pos)) = some h → h.targets.isNone = true)
    (fresh : ∀ z ∈ [scrutineeName pos, hiddenName "result" pos], ∀ (k : Nat) (a : Tree),
      (armsOf pi.stmt)[k]? = some a → ∀ x ∈ armBinders a, binderName x.2 (pos ++ [k]) ≠ z)
    (stays : ∀ k, leavesAtomic fn.body pos pos (leavePhase k) = false)
    (quiet : ∀ k, leavingRootsBy posInfo fn pos 1 pos (leavePhase k)
      ((boundIn pi.stmt k (pos ++ [k])).map (·.2)) = [])
    (begun : Begun R src m prior s f st0 inputs strand fn ⟨name, pos, 1, caller⟩ pi acc a held) :
    Takes R src m prior s f st0 inputs strand fn ⟨name, pos, 1, caller⟩ pi rd fuel a.store acc := by
  obtain ⟨copy, steps⟩ := steps
  have next : pi.next = followingWith fn.body pos := row.next
  have named : fn.name = name := row.named.symm
  have edges := resumed_edges (prm := R.params src) (sp := R.stateParams src) (src := R.source src) (fn := fn)
    (name := name) (pos := pos) (caller := caller) (rd := rd) (fuel := fuel) test
  rw [named, ← next] at edges
  have edge := armed_onEdge row edges plain_nil
  have stood := begun.stood
  unfold Takes
  rw [steps] at stood ⊢
  refine does_take row.plain free stood fun h s0 acc got past => ?_
  cases h with
  | ref target => exact does_outside fun owner => absurd owner (by decide +kernel)
  | range base elems selectors => exact does_outside fun owner => absurd owner (by decide +kernel)
  | owned w =>
    have fitting := typed w got
    refine value_dispatched row history self loops holds edges (fun m' is => .inl (Option.some.inj is).symm)
      rootless_nil edge begun.along (aside := [hiddenName "result" pos]) past.path
      (past.leaves free.reserved unnamed).beside past.valid type (slot _ got) (fits w fitting) arms (full w fitting)
      spares (fun z mem h there => ?_) (fun z mem => ?_) fresh stays quiet
    · rcases List.mem_cons.1 mem with rfl | mem
      · exact vacant _ _ _ past.path h there
      · rw [List.mem_singleton.1 mem] at there
        rcases past.emptied.slot with none_ | same
        · rw [none_] at there
          cases there
        · rw [same] at there
          cases (show some h = some (.owned w) from there.symm.trans got)
          rfl
    · rw [List.mem_singleton.1 mem]
      exact ⟨slot_scrutinee pos, free.reserved, unnamed⟩

end Resumed

end FormsProof

end Kernel
