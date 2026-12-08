import Whitefoot.OwnStatements
import Whitefoot.Determinism

/-!
# What the proofs of part L4 share

Lemmas each block of part L4's proofs reads: an invariant of every machine a
run reaches, proved one step at a time from the start (`reaches_invariant`);
the controls a realized step ends with (`Control.realizable`), the only ones
`controlMatches` admits; the parts of a realized step (`stepRealizes_ok`);
the step clause `RealizesProgram` gives at a running frame
(`realizes_at`); and the analysis's state at a node (`Realized.stateAt_of`).
The store's and a row's lemmas are in `Store.lean`.
-/

namespace Kernel

section
variable {C P : Type}

/-- An invariant of every machine a run reaches from `m₀`: it holds of `m₀`,
and a step of any source, a strand or the host, keeps it on every machine the
run reaches. -/
theorem reaches_invariant [Code C P] {c : C} {env : Env} (Q : Machine P → Prop) {m₀ : Machine P}
    (h0 : Q m₀) (hstep : ∀ m m' s, Reaches c env m₀ m → Q m → stepAt c env m s = some m' → Q m')
    {m : Machine P} (h : Reaches c env m₀ m) : Q m := by
  have key : ∀ {m₁ m₂ : Machine P}, Reaches c env m₁ m₂ → Reaches c env m₀ m₁ → Q m₁ → Q m₂ := by
    intro m₁ m₂ hr
    induction hr with
    | refl m => exact fun _ hq => hq
    | step m m' m'' s hs _ ih => exact fun hr0 hq => ih (hr0.tail hs) (hstep m m' s hr0 hq hs)
  exact key h (Reaches.refl m₀) h0

/-- Whether a control is one a realized step ends with: going on at a node,
leaving scopes, a call, a return, or the creation of a shared object. -/
def Control.realizable : Control P → Bool
  | .goto _ => true
  | .scopeExit .. => true
  | .call .. => true
  | .ret _ => true
  | .create .shared .. => true
  | _ => false

end

section
variable {Ty : Type} [DecidableEq Ty]

/-- `controlMatches` admits only the controls a realized step ends with. -/
theorem controlMatches_realizable {P : Type} {c : Ctx Ty} {fn : Nat} {prog : Program Ty}
    {nodeOf : P → Option (Nat × Nat)} {val : Valuation} {st0 : AState Ty} {evs : List (Ev Ty)}
    {store : Store} {act : ActId} {ctl : Control P}
    (h : controlMatches c fn prog nodeOf val st0 evs store act ctl = true) : ctl.realizable = true := by
  unfold controlMatches at h
  generalize nodeReleases c st0 evs = r at h
  obtain ⟨rels, ends⟩ := r
  cases ctl <;> (try cases ‹ObjKind›) <;> first | rfl | simp at h

/-- A defined step that realizes its node makes its node's accesses and
control (`stepActs`) and leaves what its node gives (`stepLeaves`), against
the node's context and the analysis's state on entry to it (`nodeAt?`). -/
theorem stepRealizes_ok {P : Type} {tc : TypeCells Ty} {val : Valuation} {prog : Program Ty}
    {nodeOf : P → Option (Nat × Nat)} {pr : Nat → Nat → Query Ty → Bool} {fn j : Nat} {st : Store}
    {act : ActId} {store : Store} {evs : List RowEvent} {ctl : Control P}
    (h : stepRealizes tc val prog nodeOf pr fn j st act (.ok store evs ctl) = true) :
    ∃ c st0 node, nodeAt? tc prog pr fn j = some (c, st0, node) ∧
      stepActs c fn prog nodeOf val st act st0 node store evs ctl = true ∧
      stepLeaves c prog val st act st0 node store evs ctl = true := by
  unfold stepRealizes at h
  cases hn : nodeAt? tc prog pr fn j with
  | none => rw [hn] at h; simp at h
  | some x =>
    obtain ⟨c, st0, node⟩ := x
    rw [hn] at h
    simp only [Bool.and_eq_true] at h
    exact ⟨c, st0, node, rfl, h.1, h.2⟩

/-- A defined step that realizes its node ends with a control a realized step
ends with. -/
theorem stepRealizes_realizable {P : Type} {tc : TypeCells Ty} {val : Valuation} {prog : Program Ty}
    {nodeOf : P → Option (Nat × Nat)} {pr : Nat → Nat → Query Ty → Bool} {fn j : Nat} {st : Store}
    {act : ActId} {store : Store} {evs : List RowEvent} {ctl : Control P}
    (h : stepRealizes tc val prog nodeOf pr fn j st act (.ok store evs ctl) = true) :
    ctl.realizable = true := by
  obtain ⟨c, st0, node, _, hacts, _⟩ := stepRealizes_ok h
  unfold stepActs at hacts
  simp only [Bool.and_eq_true] at hacts
  exact controlMatches_realizable hacts.2

/-- The step clause of `RealizesProgram` at a running frame. -/
theorem realizes_at {C P : Type} [Code C P] {c : C} {env : Env} {tc : TypeCells Ty}
    {pr : Nat → Nat → Query Ty → Bool} {prog : Program Ty} {nodeOf : P → Option (Nat × Nat)}
    {val : Machine P → Frame P → Valuation} {m : Machine P} {s : StrandId} {st : Strand P} {f : Frame P}
    (hreal : RealizesProgram c env tc pr prog nodeOf val) (hrun : RunningFrame c env m s st f) :
    ∃ fn j, nodeOf f.point = some (fn, j) ∧
      stepRealizes tc (val m f) prog nodeOf pr fn j m.store f.act
        (execRow st.reach (Code.rowAt c f.point f.act) m.store []) = true := by
  unfold RealizesProgram at hreal
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hsteps, _⟩ := hreal
  exact hsteps m s st f hrun

/-- The analysis's state on entry to node `j` of function `fn`, read from its
pass. -/
theorem Realized.stateAt_of {C P : Type} [Code C P] {R : Realized C P Ty} {fn j : Nat} {b : Body Ty}
    {a : AState Ty} (hb : R.prog[fn]? = some b)
    (ha : (analyzeBody R.tc (R.pr fn) b).pass.ins[j]? = some (some a)) : R.stateAt fn j = some a := by
  simp [Realized.stateAt, Realized.analysis, hb, ha]

end

end Kernel
