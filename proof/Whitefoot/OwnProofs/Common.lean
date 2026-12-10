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

/-- The pass's state on entry to node `j` of function `fn`, read from the
analysis's state there (`Realized.stateAt`). -/
theorem Realized.ins_of_stateAt {C P : Type} [Code C P] {R : Realized C P Ty} {fn j : Nat} {b : Body Ty}
    {a : AState Ty} (hb : R.prog[fn]? = some b) (ha : R.stateAt fn j = some a) :
    (analyzeBody R.tc (R.pr fn) b).pass.ins[j]? = some (some a) := by
  simp only [Realized.stateAt, Realized.analysis, hb, Option.map_some, Option.bind_some] at ha
  cases h : (analyzeBody R.tc (R.pr fn) b).pass.ins[j]? with
  | none => rw [h] at ha; simp at ha
  | some o =>
    rw [h] at ha
    cases o with
    | none => simp at ha
    | some a' =>
      simp only [Option.bind_some, id, Option.some.injEq] at ha
      rw [ha]

/-- The parts of what a step leaves (`stepLeaves`), each by its clause. -/
theorem stepLeaves_parts {P : Type} {c : Ctx Ty} {prog : Program Ty} {val : Valuation} {st : Store}
    {act : ActId} {st0 : AState Ty} {node : Node Ty} {store : Store} {evs : List RowEvent} {ctl : Control P}
    (h : stepLeaves c prog val st act st0 node store evs ctl = true) :
    refBindsMatch c val st act st0 node.evs evs = true ∧ boundRefsHeld c val st act st0 node.evs store = true ∧
      callArgsMatch c prog val st act st0 node.evs ctl = true ∧ entryHeld c store act node.evs = true ∧
      transferLeaves c st store act node.evs = true ∧
      fitsAfter c store act st0 node.evs ctl.pendingDest = true ∧ retFits c ctl = true := by
  unfold stepLeaves at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

/-- The conjunct of `RealizesProgram` that keeps the captured symbols the
frames' agreement reads (`CapturesKept`). -/
theorem capturesKept_of_realizes {C P : Type} [Code C P] {c : C} {env : Env} {tc : TypeCells Ty}
    {pr : Nat → Nat → Query Ty → Bool} {prog : Program Ty} {nodeOf : P → Option (Nat × Nat)}
    {val : Machine P → Frame P → Valuation} (h : RealizesProgram c env tc pr prog nodeOf val) :
    CapturesKept c env tc pr prog nodeOf val := by
  unfold RealizesProgram at h
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hk⟩ := h
  exact hk

/-! ## Valuations that agree on the symbols read -/

omit [DecidableEq Ty] in
/-- A symbol of the known prefix of a location of a reference the state holds
valid is one of the state's `heldSyms`. -/
theorem mem_heldSyms {a : AState Ty} {x : Holder Ty} {l : Loc Ty} {i : Sym} (hx : x ∈ a.holders)
    (hinv : x.invalid = none) (hl : l ∈ x.targets) (hi : i ∈ l.known.steps.flatMap StepR.syms) :
    i ∈ a.heldSyms := by
  unfold AState.heldSyms
  rw [List.mem_flatMap]
  refine ⟨x, hx, ?_⟩
  rw [hinv]
  exact List.mem_flatMap.mpr ⟨l, hl, hi⟩

/-- `List.all` of two predicates that agree on the list's members. -/
theorem own_all_congr {α : Type} {l : List α} {f g : α → Bool} (h : ∀ x ∈ l, f x = g x) :
    l.all f = l.all g := by
  induction l with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.all_cons]
    rw [h y List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

/-- `List.any` of two predicates that agree on the list's members. -/
theorem own_any_congr {α : Type} {l : List α} {f g : α → Bool} (h : ∀ x ∈ l, f x = g x) :
    l.any f = l.any g := by
  induction l with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.any_cons]
    rw [h y List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

omit [DecidableEq Ty] in
/-- One step selects the same under two valuations equal on its symbols. -/
theorem selStep_congr {tc : TypeCells Ty} {v w : Valuation} {st : Store} (sel : Sel) (s : StepR Ty)
    (h : ∀ i ∈ s.syms, v i = w i) : selStep tc v st sel s = selStep tc w st sel s := by
  cases s with
  | deref => cases sel <;> rfl
  | field _ => cases sel <;> rfl
  | payload _ _ => cases sel <;> rfl
  | index t i =>
    have hi : v i = w i := h i (by simp [StepR.syms])
    cases sel <;> simp only [selStep, hi]
  | segment t i =>
    have hi : v i = w i := h i (by simp [StepR.syms])
    cases sel <;> simp only [selStep, hi]
  | range t lo hi =>
    have hl : v lo = w lo := h lo (by simp [StepR.syms])
    have hh : v hi = w hi := h hi (by simp [StepR.syms])
    cases sel <;> simp only [selStep, hl, hh]
  | segAll _ => cases sel <;> rfl
  | page t k =>
    have hk : v k = w k := h k (by simp [StepR.syms])
    cases sel <;> simp only [selStep, hk]
  | part _ _ => cases sel <;> rfl
  | measure _ => cases sel <;> rfl

omit [DecidableEq Ty] in
/-- Steps from one selection select the same under two valuations equal on
their symbols. -/
theorem foldl_selStep_congr {tc : TypeCells Ty} {v w : Valuation} {st : Store} :
    ∀ (ss : List (StepR Ty)) (init : Option Sel), (∀ i ∈ ss.flatMap StepR.syms, v i = w i) →
      ss.foldl (fun acc s => acc.bind fun sel => selStep tc v st sel s) init =
        ss.foldl (fun acc s => acc.bind fun sel => selStep tc w st sel s) init
  | [], _, _ => rfl
  | s :: ss, init, h => by
    simp only [List.foldl_cons]
    have hs : ∀ i ∈ s.syms, v i = w i := fun i hi =>
      h i (List.mem_flatMap.mpr ⟨s, List.mem_cons_self, hi⟩)
    have hrest : ∀ i ∈ ss.flatMap StepR.syms, v i = w i := fun i hi => by
      obtain ⟨s', hs', hi'⟩ := List.mem_flatMap.mp hi
      exact h i (List.mem_flatMap.mpr ⟨s', List.mem_cons_of_mem _ hs', hi'⟩)
    have hb : (init.bind fun sel => selStep tc v st sel s) = (init.bind fun sel => selStep tc w st sel s) := by
      cases init with
      | none => rfl
      | some sel => exact selStep_congr sel s hs
    rw [hb]
    exact foldl_selStep_congr ss _ hrest

omit [DecidableEq Ty] in
/-- A place selects the same under two valuations equal on its symbols. -/
theorem concretize_congr {tc : TypeCells Ty} {v w : Valuation} {st : Store} {act : ActId} (p : RPlace Ty)
    (h : ∀ i ∈ p.steps.flatMap StepR.syms, v i = w i) :
    concretize tc v st act p = concretize tc w st act p := by
  unfold concretize
  exact foldl_selStep_congr p.steps _ h

omit [DecidableEq Ty] in
/-- A place is bounded in a store under two valuations equal on its
symbols alike. -/
theorem boundedIn_holds_congr {tc : TypeCells Ty} {v w : Valuation} {st : Store} {act : ActId} (p : RPlace Ty)
    (h : ∀ i ∈ p.steps.flatMap StepR.syms, v i = w i) :
    boundedIn (fun q => q.holds tc v st act) p = boundedIn (fun q => q.holds tc w st act) p := by
  unfold boundedIn
  apply own_all_congr
  intro n _
  try dsimp only
  have hpre : ∀ i ∈ (p.take n).steps.flatMap StepR.syms, v i = w i := by
    intro i hi
    obtain ⟨s', hs', hi'⟩ := List.mem_flatMap.mp hi
    exact h i (List.mem_flatMap.mpr ⟨s', List.mem_of_mem_take hs', hi'⟩)
  have hlen : lenOf tc v st act (p.take n) = lenOf tc w st act (p.take n) := by
    unfold lenOf
    rw [concretize_congr (p.take n) hpre]
  cases hs : p.steps[n]? with
  | none => rfl
  | some s =>
    have hsyms : ∀ i ∈ s.syms, v i = w i := by
      intro i hi
      obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp hs
      have hmem : s ∈ p.steps := heq ▸ List.getElem_mem hlt
      exact h i (List.mem_flatMap.mpr ⟨s, hmem, hi⟩)
    cases s with
    | deref => rfl
    | field _ => rfl
    | payload _ _ => rfl
    | index t i =>
      have hi : v i = w i := hsyms i (by simp [StepR.syms])
      simp only [Query.holds, hlen, hi]
    | segment _ _ => rfl
    | range t lo hi =>
      have hh : v hi = w hi := hsyms hi (by simp [StepR.syms])
      simp only [Query.holds, hlen, hh]
    | segAll _ => rfl
    | page _ _ => rfl
    | part _ _ => rfl
    | measure _ => rfl

omit [DecidableEq Ty] in
/-- A location holds a reference in a store under two valuations equal on the
symbols of its known prefix alike (`locHolds`). -/
theorem locHolds_congr {tc : TypeCells Ty} {v w : Valuation} {st : Store} {act : ActId} (l : Loc Ty)
    (ts : List Place) (base : Option Place) (h : ∀ i ∈ l.known.steps.flatMap StepR.syms, v i = w i) :
    locHolds tc v st act l ts base = locHolds tc w st act l ts base := by
  have hb : l.boundedAt tc v st act = l.boundedAt tc w st act := boundedIn_holds_congr l.known h
  have hs : locSelects tc v st act l ts base = locSelects tc w st act l ts base := by
    cases l with
    | path p =>
      have hc := concretize_congr (tc := tc) (st := st) (act := act) p h
      simp only [locSelects, hc]
    | cover a t s =>
      have hc := concretize_congr (tc := tc) (st := st) (act := act) a h
      have hf : concretizesB tc v st act (.cover a t s) = concretizesB tc w st act (.cover a t s) := by
        funext q
        simp only [concretizesB, hc]
      simp only [locSelects, hf, hc]
  unfold locHolds
  rw [hs, hb]

end

end Kernel
