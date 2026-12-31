module

public import Whitefoot.OwnProofs.TargetIdentities

/-! # Simultaneous renewal of references at a loop head [REF-1] -/

@[expose] public section


namespace Kernel.CaptureTransport

open Joins

variable {T : Type}

/-- Read every incoming symbol in the old valuation, including one
belonging to another holder renewed on the same edge. -/
def combine (j : Nat) (picked : String → Option (Loc T)) (old : Valuation) : Valuation
  | .at n => old (.at n)
  | .header k g r path e =>
    let i := Sym.header k g r path e
    if k = j then
      match picked g with
      | some l =>
        if i ∈ (l.known.atHeader j g).steps.flatMap StepR.syms then headerVal j g l.known old i
        else old i
      | none => old i
    else old i

theorem unchanged (j : Nat) (picked : String → Option (Loc T)) (old : Valuation) (i : Sym)
    (away : ∀ g l, picked g = some l → i ∉ (l.known.atHeader j g).steps.flatMap StepR.syms) :
    combine j picked old i = old i := by
  cases i with
  | «at» => rfl
  | header k g r path e =>
    cases h : picked g with
    | none => simp [combine, h]
    | some l => simp [combine, h, away g l h]

theorem named (j : Nat) (g : String) (r : SRoot) (pre : List StepTag) (ss : List (StepR T)) :
    ∀ i ∈ (headerSteps j g r pre ss).flatMap StepR.syms, ∃ path e, i = .header j g r path e := by
  induction ss generalizing pre with
  | nil => simp [headerSteps]
  | cons s ss ih =>
    intro i hi
    simp only [headerSteps, List.flatMap_cons] at hi
    rcases List.mem_append.mp hi with hi | hi
    · cases s <;> simp [StepR.atHeader, StepR.syms] at hi
      all_goals first
        | (subst hi; exact ⟨_, _, rfl⟩)
        | (rcases hi with rfl | rfl <;> exact ⟨_, _, rfl⟩)
    · exact ih _ i hi

theorem reads (j : Nat) (g : String) (picked : String → Option (Loc T)) (old : Valuation)
    (l : Loc T) (hit : picked g = some l) :
    ∀ i ∈ (l.known.atHeader j g).steps.flatMap StepR.syms,
      combine j picked old i = headerVal j g l.known old i := by
  intro i hi
  obtain ⟨path, e, rfl⟩ := named j g l.known.root [] l.known.steps i hi
  simp [combine, hit, hi]

private theorem agree_of_reads {w v old : Valuation} {j : Nat} {g : String} {r : SRoot}
    (pre : List StepTag) (ss : List (StepR T))
    (eq : ∀ i ∈ (headerSteps j g r pre ss).flatMap StepR.syms, w i = v i)
    (h : HeaderAgree v old j g r pre ss) : HeaderAgree w old j g r pre ss := by
  induction ss generalizing pre with
  | nil => trivial
  | cons s ss ih =>
    simp only [headerSteps, List.flatMap_cons, List.mem_append] at eq
    simp only [HeaderAgree] at h ⊢
    refine ⟨?_, ih _ (fun i hi => eq i (.inr hi)) h.2⟩
    intro e i hi
    refine (eq _ (.inl ?_)).trans (h.1 e i hi)
    cases e with
    | zero => cases s <;> simp [symAt, StepR.atHeader, StepR.tag, StepR.syms] at hi ⊢
    | succ e => cases e <;> cases s <;> simp [symAt, StepR.atHeader, StepR.tag, StepR.syms] at hi ⊢

theorem equations (j : Nat) (g : String) (picked : String → Option (Loc T)) (old : Valuation)
    (l : Loc T) (hit : picked g = some l) :
    HeaderAgree (combine j picked old) old j g l.known.root [] l.known.steps :=
  agree_of_reads _ _ (reads j g picked old l hit)
    (headerVal_agrees j g l.known old 0 [] l.known.steps rfl rfl)

variable [DecidableEq T]

/-- The same function works for every retained target, even when a join
shortens its known prefix. -/
theorem together {tc : TypeCells T} {s : Store} {act : ActId} {rt : Root → Option T}
    {j : Nat} {picked : String → Option (Loc T)} {old : Valuation}
    {v : Valuation}
    (same : ∀ g r p e, v (.header j g r p e) = combine j picked old (.header j g r p e))
    {x y : Holder T} {l : Loc T} {held : Held} {ts : List Place}
    (hit : picked x.name = some l) (seen : s.root? (.binding act x.name) = some held)
    (places : held.targets = some ts) (path : Joins.Resolved l)
    (holds : locHolds tc old s act l ts held.base = true)
    (typed : l.knownTyped tc old s rt act = true)
    (mem : l.atHeader j x.name ∈ y.targets) (keep : Retains j y x) :
    HeaderAgree v old j x.name l.known.root [] l.known.steps ∧
    ∃ u ∈ x.targets, Joins.Resolved u ∧
      u.known.root = l.known.root ∧
      u.known.steps <+: (l.known.atHeader j x.name).steps ∧
      locHolds tc v s act u ts held.base = true ∧
      u.knownTyped tc v s rt act = true ∧
      holderSelected tc v s act x = true ∧
      holderLocated tc v s rt act x = true := by
  have eq : ∀ i ∈ (l.known.atHeader j x.name).steps.flatMap StepR.syms,
      v i = headerVal j x.name l.known old i := by
    intro i hi
    obtain ⟨p, e, rfl⟩ := named j x.name l.known.root [] l.known.steps i hi
    exact (same _ _ p e).trans (reads j x.name picked old l hit _ hi)
  have agree : ∀ i ∈ (l.atHeader j x.name).known.steps.flatMap StepR.syms,
      v i = headerVal j x.name l.known old i := by
    rw [known_atHeader]
    exact eq
  have h : locHolds tc v s act (l.atHeader j x.name) ts held.base = true := by
    rw [locHolds_congr _ _ _ agree, locHolds_atHeader]
    exact holds
  have t : (l.atHeader j x.name).knownTyped tc v s rt act = true := by
    rw [← TargetIdentities.known_header j x.name l] at typed
    unfold Loc.knownTyped at typed ⊢
    rw [TargetIdentities.bases_congr _ _ agree]
    exact typed
  let w := v
  have stable : StableAt (j, x.name) (fun u : Loc T =>
      (Joins.Resolved u ∧ (locHolds tc w s act u ts held.base && u.knownTyped tc w s rt act) = true) ∧
      u.known.root = l.known.root ∧ u.known.steps <+: (l.known.atHeader j x.name).steps) := by
    intro u p crossed h root pre measure
    exact ⟨TargetIdentities.stable_known tc w s rt act ts held.base h.1 root pre measure,
      root.trans h.2.1, pre.trans h.2.2⟩
  obtain ⟨u, hu, ⟨res, ok⟩, root, pre⟩ := keep.1 stable
    ⟨_, mem, ⟨resolved_atHeader path, Bool.and_eq_true_iff.mpr ⟨h, t⟩⟩, by
      rw [known_atHeader]
      exact ⟨rfl, ⟨[], List.append_nil _⟩⟩⟩
  obtain ⟨sel, layout⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨agree_of_reads _ _ eq (headerVal_agrees j x.name l.known old 0 [] l.known.steps rfl rfl), u, hu, res, root, pre, sel, layout, ?_⟩
  simp only [holderSelected, holderLocated, seen, places]
  exact ⟨List.any_eq_true.mpr ⟨u, hu, sel⟩, List.any_eq_true.mpr ⟨u, hu, ok⟩⟩

end Kernel.CaptureTransport
