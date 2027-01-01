module

public import Whitefoot.DescribeProof.EntryRows

/-! # Recovering the ordered arguments from an installation

Each binding is prepended. Reading the new roots from the front and
prepending their values recovers the caller's order, including copies.
No event log or comparison of values is needed.
-/

@[expose] public section


namespace Kernel.DescribeProof.EntryRows

def peel (a : ActId) : List (Root × Held) → List (String × Held) →
    List (String × Held) × List (Root × Held)
  | (.binding b x, v) :: rest, acc =>
    if b == a then peel a rest ((x, v) :: acc)
    else (acc, (.binding b x, v) :: rest)
  | roots, acc => (acc, roots)

def installedArgs (s : Store) (a : ActId) : List (String × Held) :=
  (peel a s.roots []).1

private theorem peel_fold (a : ActId) (args : List (String × Held)) (s : Store)
    (acc : List (String × Held)) (distinct : (args.map Prod.fst).Nodup)
    (absent : ∀ x ∈ args.map Prod.fst, ∀ z ∈ s.roots, z.1 ≠ .binding a x) :
    let t := args.foldl (fun st (x, v) => st.setRoot (.binding a x) (some v)) s
    peel a t.roots acc = peel a s.roots (args ++ acc) ∧ t.acts = s.acts := by
  induction args generalizing s acc with
  | nil => exact ⟨rfl, rfl⟩
  | cons p ps ih =>
    obtain ⟨x, v⟩ := p
    rw [List.map_cons, List.nodup_cons] at distinct
    let u := s.setRoot (.binding a x) (some v)
    have roots : u.roots = (.binding a x, v) :: s.roots := by
      have kept : s.roots.filter (·.1 != Root.binding a x) = s.roots :=
        List.filter_eq_self.mpr fun z hz =>
          bne_iff_ne.mpr (absent x (by simp) z hz)
      simp only [u, Store.setRoot, kept]
    have fresh : ∀ y ∈ ps.map Prod.fst, ∀ z ∈ u.roots, z.1 ≠ .binding a y := by
      intro y hy z hz
      rw [roots] at hz
      rcases List.mem_cons.mp hz with rfl | old
      · intro eq
        exact distinct.1 ((Root.binding.inj eq).2.symm ▸ hy)
      · exact absent y (List.mem_cons_of_mem _ hy) z old
    obtain ⟨read, acts⟩ := ih u acc distinct.2 fresh
    rw [roots, peel, ite_eq_left (beq_self_eq_true a)] at read
    exact ⟨read, acts⟩

variable {m : Machine SourcePt} {s t : Store} {a : ActId} {args values : List (String × Held)}

theorem Bound.unbind (h : Bound m s a args) :
    peel a m.store.roots [] = (args, s.roots) ∧ m.store.acts = a :: s.acts := by
  have absent : ∀ x, ∀ z ∈ s.roots, z.1 ≠ .binding a x := by
    intro x z hz eq
    have missing := h.fresh x
    unfold Store.root? at missing
    cases found : s.roots.find? (·.1 == Root.binding a x) with
    | none => exact List.find?_eq_none.mp found z hz (beq_iff_eq.mpr eq)
    | some p => simp [found] at missing
  obtain ⟨read, acts⟩ := peel_fold a args (s.beginActivation a) [] h.distinct (fun x _ => absent x)
  rw [h.stored]
  refine ⟨read.trans ?_, acts⟩
  change peel a s.roots (args ++ []) = _
  rw [List.append_nil]
  cases roots : s.roots with
  | nil => rfl
  | cons z zs =>
    have first := fun x => absent x z (by rw [roots]; exact List.mem_cons_self)
    obtain ⟨r, v⟩ := z
    cases r with
    | binding b x =>
      have different : b ≠ a := fun eq => first x (by simp [eq])
      simp [peel, different]
    | _ => rfl

theorem Bound.installed (h : Bound m s a args) : installedArgs m.store a = args :=
  congrArg Prod.fst h.unbind.1

/-- Even if the descriptions of the call were obtained independently,
they agree on the entire ordered list and the store before installation. -/
theorem Bound.unique_installation (h : Bound m s a args) (k : Bound m t a values) :
    args = values ∧ s = t := by
  have roots := (Prod.mk.inj (h.unbind.1.symm.trans k.unbind.1)).2
  have acts := (List.cons.inj (h.unbind.2.symm.trans k.unbind.2)).2
  refine ⟨h.installed.symm.trans k.installed, ?_⟩
  cases s
  cases t
  simp only [Store.mk.injEq]
  exact ⟨roots, acts⟩

end Kernel.DescribeProof.EntryRows
