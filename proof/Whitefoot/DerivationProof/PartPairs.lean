module

public import Whitefoot.DerivationProof.PartTheory

/-! # Cases already determined by the whole's root literals -/

@[expose] public section


namespace Kernel.Der.Parts

open TheoryProof Order

/-- A disequality may itself become a trial. Either one side follows,
or both sides correspond to those of a disequality already present. -/
inductive Backed (c : Ctx) (M : List Lit) : Lit → Prop where
  | mem {l : Lit} (h : l ∈ M) : Backed c M l
  | eq {e : Affine} (h : Follows c M (.eq e)) : Backed c M (.eq e)
  | le {e : Affine} (h : Follows c M (.le e)) : Backed c M (.le e)
  | forced {e : Affine} (h : Follows c M (.ne e))
      (side : Follows c M (.le (e + 1)) ∨ Follows c M (.le (1 - e))) : Backed c M (.ne e)
  | twin {e g : Affine} (h : Follows c M (.ne e)) (hg : Lit.ne g ∈ M)
      (same : (Always c M fun _ s => s.apply g = s.apply e) ∨
              (Always c M fun _ s => s.apply g = s.apply (0 - e))) : Backed c M (.ne e)

variable {c : Ctx} {M N : List Lit} {j : Lit}

theorem Backed.mono (h : Backed c M j) (sub : M ⊆ N) : Backed c N j := by
  cases h with
  | mem h => exact .mem (sub h)
  | eq h => exact .eq (Always.mono h sub)
  | le h => exact .le (Always.mono h sub)
  | forced h hs =>
    exact .forced (Always.mono h sub)
      (hs.imp (fun a => Always.mono a sub) (fun a => Always.mono a sub))
  | twin h hg hs =>
    exact .twin (Always.mono h sub) (sub hg)
      (hs.imp (fun a => Always.mono a sub) (fun a => Always.mono a sub))

theorem Backed.follows (h : Backed c M j) : j ∈ M ∨ Follows c M j := by
  cases h with
  | mem h => exact .inl h
  | eq h | le h | forced h _ | twin h _ _ => exact .inr h

private theorem by_constant {e : Affine} {k : Int} (hk : k ≠ 0)
    (hv : Always c M fun _ s => ∀ t, (s.apply e).eval t = k) : Backed c M (.ne e) := by
  apply Backed.forced
  · intro L s sub hs
    refine .ne e ?_ (fun _ _ _ => .inl fun t u => (hv sub hs t).trans (hv sub hs u).symm)
    intro he
    have h := hv sub hs (fun _ => 0)
    rw [he, SolveProof.eval_zero] at h
    omega
  · by_cases h : k < 0
    · left
      intro L s sub hs
      exact .le _ (.inl ⟨k + 1, by omega, fun t => by rw [apply_add, apply_one, hv sub hs]⟩)
    · right
      intro L s sub hs
      exact .le _ (.inl ⟨1 - k, by omega, fun t => by rw [apply_eval_sub, apply_one, hv sub hs]⟩)

private theorem by_bound {e g : Affine} (hg : Lit.le g ∈ M)
    (h : (Always c M fun _ s => s.apply (g - 1) = s.apply e) ∨
      (Always c M fun _ s => s.apply (g - 1) = s.apply (0 - e))) : Backed c M (.ne e) := by
  have key : (Always c M fun _ s => ∀ t, (s.apply g).eval t = 1 + (s.apply e).eval t) ∨
      (Always c M fun _ s => ∀ t, (s.apply g).eval t = 1 - (s.apply e).eval t) := by
    rcases h with h | h
    · left
      intro L s sub hs t
      have ht := (apply_eq_iff _ _ _).mp (h sub hs) t
      rw [apply_eval_sub, apply_one] at ht
      omega
    · right
      intro L s sub hs t
      have ht := (apply_eq_iff _ _ _).mp (h sub hs) t
      rw [apply_eval_sub, apply_one, apply_eval_sub, Sol.eval_apply s 0, SolveProof.eval_zero] at ht
      omega
  apply Backed.forced
  · intro L s sub hs
    have hm := sub (List.mem_append_right c.bounds hg)
    have hr := key.imp (fun a => a sub hs) (fun a => a sub hs)
    refine .ne e ?_ (fun _ _ rows => .inr (.inr ⟨s.apply g, Sol.apply_normal s g, rows g hm, hr⟩))
    intro hz
    apply hs.impossible hm
    intro t
    rcases hr with r | r <;> rw [r, hz, SolveProof.eval_zero] <;> omega
  · rcases key with h | h
    · left
      intro L s sub hs
      refine .le _ (.inr ⟨g, sub (List.mem_append_right _ hg), (apply_eq_iff _ _ _).mpr ?_⟩)
      intro t
      rw [apply_add, apply_one, h sub hs]
      omega
    · right
      intro L s sub hs
      refine .le _ (.inr ⟨g, sub (List.mem_append_right _ hg), (apply_eq_iff _ _ _).mpr ?_⟩)
      intro t
      rw [apply_eval_sub, apply_one, h sub hs]

private theorem by_twin {e g : Affine} (hg : Lit.ne g ∈ M)
    (h : (Always c M fun _ s => s.apply g = s.apply e) ∨
      (Always c M fun _ s => s.apply g = s.apply (0 - e))) : Backed c M (.ne e) := by
  refine .twin ?_ hg h
  intro L s sub hs
  have hm := sub (List.mem_append_right c.bounds hg)
  have hr : (∀ t, (s.apply g).eval t = (s.apply e).eval t) ∨
      (∀ t, (s.apply g).eval t = -(s.apply e).eval t) := by
    rcases h with h | h
    · exact .inl ((apply_eq_iff _ _ _).mp (h sub hs))
    · right
      intro t
      rw [h sub hs, apply_eval_sub, Sol.eval_apply s 0, SolveProof.eval_zero, Int.zero_sub]
  refine .ne e ?_ (fun _ _ _ => .inr (.inl
    ⟨s.apply g, mem_apartFrom.mpr (.inl ⟨g, hm, rfl⟩), hr⟩))
  intro hz
  apply hs.nonzero hm
  apply (apply_zero_iff _ _).mpr
  intro t
  rcases hr with r | r <;> rw [r, hz, SolveProof.eval_zero] <;> omega

private theorem apart_case {s : Sol} (hs : Good c M s) {e : Affine}
    (he : ∀ a ∈ e.atoms, a ∈ litAtoms M ++ readAtoms c.reads)
    (hn : s.apply e ≠ 0)
    (sub : M ⊆ c.bounds ++ N)
    (named : heldApart s N e = true)
    (hN : N ⊆ M) : Backed c N (.ne e) := by
  have fine : Always c N fun _ t => Finer s t (litAtoms M ++ readAtoms c.reads) := by
    intro L t h ht
    exact finer_of derSolvedSetMonotone hs.solved ht.solved (fun _ m => h (sub m))
  rcases Bool.or_eq_true_iff.mp named with hk | hm
  · apply by_constant (k := (s.apply e).const)
    · intro hz
      exact hn ((apply_zero_iff _ _).mpr fun t => (eval_of_isConst hk t).trans hz)
    · intro L t h ht u
      obtain ⟨hc, hv⟩ := (fine h ht).const he hk
      exact (eval_of_isConst hc u).trans hv
  obtain ⟨l, hm, hd⟩ := List.any_eq_true.mp hm
  have hla : ∀ a ∈ l.atoms, a ∈ litAtoms M ++ readAtoms c.reads :=
    fun _ hx => mem_A_of_lit _ (hN hm) hx
  have sign : ∀ g : Affine, (∀ a ∈ g.atoms, a ∈ litAtoms M ++ readAtoms c.reads) →
      sameUpToSign s g e = true →
      (Always c N fun _ t => t.apply g = t.apply e) ∨
      (Always c N fun _ t => t.apply g = t.apply (0 - e)) := by
    intro g hg h
    rcases (sameUpToSign_iff _ _ _).mp h with h | h
    · exact .inl fun _ _ m ht => (fine m ht).same hg he h
    · exact .inr fun _ _ m ht => (fine m ht).same hg (atoms_sub_in atoms_zero_in he) h
  cases l with
  | ne g => exact by_twin hm (sign g hla hd)
  | le g => exact by_bound hm (sign (g - 1) (atoms_sub_in hla atoms_one_in) hd)
  | _ => simp at hd

theorem closed_case {pr : Read × Read} (hp : pr ∈ readPairs c.reads)
    (hc : pr ∉ openPairs c.strat.theory c.reads c.bounds M)
    (hok : c.clash M = false) :
    ∃ w ∈ pairCases pr, ∀ l ∈ w, Backed c M l := by
  obtain ⟨s, hs⟩ := good_of (c := c) (L := c.bounds ++ M) (Bool.not_eq_true _ |>.mpr hok)
  have atoms : ∀ e ∈ subDiffs pr.1 pr.2, ∀ a ∈ e.atoms, a ∈ litAtoms (c.bounds ++ M) ++ readAtoms c.reads := by
    intro e he a ha
    have hr := readPairs_mem (r := pr.1) (r' := pr.2) hp
    exact List.mem_append_right _ (pair_paths_in hr.1 hr.2 a (subDiffs_atoms he a ha))
  by_cases h : (pairDiffs s pr.1 pr.2).isEmpty = true
  · refine ⟨_, List.mem_cons_self, ?_⟩
    intro l hl
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hl
    have hz : s.apply e = 0 := by
      apply Classical.byContradiction
      intro hn
      have hm := (mem_pairDiffs (sol := s)).mpr ⟨he, hn⟩
      rw [List.isEmpty_iff.mp h] at hm
      cases hm
    apply Backed.eq
    intro L t sub ht
    exact .eq e ((finer_of derSolvedSetMonotone hs.solved ht.solved (fun _ m => sub m)).zero (atoms e he) hz)
  · have ha : (pairDiffs s pr.1 pr.2).any (heldApart s M) = true := by
      apply Classical.byContradiction
      intro hn
      apply hc
      rw [openPairs, hs.solved]
      exact List.mem_filter.mpr ⟨hp, by simp [pairOpen, h, hn]⟩
    obtain ⟨e, he, ha⟩ := List.any_eq_true.mp ha
    obtain ⟨hm, hn⟩ := mem_pairDiffs.mp he
    refine ⟨[.ne e], List.mem_cons_of_mem _ (List.mem_map.mpr ⟨e, hm, rfl⟩), ?_⟩
    intro l hl
    obtain rfl := List.mem_singleton.mp hl
    exact apart_case hs (atoms e hm) hn (fun _ m => m) ha (fun _ m => List.mem_append_right _ m)

end Kernel.Der.Parts
