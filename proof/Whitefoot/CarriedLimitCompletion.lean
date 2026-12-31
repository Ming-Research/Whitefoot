module

public import Whitefoot.CarriedLimitLink

/-!
# Completions are INV-2's shortest

The paths the graph's root grows are those INV-2 lets the type reach with at
most two subscripts (`grown_reaches`, `reaches_grown`), so a step kept lies on
a carried path and a completion is a shortest carried path through it
(`completion_exact`).
-/

@[expose] public section


namespace Kernel

namespace CarryLimit

open Carry

section Growth

variable {Ty : Type} {g : CarryGraph Ty}

theorem Grows.fine (hg : Sound g) {p q : Prefix Ty} (h : Grows g p q) (hp : Fine g.size p) :
    Fine g.size q := by
  induction h with
  | refl => exact hp
  | take _ hs hc hn ih => exact ih.take hg hs hc hn

theorem Grows.trans {p q r : Prefix Ty} (h : Grows g p q) (h' : Grows g q r) : Grows g p r := by
  induction h' with
  | refl => exact h
  | take _ hs hc hn ih => exact .take ih hs hc hn

theorem Grows.pre {p q : Prefix Ty} (h : Grows g p q) : p.rpath.reverse <+: q.rpath.reverse := by
  induction h with
  | refl => exact List.prefix_refl _
  | @take q s _ _ _ _ ih =>
    show _ <+: ((s.place, s.step) :: q.rpath).reverse
    rw [List.reverse_cons]
    exact ih.trans (List.prefix_append _ _)

/-- A walk from a grown path, with the steps grown, is one from the path. -/
theorem Grows.walk (hg : Sound g) {p q : Prefix Ty} (h : Grows g p q) (hp : Fine g.size p) :
    ∀ k, Walk g q.before q.last q.left k →
      ∃ j, j + p.rpath.length = k + q.rpath.length ∧ Walk g p.before p.last p.left j := by
  induction h with
  | refl => exact fun k hk => ⟨k, rfl, hk⟩
  | @take q s hq hs hc _ ih =>
    intro k hk
    have hf := hq.fine hg hp
    obtain ⟨j, hj, hw⟩ := ih (k + 1) (.step hf.last_new hs hc
      (Walk.mono_block (fun x hx => List.mem_cons.2 (Or.inr hx)) hk))
    refine ⟨j, ?_, hw⟩
    show _ = k + ((s.place, s.step) :: q.rpath).length
    rw [List.length_cons]
    omega

theorem grown_nil {q : Prefix Ty} (h : Grows g (rootPrefix Ty) q) (hq : q.rpath = []) :
    q = rootPrefix Ty := by
  cases h with
  | refl => rfl
  | take => cases hq

theorem place_inj (hg : Sound g) {v : Nat} {a b : GStep Ty} (ha : a ∈ g.stepsAt v)
    (hb : b ∈ g.stepsAt v) (h : a.place = b.place) : a = b := by
  refine nodup_map_inj (f := GStep.place) ?_ ha hb h
  show List.Pairwise (· ≠ ·) _
  rw [List.pairwise_map]
  exact pairwise_imp_mem (fun _ _ _ _ h => Nat.ne_of_lt h) (hg.placed v)

/-- A path the root grows is fixed by its steps. -/
theorem grown_det (hg : Sound g) {a : Prefix Ty} (ha : Grows g (rootPrefix Ty) a) :
    ∀ {b : Prefix Ty}, Grows g (rootPrefix Ty) b → a.rpath = b.rpath → a = b := by
  induction ha with
  | refl => exact fun hb h => (grown_nil hb h.symm).symm
  | @take a s _ hs _ _ ih =>
    intro b hb h
    cases hb with
    | refl => cases h
    | @take b s' hb hs' _ _ =>
      have h' : (s.place, s.step) :: a.rpath = (s'.place, s'.step) :: b.rpath := h
      simp only [List.cons.injEq, Prod.mk.injEq] at h'
      have hab := ih hb h'.2
      subst hab
      rw [place_inj hg hs hs' h'.1.1]

/-- A beginning of a grown path is grown too, and grows to it. -/
theorem grown_prefix {q : Prefix Ty} (h : Grows g (rootPrefix Ty) q) :
    ∀ l, l <+: q.rpath.reverse →
      ∃ a, Grows g (rootPrefix Ty) a ∧ Grows g a q ∧ a.rpath.reverse = l := by
  induction h with
  | refl =>
    intro l hl
    exact ⟨_, .refl, .refl, (List.prefix_nil.1 hl).symm⟩
  | @take q s hq hs hc hn ih =>
    intro l hl
    have hl' : l <+: q.rpath.reverse ++ [(s.place, s.step)] := by
      rw [← List.reverse_cons]
      exact hl
    rcases prefix_snoc hl' with h | h
    · refine ⟨_, .take hq hs hc hn, .refl, ?_⟩
      show ((s.place, s.step) :: q.rpath).reverse = l
      rw [List.reverse_cons, h]
    · obtain ⟨a, h1, h2, h3⟩ := ih l h
      exact ⟨a, h1, .take h2 hs hc hn, h3⟩

/-- A completion lifts an invariant at the end of a path grown by its
distance. -/
theorem compl_from (hg : Sound g) {h : Hit Ty} : ∀ (m : Nat) (p : Prefix Ty), Fine g.size p →
    compl g m p = some h →
      ∃ q, Grows g p q ∧ h ∈ hitsOf g q ∧ q.rpath.length = p.rpath.length + m
  | 0, p, _, hc => ⟨p, .refl, List.mem_of_mem_head? hc, rfl⟩
  | m + 1, p, hp, hc => by
    have hc' : (((kids g p).find? fun q => q.1 == m).bind fun q => compl g m q.2) = some h := hc
    obtain ⟨q, hq, hc'⟩ := Option.bind_eq_some_iff.1 hc'
    have hmem := List.mem_of_find?_eq_some hq
    obtain ⟨s, hs, hcost, h2, hm⟩ := (mem_kids hg hp).1 hmem
    rw [h2] at hc'
    obtain ⟨r, h3, h4, h5⟩ := compl_from hg m (p.take s) (hp.take hg hs hcost hm.1.not_mem) hc'
    refine ⟨r, (Grows.take .refl hs hcost hm.1.not_mem).trans h3, h4, ?_⟩
    rw [h5]
    show ((s.place, s.step) :: p.rpath).length + m = _
    rw [List.length_cons]
    omega

end Growth

variable {base : RelSetting} {inp : CarryInputs base} {T : base.Ty} {g : CarryGraph base.Ty}

theorem root_path (R : Represents base inp T g) :
    toPath T g (rootPrefix base.Ty) = { path := [], tys := [T], last := T } := by
  obtain ⟨n, hn, ht⟩ := Option.map_eq_some_iff.1 R.root
  have h0 : tyOf T g 0 = T := by rw [tyOf_some hn, ht]
  refine carryPath_ext rfl ?_ h0
  show [tyOf T g 0] = [T]
  rw [h0]

/-- A path the root grows is one INV-2 lets the type reach. -/
theorem grown_reaches (hsame : ∀ a b, base.sameTy a b = true ↔ a = b)
    (R : Represents base inp T g) {p : Prefix base.Ty} (h : Grows g (rootPrefix base.Ty) p) :
    PathReaches base inp T (toPath T g p).path (toPath T g p).tys (toPath T g p).last := by
  induction h with
  | refl =>
    rw [root_path R]
    exact .root
  | @take p s hp hs hc hn ih =>
    have hf := hp.fine R.sound (root_fine R.pos)
    obtain ⟨n, hnode, hs'⟩ := mem_stepsAt hs
    have hl := step_link hsame R hf hnode hs'
    rw [ite_eq_left ⟨hc, hn⟩] at hl
    obtain ⟨h1, -, h2⟩ := stepOf_eq_some.1 (show stepOf base (toPath T g p) (s.step, s.place) =
      some (toPath T g (p.take s)) from hl.symm)
    rw [h2]
    refine .step ih ?_ h1
    show (inp.steps (tyOf T g p.last))[s.place]? = _
    rw [tyOf_some hnode]
    exact steps_fwd R hnode hs'

theorem grown_carries (hsame : ∀ a b, base.sameTy a b = true ↔ a = b)
    (R : Represents base inp T g) {p : Prefix base.Ty} (h : Grows g (rootPrefix base.Ty) p)
    {x : Hit base.Ty} (hx : x ∈ hitsOf g p) : Carries base inp T x.lifted := by
  have hf := h.fine R.sound (root_fine R.pos)
  have hm : x.lifted ∈ liftedAt base inp (toPath T g p) := by
    rw [← hits_link R hf]
    exact List.mem_map.2 ⟨x, hx, rfl⟩
  obtain ⟨k, i, hk, hb, he⟩ := mem_liftedAt.1 hm
  rw [he]
  exact .lifted (grown_reaches hsame R h) hk hb

/-- A path INV-2 lets the type reach with at most two subscripts is one the
root grows. -/
theorem reaches_grown (hsame : ∀ a b, base.sameTy a b = true ↔ a = b)
    (R : Represents base inp T g) {p : List (Nat × PartStep base.Ty)} {tys : List base.Ty}
    {U : base.Ty} (h : PathReaches base inp T p tys U) : subscriptsOf p ≤ 2 →
      ∃ q, Grows g (rootPrefix base.Ty) q ∧
        toPath T g q = { path := p, tys := tys, last := U } := by
  induction h with
  | root => exact fun _ => ⟨_, .refl, root_path R⟩
  | @step p tys U k s _ hk hty ih =>
    intro hsub
    have h1 := subscriptsOf_append p [(k, s)]
    obtain ⟨q, hq, hqp⟩ := ih (by omega)
    have hf := hq.fine R.sound (root_fine R.pos)
    obtain ⟨n, hn⟩ := node_at hf.last_lt
    have hU : n.ty = U := by
      rw [← tyOf_some (T := T) hn]
      exact congrArg CarryPath.last hqp
    rw [← hU] at hk
    obtain ⟨gs, hgs, hst, hpl⟩ := steps_bwd R hn hk
    have hl := step_link hsame R hf hn hgs
    have hstep : stepOf base (toPath T g q) (gs.step, gs.place) =
        some { path := p ++ [(k, s)], tys := tys ++ [s.ty], last := s.ty } := by
      rw [hqp, hst, hpl]
      refine stepOf_eq_some.2 ⟨hty, ?_, rfl⟩
      rintro ⟨hi, h2⟩
      have h3 := subscriptsOf_single k s
      rw [hi] at h3
      have h4 : subscriptsOf [(k, s)] = 1 := h3
      have h5 : 2 ≤ subscriptsOf p := h2
      omega
    rw [hstep] at hl
    by_cases hc : gs.cost ≤ q.left ∧ gs.to ∉ q.last :: q.before
    · rw [ite_eq_left hc] at hl
      refine ⟨q.take gs, .take hq ?_ hc.1 hc.2, Option.some.inj hl⟩
      rw [stepsAt_some hn]
      exact hgs
    · rw [ite_eq_right hc] at hl
      cases hl

/-- A carried invariant is lifted at the end of a path the root grows. -/
theorem carries_grown (hsame : ∀ a b, base.sameTy a b = true ↔ a = b)
    (R : Represents base inp T g) {c : Lifted base.Ty} (hc : Carries base inp T c) :
    ∃ q, Grows g (rootPrefix base.Ty) q ∧ q.rpath.reverse = c.path ∧
      Walk g q.before q.last q.left 0 := by
  cases hc with
  | @lifted p tys U k i hreach hk hb =>
    obtain ⟨q, hq, hqp⟩ := reaches_grown hsame R hreach (by omega)
    have hf := hq.fine R.sound (root_fine R.pos)
    refine ⟨q, hq, congrArg CarryPath.path hqp, ?_⟩
    have hm : ({ path := p, owner := U, rank := k, inv := i } : Lifted base.Ty) ∈
        (hitsOf g q).map Hit.lifted := by
      rw [hits_link R hf, hqp]
      exact mem_liftedAt.2 ⟨k, i, hk, hb, rfl⟩
    obtain ⟨x, hx, -⟩ := List.mem_map.1 hm
    exact hits_walk hf hx

theorem completion_exact (hsame : ∀ a b, base.sameTy a b = true ↔ a = b)
    (R : Represents base inp T g) {p : Prefix base.Ty} (hp : Grows g (rootPrefix base.Ty) p) :
    (∀ s ∈ g.stepsAt p.last, (∃ q ∈ (kidsC g p).val, q.2 = p.take s) ↔
      ∃ c, Carries base inp T c ∧ (p.take s).rpath.reverse <+: c.path) ∧
    ∀ q ∈ (kidsC g p).val, ∃ h, (completeC g q.1 q.2).val = some h ∧
      Carries base inp T h.lifted ∧ q.2.rpath.reverse <+: h.lifted.path ∧
      h.lifted.path.length = q.2.rpath.length + q.1 ∧
      ∀ c, Carries base inp T c → q.2.rpath.reverse <+: c.path →
        h.lifted.path.length ≤ c.path.length := by
  have hg := R.sound
  have hf := hp.fine hg (root_fine R.pos)
  have hpart : ∀ q ∈ kids g p, ∃ h, (completeC g q.1 q.2).val = some h ∧
      Carries base inp T h.lifted ∧ q.2.rpath.reverse <+: h.lifted.path ∧
      h.lifted.path.length = q.2.rpath.length + q.1 ∧
      ∀ c, Carries base inp T c → q.2.rpath.reverse <+: c.path →
        h.lifted.path.length ≤ c.path.length := by
    intro q hq
    have hnear := kids_near hg hf hq
    obtain ⟨s, hs, hc, h2, hm⟩ := (mem_kids hg hf).1 hq
    have hgrown : Grows g (rootPrefix base.Ty) q.2 := by
      rw [h2]
      exact .take hp hs hc hm.1.not_mem
    obtain ⟨h, hh, -⟩ := compl_spec hg q.1 q.2 hnear
    obtain ⟨r, h3, h4, h5⟩ := compl_from hg q.1 q.2 hnear.1 hh
    have hpath : h.lifted.path = r.rpath.reverse := by
      show h.rpath.reverse = _
      rw [hits_rpath h4]
    have hlen : h.lifted.path.length = q.2.rpath.length + q.1 := by
      rw [hpath, List.length_reverse, h5]
    refine ⟨h, (complete_eq hg hnear).trans hh, grown_carries hsame R (hgrown.trans h3) h4,
      by rw [hpath]; exact h3.pre, hlen, ?_⟩
    intro c hcar hpre
    obtain ⟨t, ht, htp, hw⟩ := carries_grown hsame R hcar
    rw [← htp] at hpre
    obtain ⟨a, ha, hat, hap⟩ := grown_prefix ht _ hpre
    have haq : a = q.2 := grown_det hg ha hgrown (List.reverse_inj.1 hap)
    rw [haq] at hat
    obtain ⟨j, hj, hwj⟩ := hat.walk hg hnear.1 0 hw
    have := hnear.2.le hwj
    rw [hlen, ← htp, List.length_reverse]
    omega
  refine ⟨?_, hpart⟩
  intro s hs
  constructor
  · rintro ⟨q, hq, h2⟩
    obtain ⟨h, -, h3, h4, -⟩ := hpart q hq
    exact ⟨h.lifted, h3, by rw [← h2]; exact h4⟩
  · rintro ⟨c, hcar, hpre⟩
    obtain ⟨t, ht, htp, hw⟩ := carries_grown hsame R hcar
    rw [← htp] at hpre
    obtain ⟨a, ha, hat, hap⟩ := grown_prefix ht _ hpre
    have hapath : a.rpath = (s.place, s.step) :: p.rpath := List.reverse_inj.1 hap
    cases ha with
    | refl => cases hapath
    | @take a s' ha hs' hc hn =>
      have h' : (s'.place, s'.step) :: a.rpath = (s.place, s.step) :: p.rpath := hapath
      simp only [List.cons.injEq, Prod.mk.injEq] at h'
      have hab := grown_det hg ha hp h'.2
      subst hab
      have hss := place_inj hg hs' hs h'.1.1
      subst hss
      obtain ⟨j, -, hwj⟩ := hat.walk hg (hf.take hg hs hc hn) 0 hw
      obtain ⟨m, -, hm⟩ := exists_min j hwj
      exact ⟨(m, a.take s'), (mem_kids hg hf).2 ⟨s', hs, hc, rfl, hm⟩, rfl⟩

end CarryLimit

end Kernel
