module

public import Whitefoot.ViewsAgree

/-!
# OWN-7 judges two plain locations alike in either order

EFF-5 compares each pair of a call's effects once, in the order of the
effects; chapter 7's premises ask of the pair in either order. The judgment
reads its first place's prefix as the base of both, which only a window's
part or a storage with equal slots would tell from the second's. Neither
stands in a location a call compares (`Loc.plain`).
-/

@[expose] public section


namespace Kernel
namespace ViewsProof

variable {T : Type} [DecidableEq T] {tc : TypeCells T} {pr : Query T → Bool}

theorem any_some {α : Type} {o : Option α} {f : α → Bool} (h : o.any f = true) : ∃ x, o = some x ∧ f x = true := by
  cases o with
  | none => cases h
  | some x => exact ⟨x, rfl, h⟩

theorem eqb_comm {α : Type} [DecidableEq α] (a b : α) : (a == b) = (b == a) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  exact ⟨Eq.symm, Eq.symm⟩

theorem neb_comm {α : Type} [DecidableEq α] (a b : α) : (a != b) = (b != a) := by
  unfold bne
  rw [eqb_comm]

omit [DecidableEq T] in
theorem provedNe_comm (pr : Query T → Bool) (a b : Sym) : provedNe pr a b = provedNe pr b a := by
  unfold provedNe
  cases pr (.ne a b) <;> cases pr (.ne b a) <;> cases pr (.lt a b) <;> cases pr (.lt b a) <;> rfl

omit [DecidableEq T] in
theorem rangesApart_comm (pr : Query T → Bool) (lo hi lo' hi' : Sym) :
    rangesApart pr lo hi lo' hi' = rangesApart pr lo' hi' lo hi := by
  unfold rangesApart
  cases pr (.le hi lo') <;> cases pr (.le hi' lo) <;> cases pr (.le hi lo) <;> cases pr (.le hi' lo') <;> rfl

theorem typesDiffer_comm (a b : StepR T) : typesDiffer a b = typesDiffer b a := by
  unfold typesDiffer
  cases a.baseTy? <;> cases b.baseTy? <;> first | rfl | exact neb_comm _ _

theorem stepJudge_comm {base base' : RPlace T} {a b : StepR T} (ha : a.isPart = false) (hb : b.isPart = false)
    (h : base.elemsDistinct tc = true) (h' : base'.elemsDistinct tc = true) :
    stepJudge tc pr base a b = stepJudge tc pr base' b a := by
  by_cases e : a = b
  · subst e
    simp [stepJudge]
  have e₁ : ¬ (a == b) = true := fun x => e (beq_iff_eq.mp x)
  have e₂ : ¬ (b == a) = true := fun x => e (beq_iff_eq.mp x).symm
  unfold stepJudge
  rw [ite_eq_right e₁, ite_eq_right e₂, typesDiffer_comm b a, h, h']
  by_cases differ : typesDiffer a b = true
  · rw [ite_eq_left differ, ite_eq_left differ]
  rw [ite_eq_right differ, ite_eq_right differ]
  have one : ∀ t u, a.baseTy? = some t → b.baseTy? = some u → t = u := by
    intro t u ht hu
    by_cases eq : t = u
    · exact eq
    · exact absurd (by simp [typesDiffer, ht, hu, eq]) differ
  clear e e₁ e₂ differ
  cases a with
  | part t w => simp [StepR.isPart] at ha
  | index t i =>
    cases b with
    | part u w => simp [StepR.isPart] at hb
    | index u j =>
      obtain rfl := one t u rfl rfl
      simp only [StepR.isSlot, StepR.injectiveIn, StepR.baseTy?, indexPair]
      rw [provedNe_comm pr j i]
      rfl
    | range u lo hi =>
      obtain rfl := one t u rfl rfl
      rfl
    | page u k =>
      obtain rfl := one t u rfl rfl
      rfl
    | segment u k =>
      obtain rfl := one t u rfl rfl
      rfl
    | segAll u =>
      obtain rfl := one t u rfl rfl
      rfl
    | _ => simp [StepR.isSlot]
  | segment t i =>
    cases b with
    | part u w => simp [StepR.isPart] at hb
    | segment u j =>
      obtain rfl := one t u rfl rfl
      simp only [StepR.isSlot, StepR.injectiveIn, StepR.baseTy?, indexPair]
      rw [provedNe_comm pr j i]
      rfl
    | index u k =>
      obtain rfl := one t u rfl rfl
      rfl
    | range u lo hi =>
      obtain rfl := one t u rfl rfl
      rfl
    | page u k =>
      obtain rfl := one t u rfl rfl
      rfl
    | segAll u =>
      obtain rfl := one t u rfl rfl
      rfl
    | _ => simp [StepR.isSlot]
  | page t i =>
    cases b with
    | part u w => simp [StepR.isPart] at hb
    | page u j =>
      obtain rfl := one t u rfl rfl
      simp only [StepR.isSlot, StepR.injectiveIn, StepR.baseTy?]
      rw [provedNe_comm pr j i]
      rfl
    | index u k =>
      obtain rfl := one t u rfl rfl
      rfl
    | range u lo hi =>
      obtain rfl := one t u rfl rfl
      rfl
    | segment u k =>
      obtain rfl := one t u rfl rfl
      rfl
    | segAll u =>
      obtain rfl := one t u rfl rfl
      rfl
    | _ => simp [StepR.isSlot]
  | range t lo hi =>
    cases b with
    | part u w => simp [StepR.isPart] at hb
    | range u lo' hi' =>
      obtain rfl := one t u rfl rfl
      simp only [StepR.isSlot, StepR.injectiveIn, StepR.baseTy?]
      rw [rangesApart_comm pr lo' hi' lo hi]
      rfl
    | index u k =>
      obtain rfl := one t u rfl rfl
      rfl
    | page u k =>
      obtain rfl := one t u rfl rfl
      rfl
    | segment u k =>
      obtain rfl := one t u rfl rfl
      rfl
    | segAll u =>
      obtain rfl := one t u rfl rfl
      rfl
    | _ => simp [StepR.isSlot]
  | segAll t =>
    cases b with
    | part u w => simp [StepR.isPart] at hb
    | index u k =>
      obtain rfl := one t u rfl rfl
      rfl
    | range u lo hi =>
      obtain rfl := one t u rfl rfl
      rfl
    | page u k =>
      obtain rfl := one t u rfl rfl
      rfl
    | segment u k =>
      obtain rfl := one t u rfl rfl
      rfl
    | segAll u =>
      obtain rfl := one t u rfl rfl
      rfl
    | _ => simp [StepR.isSlot]
  | payload v i =>
    cases b with
    | part u w => simp [StepR.isPart] at hb
    | payload w j =>
      change (if (v == w && i != j) = true then PosV.separates else .overlaps) =
        if (w == v && j != i) = true then PosV.separates else .overlaps
      rw [eqb_comm w v, neb_comm j i]
    | _ => simp [StepR.isSlot]
  | _ =>
    cases b with
    | part u w => simp [StepR.isPart] at hb
    | _ => simp [StepR.isSlot]

omit [DecidableEq T] in
theorem elemsDistinct_extend {base : RPlace T} {s : StepR T} (h : base.elemsDistinct tc = true)
    (hs : s.plain tc = true) : (base.extend [s]).elemsDistinct tc = true := by
  unfold StepR.plain at hs
  unfold RPlace.elemsDistinct at h ⊢
  simp only [RPlace.extend, List.all_append, List.all_cons, List.all_nil, Bool.and_true]
  rw [h, Bool.true_and]
  exact (Bool.and_eq_true_iff.mp hs).2

omit [DecidableEq T] in
theorem plain_isPart {s : StepR T} (hs : s.plain tc = true) : s.isPart = false := by
  unfold StepR.plain at hs
  exact (Bool.not_eq_true' _).mp (Bool.and_eq_true_iff.mp hs).1

theorem judgeSteps_comm {s s' : List (StepR T)} (hs : s.all (StepR.plain tc) = true)
    (hs' : s'.all (StepR.plain tc) = true) {base base' : RPlace T} (h : base.elemsDistinct tc = true)
    (h' : base'.elemsDistinct tc = true) (same : Bool) :
    judgeSteps tc pr base s s' same = judgeSteps tc pr base' s' s same := by
  induction s generalizing s' base base' same with
  | nil => cases s' <;> rfl
  | cons a s ih =>
    cases s' with
    | nil => rfl
    | cons b s' =>
      rw [List.all_cons, Bool.and_eq_true] at hs hs'
      have step := stepJudge_comm (pr := pr) (plain_isPart hs.1) (plain_isPart hs'.1) h h'
      simp only [judgeSteps, step]
      cases stepJudge tc pr base' b a with
      | identical => exact ih hs.2 hs'.2 (elemsDistinct_extend h hs.1) (elemsDistinct_extend h' hs'.1) same
      | transparent => exact ih hs.2 hs'.2 (elemsDistinct_extend h hs.1) (elemsDistinct_extend h' hs'.1) false
      | separates => rfl
      | overlaps => rfl

theorem rootsApart_comm (a b : SRoot) : rootsApart a b = rootsApart b a := by
  cases a <;> cases b <;> first | rfl | exact neb_comm _ _

theorem rootsApartFor_comm (p q : RPlace T) : rootsApartFor p q = rootsApartFor q p := by
  unfold rootsApartFor
  rw [rootsApart_comm, Bool.and_assoc, Bool.and_assoc, Bool.and_comm (!p.hasDeref)]

theorem judge_comm (apart : ∀ p q, pr (.apart p q) = pr (.apart q p)) {p q : RPlace T}
    (hp : p.steps.all (StepR.plain tc) = true) (hq : q.steps.all (StepR.plain tc) = true) :
    judge tc pr p q = judge tc pr q p := by
  unfold judge
  rw [eqb_comm p.root q.root, rootsApartFor_comm p q, apart p q,
    judgeSteps_comm hp hq (base := ⟨p.root, []⟩) (base' := ⟨q.root, []⟩) rfl rfl true]

omit [DecidableEq T] in
theorem plain_take {s : List (StepR T)} (h : s.all (StepR.plain tc) = true) (n : Nat) :
    (s.take n).all (StepR.plain tc) = true :=
  List.all_eq_true.mpr fun x hx => List.all_eq_true.mp h x (List.mem_of_mem_take hx)

theorem separatedBefore_comm (apart : ∀ p q, pr (.apart p q) = pr (.apart q p)) {p q : RPlace T}
    (hp : p.steps.all (StepR.plain tc) = true) (hq : q.steps.all (StepR.plain tc) = true) :
    separatedBefore tc pr p q = separatedBefore tc pr q p := by
  unfold separatedBefore
  simp only [Nat.min_comm q.steps.length p.steps.length, eqb_comm q.root p.root,
    Bool.and_comm (!q.hasDeref) (!p.hasDeref)]
  rw [judge_comm apart (p := p.take _) (q := q.take _) (plain_take hp _) (plain_take hq _)]

omit [DecidableEq T] in
theorem plain_distinct {p : RPlace T} (h : p.steps.all (StepR.plain tc) = true) : p.elemsDistinct tc = true := by
  refine List.all_eq_true.mpr fun x hx => ?_
  have hs := List.all_eq_true.mp h x hx
  unfold StepR.plain at hs
  exact (Bool.and_eq_true_iff.mp hs).2

/-- OWN-7's judgment of two plain locations does not depend on their order. -/
theorem judgeLoc_comm (apart : ∀ p q, pr (.apart p q) = pr (.apart q p)) {l m : Loc T}
    (hl : l.plain tc = true) (hm : m.plain tc = true) : judgeLoc tc pr l m = judgeLoc tc pr m l := by
  cases l with
  | path p =>
    cases m with
    | path q => exact judge_comm apart hl hm
    | cover b u s' _ => rfl
  | cover a t s _ =>
    cases m with
    | path q => rfl
    | cover b u s' _ =>
      unfold Loc.plain at hl hm
      rw [Bool.and_eq_true] at hl hm
      unfold judgeLoc
      dsimp only
      rw [eqb_comm t u, judgeSteps_comm hl.2 hm.2 (plain_distinct hl.1) (plain_distinct hm.1) true,
        separatedBefore_comm apart hl.1 hm.1]

variable {K : Type} [TypeSys T] [ContractReads K]

private theorem swapPairs (a b c d : Bool) : ((a && b) || (c && d)) = ((d && c) || (b && a)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

omit [TypeSys T] in
/-- States the opened statements' types separate are separated in either order. -/
private theorem statesApart_comm (o : OverlapAt T) (p q : RPlace T) : statesApart o p q = statesApart o q p := by
  unfold statesApart
  rw [Bool.and_comm (!q.hasDeref) (!p.hasDeref)]
  cases p.root <;> cases q.root <;> first
    | rfl
    | (refine congrArg (_ && ·) (Bool.eq_iff_iff.mpr ?_)
       simp only [List.any_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq]
       exact ⟨fun ⟨names, z, hz, h, w, hw, g, ne⟩ => ⟨Ne.symm names, w, hw, g, z, hz, h, Ne.symm ne⟩,
         fun ⟨names, z, hz, h, w, hw, g, ne⟩ => ⟨Ne.symm names, w, hw, g, z, hz, h, Ne.symm ne⟩⟩)

/-- A function's row answers whether two places are apart alike in either
order. -/
theorem rowApart_comm (self : Boundary T K) (o : OverlapAt T) (p q : RPlace T) :
    rowApart self o p q = rowApart self o q p := by
  unfold rowApart coversApart
  dsimp only
  rw [Bool.and_comm (!q.hasDeref) (!p.hasDeref)]
  cases p.root <;> cases q.root <;> first
    | rfl
    | exact congrArg (_ && ·) (statesApart_comm o p q)
    | exact statesApart_comm o p q
    | (dsimp only
       rw [neb_comm]
       exact congrArg (fun z => _ && (_ && z)) (swapPairs _ _ _ _))

/-- Two paths that resolve to plain locations are disjoint for a function's
node alike in either order. -/
theorem disjoint_comm (self : Boundary T K) (o : OverlapAt T) {a b : CodePath}
    (ha : (o.resolve a).any (Loc.plain o.tc) = true) (hb : (o.resolve b).any (Loc.plain o.tc) = true) :
    (o.withRow self).disjoint a b = (o.withRow self).disjoint b a := by
  obtain ⟨l, el, pl⟩ := any_some ha
  obtain ⟨m, em, pm⟩ := any_some hb
  have el' : (o.withRow self).resolve a = some l := el
  have em' : (o.withRow self).resolve b = some m := em
  unfold OverlapAt.disjoint
  rw [el', em']
  exact congrArg (· == PathVerdict.disjoint)
    (judgeLoc_comm (pr := (o.withRow self).pr) (fun p q => rowApart_comm self o p q) pl pm)

end ViewsProof
end Kernel
