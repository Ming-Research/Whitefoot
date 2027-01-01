module

public import Whitefoot.ObligationProblem.FactProof
public import Whitefoot.StateProof.ReadMap.Clause

/-!
# Range clauses of a problem

A clause's schema at a tuple of its bound variables is read as the clause in
the frame that binds them to the tuple's values, its own reads the contents
of their versions there (`atTuple_read`). So a range fact's schema holds
where the fact does (`Base.schema_holds`), and what a range clause owes holds
where its schema as a goal does (`Base.clause_holds`).
-/

@[expose] public section


namespace Kernel.ObligationProblem

open Der (Affine Lit Interp PathVal Schema)
open StateProof

variable {σ : StateSetting}

/-! ## An interpretation at a tuple -/

section Tuple

open Der.Elaborate

variable {s : Schema} {I : Interp} {xs : List Int}

theorem fold_keep {a : Der.Atom} : ∀ (rs : List Der.Read) (A : List (Der.Atom × Int)),
    (a ∈ A.map (·.1) ∨ a ∉ rs.map (·.atom)) → rvVal s I xs (rs.foldl (rvStep s I xs) A) a = rvVal s I xs A a
  | [], _, _ => rfl
  | r :: rs, A, h => by
    rw [List.foldl_cons]
    rw [fold_keep rs (rvStep s I xs A r) (by
      rcases h with h | h
      · exact Or.inl (by rw [rvStep_keys]; exact List.mem_append_left _ h)
      · exact Or.inr fun hm => h (List.mem_cons_of_mem _ hm))]
    unfold rvStep
    by_cases hr : r.atom = a
    · rcases h with h | h
      · cases hf : A.find? (fun p => p.1 == a) with
        | none =>
          obtain ⟨p, hp, he⟩ := List.mem_map.1 h
          exact absurd (beq_iff_eq.2 he) (List.find?_eq_none.1 hf p hp)
        | some p =>
          unfold rvVal
          rw [find?_append_some _ A hf, hf]
      · exact absurd (List.mem_cons.2 (Or.inl hr.symm)) h
    · exact rvVal_snoc_ne s I xs _ hr

theorem atTuple_low (hv : ∀ w ∈ s.vars, localBase ≤ w.atom) (hr : ∀ r ∈ s.reads, localBase ≤ r.atom)
    {a : Der.Atom} (ha : a < localBase) : (s.atTuple I xs).val a = I.val a := by
  rw [atTuple_val, rvVal_of_not_mem]
  · unfold Schema.varVal
    cases h : (s.vars.zip xs).find? (fun p => p.1.atom == a) with
    | none => rfl
    | some p =>
      have h1 : p.1.atom = a := by simpa using List.find?_some h
      have h2 := hv p.1 (List.of_mem_zip (List.mem_of_find?_eq_some h)).1
      exact absurd (h1 ▸ h2) (Nat.not_le.2 ha)
  · rw [readVals_eq, readVals_keys, List.map_nil, List.nil_append]
    intro hm
    obtain ⟨r, h1, h2⟩ := List.mem_map.1 hm
    exact absurd (h2 ▸ hr r h1) (Nat.not_le.2 ha)

theorem below_tuple {E : Env σ} {f : RelFrame σ.toRelSetting} {v : SValuation} {M : List (String × Option Held)}
    (hI : Below E f v M I) (hv : ∀ w ∈ s.vars, localBase ≤ w.atom) (hr : ∀ r ∈ s.reads, localBase ≤ r.atom) :
    Below E f v M (s.atTuple I xs) :=
  ⟨hI.mem, hI.dom, fun a ha => (atTuple_low hv hr ha).trans (hI.val a ha)⟩

/-- Each of a clause's own reads is its version's content at the tuple. -/
theorem atTuple_read (hr : ∀ r ∈ s.reads, localBase ≤ r.atom)
    (hnd : (s.vars.map (·.atom) ++ s.reads.map (·.atom)).Nodup) (ho : readsOrdered s = true) :
    ∀ r ∈ s.reads, (s.atTuple I xs).val r.atom =
      (s.atTuple I xs).mem r.ver (r.path.map (Der.Step.val (s.atTuple I xs).val)) := by
  intro r hm
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hm
  obtain ⟨hlt, hri⟩ := List.getElem?_eq_some_iff.1 hi
  have hsplit : s.reads = s.reads.take i ++ r :: s.reads.drop (i + 1) := by
    rw [← hri, List.getElem_cons_drop, List.take_append_drop]
  have hpath := List.all_eq_true.1 ho (r, i) (List.mk_mem_zipIdx_iff_getElem?.2 hi)
  dsimp only at hpath
  rw [List.all_eq_true] at hpath
  -- the reads valued before this one
  have hA : ∀ (A : List (Der.Atom × Int)), A = (s.reads.take i).foldl (rvStep s I xs) [] →
      A.map (·.1) = (s.reads.take i).map (·.atom) := by
    intro A h
    rw [h, readVals_keys]
    rfl
  generalize hAd : (s.reads.take i).foldl (rvStep s I xs) [] = A at hA
  have hkeys := hA A rfl
  have hall : ∀ a, (s.atTuple I xs).val a = rvVal s I xs ((r :: s.reads.drop (i + 1)).foldl (rvStep s I xs) A) a := by
    intro a
    rw [atTuple_val, readVals_eq]
    conv => lhs; rw [hsplit]
    rw [List.foldl_append, hAd]
  have hnr : ((s.reads.take i).map (·.atom) ++ r.atom :: (s.reads.drop (i + 1)).map (·.atom)).Nodup := by
    have h1 := (List.nodup_append.1 hnd).2.1
    rw [hsplit, List.map_append, List.map_cons] at h1
    exact h1
  have hrA : r.atom ∉ A.map (·.1) := by
    rw [hkeys]
    exact fun h => (List.nodup_append.1 hnr).2.2 _ h _ List.mem_cons_self rfl
  have hval : (s.atTuple I xs).val r.atom = I.mem r.ver (r.path.map (Der.Step.val (rvVal s I xs A))) := by
    rw [hall, List.foldl_cons, fold_keep _ _ (Or.inl (by
      rw [rvStep_keys]
      exact List.mem_append_right _ (List.mem_singleton.2 rfl)))]
    exact rvVal_snoc_self s I xs _ hrA
  rw [hval]
  show I.mem r.ver _ = I.mem r.ver _
  congr 1
  refine path_congr fun a ha => ?_
  rw [hall]
  refine (fold_keep _ _ ?_).symm
  have h1 := hpath a ha
  rw [Bool.or_eq_true, Bool.or_eq_true] at h1
  have hin : ∀ b ∈ (r :: s.reads.drop (i + 1)).map (·.atom), b ∈ s.reads.map (·.atom) := by
    intro b hb
    rw [hsplit, List.map_append]
    exact List.mem_append_right _ hb
  rcases h1 with (h1 | h1) | h1
  · refine Or.inr fun hb => ?_
    obtain ⟨r', h2, h3⟩ := List.mem_map.1 (hin a hb)
    exact absurd (h3 ▸ hr r' h2) (Nat.not_le.2 (of_decide_eq_true h1))
  · refine Or.inr fun hb => ?_
    obtain ⟨w, h2, h3⟩ := List.any_eq_true.1 h1
    exact (List.nodup_append.1 hnd).2.2 _ (List.mem_map_of_mem h2) _ (hin a hb) (beq_iff_eq.1 h3)
  · obtain ⟨r', h2, h3⟩ := List.any_eq_true.1 h1
    refine Or.inl ?_
    rw [hkeys, ← beq_iff_eq.1 h3]
    exact List.mem_map_of_mem h2

/-- A bound variable's atom has its number in the tuple. -/
theorem atTuple_at (hnd : (s.vars.map (·.atom) ++ s.reads.map (·.atom)).Nodup) {n : Nat} {w : Der.BVar} {z : Int}
    (hw : s.vars[n]? = some w) (hz : xs[n]? = some z) : (s.atTuple I xs).val w.atom = z := by
  have hxs : (xs.map Affine.ofConst).map (Affine.eval fun _ => 0) = xs := by
    rw [List.map_map]
    refine (List.map_congr_left fun x _ => ?_).trans (List.map_id _)
    exact Der.Affine.eval_ofConst _ _
  have hmem : (w, Affine.ofConst z) ∈ s.vars.zip (xs.map Affine.ofConst) := by
    refine List.mem_iff_getElem?.2 ⟨n, ?_⟩
    rw [List.getElem?_zip_eq_some]
    exact ⟨hw, by rw [List.getElem?_map, hz]; rfl⟩
  have h := atTuple_var (s := s) I (fun _ => 0) hnd hmem
  rw [hxs, Der.Affine.eval_ofConst] at h
  exact h

end Tuple

/-! ## Names a term with a value evaluates -/

section Has

variable {τ : RelSetting} {f : RelFrame τ}

/-- A name that is no constant and no bound variable is bound to an owned
value. -/
def Has (f : RelFrame τ) (x : String) : Prop :=
  τ.constant x = none → f.bound.lookup x = none → ∃ e w, f.lookup x = some e ∧ e.held = .owned w

/-- A cursor at a root's content is at an owned value. -/
def AtOwned (c : Cursor) : Prop := ∀ rt h, c = .held rt h → ∃ w, h = .owned w

theorem atOwned_part {c c' : Cursor} {i : Nat} {pre : Path} (h : c.part i pre = some c') : AtOwned c := by
  intro rt hd he
  subst he
  cases hd with
  | owned w => exact ⟨w, rfl⟩
  | ref _ _ => cases h
  | range _ _ _ => cases h

theorem atOwned_value {c : Cursor} {w : Owned} (h : c.value? = some w) : AtOwned c := by
  intro rt hd he
  subst he
  cases hd with
  | owned w => exact ⟨w, rfl⟩
  | ref _ _ => cases h
  | range _ _ _ => cases h

theorem atOwned_field {r r' : ReadSoFar τ} {fl : String} (h : stepField τ fl r = some r') : AtOwned r.1 := by
  obtain ⟨c, ty, e⟩ := r
  simp only [stepField] at h
  split at h
  · obtain ⟨c', h1, _⟩ := rel_map_some h
    exact atOwned_part h1
  · cases h

theorem atOwned_payload {r r' : ReadSoFar τ} {vn fl : String} (h : stepPayload τ vn fl r = some r') :
    AtOwned r.1 := by
  obtain ⟨c, ty, e⟩ := r
  simp only [stepPayload] at h
  split at h
  · split at h
    · split at h
      · obtain ⟨c', h1, _⟩ := rel_map_some h
        exact atOwned_part h1
      · cases h
    · cases h
  · cases h

theorem atOwned_index {r r' : ReadSoFar τ} {z : Int} (h : stepIndex τ z r = some r') : AtOwned r.1 := by
  obtain ⟨c, ty, e⟩ := r
  by_cases hc : ∃ s hd, c = .through s hd
  · obtain ⟨s, hd, rfl⟩ := hc
    intro rt h1 he
    cases he
  · rw [RelSubst.stepIndex_plain z c ty e (fun s hd he => hc ⟨s, hd, he⟩)] at h
    simp only [RelSubst.plainIndex] at h
    split at h
    · split at h
      · obtain ⟨c', h1, _⟩ := rel_map_some h
        exact atOwned_part h1
      · cases h
    · cases h

theorem atOwned_measure {r : ReadSoFar τ} {m : String} {v : Val} (h : relMeasureOf τ m (some r) = some v) :
    AtOwned r.1 := by
  obtain ⟨c, ty, e⟩ := r
  obtain ⟨z, h1, _⟩ := rel_map_some (show (c.measure τ ty m).map Val.int = some v from h)
  intro rt hd he
  subst he
  obtain ⟨w, h2, _⟩ := rel_bind_some (show ((Cursor.held rt hd).value?.bind (τ.measure ty m)) = some z from h1)
  exact atOwned_value h2 rt hd rfl

mutual
theorem read_has : ∀ (t : Term) (r : ReadSoFar τ), readAt τ f false t = some r → AtOwned r.1 →
    ∀ x ∈ evaluated t, Has f x
  | .name y, r, h, hp, x, hx => by
    rw [List.mem_singleton.1 hx]
    intro hc hb
    simp only [readAt, hb] at h
    cases hl : f.lookup y with
    | none =>
      simp only [hl, constRead, hc] at h
      cases h
    | some e =>
      simp only [hl] at h
      cases h
      obtain ⟨w, hw⟩ := hp _ _ rfl
      exact ⟨e, w, rfl, hw⟩
  | .field t fl, r, h, _, x, hx => by
    rw [rel_readAt_field] at h
    obtain ⟨r', h1, h2⟩ := rel_bind_some h
    exact read_has t r' h1 (atOwned_field h2) x hx
  | .payload t vn fl, r, h, _, x, hx => by
    rw [rel_readAt_payload] at h
    obtain ⟨r', h1, h2⟩ := rel_bind_some h
    exact read_has t r' h1 (atOwned_payload h2) x hx
  | .index t i, r, h, _, x, hx => by
    cases hz : (evalVal τ f i).bind Val.asInt with
    | none => rw [rel_readAt_index_none τ f hz] at h; cases h
    | some z =>
      rw [rel_readAt_index_some τ f hz] at h
      obtain ⟨r', h1, h2⟩ := rel_bind_some h
      obtain ⟨v, hv⟩ := int_of_some hz
      rcases List.mem_append.1 hx with hx | hx
      · exact read_has t r' h1 (atOwned_index h2) x hx
      · exact val_has i v hv x hx
  | .entry _, _, _, _, _, hx => by cases hx
  | .deref _, _, _, _, _, hx => by cases hx
  | .lit .., _, _, _, _, hx => by cases hx
  | .flt .., _, _, _, _, hx => by cases hx
  | .measure .., _, h, _, _, _ => by rw [rel_readAt_measure] at h; cases h
  | .row .., _, h, _, _, _ => by rw [rel_readAt_row] at h; cases h
  | .add .., _, h, _, _, _ => by rw [rel_readAt_add] at h; cases h
  | .sub .., _, h, _, _, _ => by rw [rel_readAt_sub] at h; cases h
  | .mul .., _, h, _, _, _ => by rw [rel_readAt_mul] at h; cases h

/-- Each name a term with a value evaluates is bound to a value. -/
theorem val_has : ∀ (t : Term) (v : Val), evalVal τ f t = some v → ∀ x ∈ evaluated t, Has f x
  | .name y, v, h, x, hx => by
    rw [List.mem_singleton.1 hx]
    intro hc hb
    simp only [evalVal, hb] at h
    cases hl : f.lookup y with
    | none =>
      simp only [hl, constRead, hc] at h
      cases h
    | some e =>
      simp only [hl] at h
      cases hh : e.held with
      | owned w => exact ⟨e, w, rfl, hh⟩
      | ref _ _ => rw [hh] at h; cases h
      | range _ _ _ => rw [hh] at h; cases h
  | .field t fl, v, h, x, hx => by
    rw [rel_evalVal_field, rel_readAt_field] at h
    obtain ⟨r, hr⟩ := read_of_value h
    obtain ⟨r', h1, h2⟩ := rel_bind_some hr
    exact read_has t r' h1 (atOwned_field h2) x hx
  | .payload t vn fl, v, h, x, hx => by
    rw [rel_evalVal_payload, rel_readAt_payload] at h
    obtain ⟨r, hr⟩ := read_of_value h
    obtain ⟨r', h1, h2⟩ := rel_bind_some hr
    exact read_has t r' h1 (atOwned_payload h2) x hx
  | .index t i, v, h, x, hx => by
    rw [rel_evalVal_index] at h
    obtain ⟨r, hr⟩ := read_of_value h
    cases hz : (evalVal τ f i).bind Val.asInt with
    | none => rw [rel_readAt_index_none τ f hz] at hr; cases hr
    | some z =>
      rw [rel_readAt_index_some τ f hz] at hr
      obtain ⟨r', h1, h2⟩ := rel_bind_some hr
      obtain ⟨v', hv⟩ := int_of_some hz
      rcases List.mem_append.1 hx with hx | hx
      · exact read_has t r' h1 (atOwned_index h2) x hx
      · exact val_has i v' hv x hx
  | .measure t m, v, h, x, hx => by
    rw [rel_evalVal_measure] at h
    obtain ⟨r, hr⟩ := read_of_measure h
    rw [hr] at h
    exact read_has t r hr (atOwned_measure h) x hx
  | .row r tys args, v, h, x, hx => by
    simp only [evalVal] at h
    split at h
    · next hvs => exact vals_has args _ hvs x hx
    · cases h
  | .add a b, v, h, x, hx => by
    simp only [evalVal] at h
    split at h
    · next h1 h2 =>
      obtain ⟨y, hy⟩ := int_of_some h1
      obtain ⟨z, hz⟩ := int_of_some h2
      exact (List.mem_append.1 hx).elim (val_has a y hy x) (val_has b z hz x)
    · cases h
  | .sub a b, v, h, x, hx => by
    simp only [evalVal] at h
    split at h
    · next h1 h2 =>
      obtain ⟨y, hy⟩ := int_of_some h1
      obtain ⟨z, hz⟩ := int_of_some h2
      exact (List.mem_append.1 hx).elim (val_has a y hy x) (val_has b z hz x)
    · cases h
  | .mul a b, v, h, x, hx => by
    simp only [evalVal] at h
    split at h
    · next h1 h2 =>
      obtain ⟨y, hy⟩ := int_of_some h1
      obtain ⟨z, hz⟩ := int_of_some h2
      exact (List.mem_append.1 hx).elim (val_has a y hy x) (val_has b z hz x)
    · cases h
  | .lit .., _, _, _, hx => by cases hx
  | .flt .., _, _, _, hx => by cases hx
  | .entry _, _, _, _, hx => by cases hx
  | .deref _, _, _, _, hx => by cases hx

theorem vals_has : ∀ (ts : Terms) (vs : List Val), evalVals τ f ts = some vs → ∀ x ∈ evaluatedEach ts, Has f x
  | .nil, _, _, _, hx => by cases hx
  | .cons t r, vs, h, x, hx => by
    simp only [evalVals] at h
    split at h
    · next h1 h2 => exact (List.mem_append.1 hx).elim (val_has t _ h1 x) (vals_has r _ h2 x)
    · cases h
end

end Has

/-! ## Bound variables -/

theorem num_int {E : Env σ} {C : Ctx} {g : RelFrame σ.toRelSetting} {J : Interp} {r : Res σ} {e : Affine} {t : Term}
    (R : Reading E C g J) (D : Den E C g J r t) (he : r.num E C = .ok e) {z : Int}
    (h : evalInt σ.toRelSetting g t = some z) : e.eval J.val = z := by
  obtain ⟨x, hx, hz⟩ := rel_bind_some h
  cases x with
  | int z' =>
    cases hz
    exact ((D.num R he).val _ hx).2 z rfl
  | other _ => cases hz

section Binders

variable {E : Env σ} {v : SValuation} {f : RelFrame σ.toRelSetting} {M : List (String × Option Held)}

theorem Under.asks {C : Ctx} {g : RelFrame σ.toRelSetting} {J : Interp} (U : Under E f v M C g J) (b : Bool) :
    Under E f v M { C with needs := b } g J :=
  { U.toBelow with
    cond := U.cond
    frame := U.frame
    bound := U.bound
    locals := U.locals
    read := U.read }

/-- A bound variable that takes its atom's value. -/
theorem Under.bind {C : Ctx} {g : RelFrame σ.toRelSetting} {J : Interp} (U : Under E f v M C g J) (x : String)
    (a : Der.Atom) : Under E f v M { C with bound := (x, a) :: C.bound } (g.bind x (J.val a)) J :=
  { U.toBelow with
    cond := U.cond
    frame := by
      rw [U.frame]
      rfl
    bound := fun y => by
      show List.lookup y ((x, J.val a) :: g.bound) = (List.lookup y ((x, a) :: C.bound)).map J.val
      simp only [List.lookup_cons]
      cases h : y == x with
      | true => rfl
      | false => exact U.bound y
    locals := U.locals
    read := U.read }

/-- One bound variable's translation. -/
theorem binders_cons {C C' : Ctx} {goal : Bool} {n : Nat} {b : Binder} {bs : List Binder} {vs : List Der.BVar}
    (h : bindersTr E C goal n (b :: bs) = .ok (vs, C')) : ∃ lo hi l u vs', termTr E C b.lo = .ok lo ∧
      termTr E C b.hi = .ok hi ∧ lo.num E C = .ok l ∧ hi.num E C = .ok u ∧
      (goal = true → lo.sure = true ∧ hi.sure = true ∧ lo.need = some [] ∧ hi.need = some []) ∧
      bindersTr E { C with bound := (b.var, localBase + n) :: C.bound } goal (n + 1) bs = .ok (vs', C') ∧
      vs = { atom := localBase + n, lo := l, hi := some u } :: vs' := by
  unfold bindersTr at h
  obtain ⟨lo, hlo, h⟩ := bind_ok h
  obtain ⟨hi, hhi, h⟩ := bind_ok h
  split at h
  · cases h
  · next hg =>
    obtain ⟨l, hl, h⟩ := bind_ok h
    obtain ⟨u, hu, h⟩ := bind_ok h
    obtain ⟨q, hq, h⟩ := bind_ok h
    obtain ⟨vs', C0⟩ := q
    cases pure_ok h
    refine ⟨lo, hi, l, u, vs', hlo, hhi, hl, hu, fun hgoal => ?_, hq, rfl⟩
    rw [hgoal] at hg
    simp only [Bool.true_and, Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true] at hg
    obtain ⟨⟨h1, h2⟩, h3⟩ := hg
    cases hb : both lo.need hi.need with
    | none => rw [hb] at h3; cases h3
    | some ds =>
      rw [hb] at h3
      obtain ⟨x, y, h4, h5, h6⟩ := both_some hb
      have h7 : ds = [] := List.isEmpty_iff.1 h3
      rw [h7] at h6
      obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 h6.symm
      exact ⟨h1, h2, h4, h5⟩

theorem binders_atoms {goal : Bool} : ∀ {bs : List Binder} {C C' : Ctx} {n : Nat} {vs : List Der.BVar},
    bindersTr E C goal n bs = .ok (vs, C') → ∀ w ∈ vs, localBase ≤ w.atom
  | [], _, _, _, _, h, w, hw => by
    unfold bindersTr at h
    cases h
    cases hw
  | b :: bs, C, C', n, vs, h, w, hw => by
    obtain ⟨lo, hi, l, u, vs', _, _, _, _, _, hr, rfl⟩ := binders_cons h
    rcases List.mem_cons.1 hw with rfl | hw
    · exact Nat.le_add_right _ _
    · exact binders_atoms hr w hw

theorem binders_needs {goal : Bool} : ∀ {bs : List Binder} {C C' : Ctx} {n : Nat} {vs : List Der.BVar},
    bindersTr E C goal n bs = .ok (vs, C') → C'.needs = C.needs
  | [], _, _, _, _, h => by
    unfold bindersTr at h
    cases h
    rfl
  | b :: bs, C, C', n, vs, h => by
    obtain ⟨lo, hi, l, u, vs', _, _, _, _, _, hr, rfl⟩ := binders_cons h
    have h1 := binders_needs hr
    exact h1

/-- The bound variables lie in their ranges. -/
def InRanges (J : Interp) (vs : List Der.BVar) : Prop :=
  ∀ w ∈ vs, w.lo.eval J.val ≤ J.val w.atom ∧ ∀ h, w.hi = some h → J.val w.atom < h.eval J.val

end Binders

variable {E : Env σ} {v : SValuation} {entry now : Store} {hist : σ.History}

/-- What holds at each tuple of binders holds in the frame of a tuple within
the ranges their translation has. -/
theorem Base.fact_binders (B : Base E v entry now hist) {J : Interp} {P : RelFrame σ.toRelSetting → Prop} : ∀ (bs : List Binder) (n : Nat)
    (C C' : Ctx) (vs : List Der.BVar) (g : RelFrame σ.toRelSetting), bindersTr E C false n bs = .ok (vs, C') →
    Under E (frameOf σ E.st (evalAll σ v E.st) entry now hist) v (evalAll σ v E.st) C g J → ReadMapProof.eachTuple σ.toRelSetting P g bs → InRanges J vs →
    ∃ g', Under E (frameOf σ E.st (evalAll σ v E.st) entry now hist) v (evalAll σ v E.st) C' g' J ∧ P g'
  | [], n, C, C', vs, g, h, U, hc, _ => by
    unfold bindersTr at h
    cases h
    exact ⟨g, U, hc⟩
  | b :: bs, n, C, C', vs, g, h, U, hc, hr => by
    obtain ⟨lo, hi, l, u, vs', hlo, hhi, hl, hu, _, hrec, rfl⟩ := binders_cons h
    obtain ⟨z0, z1, h0, h1, hc⟩ := hc
    have R := (reading_of B U).toReading
    have e0 := num_int R (termTr_den B.laws R _ lo hlo) hl h0
    have e1 := num_int R (termTr_den B.laws R _ hi hhi) hu h1
    obtain ⟨h2, h3⟩ := hr _ List.mem_cons_self
    have h3 := h3 u rfl
    dsimp only at h2 h3
    rw [e0] at h2
    rw [e1] at h3
    exact B.fact_binders bs (n + 1) _ C' vs' _ hrec (U.bind b.var (localBase + n)) (hc _ h2 h3)
      fun w hw => hr w (List.mem_cons_of_mem _ hw)

/-- A clause holds where at every tuple within its ranges its conclusions
do. Ranges read without `strict` are known to have values. -/
theorem Base.goal_binders (B : Base E v entry now hist) {I : Interp} {s : Schema} {strict : Bool} {P : RelFrame σ.toRelSetting → Prop}
    (hnd : (s.vars.map (·.atom) ++ s.reads.map (·.atom)).Nodup) : ∀ (bs : List Binder) (n : Nat) (C C' : Ctx)
    (vs pre : List Der.BVar) (ys : List Int) (g : RelFrame σ.toRelSetting), bindersTr E C strict n bs = .ok (vs, C') →
    s.vars = pre ++ vs → pre.length = n → ys.length = n → C.needs = true →
    (strict = false → ReadMapProof.eachTuple σ.toRelSetting (fun _ => True) g bs) →
    (∀ xs, xs.length = s.vars.length → xs.take n = ys → Under E (frameOf σ E.st (evalAll σ v E.st) entry now hist) v (evalAll σ v E.st) C g (s.atTuple I xs)) →
    (∀ xs g', xs.length = s.vars.length → xs.take n = ys → Under E (frameOf σ E.st (evalAll σ v E.st) entry now hist) v (evalAll σ v E.st) C' g' (s.atTuple I xs) →
      InRanges (s.atTuple I xs) vs → P g') →
    ReadMapProof.eachTuple σ.toRelSetting P g bs
  | [], n, C, C', vs, pre, ys, g, h, hs, hp, hy, _, _, U, K => by
    unfold bindersTr at h
    cases h
    rw [List.append_nil] at hs
    have h1 : ys.length = s.vars.length := by rw [hs, hp, hy]
    have h2 : ys.take n = ys := List.take_of_length_le (Nat.le_of_eq hy)
    exact K ys g h1 h2 (U ys h1 h2) fun w hw => by cases hw
  | b :: bs, n, C, C', vs, pre, ys, g, h, hs, hp, hy, hn, ends, U, K => by
    obtain ⟨lo, hi, l, u, vs', hlo, hhi, hl, hu, hgoal, hrec, rfl⟩ := binders_cons h
    have hlen : s.vars.length = n + (vs'.length + 1) := by rw [hs, List.length_append, hp, List.length_cons]
    -- the ends' values, at any tuple that goes on from the numbers taken
    have hx0 : (ys ++ List.replicate (vs'.length + 1) 0).length = s.vars.length := by
      rw [List.length_append, List.length_replicate, hy, hlen]
    have U0 := U (ys ++ List.replicate (vs'.length + 1) 0) hx0 (List.take_left' hy)
    have R0 := (reading_of B U0).toReading
    have hends : ∃ z0 z1, evalInt σ.toRelSetting g b.lo = some z0 ∧ evalInt σ.toRelSetting g b.hi = some z1 ∧
        (strict = false → ∀ z, z0 ≤ z → z < z1 →
          ReadMapProof.eachTuple σ.toRelSetting (fun _ => True) (g.bind b.var z) bs) := by
      cases hst : strict with
      | false =>
        obtain ⟨z0, z1, h0, h1, h2⟩ := ends hst
        exact ⟨z0, z1, h0, h1, fun _ => h2⟩
      | true =>
        obtain ⟨s0, s1, n0, n1⟩ := hgoal hst
        obtain ⟨z0, h0⟩ := ((termTr_den B.laws R0 _ lo hlo).num R0 hl).need hn (Res.ints_of_sure s0) [] n0
          (fun d hd => by cases hd)
        obtain ⟨z1, h1⟩ := ((termTr_den B.laws R0 _ hi hhi).num R0 hu).need hn (Res.ints_of_sure s1) [] n1
          (fun d hd => by cases hd)
        exact ⟨z0, z1, by unfold evalInt; rw [h0]; rfl, by unfold evalInt; rw [h1]; rfl, fun h => by cases h⟩
    obtain ⟨z0, z1, h0', h1', hnext⟩ := hends
    refine ⟨z0, z1, h0', h1', fun z hz0 hz1 => ?_⟩
    have hvn : s.vars[n]? = some { atom := localBase + n, lo := l, hi := some u } := by
      rw [hs, List.getElem?_append_right (Nat.le_of_eq hp), hp, Nat.sub_self]
      rfl
    have split : ∀ xs : List Int, xs.take (n + 1) = ys ++ [z] → xs.take n = ys ∧ xs[n]? = some z := by
      intro xs hxs
      constructor
      · have h2 := congrArg (List.take n) hxs
        rw [List.take_take, Nat.min_eq_left (Nat.le_succ n), List.take_left' hy] at h2
        exact h2
      · have h2 : (xs.take (n + 1))[n]? = (ys ++ [z])[n]? := by rw [hxs]
        rw [List.getElem?_take_of_lt (Nat.lt_succ_self n), List.getElem?_append_right (Nat.le_of_eq hy), hy,
          Nat.sub_self] at h2
        exact h2
    refine B.goal_binders (I := I) hnd bs (n + 1) _ C' vs' (pre ++ [{ atom := localBase + n, lo := l, hi := some u }])
      (ys ++ [z]) _ hrec (by rw [hs, List.append_assoc]; rfl) (by rw [List.length_append, hp]; rfl)
      (by rw [List.length_append, hy]; rfl) hn (fun hs => hnext hs z hz0 hz1) (fun xs hx ht => ?_) fun xs g' hx ht U' hr => ?_
    · obtain ⟨h2, h3⟩ := split xs ht
      have h4 := (U xs hx h2).bind b.var (localBase + n)
      rw [show (s.atTuple I xs).val (localBase + n) = z from atTuple_at hnd hvn h3] at h4
      exact h4
    · obtain ⟨h2, h3⟩ := split xs ht
      have hz : (s.atTuple I xs).val (localBase + n) = z := atTuple_at hnd hvn h3
      have R := (reading_of B (U xs hx h2)).toReading
      refine K xs g' hx h2 U' fun w hw => ?_
      rcases List.mem_cons.1 hw with rfl | hw
      · have e0 := num_int R (termTr_den B.laws R _ lo hlo) hl h0'
        have e1 := num_int R (termTr_den B.laws R _ hi hhi) hu h1'
        dsimp only
        rw [hz, e0]
        refine ⟨hz0, fun h hh => ?_⟩
        cases hh
        rw [e1]
        exact hz1
      · exact hr w hw

/-! ## Clauses -/

theorem ownReads_ok {tr : List Der.Read → Tr σ Schema} {k : Nat} {s : Schema} : ∀ (n : Nat)
    (locals : List Der.Read), (∀ r ∈ locals, localBase ≤ r.atom) → ownReads tr k n locals = .ok s →
    ∃ ls, (∀ r ∈ ls, localBase ≤ r.atom) ∧ tr ls = .ok s
  | 0, _, _, h => by
    unfold ownReads at h
    cases h
  | n + 1, locals, hb, h => by
    unfold ownReads at h
    split at h
    · refine ownReads_ok n _ (fun r hr => ?_) h
      rcases List.mem_append.1 hr with hr | hr
      · exact hb r hr
      · rw [List.mem_singleton.1 hr]
        show localBase ≤ localBase + k + locals.length
        omega
    · exact ⟨locals, hb, h⟩

/-- What `partConcls` states of the parts it reads holds. -/
theorem partConcls_hold (laws : StateLaws σ) {C : Ctx} {g : RelFrame σ.toRelSetting} {J : Interp}
    (R : Reading E { C with needs := true } g J) {parts : List Term} {more : List (Lit × List Lit)}
    (h : partConcls E C false parts = .ok more) : ∀ cl ∈ more, cl.1.holds J := by
  obtain ⟨rs, hrs, rfl⟩ := map_ok (show (skipAll (termTr E { C with needs := true }) parts).map (fun rs =>
    ((rs.flatMap (·.facts)).filter saysPresent).map (·, [])) = .ok more from h)
  intro cl hcl
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hcl
  obtain ⟨r, hr, hl⟩ := List.mem_flatMap.1 (List.mem_filter.1 hl).1
  obtain ⟨t, _, ht⟩ := skipAll_mem hrs r hr
  exact (termTr_den laws R t r ht).2 l hl

/-- Guards whose literals hold, and what those need, are true. -/
theorem guards_true (laws : StateLaws σ) {C : Ctx} {g : RelFrame σ.toRelSetting} {J : Interp}
    (R : RelReading E { C with needs := true } g J) {guards : List Rel} {gs : List RelRes} {ds : List (List Lit)}
    (hgs : guards.mapM (relTr E { C with needs := true }) = .ok gs)
    (hds : gs.mapM (needOf (σ := σ)) = .ok ds) (hlits : ∀ y ∈ gs, y.lit.holds J)
    (hneed : ∀ l ∈ ds.flatten, l.holds J) : ∀ g0 ∈ guards, evalRel σ.toRelSetting g g0 = some true := by
  intro g0 hg0
  obtain ⟨y, hy, hy'⟩ := tr_mapM_of hgs hg0
  obtain ⟨d, hd, hd'⟩ := tr_mapM_of hds hy
  have hyn : y.need = some d := by
    unfold needOf at hd'
    split at hd'
    · next hq =>
      cases hd'
      exact hq
    · cases hd'
  have D := relTr_den laws R g0 y hy'
  have hmet : ∀ l ∈ d, l.holds J := fun l hl => hneed l (List.mem_flatten.2 ⟨d, hd, hl⟩)
  obtain ⟨b, hb⟩ := D.need rfl d hyn hmet
  have h1 := (D.truth (.inr ⟨d, hyn, hmet⟩) b hb).1.1 (hlits y hy)
  rw [hb, h1]

theorem guards_valued {g : RelFrame σ.toRelSetting} {guards : List Rel}
    (h : ∀ g0 ∈ guards, evalRel σ.toRelSetting g g0 = some true) : Valued g (guards.flatMap Rel.reads) := by
  intro t ht
  obtain ⟨g0, hg0, ht⟩ := List.mem_flatMap.1 ht
  exact rel_valued g0 true (h g0 hg0) t ht

/-- A conclusion over a row's result that is true where its reads are defined
holds where the row's operands have values. -/
theorem rowConcl_hold (laws : StateLaws σ) {C : Ctx} {g : RelFrame σ.toRelSetting} {J : Interp}
    (R : RelReading E C g J) {q : String} {tys : List String} {args : Terms} {neg : Bool} {vn : String} {x : RowTruth}
    (hx : rowIsV E C q tys args neg vn = .ok x) (hseen : ∀ l ∈ x.seen, l.holds J)
    (h : Valued g (Rel.isV (.row q tys args) neg vn).reads →
      evalRel σ.toRelSetting g (.isV (.row q tys args) neg vn) = some true) :
    (Der.bandAll [x.lit, x.present]).holds J := by
  have hvals : ∃ vs, evalVals σ.toRelSetting g args = some vs := by
    unfold rowIsV at hx
    obtain ⟨y, hy, hx⟩ := bind_ok hx
    obtain ⟨_, _, hx⟩ := bind_ok hx
    split at hx
    · obtain ⟨_, _, hx⟩ := bind_ok hx
      obtain ⟨_, _, hx⟩ := bind_ok hx
      cases pure_ok hx
      exact ⟨_, rowOperands_den laws R args y hy hseen⟩
    · cases hx
  obtain ⟨vs, hvs⟩ := hvals
  obtain ⟨h1, h2⟩ := (rowIsV_den laws R hx hseen).1 true (h (RelSubst.readsDef_vals g args vs hvs))
  refine holds_and.2 fun l hl => ?_
  rcases List.mem_cons.1 hl with rfl | hl
  · exact h1.2 rfl
  · rw [List.mem_singleton.1 hl]
    exact h2

/-- A fact's conclusion is over a row's result or over what its terms read. -/
theorem conclTr_cases {C : Ctx} {guards : List Lit} (r : Rel) :
    (∃ q tys args neg vn, r = .isV (.row q tys args) neg vn ∧ conclTr E C false guards r =
      (rowIsV E { C with needs := true } q tys args neg vn).map fun x =>
        (Der.bandAll [x.lit, x.present], guards ++ x.seen)) ∨
    conclTr E C false guards r = readConcl E C false guards r := by
  cases r with
  | isV t neg vn =>
    cases t with
    | row q tys args => exact .inl ⟨q, tys, args, neg, vn, rfl, rfl⟩
    | _ => exact .inr rfl
  | _ => exact .inr rfl

/-- A range fact's schema holds where the fact does. -/
theorem Base.schema_holds (B : Base E v entry now hist) {I : Interp} (hI : Below E (frameOf σ E.st (evalAll σ v E.st) entry now hist) v (evalAll σ v E.st) I) {fact : Fact}
    (hf : v.holds fact.cond = true → fact.Selected (frameOf σ E.st (evalAll σ v E.st) entry now hist) → Holds σ.toRelSetting (frameOf σ E.st (evalAll σ v E.st) entry now hist) fact.stated) {s : Schema}
    {defs : List (Nat × Der.VerDef)} (h : schemaTr E fact defs = .ok s) (hnd : (s.vars.map (·.atom) ++ s.reads.map (·.atom)).Nodup) : s.holds I := by
  unfold schemaTr at h
  split at h
  · next c hs =>
      obtain ⟨cond, hcond, h⟩ := bind_ok h
      obtain ⟨route, hroute, h⟩ := bind_ok h
      obtain ⟨s', hcl, h⟩ := bind_ok h
      split at h
      · next hord =>
        cases pure_ok h
        obtain ⟨ls, hbase, hcl⟩ := ownReads_ok 64 [] (fun r hr => by cases hr) hcl
        unfold clauseWith at hcl
        obtain ⟨q, hb, hcl⟩ := bind_ok hcl
        obtain ⟨vars, C'⟩ := q
        obtain ⟨gs, hgs, hcl⟩ := bind_ok hcl
        obtain ⟨ds, hds, hcl⟩ := bind_ok hcl
        obtain ⟨made, hmade, hcl⟩ := bind_ok hcl
        cases (show (Except.ok [] : Tr σ (List (List Lit))) = .ok made from hmade)
        obtain ⟨concls, hconcl, hcl⟩ := bind_ok hcl
        obtain ⟨more, hmore, hcl⟩ := bind_ok hcl
        cases pure_ok hcl
        have hvars := binders_atoms hb
        intro hgiven xs _ hrange hguards cl hcl hcs
        have hJ := below_tuple (s := { vars, guards := route.toList ++ (gs.map (·.lit) ++ []), concls := concls ++ more, reads := ls, cond })
          (xs := xs) hI hvars hbase
        have hv : v.holds fact.cond = true := (B.cond_iff hI hcond).1 hgiven
        have ht := hf hv (B.selected hJ hv hroute fun p hp =>
          hguards p (List.mem_append_left _ hp))
        rw [hs] at ht
        obtain ⟨g', U', hconc⟩ := B.fact_binders c.binders 0 _ C' vars (frameOf σ E.st (evalAll σ v E.st) entry now hist) hb
          { hJ with
            cond := hv
            frame := rfl
            bound := fun _ => rfl
            locals := atTuple_read hbase hnd hord
            read := fun x hx hx0 => by
              have hx' : x ∈ (match c.binders with
                  | b :: _ => evaluated b.lo ++ evaluated b.hi
                  | [] => []) := hx
              have hh : holdsFrom σ.toRelSetting c (frameOf σ E.st (evalAll σ v E.st) entry now hist) c.binders := ht
              cases hbs : c.binders with
              | nil => rw [hbs] at hx'; cases hx'
              | cons b bs =>
                rw [hbs] at hx' hh
                obtain ⟨z0, z1, h0, h1, _⟩ := hh
                obtain ⟨w0, h0⟩ := int_of_some h0
                obtain ⟨w1, h1⟩ := int_of_some h1
                exact (List.mem_append.1 hx').elim (fun h => val_has _ w0 h0 x h hx0 rfl)
                  (fun h => val_has _ w1 h1 x h hx0 rfl) } ((ReadMapProof.holdsFrom_each c.binders _).1 ht) hrange
        have R := reading_of B (U'.asks true)
        have hgs' : c.guards.mapM (relTr E { C' with needs := true }) = .ok gs := hgs
        have hds' : gs.mapM needOf = .ok ds := hds
        rcases List.mem_append.1 (show cl ∈ concls ++ more from hcl) with hcl | hcl
        case inr =>
          exact partConcls_hold B.laws R.toReading hmore cl hcl
        obtain ⟨r, hr, hc1⟩ := skipAll_mem (show skipAll (conclTr E C' false ds.flatten) c.concl = .ok concls
          from hconcl) cl hcl
        have hlits : ∀ y ∈ gs, y.lit.holds _ := fun y hy => hguards y.lit
          (List.mem_append_right _ (List.mem_append_left _ (List.mem_map_of_mem hy)))
        rcases conclTr_cases (E := E) (C := C') (guards := ds.flatten) r with ⟨q, tys, args, neg, vn, rfl, hc⟩ | hc
        · rw [hc] at hc1
          obtain ⟨x, hx, rfl⟩ := map_ok hc1
          have hgv := guards_true B.laws R hgs' hds' hlits fun l hl => hcs l (List.mem_append_left _ hl)
          exact rowConcl_hold B.laws R hx (fun l hl => hcs l (List.mem_append_right _ hl)) fun hrd =>
            hconc _ hr (fun t ht => (List.mem_append.1 ht).elim (guards_valued hgv t) (hrd t)) hgv
        rw [hc] at hc1
        unfold readConcl at hc1
        obtain ⟨x, hx, hc1⟩ := bind_ok hc1
        split at hc1
        · next ds1 hn =>
          have hcl' : cl = (x.lit, ds.flatten ++ ds1) := (pure_ok hc1).symm
          subst hcl'
          have D := relTr_den B.laws R r x hx
          have hmet : ∀ l ∈ ds1, l.holds _ := fun l hl => hcs l (List.mem_append_right _ hl)
          obtain ⟨b, hb⟩ := D.need rfl ds1 hn hmet
          have hgv := guards_true B.laws R hgs' hds' hlits fun l hl => hcs l (List.mem_append_left _ hl)
          have ht := hconc r hr (fun t ht => (List.mem_append.1 ht).elim (guards_valued hgv t) (rel_valued r b hb t)) hgv
          exact ((D.truth (.inr ⟨ds1, hn, hmet⟩) true ht).1).2 rfl
        · cases hc1
      · cases h
  · cases h

theorem indexIn_lt {x : String} : ∀ {l : List String} {n : Nat}, indexIn x l = some n → n < l.length
  | [], n, h => by simp [indexIn] at h
  | y :: ys, n, h => by
    unfold indexIn at h
    split at h
    · cases h
      exact Nat.succ_pos _
    · obtain ⟨m, hm, rfl⟩ := Option.map_eq_some_iff.1 h
      exact Nat.succ_lt_succ (indexIn_lt hm)

theorem bor_true {τ : RelSetting} {g : RelFrame τ} {a b : Rel} (h : evalRel τ g (.truth2 .bor a b) = some true) :
    evalRel τ g a = some true ∨ evalRel τ g b = some true := by
  cases hp : evalRel τ g a with
  | none => simp [evalRel, hp] at h
  | some p =>
    cases hq : evalRel τ g b with
    | none => simp [evalRel, hp, hq] at h
    | some q => simpa [evalRel, hp, hq] using h

/-- The term of a relation that says it holds one of some variants holds one. -/
theorem variantOf_true {τ : RelSetting} {g : RelFrame τ} {t : Term} (r : Rel) :
    variantOf r = some t → evalRel τ g r = some true → ∃ vn, evalRel τ g (.isV t false vn) = some true := by
  induction r with
  | isV u neg vn =>
    intro h he
    cases neg with
    | false =>
      simp only [variantOf, Option.some.injEq] at h
      exact ⟨vn, h ▸ he⟩
    | true => simp [variantOf] at h
  | truth2 k a b iha _ =>
    intro h he
    cases k with
    | bor =>
      cases b with
      | isV u neg vn =>
        cases neg with
        | false =>
          simp only [variantOf] at h
          split at h
          · next hb =>
            obtain ⟨t', ht, hbeq⟩ := opt_any hb
            have hsame := rel_term_beq_eq _ _ hbeq
            subst hsame
            cases h
            rcases bor_true he with he | he
            · exact iha ht he
            · exact ⟨vn, he⟩
          · cases h
        | true => simp [variantOf] at h
      | _ => simp [variantOf] at h
    | _ => simp [variantOf] at h
  | _ =>
    intro h
    simp [variantOf] at h

/-- A term that holds a variant has a value whose tag lies in the bounds of its
type's variants. -/
theorem tagBounds_hold (laws : StateLaws σ) {C : Ctx} {g : RelFrame σ.toRelSetting} {J : Interp}
    (R : RelReading E C g J) {t : Term} {vn : String} {bs : List Lit} (h : tagBounds E C t = .ok bs)
    (he : evalRel σ.toRelSetting g (.isV t false vn) = some true) :
    (∀ l ∈ bs, l.holds J) ∧ ∃ u, evalVal σ.toRelSetting g t = some u ∧ MadeAs.tag.Of g t u := by
  unfold tagBounds at h
  obtain ⟨y, hy, h⟩ := bind_ok h
  have D := termTr_den laws R.toReading t y hy
  split at h
  · next v p ty hs =>
    have hk : t.isRow = false := by
      cases t with
      | row q tys args =>
        unfold termTr at hy
        obtain ⟨_, _, hy⟩ := bind_ok hy
        obtain ⟨_, _, hy⟩ := bind_ok hy
        cases pure_ok hy
        cases hs
      | _ => rfl
    have A := D.part hs
    split at h
    · next v0 vs hvs =>
      obtain ⟨a, ha, h⟩ := bind_ok h
      cases pure_ok h
      rw [RelSubst.evalRel_isV _ t false vn hk] at he
      cases h1 : readAt σ.toRelSetting g false t with
      | none => simp [h1] at he
      | some r =>
        obtain ⟨c, ty0, e⟩ := r
        obtain ⟨_, rfl, h2⟩ := A.read c ty0 e h1
        simp only [h1, Option.bind_some, RelSubst.isVOf, hvs] at he
        cases h3 : c.value? with
        | none => simp [h3] at he
        | some w =>
          cases hn : indexIn vn (v0 :: vs) with
          | none => simp [h3, hn] at he
          | some n =>
            cases h4 : w.tag? with
            | none => simp [h3, hn, h4] at he
            | some tag =>
              have htn : tag = n := by simpa [h3, hn, h4] using he
              have h5 := R.toReading.tag ha (h2 w h3).1
              rw [h4] at h5
              have h5' : J.val a = (tag : Int) := h5
              have hlt : n < vs.length + 1 := indexIn_lt hn
              refine ⟨fun l hl => ?_, Val.ofOwned w, by rw [A.val, h1]; exact valueOf_of h3,
                fun h => (by cases h), fun _ c1 ty1 e1 w1 j1 j2 => ?_⟩
              · rcases List.mem_cons.1 hl with rfl | hl
                · simp only [Lit.holds, Der.Affine.sub_def, Der.Affine.eval_sub, Der.Affine.eval_var,
                    Der.Affine.eval_ofConst, h5']
                  omega
                · rw [List.mem_singleton.1 hl]
                  simp only [Lit.holds, Der.Affine.sub_def, Der.Affine.eval_sub, Der.Affine.eval_var,
                    Der.Affine.eval_ofConst, h5']
                  omega
              · rw [h1] at j1
                cases j1
                rw [h3] at j2
                cases j2
                rw [h4]
                rfl
    · cases h
  · cases h

theorem heldLits_hold (laws : StateLaws σ) {C : Ctx} {g : RelFrame σ.toRelSetting} {J : Interp}
    (R : RelReading E C g J) (hneeds : C.needs = false) {r : Rel} {ls : List Lit} (h : heldLits E C r = .ok ls)
    (hr : evalRel σ.toRelSetting g r = some true) : ∀ l ∈ ls, l.holds J := by
  unfold heldLits at h
  split at h
  · next op a b =>
    split at h
    case isFalse => cases h
    rename_i hop
    obtain ⟨x, hx, h⟩ := bind_ok h
    obtain ⟨la, hla, h⟩ := bind_ok h
    obtain ⟨lb, hlb, h⟩ := bind_ok h
    cases pure_ok h
    have ints : (∃ m, evalVal σ.toRelSetting g a = some (.int m)) ∧ ∃ n, evalVal σ.toRelSetting g b = some (.int n) := by
      cases ha : evalVal σ.toRelSetting g a with
      | none => simp [evalRel, ha] at hr
      | some u =>
        cases hb : evalVal σ.toRelSetting g b with
        | none => simp [evalRel, ha, hb] at hr
        | some w => cases op <;> cases u <;> cases w <;> simp_all [evalRel, ordered]
    obtain ⟨⟨m, hm⟩, n, hn⟩ := ints
    intro l hl
    rcases List.mem_cons.1 hl with rfl | hl
    · exact (((relTr_den laws R _ x hx).truth (.inl hneeds) true hr).1).2 rfl
    · rcases List.mem_append.1 hl with hl | hl
      · exact madeTr_holds laws R.toReading.needed a .int la hla _ hm (MadeAs.of_int _ _) l hl
      · exact madeTr_holds laws R.toReading.needed b .int lb hlb _ hn (MadeAs.of_int _ _) l hl
  · next a b =>
    split at h
    · cases ha : evalVal σ.toRelSetting g a with
      | none => simp [evalRel, ha] at hr
      | some u => exact madeTr_holds laws R.toReading.needed a .value ls h _ ha (MadeAs.of_value _ _)
    · cases h
  · split at h
    · next t hv =>
      obtain ⟨bs, hbs, h⟩ := bind_ok h
      obtain ⟨lt, hlt, h⟩ := bind_ok h
      cases pure_ok h
      obtain ⟨vn, he⟩ := variantOf_true _ hv hr
      obtain ⟨hb, u, hu, hof⟩ := tagBounds_hold laws R hbs he
      intro l hl
      rcases List.mem_append.1 hl with hl | hl
      · exact hb l hl
      · exact madeTr_holds laws R.toReading.needed t .tag lt hlt u hu hof l hl
    · cases h

theorem discharge_holds {J : Interp} {ls : List Lit} (hls : ∀ m ∈ ls, m.holds J) (l : Lit) (h : l.holds J) :
    (discharge ls l).holds J := by
  induction l with
  | bor a b _ ih =>
    have h' : a.holds J ∨ b.holds J := h
    unfold discharge
    split
    · next hc =>
      obtain ⟨m, hm, he⟩ := List.any_eq_true.1 hc
      rcases h' with h' | h'
      · rw [← of_decide_eq_true he] at h'
        exact absurd (hls m hm) ((Lit.holds_neg J m).1 h')
      · exact ih h'
    · exact h'.imp id ih
  | _ => first | exact h | simpa only [discharge] using h

theorem substGet_out {m : List (Der.Atom × Affine)} {a : Der.Atom} (h : ∀ p ∈ m, p.1 ≠ a) :
    Der.substGet m a = Affine.var a := by
  unfold Der.substGet
  rw [List.find?_eq_none.2 fun p hp => by simpa using h p hp]

theorem movesOf_atom {s : Schema} {p : Der.Atom × Affine} (h : p ∈ movesOf s) : ∃ w ∈ s.vars, w.atom = p.1 := by
  obtain ⟨w, hw, h⟩ := List.mem_filterMap.1 h
  obtain ⟨c, _, h⟩ := rel_map_some h
  exact ⟨w, hw, by rw [← h]⟩

/-- The values a clause's atoms have where its moved form's have those of
`J`. -/
def movedAt (m : List (Der.Atom × Affine)) (J : Interp) : Interp :=
  { J with val := fun a => (Der.substGet m a).eval J.val }

theorem movedRange_atom (m : List (Der.Atom × Affine)) (w : Der.BVar) : (movedRange m w).atom = w.atom := by
  unfold movedRange
  dsimp only
  split
  · split <;> rfl
  · rfl

/-- A variable in its moved range has a value before the move that is in its
range. -/
theorem movedRange_in {m : List (Der.Atom × Affine)} {w : Der.BVar} {J : Interp}
    (h1 : (movedRange m w).lo.eval J.val ≤ J.val (movedRange m w).atom)
    (h2 : ∀ h, (movedRange m w).hi = some h → J.val (movedRange m w).atom < h.eval J.val) :
    w.lo.eval (movedAt m J).val ≤ (movedAt m J).val w.atom ∧
      ∀ h, w.hi = some h → (movedAt m J).val w.atom < h.eval (movedAt m J).val := by
  have hb : ∀ e : Affine, (e.bind (Der.substGet m)).eval J.val = e.eval (movedAt m J).val := fun e => by
    rw [Der.Affine.eval_bind]
    rfl
  obtain ⟨atom, lo, hi⟩ := w
  have hs : (Der.substGet m atom).eval J.val = (movedAt m J).val atom := rfl
  rw [movedRange_atom] at h1 h2
  unfold movedRange at h1 h2
  dsimp only at h1 h2 ⊢
  cases hi with
  | none =>
    dsimp only at h1
    simp only [Der.Affine.add_def, Der.Affine.sub_def, Der.Affine.eval_add, Der.Affine.eval_sub,
      Der.Affine.eval_var, hb, hs] at h1
    exact ⟨by omega, fun h hh => by cases hh⟩
  | some h =>
    dsimp only at h1 h2
    cases hc : (Affine.var atom + Der.substGet m atom).atoms.contains atom with
    | true =>
      simp only [hc, ↓reduceIte] at h1 h2
      have h3 := h2 _ rfl
      simp only [Der.Affine.add_def, Der.Affine.sub_def, Der.Affine.eval_add, Der.Affine.eval_sub,
        Der.Affine.eval_var, hb, hs] at h1 h3
      exact ⟨by omega, fun h' hh => by cases hh; omega⟩
    | false =>
      simp only [hc, Bool.false_eq_true, ↓reduceIte] at h1 h2
      have h3 := h2 _ rfl
      simp only [Der.Affine.add_def, Der.Affine.sub_def, Der.Affine.eval_add, Der.Affine.eval_sub,
        Der.Affine.eval_var, Der.Affine.eval_ofConst, hb, hs] at h1 h3
      exact ⟨by omega, fun h' hh => by cases hh; omega⟩

/-- The schema of a clause that holds with its reads defined holds. -/
theorem Base.held_holds (B : Base E v entry now hist) {I : Interp} (hI : Below E (frameOf σ E.st (evalAll σ v E.st) entry now hist) v (evalAll σ v E.st) I)
    {c : RangeClause} (hc : ReadMapProof.Owed σ.toRelSetting (frameOf σ E.st (evalAll σ v E.st) entry now hist) c)
    {s : Schema} (h : heldTr E (.range c) = .ok s) (hnd : (s.vars.map (·.atom) ++ s.reads.map (·.atom)).Nodup) :
    s.holds I := by
  unfold heldTr at h
  obtain ⟨s', hcl, h⟩ := bind_ok h
  dsimp only at h
  split at h
  · next hord =>
    cases pure_ok h
    obtain ⟨ls, hbase, hcl⟩ := ownReads_ok 64 [] (fun r hr => by cases hr) hcl
    unfold heldWith at hcl
    obtain ⟨q, hb, hcl⟩ := bind_ok hcl
    obtain ⟨vars, C'⟩ := q
    obtain ⟨gs, hgs, hcl⟩ := bind_ok hcl
    obtain ⟨ds, hds, hcl⟩ := bind_ok hcl
    obtain ⟨ks, hks, hcl⟩ := bind_ok hcl
    cases pure_ok hcl
    have hvars := binders_atoms hb
    intro _ xs _ hrange' hguards' cl hcl hcs'
    generalize hs0 : ({ vars, guards := gs.map (·.lit), concls := ks.flatten.map fun l => (discharge ks.flatten l, ds.flatten), reads := ls } : Schema) = s0
      at hord hnd hrange' hguards' hcl hcs' ⊢
    have hv0 : s0.vars = vars := by rw [← hs0]
    have hr0 : s0.reads = ls := by rw [← hs0]
    generalize hm : movesOf s0 = m at hord hnd hrange' hguards' hcl hcs' ⊢
    -- a moved atom is a bound variable, so neither a value's nor a read's
    have hvm : ∀ p ∈ m, ∃ w ∈ vars, w.atom = p.1 := fun p hp => by
      rw [← hm] at hp
      rw [← hv0]
      exact movesOf_atom hp
    have hnd0 : (vars.map (·.atom) ++ ls.map (·.atom)).Nodup := by
      have h1 : (movedBy m s0).vars.map (·.atom) = vars.map (·.atom) := by
        rw [← hv0]
        show (s0.vars.map (movedRange m)).map _ = _
        rw [List.map_map]
        exact List.map_congr_left fun w _ => movedRange_atom m w
      have h2 : (movedBy m s0).reads.map (·.atom) = ls.map (·.atom) := by
        rw [← hr0]
        show (s0.reads.map _).map _ = _
        rw [List.map_map]
        rfl
      rwa [h1, h2] at hnd
    have hlow : ∀ a, a < localBase → Der.substGet m a = Affine.var a := fun a ha =>
      substGet_out fun p hp he => by
        obtain ⟨w, hw, hwp⟩ := hvm p hp
        have h1 := hvars w hw
        rw [hwp, he] at h1
        exact absurd h1 (Nat.not_le.2 ha)
    have hread : ∀ r ∈ ls, Der.substGet m r.atom = Affine.var r.atom := fun r hr =>
      substGet_out fun p hp he => by
        obtain ⟨w, hw, hwp⟩ := hvm p hp
        exact (List.nodup_append.1 hnd0).2.2 w.atom (List.mem_map_of_mem hw) r.atom (List.mem_map_of_mem hr)
          (hwp.trans he)
    have hJ' : Below E (frameOf σ E.st (evalAll σ v E.st) entry now hist) v (evalAll σ v E.st)
        ((movedBy m s0).atTuple I xs) := by
      refine below_tuple hI (fun w hw => ?_) fun r hr => ?_
      · obtain ⟨w0, hw0, rfl⟩ := List.mem_map.1 (show w ∈ s0.vars.map _ from hw)
        rw [movedRange_atom]
        exact hvars w0 (hv0 ▸ hw0)
      · obtain ⟨r0, hr0', rfl⟩ := List.mem_map.1 (show r ∈ s0.reads.map _ from hr)
        exact hbase r0 (hr0 ▸ hr0')
    have hlocal := atTuple_read (s := movedBy m s0) (I := I) (xs := xs) (fun r hr => by
      obtain ⟨r0, hr0', rfl⟩ := List.mem_map.1 (show r ∈ s0.reads.map _ from hr)
      exact hbase r0 (hr0 ▸ hr0')) hnd hord
    generalize (movedBy m s0).atTuple I xs = J' at hrange' hguards' hcs' hJ' hlocal ⊢
    have hJ : Below E (frameOf σ E.st (evalAll σ v E.st) entry now hist) v (evalAll σ v E.st) (movedAt m J') :=
      ⟨hJ'.mem, hJ'.dom, fun a ha => by
        show (Der.substGet m a).eval J'.val = _
        rw [hlow a ha, Der.Affine.eval_var]
        exact hJ'.val a ha⟩
    have hrange : InRanges (movedAt m J') vars := by
      intro w hw
      obtain ⟨h1, h2⟩ := hrange' _ (List.mem_map_of_mem (hv0.symm ▸ hw : w ∈ s0.vars))
      exact movedRange_in h1 h2
    have hguards : ∀ g ∈ gs.map (·.lit), g.holds (movedAt m J') := fun g hg =>
      (Der.Lit.holds_subst m J' g).1 (hguards' _ (List.mem_map_of_mem (show g ∈ s0.guards by rw [← hs0]; exact hg)))
    obtain ⟨cl0, hcl0, rfl⟩ := List.mem_map.1 (show cl ∈ s0.concls.map _ from hcl)
    have hcs : ∀ d ∈ cl0.2, d.holds (movedAt m J') := fun d hd =>
      (Der.Lit.holds_subst m J' d).1 (hcs' _ (List.mem_map_of_mem hd))
    refine (Der.Lit.holds_subst m J' cl0.1).2 (show cl0.1.holds (movedAt m J') from ?_)
    obtain ⟨g', U', hconc⟩ := B.fact_binders c.binders 0 _ C' vars (frameOf σ E.st (evalAll σ v E.st) entry now hist) hb
      { hJ with
        cond := rfl
        frame := rfl
        bound := fun _ => rfl
        locals := fun r hr => by
          have h1 := hlocal _ (List.mem_map_of_mem (hr0.symm ▸ hr : r ∈ s0.reads))
          dsimp only at h1
          rw [Der.Elaborate.path_subst_val] at h1
          show (Der.substGet m r.atom).eval J'.val = _
          rw [hread r hr, Der.Affine.eval_var]
          exact h1
        read := fun _ h _ => by cases h } hc hrange
    have R := reading_of B (U'.asks true)
    have hgs' : c.guards.mapM (relTr E { C' with needs := true }) = .ok gs := hgs
    have hds' : gs.mapM needOf = .ok ds := hds
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1
      (show cl0 ∈ ks.flatten.map (fun l => (discharge ks.flatten l, ds.flatten)) by rw [← hs0] at hcl0; exact hcl0)
    have hgv : ∀ g0 ∈ c.guards, evalRel σ.toRelSetting g' g0 = some true := by
      intro g0 hg0
      obtain ⟨y, hy, hy'⟩ := tr_mapM_of hgs' hg0
      obtain ⟨d, hd, hd'⟩ := tr_mapM_of hds' hy
      have hyn : y.need = some d := by
        unfold needOf at hd'
        split at hd'
        · next hq =>
          cases hd'
          exact hq
        · cases hd'
      have D := relTr_den B.laws R g0 y hy'
      have hmet : ∀ l ∈ d, l.holds _ := fun l hl => hcs l (List.mem_flatten.2 ⟨d, hd, hl⟩)
      obtain ⟨b, hb⟩ := D.need rfl d hyn hmet
      have h1 := (D.truth (.inr ⟨d, hyn, hmet⟩) b hb).1.1 (hguards y.lit (List.mem_map_of_mem hy))
      rw [hb, h1]
    have hall : ∀ m' ∈ ks.flatten, m'.holds (movedAt m J') := by
      intro m' hm'
      obtain ⟨k, hk, hm'⟩ := List.mem_flatten.1 hm'
      obtain ⟨r, hr, hk'⟩ := skipAll_mem hks k hk
      exact heldLits_hold B.laws (reading_of B (U'.asks false)) rfl hk' (hconc r hr hgv) m' hm'
    exact discharge_holds hall l (hall l hl)
  · cases h

/-- A range clause's conclusions hold at each tuple its guards do, their reads
defined, where its schema as a goal holds and each range `shown` is known to have
a value. -/
theorem Base.clause_holds (B : Base E v entry now hist) {I : Interp} (hI : Below E (frameOf σ E.st (evalAll σ v E.st) entry now hist) v (evalAll σ v E.st) I) {c : RangeClause}
    {s : Schema} {shown : Bool} (h : clauseTr E [] true shown [] c = .ok s)
    (hends : shown = true → ReadMapProof.eachTuple σ.toRelSetting (fun _ => True)
      (frameOf σ E.st (evalAll σ v E.st) entry now hist) c.binders) (hord : readsOrdered s = true)
    (hnd : (s.vars.map (·.atom) ++ s.reads.map (·.atom)).Nodup) (hs : s.holds I) :
    ReadMapProof.Owed σ.toRelSetting (frameOf σ E.st (evalAll σ v E.st) entry now hist) c := by
  obtain ⟨ls, hbase, hcl⟩ := ownReads_ok 64 [] (fun r hr => by cases hr) h
  unfold clauseWith at hcl
  obtain ⟨q, hb, hcl⟩ := bind_ok hcl
  obtain ⟨vars, C'⟩ := q
  obtain ⟨gs, hgs, hcl⟩ := bind_ok hcl
  obtain ⟨ds, _, hcl⟩ := bind_ok hcl
  obtain ⟨made, hmade, hcl⟩ := bind_ok hcl
  obtain ⟨hs0, hhs, hmade⟩ := bind_ok (show (skipAll (heldLits E { C' with needs := false }) c.guards >>= fun hs =>
    skipAll (fun g => (relTr E { C' with needs := true } g).map (·.facts)) c.guards >>= fun ps =>
      pure (hs ++ ps)) = .ok made from hmade)
  obtain ⟨ps0, hps, hmade⟩ := bind_ok hmade
  cases pure_ok hmade
  obtain ⟨concls, hconcl, hcl⟩ := bind_ok hcl
  obtain ⟨more, hmore, hcl⟩ := bind_ok hcl
  cases (show (Except.ok [] : Tr σ (List (Lit × List Lit))) = .ok more from hmore)
  cases pure_ok hcl
  have hvars := binders_atoms hb
  refine B.goal_binders (I := I) hnd c.binders 0 _ C' vars [] [] (frameOf σ E.st (evalAll σ v E.st) entry now hist) hb rfl rfl rfl rfl
    (fun hs => hends (by cases shown <;> first | rfl | cases hs)) (fun xs _ _ => ?_)
    fun xs g' hlen _ U' hr r hrc hg => ?_
  · exact { below_tuple (xs := xs) hI hvars hbase with
      cond := rfl
      frame := rfl
      bound := fun _ => rfl
      locals := atTuple_read hbase hnd hord
      read := fun _ h _ => by cases h }
  · have R0 := reading_of B (U'.asks false)
    have R := reading_of B (U'.asks true)
    have hgs' : c.guards.mapM (relTr E { C' with needs := false }) = .ok gs := hgs
    obtain ⟨cl, hcl, hc1⟩ := tr_mapM_of (show c.concl.mapM (conclTr E C' true ds.flatten) = .ok concls
      from hconcl) hrc
    have hc1 : readConcl E C' true ds.flatten r = .ok cl := hc1
    unfold readConcl at hc1
    obtain ⟨x, hx, hc1⟩ := bind_ok hc1
    split at hc1
    · next ds1 hn =>
      have hcl' : cl = (Der.bandAll (ds1 ++ [x.lit]), x.facts) := (pure_ok hc1).symm
      subst hcl'
      have D := relTr_den B.laws R r x hx
      have h1 := hs (fun _ hd => by cases hd) xs hlen hr (fun l hl => by
        have hl' : l ∈ gs.map (·.lit) ++ (hs0 ++ ps0).flatten := hl
        rcases List.mem_append.1 hl' with hl' | hl'
        · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hl'
          obtain ⟨g0, hg0, hy'⟩ := tr_mapM_mem hgs' hy
          exact ((relTr_den B.laws R0 g0 y hy').truth (.inl rfl) true (hg g0 hg0)).1.2 rfl
        · obtain ⟨k, hk, hl'⟩ := List.mem_flatten.1 hl'
          rcases List.mem_append.1 hk with hk | hk
          · obtain ⟨g0, hg0, hk'⟩ := skipAll_mem hhs k hk
            exact heldLits_hold B.laws R0 rfl hk' (hg g0 hg0) l hl'
          · obtain ⟨g0, _, hk'⟩ := skipAll_mem hps k hk
            obtain ⟨y, hy, rfl⟩ := map_ok hk'
            exact (relTr_den B.laws R g0 y hy).facts l hl') _ (List.mem_append_left _ hcl) D.facts
      have h2 := holds_and.1 h1
      have hmet : ∀ l ∈ ds1, l.holds _ := fun l hl => h2 l (List.mem_append_left _ hl)
      obtain ⟨b, hb⟩ := D.need rfl ds1 hn hmet
      have h3 := (D.truth (.inr ⟨ds1, hn, hmet⟩) b hb).1.1 (h2 x.lit (List.mem_append_right _ (List.mem_singleton.2 rfl)))
      rw [hb, h3]
    · cases hc1

end Kernel.ObligationProblem
