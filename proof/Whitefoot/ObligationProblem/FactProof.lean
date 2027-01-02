module

public import Whitefoot.ObligationProblem.ModelProof
public import Whitefoot.ObligationProblem.MeasureProof
public import Whitefoot.ObligationProblem.SameProof
public import Whitefoot.StateProof.Values
public import Whitefoot.StateProof.Header.Written

/-!
# The facts of a problem hold at an arrival

Each literal the translation makes of a state's facts, of its nodes'
definitions, of the types and of the measures holds under every
interpretation that reads the state's values, each under the literals of its
condition.
-/

@[expose] public section


namespace Kernel.ObligationProblem

open Der (Affine Lit Interp PathVal)
open StateProof

variable {σ : StateSetting}

theorem skipAll_mem {α β : Type} {f : α → Tr σ β} : ∀ {xs : List α} {ys : List β}, skipAll f xs = .ok ys →
    ∀ y ∈ ys, ∃ x ∈ xs, f x = .ok y
  | [], ys, h, y, hy => by
    cases h
    cases hy
  | x :: xs, ys, h, y, hy => by
    unfold skipAll at h
    obtain ⟨o, ho, h⟩ := bind_ok h
    obtain ⟨zs, hzs, h⟩ := bind_ok h
    cases pure_ok h
    rcases List.mem_append.1 hy with hy | hy
    · refine ⟨x, List.mem_cons_self, ?_⟩
      unfold skip at ho
      split at ho
      · next a ha =>
        cases ho
        have h1 : y = a := by simpa using hy
        rw [h1, ha]
      · cases ho
        cases hy
      · cases ho
    · obtain ⟨x', h1, h2⟩ := skipAll_mem hzs y hy
      exact ⟨x', List.mem_cons_of_mem _ h1, h2⟩

section Frame

variable {E : Env σ} {C : Ctx} {f : RelFrame σ.toRelSetting} {I : Interp}

theorem visit_spec {p : MeasureKey} {v : MeasureVisit σ} (h : visitMeasure E C p = .ok v) :
    (∀ r, v.result = some r → termTr E C (.measure p.1 p.2) = .ok r) ∧
    v.rels = measureRels σ (E.typeName C) p (v.result.any (·.typed)) := by
  unfold visitMeasure at h
  obtain ⟨r, hr, h⟩ := bind_ok h
  cases pure_ok h
  exact ⟨skip_ok hr, rfl⟩

theorem visit_holds (laws : StateLaws σ) (R : RelReading E C f I)
    {p : MeasureKey} {v : MeasureVisit σ} (h : visitMeasure E C p = .ok v) (hp : HasMeasure f p) :
    ∀ r ∈ v.rels, evalRel σ.toRelSetting f r = some true := by
  obtain ⟨tr, rels⟩ := visit_spec h
  rw [rels]
  apply measureRels_hold laws R.agree hp
  intro flag z hz
  cases eq : v.result with
  | none => rw [eq] at flag; cases flag
  | some r =>
    rw [eq] at flag
    have typed : r.typed = true := flag
    have active := (active_measure laws R (tr r eq) hz).1
    rw [typed] at active
    exact active

theorem closure_holds (laws : StateLaws σ) (R : RelReading E C f I) {r : Rel} {visits}
    (walk : allMeasures E C (measuresIn ([r].flatMap Rel.reads)) = .ok visits)
    (ht : evalRel σ.toRelSetting f r = some true) :
    ∀ q ∈ visits.flatMap (fun v => v.2.rels), evalRel σ.toRelSetting f q = some true := by
  intro q hq
  obtain ⟨item, mem, inside⟩ := List.mem_flatMap.mp hq
  have init : ∀ p ∈ measuresIn ([r].flatMap Rel.reads), HasMeasure f p := by
    apply measures_valued
    intro a ha
    rw [List.mem_singleton.mp ha]
    exact ⟨true, ht⟩
  unfold allMeasures at walk
  obtain ⟨visit, defined⟩ := closure_valued (visit := visitMeasure E C) (HasMeasure f)
    (fun p v h hp => measures_valued (rs := v.rels) (fun a ha => ⟨true, visit_holds laws R h hp a ha⟩))
    _ _ _ _ walk init item mem
  exact visit_holds laws R visit defined q inside

/-- What a true relation gives with no clause holds. -/
theorem relFacts_hold (laws : StateLaws σ) (R : RelReading E C f I) (hneeds : C.needs = false) {r : Rel} {ls : List Lit}
    (h : relFacts E C r = .ok ls) (ht : evalRel σ.toRelSetting f r = some true) : ∀ l ∈ ls, l.holds I := by
  unfold relFacts at h
  obtain ⟨x, hx, h⟩ := bind_ok h
  obtain ⟨visits, walk, h⟩ := bind_ok h
  obtain ⟨ms, hms, h⟩ := bind_ok h
  cases pure_ok h
  intro l hl
  rcases List.mem_append.1 hl with hl | hl
  · exact trueTr_hold laws R hneeds r x hx ht l hl
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hl
    obtain ⟨r', hr', hy'⟩ := skipAll_mem hms y hy
    exact ((relTr_den laws R r' y hy').truth (.inl hneeds) true (closure_holds laws R walk ht r' hr')).1.2 rfl

/-- A route's test of a name whose type has a stand-in has a truth value. -/
theorem route_valued (R : RelReading E C f I) (hb : C.bound = [])
    (hnames : noRepeat (E.st.nodes.map (·.name)) = true) {x vn : String} {r : RelRes}
    (h : relTr E C (.isV (.name x) false vn) = .ok r)
    (hd : ∀ t, E.st.tyOf x = some t → (defaultHeld σ t).isSome = true) :
    ∃ b, evalRel σ.toRelSetting f (.isV (.name x) false vn) = some b := by
  rw [relTr_isV rfl] at h
  unfold readIsV at h
  obtain ⟨y, hy, h⟩ := bind_ok h
  have hl : C.bound.lookup x = none := by rw [hb]; rfl
  simp only [termTr, nameTr, hl] at hy
  cases hn : E.nameAt C x with
  | none =>
    rw [hn] at hy
    dsimp only at hy
    split at hy
    · cases hy
      cases h
    · cases hy
  | some q =>
    obtain ⟨k, ty, typed⟩ := q
    rw [hn] at hy
    dsimp only at hy
    obtain ⟨u, _, hy⟩ := bind_ok hy
    obtain ⟨need, _, hy⟩ := bind_ok hy
    cases pure_ok hy
    dsimp only at h
    split at h
    · next n hi hr =>
      obtain ⟨m, sv, hm, hmn, _, hty, _⟩ := nameAt_ok hn
      have htx : E.st.tyOf x = some ty := by rw [← hmn, tyOf_of_mem hnames hm, hty]
      obtain ⟨e, w, he, hw⟩ := R.here hl hn (Or.inr (Or.inl (hd ty htx)))
      obtain ⟨h2, h3⟩ := (R.name (.inl rfl) hl hn).2 e he
      have h4 := (h3 w hw).1
      obtain ⟨vs, hvs, hin⟩ := rel_bind_some hi
      unfold inTypeRange at h4
      rw [hr, hvs] at h4
      have hb' : f.bound.lookup x = none := by rw [R.bound, hl]; rfl
      cases vs with
      | nil => cases hin
      | cons v0 vs =>
        cases w with
        | agg hp tag ps =>
          have hr1 : readAt σ.toRelSetting f false (.name x) =
              some (.held e.root (.owned (.agg hp tag ps)), ty, false) := by
            simp only [readAt, hb', he, hw, h2]
          have hv1 : (Cursor.held e.root (.owned (.agg hp tag ps))).value? = some (.agg hp tag ps) := rfl
          refine ⟨if false then tag != n else tag == n, ?_⟩
          rw [RelSubst.evalRel_isV _ _ _ _ rfl]
          simp only [hr1, Option.bind_some, RelSubst.isVOf, hv1, hvs, hin, Owned.tag?]
        | _ => cases h4
    · cases h

/-- What the needs of a measure's translation give: the measure's value, in
the range of a measure's type where the value measured is known to be one of
its type. -/
theorem measure_range (laws : StateLaws σ) (R : RelReading E C f I) (hn : C.needs = true) {t : Term} {m : String}
    {r : Res σ} (h : termTr E C (.measure t m) = .ok r) {ds : List Lit} (hd : r.need = some ds)
    (hh : ∀ d ∈ ds, d.holds I) : ∃ z, evalVal σ.toRelSetting f (.measure t m) = some (.int z) ∧
      (r.typed = true → inTypeRange σ (.owned (.int 64 false z)) (σ.int 64 false) = true) := by
  have D := termTr_den laws R.toReading _ r h
  obtain ⟨x, hx⟩ := D.valued hn hd hh
  have step := hx
  rw [rel_evalVal_measure] at step
  obtain ⟨⟨c, ty, e⟩, read⟩ := read_of_measure step
  rw [read] at step
  obtain ⟨z, _, eq⟩ := rel_map_some (show (c.measure σ.toRelSetting ty m).map Val.int = some x from step)
  cases eq
  exact ⟨z, hx, (active_measure laws R h hx).2 hn (by rw [hd]; rfl)⟩

end Frame

variable {E : Env σ} {v : SValuation} {entry now : Store} {hist : σ.History}

/-- The frame of a state's values is read as the problem's atoms, under a
condition that holds. -/
theorem Base.reading (B : Base E v entry now hist) {J : Interp} (hJ : Below E (frameOf σ E.st (evalAll σ v E.st) entry now hist) v (evalAll σ v E.st) J) {c : Cond}
    (hc : v.holds c = true) (needs : Bool) : RelReading E { cond := c, needs } (frameOf σ E.st (evalAll σ v E.st) entry now hist) J :=
  reading_of B { hJ with
    cond := hc
    frame := rfl
    bound := fun _ => rfl
    locals := fun _ h => by cases h
    read := fun _ h _ => by cases h }

/-! ## Facts -/

/-- Where the literal of a fact's route holds, the route's variant is
selected. -/
theorem Base.selected (B : Base E v entry now hist) {J : Interp} (hJ : Below E (frameOf σ E.st (evalAll σ v E.st) entry now hist) v (evalAll σ v E.st) J) {fact : Fact} {c : Cond}
    (hv : v.holds c = true) {route : Option Lit} (h : routeTr E c fact.route = .ok route)
    (hr : ∀ p ∈ route.toList, p.holds J) : fact.Selected (frameOf σ E.st (evalAll σ v E.st) entry now hist) := by
  have R := B.reading hJ hv false
  unfold Fact.Selected
  cases he : fact.route with
  | none => trivial
  | some p =>
    obtain ⟨x, vn⟩ := p
    rw [he] at h
    unfold routeTr at h
    dsimp only at h
    split at h
    · next hd =>
      obtain ⟨y, hy, h1⟩ := bind_ok h
      cases pure_ok h1
      have hyl : y.lit.holds J := hr y.lit (List.mem_singleton.2 rfl)
      obtain ⟨b, hb⟩ := route_valued R rfl B.names hy (fun t ht => by
        rw [ht] at hd
        rw [Option.some.inj hd]
        rfl)
      have hbt := ((relTr_den B.laws R _ y hy).truth (.inl rfl) b hb).1.1 hyl
      subst hbt
      exact hb
    · cases h

/-- What the translation of a fact says holds, under its condition's
literals. -/
theorem Base.fact_holds (B : Base E v entry now hist) {J : Interp} (hJ : Below E (frameOf σ E.st (evalAll σ v E.st) entry now hist) v (evalAll σ v E.st) J) {fact : Fact}
    (hf : v.holds fact.cond = true → fact.Selected (frameOf σ E.st (evalAll σ v E.st) entry now hist) → Holds σ.toRelSetting (frameOf σ E.st (evalAll σ v E.st) entry now hist) fact.stated)
    {c ls : List Lit} (h : factTr E fact = .ok (c, ls)) (hc : ∀ d ∈ c, d.holds J) : ∀ l ∈ ls, l.holds J := by
  unfold factTr at h
  split at h
  · next r hs =>
    obtain ⟨c', hcnd, h⟩ := bind_ok h
    obtain ⟨route, hroute, h⟩ := bind_ok h
    obtain ⟨ls', hls, h⟩ := bind_ok h
    cases pure_ok h
    intro l hl
    have hv := (B.cond_iff hJ hcnd).1 hc
    obtain ⟨l0, hl0, rfl⟩ := List.mem_map.1 hl
    rw [holds_under]
    intro hr
    have ht := hf hv (B.selected hJ hv hroute hr)
    rw [hs] at ht
    exact relFacts_hold B.laws (B.reading hJ hv false) rfl hls ht l0 hl0
  · cases h

/-! ## Definitions of nodes -/

theorem Base.node_read (B : Base E v entry now hist) {J : Interp} (hJ : Below E (frameOf σ E.st (evalAll σ v E.st) entry now hist) v (evalAll σ v E.st) J) {x : String} {n : Nat}
    {a : Der.Atom} (hn : E.ver (.node x) = .ok n) (ha : E.key (.read n []) = .ok a) :
    J.val a = E.mem v (evalAll σ v E.st) x [] := by
  have h1 : J.val a = E.versMem v (evalAll σ v E.st) n [] := B.key_val hJ ha
  rw [h1, Env.mem_ok v _ hn]
  rfl

theorem Base.node_end (B : Base E v entry now hist) {J : Interp} (hJ : Below E (frameOf σ E.st (evalAll σ v E.st) entry now hist) v (evalAll σ v E.st) J) {x : String} {n : Nat}
    {l : Label} {a : Der.Atom} (hn : E.ver (.node x) = .ok n) (ha : E.endAt {} n [] l = .ok a) :
    ∃ k, labelAt E.labels l = some k ∧ J.val a = E.mem v (evalAll σ v E.st) x [.sel k] := by
  obtain ⟨k, hk, hr⟩ := endAt_ok ha
  refine ⟨k, hk, ?_⟩
  have R := B.reading hJ (c := []) rfl false
  have h1 := R.read hr
  rw [h1, ver_mem hJ hn]
  rfl

/-- A node with a value holds what its definition gives. -/
theorem Base.content (B : Base E v entry now hist) {n : SNode σ} (hn : n ∈ E.st.nodes) {w : Owned}
    (hw : contentValue (evalAll σ v E.st) n.name = some w) : nodeContent σ v (evalAll σ v E.st) E.st.tyOf n = some (.owned w) := by
  have h1 := Growing.contentValue_some hw
  cases hk : n.kind with
  | val sv => exact Growing.val_content B.wf hn hk h1
  | ver w' =>
    rw [Growing.node_content B.wf v hn] at h1
    unfold evalNode at h1
    rw [hk] at h1
    exact h1

theorem eq_holds {J : Interp} {a b : Affine} (h : a.eval J.val = b.eval J.val) : (Lit.eq (a - b)).holds J := by
  simp only [Lit.holds, Der.Affine.sub_def, Der.Affine.eval_sub, h]
  omega

theorem two_of {l : List String} (h : l.length = 2) : ∃ x y, l = [x, y] := by
  rcases l with _ | ⟨x, _ | ⟨y, _ | ⟨z, more⟩⟩⟩
  · simp at h
  · simp at h
  · exact ⟨x, y, rfl⟩
  · simp only [List.length_cons] at h
    omega

/-- A computed truth value that has a content is the truth of the relation it
states. -/
theorem Base.opened (B : Base E v entry now hist) {c : Cond} (hv : v.holds c = true) {n : SNode σ}
    (hn : n ∈ E.st.nodes) (h : E.opens n = true) (hval : E.valued c n.name = true) :
    ∃ b, contentValue (evalAll σ v E.st) n.name = some (Owned.bool b) ∧
      evalRel σ.toRelSetting (frameOf σ E.st (evalAll σ v E.st) entry now hist) (E.states n) = some b := by
  obtain ⟨name, kind, ty⟩ := n
  unfold Env.opens at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨_, hty⟩, hm⟩ := h
  dsimp only at hm hty hval ⊢
  split at hm
  · next r args =>
    obtain ⟨h0, hh⟩ := Option.isSome_iff_exists.1 (B.valued_content hv hn (sv := .row r args) rfl hval)
    have h4 := Growing.val_content B.wf hn (sv := .row r args) rfl hh
    obtain ⟨w, h5, rfl⟩ := rel_map_some
      (show ((args.mapM (operandValue σ (evalAll σ v E.st) E.st.tyOf)).bind (σ.apply r)).map Held.owned = some h0
        from h4)
    obtain ⟨ws, h6, h8⟩ := rel_bind_some h5
    obtain ⟨h7, hall⟩ := operandValues_some args ws h6
    have hargs : args.all E.st.isVal = true ∧ E.st.operandTypes r args = true := by
      have hw' := B.wf
      simp only [State.WellFormed, Bool.and_eq_true] at hw'
      have hk := hw'.2.1.1.1
      unfold State.nodeKinds at hk
      have h := List.all_eq_true.1 (Bool.and_eq_true_iff.1 hk).2 _ hn
      exact Bool.and_eq_true_iff.1 h
    have hvals : ∀ a ∈ args, E.st.isVal a = true := List.all_eq_true.1 hargs.1
    have hb : ∃ b, w = Owned.bool b := by
      rw [Bool.or_eq_true, Bool.or_eq_true] at hm
      rcases hm with (h1 | h1) | h1
      · rw [Bool.and_eq_true] at h1
        obtain ⟨op, hop⟩ := Option.isSome_iff_exists.1 h1.1
        obtain ⟨x, y, rfl⟩ := two_of (beq_iff_eq.1 h1.2)
        obtain ⟨wx, g1, g2⟩ := mapM_at h7 (i := 0) (x := x) rfl
        obtain ⟨wy, g3, g4⟩ := mapM_at h7 (i := 1) (x := y) rfl
        have hws : ws = [wx, wy] := by
          have hl := mapM_length h7
          rcases ws with _ | ⟨u, _ | ⟨u', _ | ⟨u'', more⟩⟩⟩
          · simp at g1
          · simp at g3
          · simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at g1 g3
            rw [g1, g3]
          · simp only [List.length_cons, List.length_nil] at hl
            omega
        subst hws
        obtain ⟨t, _, ht⟩ := B.laws.row_cmp r op wx wy w _ _
          (frameOf σ E.st (evalAll σ v E.st) entry now hist) hop h8
          (comparedValues_typed B.laws hargs.2 hop (hall (x, wx) (by simp)) (hall (y, wy) (by simp)))
          (termOf_value B.wf v entry now hist (hvals x (by simp)) g2)
          (termOf_value B.wf v entry now hist (hvals y (by simp)) g4)
        exact ⟨t, ht⟩
      · obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 h1
        obtain ⟨_, t, _, _, ht⟩ := B.laws.row_truth r k ws w hk h8
        exact ⟨t, ht⟩
      · obtain ⟨t, _, ht⟩ := B.laws.row_query r ws w _ _ h1 h8
          (evalVals_operands B.wf v entry now hist args ws hvals h7)
          (terms_typed B.wf v entry now hist args ws hvals hall)
        exact ⟨t, ht⟩
    obtain ⟨b, rfl⟩ := hb
    have hnode : E.st.node? name = some ⟨name, .val (.row r args), ty⟩ := node?_of_mem B.names hn
    have hisv : E.st.isVal name = true := by
      unfold State.isVal
      rw [hnode]
    have hcan : E.st.canon name = name := Growing.canon_of_has B.wf (has_of_isVal hisv)
    refine ⟨b, Growing.contentValue_of hh,
      statedBy_holds B.laws B.wf v entry now hist E.st.nodes.length name b ?_ ?_ ?_⟩
    · rw [hcan]
      exact hisv
    · rw [hcan, tyOf_of_mem B.names hn, B.laws.same_ty _ _ hty]
    · rw [hcan]
      exact hh
  · cases hm

/-! ## Values rows computed -/

/-- The operands of a computed row are values of the state. -/
theorem Base.row_vals (B : Base E v entry now hist) {name r : String} {args : List String} {ty : σ.Ty}
    (hn : (⟨name, .val (.row r args), ty⟩ : SNode σ) ∈ E.st.nodes) : ∀ a ∈ args, E.st.isVal a = true := by
  have hw := B.wf
  simp only [State.WellFormed, Bool.and_eq_true] at hw
  have hk := hw.2.1.1.1
  unfold State.nodeKinds at hk
  have h := List.all_eq_true.1 (Bool.and_eq_true_iff.1 hk).2 _ hn
  exact List.all_eq_true.1 (Bool.and_eq_true_iff.1 h).1

/-- A row's value is what the row gives of its operands' values. -/
theorem Base.row_applied (B : Base E v entry now hist) {name r : String} {args : List String} {ty : σ.Ty}
    (hn : (⟨name, .val (.row r args), ty⟩ : SNode σ) ∈ E.st.nodes) {w : Owned}
    (hw : contentValue (evalAll σ v E.st) name = some w) :
    ∃ ws, args.mapM (operandValue σ (evalAll σ v E.st) E.st.tyOf) = some ws ∧ σ.apply r ws = some w := by
  have h4 := Growing.val_content B.wf hn (sv := .row r args) rfl (Growing.contentValue_some hw)
  obtain ⟨w', h5, h6⟩ := rel_map_some
    (show ((args.mapM (operandValue σ (evalAll σ v E.st) E.st.tyOf)).bind (σ.apply r)).map Held.owned = some (.owned w)
      from h4)
  cases h6
  exact rel_bind_some h5

/-- The same of its operands in the order they are compared in. -/
theorem Base.row_ordered (B : Base E v entry now hist) {name r : String} {args : List String} {ty : σ.Ty}
    (hn : (⟨name, .val (.row r args), ty⟩ : SNode σ) ∈ E.st.nodes) {w : Owned}
    (hw : contentValue (evalAll σ v E.st) name = some w) :
    ∃ ws, (E.rowArgs name r args).mapM (operandValue σ (evalAll σ v E.st) E.st.tyOf) = some ws ∧
      σ.apply r ws = some w := by
  obtain ⟨ws, h1, h2⟩ := B.row_applied hn hw
  unfold Env.rowArgs
  split
  · next a b =>
    split
    · next hc =>
      have hc := (Bool.and_eq_true_iff.1 hc).1
      cases ha : operandValue σ (evalAll σ v E.st) E.st.tyOf a with
      | none => simp [ha] at h1
      | some x =>
        cases hb : operandValue σ (evalAll σ v E.st) E.st.tyOf b with
        | none => simp [ha, hb] at h1
        | some y =>
          have h3 : ws = [x, y] := by
            have h4 : some [x, y] = some ws := by
              rw [← h1]
              simp [ha, hb]
            exact (Option.some.inj h4).symm
          subst h3
          exact ⟨[y, x], by simp [ha, hb], (B.laws.row_commutes r x y hc).trans h2⟩
    · exact ⟨ws, h1, h2⟩
  · exact ⟨ws, h1, h2⟩

theorem rowArgs_mem {name r : String} {args : List String} {x : String} (h : x ∈ E.rowArgs name r args) : x ∈ args := by
  unfold Env.rowArgs at h
  split at h
  · split at h
    · rcases List.mem_cons.1 h with rfl | h
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · rw [List.mem_singleton.1 h]
        exact List.mem_cons_self
    · exact h
  · exact h

/-- A term has an owned value, and reads it at its type. -/
def ReadsAs (σ : StateSetting) (f : RelFrame σ.toRelSetting) (t : Term) (w : Owned) : Prop :=
  evalVal σ.toRelSetting f t = some (Val.ofOwned w) ∧ ReadTyped σ f t w

/-- Terms that read the operands' values, as the operands of a row. -/
theorem operands_value {f : RelFrame σ.toRelSetting} (g : String → Term) : ∀ (args : List String) (ws : List Owned),
    ws.length = args.length →
    (∀ p ∈ args.zip ws, ReadsAs σ f (g p.1) p.2) →
    evalVals σ.toRelSetting f (args.foldr (fun a acc => Terms.cons (g a) acc) .nil) = some (ws.map Val.ofOwned) ∧
      ∀ p ∈ (args.foldr (fun a acc => Terms.cons (g a) acc) .nil).toList.zip ws, ReadTyped σ f p.1 p.2
  | [], [], _, _ => ⟨by simp only [List.foldr_nil, evalVals, List.map_nil], fun _ m => by cases m⟩
  | [], _ :: _, h, _ => by cases h
  | _ :: _, [], h, _ => by cases h
  | a :: args, w :: ws, hl, h => by
    obtain ⟨h1, h2⟩ := h (a, w) (by rw [List.zip_cons_cons]; exact List.mem_cons_self)
    obtain ⟨h3, h4⟩ := operands_value g args ws (Nat.succ.inj hl) fun p hp =>
      h p (by rw [List.zip_cons_cons]; exact List.mem_cons_of_mem _ hp)
    refine ⟨by simp only [List.foldr_cons, evalVals, h1, h3, List.map_cons], fun p m => ?_⟩
    have m : p ∈ (g a, w) :: (args.foldr (fun a acc => Terms.cons (g a) acc) .nil).toList.zip ws := m
    rcases List.mem_cons.1 m with rfl | m
    · exact h2
    · exact h4 p m

/-- A term over the operands of the rows that computed a value has that value, and
reads it at its type. -/
theorem Base.operandTable_value (B : Base E v entry now hist)
    (hT : ∀ x a b, (frameOf σ E.st (evalAll σ v E.st) entry now hist).tyOf x = some a →
      E.typeName { needs := true } x = some b → a = b) : ∀ (ns : List (SNode σ)) (x : String) (w : Owned),
    E.st.isVal x = true → operandValue σ (evalAll σ v E.st) E.st.tyOf x = some w →
    ReadsAs σ (frameOf σ E.st (evalAll σ v E.st) entry now hist) (E.operandTable ns x) w
  | [], x, w, hx, hw =>
    ⟨termOf_value B.wf v entry now hist hx (operandValue_some hw).1, termOf_typed B.wf v entry now hist hx hw⟩
  | n :: ns, x, w, hx, hw => by
    change ReadsAs σ (frameOf σ E.st (evalAll σ v E.st) entry now hist) (if x == n.name then E.operandStep (E.operandTable ns) n.name else E.operandTable ns x) w
    split
    case isFalse => exact B.operandTable_value hT ns x w hx hw
    next eq =>
    rw [← beq_iff_eq.1 eq]
    have base : ReadsAs σ (frameOf σ E.st (evalAll σ v E.st) entry now hist) (E.st.termOf x) w :=
      ⟨termOf_value B.wf v entry now hist hx (operandValue_some hw).1, termOf_typed B.wf v entry now hist hx hw⟩
    obtain ⟨hc, tx, htx, htw⟩ := operandValue_some hw
    have hcan : E.st.canon x = x := Growing.canon_of_has B.wf (has_of_isVal hx)
    -- a term with the value is read at the value's type where it has that type
    have close : ∀ t : Term,
        evalVal σ.toRelSetting (frameOf σ E.st (evalAll σ v E.st) entry now hist) t = some (Val.ofOwned w) →
        ReadsAs σ (frameOf σ E.st (evalAll σ v E.st) entry now hist)
          (if (typeOf σ.toRelSetting (E.typeName { needs := true }) t).any fun ty =>
            (E.st.tyOf x).any (σ.sameTy ty) then t else E.st.termOf x) w := by
      intro t ht
      split
      · next hty =>
        refine ⟨ht, tx, htw, Or.inl ?_⟩
        obtain ⟨ty, h1, h2⟩ := (Option.any_eq_true _ _).1 hty
        rw [htx] at h2
        have h3 : ty = tx := B.laws.same_ty _ _ h2
        subst h3
        exact val_ty hT t ty _ h1 ht
      · exact base
    unfold Env.operandStep
    rw [hcan]
    refine close _ ?_
    split
    · next nm n b ty hnode =>
      obtain ⟨hm, rfl⟩ := node?_mem hnode
      have h1 := Growing.val_content B.wf hm (sv := .lit (.float n b)) rfl (Growing.contentValue_some hc)
      have h2 : Held.owned (.float n b) = .owned w := Option.some.inj h1
      cases h2
      simp only [evalVal, Val.ofOwned]
    · next nm r args ty hnode =>
      obtain ⟨hm, rfl⟩ := node?_mem hnode
      split
      · next q tys hkey =>
        obtain ⟨ws, h1, h2⟩ := B.row_applied hm hc
        obtain ⟨h3, h4⟩ := operandValues_some args ws h1
        have hvals := B.row_vals hm
        obtain ⟨h5, h6⟩ := operands_value (f := frameOf σ E.st (evalAll σ v E.st) entry now hist)
          (E.operandTable ns) args ws (mapM_length h3) fun p hp =>
            B.operandTable_value hT ns p.1 p.2 (hvals p.1 (List.of_mem_zip hp).1) (h4 p hp)
        dsimp only
        split
        · exact B.laws.row_value r q tys ws w _ _ hkey h2 h5 h6
        · exact base.1
      · exact base.1
    · exact base.1

theorem valFits_of_typed (laws : StateLaws σ) {w : Owned} {ty : σ.Ty} (h : σ.typed w ty = true)
    (hk : ((σ.range ty).isSome || (σ.floatOf ty).isSome || (σ.variants ty).isSome) = true) :
    valFits σ ty (Val.ofOwned w) = true := by
  cases hr : σ.range ty with
  | some e =>
    obtain ⟨b, s, z, rfl, _, _⟩ := laws.ranges w ty e.1 e.2 h hr
    simp [valFits, hr, Val.ofOwned]
  | none =>
    cases hf : σ.floatOf ty with
    | some n =>
      obtain ⟨b, rfl⟩ := laws.float_values w ty n h hf
      simp [valFits, hr, hf, Val.ofOwned]
    | none =>
      cases hv : σ.variants ty with
      | none => simp [hr, hf, hv] at hk
      | some vs =>
        obtain ⟨hp, t, ps, rfl, _⟩ := laws.variants w ty vs h hv
        simp [valFits, hr, hf, Val.ofOwned, Owned.tag?]

theorem valLeaf_ofOwned (w : Owned) : valLeaf (Val.ofOwned w) = intLeaf w := by cases w <;> rfl

theorem valTag_ofOwned (w : Owned) : valTag (Val.ofOwned w) = w.tag?.getD 0 := by cases w <;> rfl

/-- What a problem says of a value that a row computed holds. -/
theorem Base.row_facts (B : Base E v entry now hist) {J : Interp} (hJ : Below E (frameOf σ E.st (evalAll σ v E.st) entry now hist) v (evalAll σ v E.st) J) {n : SNode σ}
    (hn : n ∈ E.st.nodes) {ls : List Lit} (h : rowTr E n = .ok ls) : ∀ l ∈ ls, l.holds J := by
  have R := B.reading hJ (c := []) rfl true
  obtain ⟨name, kind, ty⟩ := n
  unfold rowTr at h
  dsimp only at h
  split at h
  case h_2 =>
    cases h
    intro l hl
    cases hl
  next r args =>
  split at h
  case h_2 =>
    cases h
    intro l hl
    cases hl
  next q tys hkey =>
  split at h
  case isFalse =>
    cases h
    intro l hl
    cases hl
  obtain ⟨x, hx, h⟩ := bind_ok h
  obtain ⟨a, ha, h⟩ := bind_ok h
  obtain ⟨given, hgiven, h⟩ := bind_ok h
  obtain ⟨o, ho, h⟩ := bind_ok h
  obtain ⟨p, hp, h⟩ := bind_ok h
  obtain ⟨same, hsame, h⟩ := bind_ok h
  split at h
  case isFalse => cases h
  next hty =>
  rw [Bool.and_eq_true] at hty
  have hat : a.ty = ty := B.laws.same_ty _ _ hty.1
  cases pure_ok h
  intro l hl
  obtain ⟨l0, hl0, rfl⟩ := List.mem_map.1 hl
  rw [holds_under]
  intro hh
  have htyped : E.typed.contains name = true →
      ∃ w, contentValue (evalAll σ v E.st) name = some w ∧ σ.typed w ty = true := fun ht =>
    B.typed name (by simpa using ht) _ (node?_of_mem B.names hn) ⟨_, rfl⟩
  have hcontent : ∃ w, contentValue (evalAll σ v E.st) name = some w := by
    cases ht : E.typed.contains name with
    | true =>
      obtain ⟨w, hw, _⟩ := htyped ht
      exact ⟨w, hw⟩
    | false =>
      rw [ht] at hgiven
      obtain ⟨e, he, rfl⟩ := map_ok (show (E.exAt name).map (fun e => [exists_ e]) = .ok given from hgiven)
      have h1 := holds_exists.1 (hh _ (List.mem_append_left _ (List.mem_singleton.2 rfl)))
      rw [B.ex_val hJ he] at h1
      cases hc : contentValue (evalAll σ v E.st) name with
      | some w => exact ⟨w, rfl⟩
      | none => simp [hc] at h1
  obtain ⟨w, hw⟩ := hcontent
  obtain ⟨ws, h1, h2⟩ := B.row_ordered hn hw
  obtain ⟨h3, h4⟩ := operandValues_some (E.rowArgs name r args) ws h1
  have hvals := fun a (ha : a ∈ E.rowArgs name r args) => B.row_vals hn a (rowArgs_mem ha)
  obtain ⟨h5, h6⟩ := operands_value (f := frameOf σ E.st (evalAll σ v E.st) entry now hist)
    E.operandTerm (E.rowArgs name r args) ws (mapM_length h3) fun p hp =>
      B.operandTable_value R.agree E.st.nodes p.1 p.2 (hvals p.1 (List.of_mem_zip hp).1) (h4 p hp)
  have hu := B.laws.row_value r q tys ws w _ _ hkey h2 h5 h6
  have D := rowResult_den R ha (rowOperands_den B.laws R _ x hx fun l hl => hh l (List.mem_append_right _ hl))
  have S := B.named_sub hJ hn (Growing.contentValue_some hw) ho
  rcases List.mem_cons.1 hl0 with rfl | hl0
  · refine eq_holds ?_
    rw [Der.Affine.eval_var, Der.Affine.eval_var]
    split at hsame
    · obtain ⟨b, hb, hsame⟩ := bind_ok hsame
      obtain ⟨c, hc, hsame⟩ := bind_ok hsame
      cases pure_ok hsame
      have h7 := S []
      rw [List.append_nil] at h7
      rw [R.toReading.read hb, h7, D.read R.toReading hc hu, valLeaf_ofOwned]
      rfl
    · obtain ⟨b, hb, hsame⟩ := bind_ok hsame
      obtain ⟨c, hc, hsame⟩ := bind_ok hsame
      cases pure_ok hsame
      rw [R.toReading.tag hb S, D.tag R.toReading hc hu, valTag_ofOwned]
  · split at hl0
    · next ht =>
      obtain ⟨w', h7, h8⟩ := htyped ht
      rw [hw] at h7
      cases h7
      rw [List.mem_singleton.1 hl0]
      refine (D.present R.toReading hp).2 ⟨_, hu, ?_⟩
      rw [hat]
      exact valFits_of_typed B.laws h8 (hat ▸ hty.2)
    · cases hl0

/-- The tag read of a node with a value. -/
theorem Base.tag_val (B : Base E v entry now hist) {J : Interp} (hJ : Below E (frameOf σ E.st (evalAll σ v E.st) entry now hist) v (evalAll σ v E.st) J) {n : SNode σ}
    (hn : n ∈ E.st.nodes) {w : Owned} (hw : contentValue (evalAll σ v E.st) n.name = some w) {x : Nat}
    {a : Der.Atom} (hver : E.ver (.node n.name) = .ok x) (ha : E.endAt {} x [] .tag = .ok a) :
    J.val a = ((w.tag?.getD 0 : Nat) : Int) := by
  obtain ⟨k, hk, hav⟩ := B.node_end hJ hver ha
  rw [hav, B.mem_content hn hw [.sel k]]
  have hl := labelAt_spec hk
  rw [leaf_end k (by simp only [partStep, hl])]
  simp only [endLeaf, hl]

/-- Nodes that count the same hold the same. -/
theorem Base.sameCount_content (B : Base E v entry now hist) {a b : SNode σ} (ha : a ∈ E.st.nodes)
    (hb : b ∈ E.st.nodes) (h : E.sameCount a b = true) :
    (∃ sv, a.kind = .val sv) ∧ (∃ sv, b.kind = .val sv) ∧ a.ty = b.ty ∧
      contentIn (evalAll σ v E.st) a.name = contentIn (evalAll σ v E.st) b.name := by
  obtain ⟨na, ka, ta⟩ := a
  obtain ⟨nb, kb, tb⟩ := b
  unfold Env.sameCount at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hty, h⟩ := h
  have hty := B.laws.same_ty _ _ hty
  dsimp only at hty h
  subst hty
  have h1 := Growing.node_content B.wf v ha
  have h2 := Growing.node_content B.wf v hb
  dsimp only at h1 h2
  split at h
  · obtain rfl := eq_of_beq h
    refine ⟨⟨_, rfl⟩, ⟨_, rfl⟩, rfl, ?_⟩
    dsimp only
    rw [h1, h2]
    simp only [evalNode, nodeContent]
  · next ts x us y =>
    rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨_, rfl⟩, h⟩ := h
    refine ⟨⟨_, rfl⟩, ⟨_, rfl⟩, rfl, ?_⟩
    have hxy : contentIn (evalAll σ v E.st) x = contentIn (evalAll σ v E.st) y := by
      split at h
      · next hx hy =>
        rw [Bool.and_eq_true] at h
        obtain rfl := eq_of_beq h.1
        have ht := B.laws.same_ty _ _ h.2
        subst ht
        obtain ⟨mx, ex⟩ := node?_mem hx
        obtain ⟨my, ey⟩ := node?_mem hy
        have h3 := Growing.node_content B.wf v mx
        have h4 := Growing.node_content B.wf v my
        dsimp only at h3 h4 ex ey
        rw [← ex, ← ey, h3, h4]
        simp only [evalNode, nodeContent]
      · cases h
    dsimp only
    rw [h1, h2]
    simp only [evalNode, nodeContent, hxy]
  · cases h

/-- An integer read of a node with no condition is what the frame binds the
node to. -/
theorem Base.count_read (B : Base E v entry now hist) {J : Interp} (hJ : Below E (frameOf σ E.st (evalAll σ v E.st) entry now hist) v (evalAll σ v E.st) J)
    {n : SNode σ} (hn : n ∈ E.st.nodes) {sv : SVal} (hkind : n.kind = .val sv) (hd : (defaultHeld σ n.ty).isSome = true)
    {k : Nat} {a : Der.Atom} (hk : E.ver (E.countKey n) = .ok k) (ha : E.key (.read k []) = .ok a) :
    J.val a = leafHeld σ E.labels (frameHeld σ (evalAll σ v E.st) n) n.ty [] := by
  unfold Env.countKey at hk
  split at hk
  · next hv =>
    obtain ⟨h0, hh0⟩ := Option.isSome_iff_exists.1 (B.valued_content (c := []) rfl hn hkind hv)
    have hh1 : frameHeld σ (evalAll σ v E.st) n = some h0 := by
      unfold frameHeld
      rw [hh0]
    obtain ⟨w, rfl⟩ := owned_of_default hd (B.held_inRange hn hkind hh1)
    rw [B.node_read hJ hk ha, hh1]
    exact B.mem_content hn (Growing.contentValue_of hh0) []
  · have h1 : J.val a = E.versMem v (evalAll σ v E.st) k [] := B.key_val hJ ha
    rw [h1, Env.mem_ok v _ hk]
    simp only [verMem, node?_of_mem B.names hn]

theorem Base.count_facts (B : Base E v entry now hist) {J : Interp} (hJ : Below E (frameOf σ E.st (evalAll σ v E.st) entry now hist) v (evalAll σ v E.st) J)
    {n : SNode σ} (hn : n ∈ E.st.nodes) {ls : List Lit} (h : countFacts E n = .ok ls) : ∀ l ∈ ls, l.holds J := by
  unfold countFacts at h
  split at h
  · next m hf =>
    split at h
    · cases h
      intro l hl
      cases hl
    · next hc =>
      obtain ⟨k, hk, h⟩ := bind_ok h
      obtain ⟨k', hk', h⟩ := bind_ok h
      obtain ⟨a, ha, h⟩ := bind_ok h
      obtain ⟨b, hb, h⟩ := bind_ok h
      cases pure_ok h
      intro l hl
      rw [List.mem_singleton.1 hl]
      have hm : m ∈ E.st.nodes := List.mem_reverse.1 (List.mem_of_find?_eq_some hf)
      obtain ⟨⟨sv, hs⟩, ⟨sv', hs'⟩, hty, hcont⟩ := B.sameCount_content hn hm (List.find?_some hf)
      have hd : (defaultHeld σ n.ty).isSome = true := by
        cases h1 : (defaultHeld σ n.ty).isSome with
        | true => rfl
        | false => exact absurd (by rw [h1]; simp) hc
      have hd' : (defaultHeld σ m.ty).isSome = true := by rw [← hty]; exact hd
      refine eq_holds ?_
      rw [Der.Affine.eval_var, Der.Affine.eval_var, B.count_read hJ hn hs hd hk ha,
        B.count_read hJ hm hs' hd' hk' hb]
      unfold frameHeld
      rw [hcont, hty]
  · cases h
    intro l hl
    cases hl

/-- The materialized run reads a write at the same captured offset. Locations
restrict which writes are allowed, but do not change the slot numbering. -/
theorem projected_write {src : RangeSource} {base : Option Place} {parent cap : Option Held}
    {ty : Option σ.Ty} {idx : String → Option Int} {x : String} {z : Int}
    {w post current sel : Owned} {p : Place} {q : Path} {put : Option Owned}
    (hz : idx x = some z)
    (addr : src.address σ idx base parent cap ty (some w) [.index x] = some (p, q))
    (written : post.at? q = put)
    (keep : ∀ r es ks f t, cap = some (.range r es ks) → es[z.toNat]? = some f →
      src.versionPath base parent f = some t → current.at? t = post.at? t)
    (read : src.contents base parent cap (some current) = some sel) :
    0 ≤ z ∧ ∃ ps, sel = .agg false 0 ps ∧ z.toNat < ps.length ∧ sel.at? [z.toNat] = put := by
  obtain ⟨b, es, ks, rfl⟩ : ∃ b es ks, cap = some (.range b es ks) := by
    cases cap with
    | none => cases read
    | some c =>
      cases c with
      | owned _ => cases read
      | ref _ _ => cases read
      | range b es ks => exact ⟨b, es, ks, rfl⟩
  obtain ⟨xs, rfl, slots⟩ := HeaderPlaces.contents_slots read
  change src.elementAddress σ idx base parent (some (.range b es ks)) ty (some w) [.index x] = _ at addr
  obtain ⟨i, e, r, _, tail, hi, pos, he, hr, _, eq, _, ⟨_, _, walk⟩, _⟩ := element_at addr
  rw [hz] at hi
  cases hi
  simp only [walkPath, Option.some.injEq, Prod.mk.injEq] at walk
  rw [← walk.1, List.append_nil] at eq
  subst q
  obtain ⟨a, ha, ha'⟩ := Option.map_eq_some_iff.1
    (show es[z.toNat]?.map Sum.inl = some (Sum.inl e) from he)
  cases ha'
  obtain ⟨r', hr', hx⟩ := slots z.toNat e ha
  rw [hr] at hr'
  cases hr'
  rw [keep _ _ _ _ _ rfl ha hr, written] at hx
  refine ⟨pos, _, rfl, by rw [ofList_length]; exact (List.getElem?_eq_some_iff.1 hx).1, ?_⟩
  cases put <;> simp only [Owned.at?, get?_ofList, hx]

private theorem run_slot {src : RangeSource} {u : RunAt} {es : List Place} {i : Nat}
    {p : Place} {q : Path} {ty : σ.Ty}
    (plain : src.projection = none) (root : u.root = src.root) (path : u.path = [])
    (held : RunHeld E v u es) (member : es[i]? = some p)
    (atSlot : src.versionPath (v.place src.root) (src.projection.bind (contentIn (evalAll σ v E.st))) p = some q)
    (hty : E.st.tyOf u.ver = some ty) :
    ∃ m, q = σ.slotsPath ty ++ [m] ∧ (u.whole = true → m = i) ∧ SegmentSlot E v u.ver ty m u.segment ∧
      ∀ s, u.span = some s → Int.ofNat m = s.1.val E.labels (E.mem v (evalAll σ v E.st)) + Int.ofNat i ∧
        Int.ofNat m < s.2.val E.labels (E.mem v (evalAll σ v E.st)) := by
  obtain ⟨b, t, r, c, m, hb, ht, rfl, after, span, whole, seg, _⟩ := held i p member
  rw [root] at hb
  rw [hb, versionPath_plain plain] at atSlot
  rw [hty] at ht
  have et := Option.some.inj ht
  subst t
  rw [path] at after
  have eq : (ty, r) = (c, σ.slotsPath c ++ [m]) := Option.some.inj after
  rw [Prod.mk.injEq] at eq
  exact ⟨m, (Option.some.inj atSlot).symm.trans (by rw [eq.1]; exact eq.2), whole, seg, span⟩

private theorem ZBound.atMost_val {a b : ZBound} (L : Labels) (g : String → Mem)
    (h : a.atMost b = true) : a.val L g ≤ b.val L g := by
  unfold ZBound.atMost at h
  rcases of_decide_eq_true h with rfl | ⟨ha, hb, la, lb, le⟩
  · exact Int.le_refl _
  · simpa only [ZBound.val, ha, hb, List.foldr_nil, la, lb, lenVal, Int.zero_add] using le

private theorem beside_slots {src target : RangeSource} {a b : RunAt} {es fs : List Place}
    {i j : Nat} {p p' : Place} {q q' : Path}
    (plain : src.projection = none) (other : target.projection = none) (root : src.root = target.root)
    (apart : separatedRuns src.root a b = true)
    (ha : RunHeld E v a es) (hb : RunHeld E v b fs)
    (hp : es[i]? = some p) (hp' : fs[j]? = some p')
    (hq : src.versionPath (v.place src.root) (src.projection.bind (contentIn (evalAll σ v E.st))) p = some q)
    (hq' : target.versionPath (v.place target.root) (target.projection.bind (contentIn (evalAll σ v E.st))) p' = some q') :
    q' ≠ [] ∧ ¬ q' <+: q ∧ ¬ q <+: q' := by
  unfold separatedRuns at apart
  split at apart
  · next l h x y left right =>
    obtain ⟨ra, rb, pa, pb, same, ends⟩ := of_decide_eq_true apart
    obtain ⟨_, ty, _, _, _, _, ht, _⟩ := ha _ _ hp
    obtain ⟨m, rfl, _, _, first⟩ := run_slot plain ra pa ha hp hq ht
    rw [same] at ht
    obtain ⟨n, rfl, _, _, second⟩ := run_slot other (rb.trans root) pb hb hp' hq' ht
    have h1 := first _ left
    have h2 := second _ right
    dsimp only at h1 h2
    have ne : m ≠ n := by
      have ni : 0 ≤ Int.ofNat i := Int.natCast_nonneg _
      have nj : 0 ≤ Int.ofNat j := Int.natCast_nonneg _
      intro eq
      subst n
      rcases ends with e | e <;>
        have le := ZBound.atMost_val E.labels (E.mem v (evalAll σ v E.st)) e <;> omega
    refine ⟨by simp, fun pre => ne ?_, fun pre => ne ?_⟩
    · simpa using (pre.eq_of_length (by simp)).symm
    · simpa using pre.eq_of_length (by simp)
  · cases apart

private theorem segment_ne (laws : StateLaws σ) {ty : σ.Ty} {ver : String} {m n i j : Nat}
    (ne : i ≠ j) (a : SegmentSlot E v ver ty m (some i)) (b : SegmentSlot E v ver ty n (some j)) :
    m ≠ n := by
  obtain ⟨tc, w, l, h, hc, hw, first, lo, hi⟩ := a i rfl
  obtain ⟨tc', w', x, y, hc', hw', second, low, high⟩ := b j rfl
  rw [hc] at hc'
  rw [hw] at hw'
  cases hc'
  cases hw'
  rcases Nat.lt_or_gt_of_ne ne with lt | gt
  · have le := laws.segment_order tc ty hc w i j l h x y lt first second
    omega
  · have le := laws.segment_order tc ty hc w j i x y l h gt second first
    omega

private theorem Base.beside_element (B : Base E v entry now hist) {src target : RangeSource}
    {w post : Owned} {i : Nat} {f : Place} {t : Path} {r : RunBase} {es ks : List Place} {p : Place} {q : Path} {x : String} {put : Option Owned}
    (apart : E.besideRun src target x (some i) = true)
    (addr : target.address σ (contentIndex (evalAll σ v E.st)) (v.place target.root)
      (target.projection.bind (contentIn (evalAll σ v E.st))) (contentIn (evalAll σ v E.st) target.ref)
      (E.st.tyOf target.ref) (some w) [.index x] = some (p, q))
    (write : q ≠ [] → w.writeAt q put = some post)
    (hs : contentIn (evalAll σ v E.st) src.ref = some (.range r es ks))
    (he : es[i]? = some f)
    (hi : src.versionPath (v.place src.root) (src.projection.bind (contentIn (evalAll σ v E.st))) f = some t) :
    post.at? t = w.at? t := by
  unfold Env.besideRun at apart
  split at apart <;> try contradiction
  next us ws hu hw =>
  obtain ⟨test, all⟩ := Bool.and_eq_true_iff.1 apart
  obtain ⟨plain, other, root⟩ := of_decide_eq_true test
  obtain ⟨_, _, _, eq, a, ma, ha⟩ := B.runs_held (c := []) rfl _ _ hu hs
  cases eq
  cases ht : contentIn (evalAll σ v E.st) target.ref with
  | none =>
    rw [ht] at addr
    exact (element_none (show target.elementAddress σ (contentIndex (evalAll σ v E.st)) (v.place target.root)
      (target.projection.bind (contentIn (evalAll σ v E.st))) none (E.st.tyOf target.ref) (some w)
      [.index x] = some (p, q) from addr)).elim
  | some cap =>
    obtain ⟨s, fs, ls, rfl, b, mb, hb⟩ := B.runs_held (c := []) rfl _ _ hw ht
    rw [ht] at addr
    obtain ⟨z, e, u, _, _, hz, _, hd, hu', _, eq, _, ⟨_, _, walk⟩, _⟩ := element_at (show
      target.elementAddress σ (contentIndex (evalAll σ v E.st)) (v.place target.root)
        (target.projection.bind (contentIn (evalAll σ v E.st))) (some (.range s fs ls))
        (E.st.tyOf target.ref) (some w) [.index x] = some (p, q) from addr)
    simp only [walkPath, Option.some.injEq, Prod.mk.injEq] at walk
    rw [← walk.1, List.append_nil] at eq
    subst q
    obtain ⟨d, hd', ed⟩ := Option.map_eq_some_iff.1
      (show fs[z.toNat]?.map Sum.inl = some (Sum.inl e) from hd)
    cases ed
    have sep := List.all_eq_true.1 (List.all_eq_true.1 all a ma) b mb
    have disjoint : u ≠ [] ∧ ¬ u <+: t ∧ ¬ t <+: u := by
      rcases Bool.or_eq_true_iff.1 sep with sep | test
      · rcases Bool.or_eq_true_iff.1 sep with runs | segments
        · exact beside_slots plain other root runs ha hb he hd' hi hu'
        unfold separatedSegments at segments
        split at segments
        · next s1 s2 first second =>
          obtain ⟨ra, rb, pa, pb, same, diff⟩ := of_decide_eq_true segments
          obtain ⟨_, ty, _, _, _, _, hty, _⟩ := ha _ _ he
          obtain ⟨m, mt, _, one, _⟩ := run_slot plain ra pa ha he hi hty
          rw [same] at hty one
          obtain ⟨n, nu, _, two, _⟩ := run_slot other (rb.trans root) pb hb hd' hu' hty
          rw [first] at one
          rw [second] at two
          have ne := segment_ne B.laws diff one two
          rw [mt, nu]
          refine ⟨by simp, fun pre => ne ?_, fun pre => ne ?_⟩
          · simpa using (pre.eq_of_length (by simp)).symm
          · simpa using pre.eq_of_length (by simp)
        · cases segments
      obtain ⟨both, skip⟩ := Bool.and_eq_true_iff.1 test
      obtain ⟨ra, rb, pa, pb, same, wa, wb, _⟩ := of_decide_eq_true both
      obtain ⟨j, lit, diff⟩ := (Option.any_eq_true _ _).1 skip
      have ix := Growing.LitIn.index B.wf v (Growing.litIndex_in E.st) _ _ lit
      rw [hz] at ix
      cases ix
      obtain ⟨_, ty, _, _, _, _, hty, _⟩ := ha _ _ he
      obtain ⟨m, mt, first, _⟩ := run_slot plain ra pa ha he hi hty
      rw [same] at hty
      obtain ⟨n, nu, second, _⟩ := run_slot other (rb.trans root) pb hb hd' hu' hty
      have ne : m ≠ n := by
        rw [first wa, second wb]
        simpa using diff
      rw [mt, nu]
      refine ⟨by simp, fun pre => ne ?_, fun pre => ne ?_⟩
      · simpa using (pre.eq_of_length (by simp)).symm
      · simpa using pre.eq_of_length (by simp)
    obtain ⟨ne, left, right⟩ := disjoint
    cases u with
    | nil => exact (ne rfl).elim
    | cons k tail => exact (setAt_reads _ _ _ _ _ (writeAt_some (write ne)).2).2 t left right

private theorem Base.projection_base (B : Base E v entry now hist) (src : RangeSource) (i : Nat) :
    ∀ fuel ver post, contentValue (evalAll σ v E.st) ver = some post →
    ∃ prior, contentValue (evalAll σ v E.st) (E.projectionBase src (some i) fuel ver) = some prior ∧
      ∀ r es ks f t, contentIn (evalAll σ v E.st) src.ref = some (.range r es ks) →
        es[i]? = some f →
        src.versionPath (v.place src.root) (src.projection.bind (contentIn (evalAll σ v E.st))) f = some t →
        post.at? t = prior.at? t
  | 0, _, post, hp => ⟨post, hp, by intros; rfl⟩
  | fuel + 1, ver, post, postEq => by
    rw [Env.projectionBase]
    split
    · next nm chosen other tv hv =>
      split
      · next nm' old target x y tc hc =>
        split
        · next apart =>
          obtain ⟨mv, rfl⟩ := node?_mem hv
          obtain ⟨mc, rfl⟩ := node?_mem hc
          have hpost : contentIn (evalAll σ v E.st) nm' = some (.owned post) := B.ver_content mv postEq
          have write := B.ver_content mc (Growing.contentValue_of hpost)
          simp only [nodeContent] at write
          obtain ⟨_, write⟩ := of_ite_some write
          obtain ⟨w, hw, write⟩ := rel_bind_some write
          obtain ⟨⟨p, q⟩, addr, write⟩ := rel_bind_some write
          obtain ⟨prior, found, keep⟩ := B.projection_base src i fuel old w hw
          refine ⟨prior, found, fun r es ks f t cap at_ path => ?_⟩
          refine Eq.trans (B.beside_element (put := contentValue (evalAll σ v E.st) y)
            apart addr (fun ne => ?_) cap at_ path) (keep r es ks f t cap at_ path)
          cases q with
          | nil => exact (ne rfl).elim
          | cons i rest =>
            obtain ⟨post', set, eq⟩ := rel_map_some (show
              (w.writeAt (i :: rest) (contentValue (evalAll σ v E.st) y)).map Held.owned = some (.owned post) from write)
            cases eq
            exact set
        · exact ⟨post, postEq, by intros; rfl⟩
      · exact ⟨post, postEq, by intros; rfl⟩
    · exact ⟨post, postEq, by intros; rfl⟩

theorem Base.projection_facts (B : Base E v entry now hist) {J : Interp}
    (hJ : Below E (frameOf σ E.st (evalAll σ v E.st) entry now hist) v (evalAll σ v E.st) J)
    {name ver : String} {src : RangeSource} {ty : σ.Ty}
    (hn : (⟨name, .val (.projection ver src), ty⟩ : SNode σ) ∈ E.st.nodes)
    {ls : List Lit} (h : projectionFacts E name ver src ty = .ok ls) : ∀ l ∈ ls, l.holds J := by
  intro l hl
  unfold projectionFacts at h
  split at h <;> try (cases h; cases hl)
  next nm chosen other tv hv =>
  split at h <;> try (cases h; cases hl)
  next nm' old target x y tc hc =>
  split at h <;> try (cases h; cases hl)
  next z arr hz _ =>
  split at h
  case isFalse => cases h; cases hl
  next test =>
  obtain ⟨verified, root, ref, parent, element, same⟩ := test
  obtain ⟨el, he⟩ := Option.isSome_iff_exists.1 element
  have ht := B.laws.same_ty _ _ same
  subst ty
  obtain ⟨r, hr, h⟩ := bind_ok h
  obtain ⟨t, ht, h⟩ := bind_ok h
  obtain ⟨a, ha, h⟩ := bind_ok h
  obtain ⟨b, hb, h⟩ := bind_ok h
  obtain ⟨ok, ho, h⟩ := bind_ok h
  cases pure_ok h
  rw [List.mem_singleton.1 hl, holds_under]
  intro good
  have present := holds_isOne.1 (good _ List.mem_cons_self)
  obtain ⟨k, _, hk⟩ := endAt_ok ho
  have R := B.reading hJ (c := []) rfl false
  rw [R.read hk, ver_mem hJ hr] at present
  change E.mem v (evalAll σ v E.st) name [.sub z, .sel k] = 1 at present
  refine eq_holds ?_
  rw [Affine.eval_var, Affine.eval_var, B.node_read hJ ht hb, B.key_val hJ ha]
  change E.versMem v (evalAll σ v E.st) r [.sub z] = _
  rw [Env.mem_ok v _ hr]
  change E.mem v (evalAll σ v E.st) name [.sub z] = _
  cases hs : contentValue (evalAll σ v E.st) name with
  | none =>
    have absent := congrFun (B.mem_fallback hn hs) [.sub z, .sel k]
    change E.mem v (evalAll σ v E.st) name [.sub z, .sel k] = 0 at absent
    rw [absent] at present
    contradiction
  | some sel =>
    have seen := B.mem_content hn hs
    dsimp only at seen
    rw [seen] at present ⊢
    have read := B.content hn hs
    simp only [nodeContent] at read
    obtain ⟨sel', read, eq⟩ := rel_map_some read
    cases eq
    cases postEq : contentValue (evalAll σ v E.st) ver with
    | none =>
      rw [postEq] at read
      cases cap : contentIn (evalAll σ v E.st) src.ref with
      | none => rw [cap] at read; cases read
      | some c => cases c <;> rw [cap] at read <;> cases read
    | some current =>
      rw [postEq] at read
      obtain ⟨post, earlier, keep⟩ := B.projection_base src z.toNat E.st.nodes.length ver current postEq
      rw [verified] at earlier
      obtain ⟨mv, rfl⟩ := node?_mem hv
      obtain ⟨mc, rfl⟩ := node?_mem hc
      have hpost : contentIn (evalAll σ v E.st) nm' = some (.owned post) := B.ver_content mv earlier
      have write := B.ver_content mc (Growing.contentValue_of hpost)
      simp only [nodeContent] at write
      obtain ⟨_, write⟩ := of_ite_some write
      obtain ⟨w, _, write⟩ := rel_bind_some write
      obtain ⟨⟨p, q⟩, addr, write⟩ := rel_bind_some write
      have written : post.at? q = contentValue (evalAll σ v E.st) y := by
        cases q with
        | nil =>
          have hc' : contentIn (evalAll σ v E.st) y = some (.owned post) := write
          exact (Growing.contentValue_of hc').symm
        | cons i rest =>
          obtain ⟨post', set, eq⟩ := rel_map_some (show
            (w.writeAt (i :: rest) (contentValue (evalAll σ v E.st) y)).map Held.owned = some (.owned post) from write)
          cases eq
          exact (setAt_reads _ _ _ _ _ (writeAt_some set).2).1
      have sameSrc : src = {target with locs := src.locs} := by
        cases src
        cases target
        simp only at root ref parent
        subst_vars
        rfl
      rw [sameSrc] at read keep
      have ix := Growing.LitIn.index B.wf v (Growing.litIndex_in E.st) _ _ hz
      obtain ⟨pos, ps, rfl, bound, part⟩ := projected_write ix addr written keep read
      obtain ⟨hel, _, _, slots⟩ := B.laws.projection_slots arr el he
      have slot := slots ps z
      rw [ite_eq_left ⟨pos, bound⟩] at slot
      obtain ⟨i, hi, path⟩ := Option.map_eq_some_iff.1 slot
      simp only [leaf, partStep, ObservationStep.part, hel, hi, path, part] at present ⊢
      cases hy : contentValue (evalAll σ v E.st) y with
      | none => simp [hy] at present
      | some val =>
        obtain ⟨m, hm, rfl⟩ := node_of_content (Growing.contentValue_some hy)
        rw [B.mem_content hm hy]
        rfl

/-- What a node's definition says of its integers holds. -/
theorem Base.node_facts (B : Base E v entry now hist) {J : Interp} (hJ : Below E (frameOf σ E.st (evalAll σ v E.st) entry now hist) v (evalAll σ v E.st) J) {n : SNode σ}
    (hn : n ∈ E.st.nodes) {ls : List Lit} (h : nodeFacts E n = .ok ls) : ∀ l ∈ ls, l.holds J := by
  obtain ⟨name, kind, ty⟩ := n
  unfold nodeFacts at h
  dsimp only at h
  split at h
  · next b s z =>
    split at h
    · next hr =>
      obtain ⟨n, hver, h⟩ := bind_ok h
      obtain ⟨a, ha, h⟩ := bind_ok h
      cases pure_ok h
      intro l hl
      rw [List.mem_singleton.1 hl]
      have hc : contentIn (evalAll σ v E.st) name = some (.owned (.int b s z)) :=
        (Growing.node_content B.wf v hn).trans (by
          simp only [evalNode, nodeContent, Option.filter_some, hr, ↓reduceIte])
      refine eq_holds ?_
      rw [Der.Affine.eval_var, Der.Affine.eval_ofConst, B.node_read hJ hver ha]
      exact B.mem_content hn (Growing.contentValue_of hc) []
    · cases h
      intro l hl
      cases hl
  · next x m =>
    obtain ⟨n, hver, h⟩ := bind_ok h
    obtain ⟨w0, hw0, h⟩ := bind_ok h
    obtain ⟨a, ha, h⟩ := bind_ok h
    obtain ⟨b, hb, h⟩ := bind_ok h
    cases pure_ok h
    intro l hl
    rw [List.mem_singleton.1 hl]
    refine eq_holds ?_
    obtain ⟨k, hk, hbv⟩ := B.node_end hJ hw0 hb
    rw [Der.Affine.eval_var, Der.Affine.eval_var, B.node_read hJ hver ha, hbv]
    cases hv : contentValue (evalAll σ v E.st) name with
    | none =>
      refine (congrFun (B.mem_fallback hn hv) []).trans ?_
      simp only [fallback, Env.copyOf, Option.filter_none, hk]
    | some w1 =>
      have h1 := B.content hn hv
      simp only [nodeContent] at h1
      split at h1
      · next wx tx hx ht =>
        obtain ⟨z, hz, he⟩ := rel_map_some h1
        cases he
        refine (B.mem_content hn hv []).trans ?_
        have hl := labelAt_spec hk
        rw [B.mem_named hx ht, leaf_end k (by simp only [partStep, hl])]
        simp only [endLeaf, hl, hz, Option.getD_some, leaf, intLeaf]
      · cases h1
  · next tag fields =>
    split at h
    · obtain ⟨n, hver, h⟩ := bind_ok h
      obtain ⟨a, ha, h⟩ := bind_ok h
      cases pure_ok h
      intro l hl
      rw [List.mem_singleton.1 hl]
      refine eq_holds ?_
      obtain ⟨k, hk, hav⟩ := B.node_end hJ hver ha
      rw [Der.Affine.eval_var, Der.Affine.eval_ofConst, hav]
      cases hv : contentValue (evalAll σ v E.st) name with
      | none =>
        refine (congrFun (B.mem_fallback hn hv) [.sel k]).trans ?_
        simp only [fallback, Env.copyOf, Option.filter_none, hk, Option.any_some, decide_true, ↓reduceIte]
      | some w1 =>
        have h1 := B.content hn hv
        simp only [nodeContent] at h1
        obtain ⟨ws, _, he⟩ := rel_map_some h1
        cases he
        refine (B.mem_content hn hv [.sel k]).trans ?_
        have hl := labelAt_spec hk
        rw [leaf_end k (by simp only [partStep, hl])]
        simp only [endLeaf, hl, Owned.tag?, Option.getD_some]
    · cases h
      intro l hl
      cases hl
  · exact B.projection_facts hJ hn h
  · exact B.count_facts hJ hn h
  · exact B.count_facts hJ hn h
  · cases h
    intro l hl
    cases hl

/-- Where a computed truth value was computed it is the truth of the relation it
states. -/
theorem Base.opened_at (B : Base E v entry now hist) {n : SNode σ} (hn : n ∈ E.st.nodes) {c : Cond}
    (h : c ∈ E.openedAt n) (hv : v.holds c = true) :
    ∃ b, contentValue (evalAll σ v E.st) n.name = some (Owned.bool b) ∧
      evalRel σ.toRelSetting (frameOf σ E.st (evalAll σ v E.st) entry now hist) (E.states n) = some b := by
  unfold Env.openedAt at h
  split at h
  · cases h
  · next ho =>
    have ho' : E.opens n = true := by simpa using ho
    refine B.opened hv hn ho' ?_
    split at h
    · next hval =>
      rw [List.mem_singleton.1 h]
      exact hval
    · obtain ⟨f, hf, rfl⟩ := List.mem_map.1 (List.mem_eraseDups.1 h)
      obtain ⟨hf, both⟩ := List.mem_filter.1 hf
      rw [Bool.and_eq_true] at both
      unfold Env.valued
      rw [Bool.or_eq_true]
      refine Or.inr (List.any_eq_true.2 ⟨f, hf, ?_⟩)
      rw [Bool.and_eq_true, Bool.and_eq_true]
      exact ⟨⟨both.1, List.all_eq_true.2 fun t ht => by simpa using ht⟩, both.2⟩

/-- The atom of a relation has the variant the relation gives. -/
theorem Base.truth_holds (B : Base E v entry now hist) {J : Interp} (hJ : Below E (frameOf σ E.st (evalAll σ v E.st) entry now hist) v (evalAll σ v E.st) J) {n : SNode σ}
    {ts : List Der.TruthDef} (h : truthTr E n = .ok ts) : ∀ t ∈ ts, t.holds J := by
  unfold truthTr at h
  intro t ht
  obtain ⟨_, _, h⟩ := tr_mapM_mem h ht
  obtain ⟨x, _, h⟩ := bind_ok h
  obtain ⟨tag, htag, h⟩ := bind_ok h
  cases pure_ok h
  rcases B.holds_val hJ htag with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inr ⟨fun h3 => (Der.Lit.holds_neg J _).1 h3 h1, h2⟩
  · exact Or.inl ⟨(Der.Lit.holds_neg J _).2 h1, h2⟩

/-- A truth value has the tag of its relation's atom where it was computed. -/
theorem Base.tag_facts (B : Base E v entry now hist) {J : Interp} (hJ : Below E (frameOf σ E.st (evalAll σ v E.st) entry now hist) v (evalAll σ v E.st) J) {n : SNode σ}
    (hn : n ∈ E.st.nodes) {fs : List (List Lit × Lit)} (h : tagTr E n = .ok fs) :
    ∀ g ∈ fs, (∀ c ∈ g.1, Lit.holds J c) → g.2.holds J := by
  unfold tagTr at h
  intro g hg hcs
  obtain ⟨c, hc, h⟩ := tr_mapM_mem h hg
  obtain ⟨ls, hls, h⟩ := bind_ok h
  obtain ⟨x, hver, h⟩ := bind_ok h
  obtain ⟨a, ha, h⟩ := bind_ok h
  obtain ⟨y, hy, h⟩ := bind_ok h
  obtain ⟨tag, htag, h⟩ := bind_ok h
  cases pure_ok h
  have hv := (B.cond_iff hJ hls).1 hcs
  obtain ⟨b, hw, hrel⟩ := B.opened_at hn hc hv
  have hlit := ((relTr_den B.laws (B.reading hJ hv false) _ y hy).truth (.inl rfl) b hrel).1
  refine eq_holds ?_
  rw [Der.Affine.eval_var, Der.Affine.eval_var, B.tag_val hJ hn hw hver ha]
  rcases B.holds_val hJ htag with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h2, hlit.1 h1]
    rfl
  · cases b with
    | true => exact absurd (hlit.2 rfl) h1
    | false =>
      rw [h2]
      rfl

theorem filter_again {α : Type} (p : α → Bool) (o : Option α) : (o.filter p).filter p = o.filter p := by
  cases o with
  | none => rfl
  | some a => cases h : p a <;> simp [Option.filter, h]

/-- The length read through a joined reference is its element count where the
read holds a value. -/
theorem Base.guarded_facts (B : Base E v entry now hist) {J : Interp} (hJ : Below E (frameOf σ E.st (evalAll σ v E.st) entry now hist) v (evalAll σ v E.st) J) {n : SNode σ}
    (hn : n ∈ E.st.nodes) {fs : List (List Lit × Lit)} (h : guardedTr E n = .ok fs) :
    ∀ g ∈ fs, (∀ c ∈ g.1, Lit.holds J c) → g.2.holds J := by
  obtain ⟨name, kind, ty⟩ := n
  unfold guardedTr at h
  dsimp only at h
  split at h
  · next ts y =>
    split at h
    · next x r ty' hy =>
      split at h
      · next hc =>
        rw [Bool.and_eq_true, Bool.and_eq_true] at hc
        obtain ⟨⟨hty, hd⟩, hv⟩ := hc
        have hty := B.laws.same_ty _ _ hty
        subst hty
        obtain ⟨hm, hx⟩ := node?_mem hy
        have hx : x = y := hx
        intro g hg _
        obtain ⟨k, hk, h1⟩ := bind_ok h
        obtain ⟨k', hk', h1⟩ := bind_ok h1
        obtain ⟨a, ha, h1⟩ := bind_ok h1
        obtain ⟨b, hb, h1⟩ := bind_ok h1
        cases pure_ok h1
        cases List.mem_singleton.1 hg
        have hactive : activeChoice v (evalAll σ v E.st) ts = true := by
          have hval := B.valued_content (c := []) rfl hn rfl hv
          rw [Growing.node_content B.wf v hn] at hval
          cases ha : activeChoice v (evalAll σ v E.st) ts with
          | true => rfl
          | false => simp [evalNode, nodeContent, ha] at hval
        have hcont : contentIn (evalAll σ v E.st) name = contentIn (evalAll σ v E.st) x := by
          have h2 := Growing.node_content B.wf v hn
          have h3 := Growing.node_content B.wf v hm
          dsimp only at h2 h3
          rw [hx] at h3 ⊢
          simp only [evalNode, nodeContent, hactive, ↓reduceIte] at h2
          rw [h2, h3]
          unfold evalNode
          exact filter_again _ _
        refine eq_holds ?_
        rw [Der.Affine.eval_var, Der.Affine.eval_var, B.count_read hJ hn rfl hd hk ha,
          B.count_read hJ hm rfl hd hk' hb]
        simp only [frameHeld, hcont]
      · cases h
        intro g hg
        cases hg
    · cases h
      intro g hg
      cases hg
  · cases h
    intro g hg
    cases hg

theorem Base.link_holds (B : Base E v entry now hist) {J : Interp} (hJ : Below E (frameOf σ E.st (evalAll σ v E.st) entry now hist) v (evalAll σ v E.st) J)
    (hr : ∀ n ∈ E.reached, n ∈ E.st.nodes) : ∀ g ∈ E.links, (∀ c ∈ g.1, Lit.holds J c) → g.2.holds J := by
  intro g hg
  obtain ⟨n, hn, h⟩ := List.mem_flatMap.1 hg
  rcases List.mem_append.1 h with h | h
  · cases ht : tagTr E n with
    | error m => rw [ht] at h; cases h
    | ok l =>
      rw [ht] at h
      exact B.tag_facts hJ (hr n hn) ht g h
  · cases ht : guardedTr E n with
    | error m => rw [ht] at h; cases h
    | ok l =>
      rw [ht] at h
      exact B.guarded_facts hJ (hr n hn) ht g h

/-! ## The atoms of conditions -/

theorem Base.condFact_holds (B : Base E v entry now hist) {J : Interp} (hJ : Below E (frameOf σ E.st (evalAll σ v E.st) entry now hist) v (evalAll σ v E.st) J) {cond : Cond}
    {c ls : List Lit} (h : condFact E cond = .ok (c, ls)) (hc : ∀ d ∈ c, d.holds J) : ∀ l ∈ ls, l.holds J := by
  unfold condFact at h
  obtain ⟨c', hcnd, h⟩ := bind_ok h
  obtain ⟨ls', hls, h⟩ := bind_ok h
  cases pure_ok h
  have hv := (B.cond_iff hJ hcnd).1 hc
  unfold givenTr at hls
  split at hls
  · cases hls
    intro l hl
    cases hl
  · obtain ⟨a, ha, rfl⟩ := map_ok hls
    intro l hl
    have h2 : J.val a = if v.holds cond then 1 else 0 := B.key_val hJ ha
    rw [hv] at h2
    rw [List.mem_singleton.1 hl]
    exact holds_isOne.2 h2

theorem Base.joined_holds (B : Base E v entry now hist) {J : Interp} (hJ : Below E (frameOf σ E.st (evalAll σ v E.st) entry now hist) v (evalAll σ v E.st) J)
    {e : Cond × String × List Nat} {c ls : List Lit} (h : joinedFact E e = .ok (c, ls))
    (hc : ∀ d ∈ c, d.holds J) : ∀ l ∈ ls, l.holds J := by
  unfold joinedFact at h
  split at h
  · exact B.condFact_holds hJ h hc
  · cases h
    intro l hl
    cases hl

/-! ## Which nodes hold a value -/

theorem Base.exLe_holds (B : Base E v entry now hist) {J : Interp} (hJ : Below E (frameOf σ E.st (evalAll σ v E.st) entry now hist) v (evalAll σ v E.st) J) {x y : String}
    {l : Lit} (h : exLe E x y = .ok l) (hxy : (contentValue (evalAll σ v E.st) x).isSome = true → (contentValue (evalAll σ v E.st) y).isSome = true) :
    l.holds J := by
  unfold exLe at h
  obtain ⟨a, ha, h⟩ := bind_ok h
  obtain ⟨b, hb, h⟩ := bind_ok h
  cases pure_ok h
  simp only [Lit.holds, Der.Affine.sub_def, Der.Affine.eval_sub, Der.Affine.eval_var, B.ex_val hJ ha, B.ex_val hJ hb]
  cases hx : (contentValue (evalAll σ v E.st) x).isSome with
  | false => cases (contentValue (evalAll σ v E.st) y).isSome <;> decide
  | true =>
    have h1 := hxy hx
    generalize (contentValue (evalAll σ v E.st) y).isSome = b at h1 ⊢
    subst h1
    decide

theorem Base.exAll_hold (B : Base E v entry now hist) {J : Interp} (hJ : Below E (frameOf σ E.st (evalAll σ v E.st) entry now hist) v (evalAll σ v E.st) J) {x : String}
    {ys : List String} {fs : List (List Lit × Lit)}
    (h : ys.mapM (fun y => (exLe E x y).map (([] : List Lit), ·)) = .ok fs)
    (hxy : ∀ y ∈ ys, (contentValue (evalAll σ v E.st) x).isSome = true → (contentValue (evalAll σ v E.st) y).isSome = true) :
    ∀ g ∈ fs, (∀ c ∈ g.1, Lit.holds J c) → g.2.holds J := by
  intro g hg _
  obtain ⟨y, hy, h1⟩ := tr_mapM_mem h hg
  obtain ⟨l, hl, rfl⟩ := map_ok h1
  exact B.exLe_holds hJ hl (hxy y hy)

theorem isSome_of {memo : List (String × Option Held)} {x : String} {w : Owned}
    (h : contentIn memo x = some (.owned w)) : (contentValue memo x).isSome = true := by
  rw [Growing.contentValue_of h]
  rfl

theorem Base.ex_facts (B : Base E v entry now hist) {J : Interp} (hJ : Below E (frameOf σ E.st (evalAll σ v E.st) entry now hist) v (evalAll σ v E.st) J) {n : SNode σ}
    (hn : n ∈ E.st.nodes) {fs : List (List Lit × Lit)} (h : exTr E n = .ok fs) :
    ∀ g ∈ fs, (∀ c ∈ g.1, Lit.holds J c) → g.2.holds J := by
  -- what a node with a value takes it from
  have take : ∀ {P : Prop}, (∀ w, nodeContent σ v (evalAll σ v E.st) E.st.tyOf n = some (.owned w) → P) →
      (contentValue (evalAll σ v E.st) n.name).isSome = true → P := by
    intro P hP hs
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 hs
    exact hP w (B.content hn hw)
  obtain ⟨name, kind, ty⟩ := n
  unfold exTr at h
  dsimp only at h
  split at h
  · cases h
    intro g hg
    cases hg
  · split at h
    · next y path =>
      refine B.exAll_hold hJ h fun z hz => take fun w hw => ?_
      rw [List.mem_singleton.1 hz]
      simp only [nodeContent, readContent] at hw
      split at hw
      · exact isSome_of hw
      · obtain ⟨w0, h0, _⟩ := rel_bind_some hw
        rw [h0]
        rfl
    · next ts y =>
      refine B.exAll_hold hJ h fun z hz => take fun w hw => ?_
      rw [List.mem_singleton.1 hz]
      simp only [nodeContent] at hw
      split at hw
      · exact isSome_of hw
      · cases hw
    · next y m =>
      refine B.exAll_hold hJ h fun z hz => take fun w hw => ?_
      rw [List.mem_singleton.1 hz]
      simp only [nodeContent] at hw
      split at hw
      · next h0 _ =>
        rw [h0]
        rfl
      · cases hw
    · next y =>
      refine B.exAll_hold hJ h fun z hz => take fun w hw => ?_
      rw [List.mem_singleton.1 hz]
      simp only [nodeContent] at hw
      exact isSome_of hw
    · next tag fields =>
      refine B.exAll_hold hJ h fun z hz => take fun w hw => ?_
      simp only [nodeContent] at hw
      obtain ⟨ws, hws, _⟩ := rel_map_some hw
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hz
      obtain ⟨u, _, hu⟩ := mapM_at hws hi
      rw [hu]
      rfl
    · next old place w0 =>
      refine B.exAll_hold hJ h fun z hz hs => ?_
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 hs
      by_cases hne : place = []
      · subst hne
        have h1 := B.content hn hw
        simp only [nodeContent, List.isEmpty_nil, ↓reduceIte] at h1
        cases w0 with
        | value y =>
          have h2 : z = y := by simpa using hz
          subst h2
          exact isSome_of h1
        | effect => simp at hz
        | consumed => simp at hz
      · obtain ⟨o1, _, _, _, y, h3, _, _, _, h4⟩ := B.written hn hw hne
        rcases List.mem_append.1 hz with hz | hz
        · split at hz
          · cases hz
          · rw [List.mem_singleton.1 hz, h3]
            rfl
        · cases w0 with
          | value y =>
            obtain ⟨yv, _, h5⟩ := h4 y rfl
            rw [List.mem_singleton.1 hz, h5]
            rfl
          | effect => cases hz
          | consumed => cases hz
    · next j ins =>
      split at h
      · intro g hg hc
        obtain ⟨⟨y, i⟩, hm, h1⟩ := tr_mapM_mem h hg
        dsimp only at h1
        obtain ⟨a, ha, h1⟩ := bind_ok h1
        obtain ⟨l, hl, h1⟩ := bind_ok h1
        cases pure_ok h1
        have hy := List.mk_mem_zipIdx_iff_getElem?.1 hm
        have hlt : i < E.arity j := Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.1 hy).1 (arity_joined hn)
        have hsel := hc _ (List.mem_singleton.2 rfl)
        have hav : J.val a = (E.joinVal v j : Int) := B.key_val hJ ha
        simp only [Lit.holds, Der.Affine.sub_def, Der.Affine.eval_sub, Der.Affine.eval_var,
          Der.Affine.eval_ofConst, hav] at hsel
        have htook := (joinVal_iff (E := E) (v := v) hlt).1 (by omega)
        refine B.exLe_holds hJ hl (take fun w hw => ?_)
        have hw' : contentIn (evalAll σ v E.st) y = some (.owned w) := by
          simpa only [nodeContent, htook, hy] using hw
        exact isSome_of hw'
      · cases h
    · next c choice chosen other =>
      intro g hg hc
      obtain ⟨i, _, h1⟩ := tr_mapM_mem h hg
      obtain ⟨a, ha, h1⟩ := bind_ok h1
      obtain ⟨l, hl, h1⟩ := bind_ok h1
      cases pure_ok h1
      have hsel := hc _ (List.mem_singleton.2 rfl)
      have hav : J.val a = (E.selectVal v (evalAll σ v E.st) name : Int) := B.key_val hJ ha
      simp only [Lit.holds, Der.Affine.sub_def, Der.Affine.eval_sub, Der.Affine.eval_var,
        Der.Affine.eval_ofConst, hav] at hsel
      have hsel' : E.selectVal v (evalAll σ v E.st) name = i := by omega
      have hnode : E.st.node? name = some ⟨name, .ver (.cond c choice chosen other), ty⟩ := node?_of_mem B.names hn
      simp only [Env.selectVal, hnode] at hsel'
      refine B.exLe_holds hJ hl (take fun w hw => ?_)
      simp only [nodeContent] at hw
      cases hb : v.holds c && choiceHolds (evalAll σ v E.st) choice with
      | true =>
        rw [hb] at hsel' hw
        have h0 : i = 0 := hsel'.symm
        subst h0
        exact isSome_of hw
      | false =>
        rw [hb] at hsel' hw
        simp only [Bool.false_eq_true, ↓reduceIte] at hsel' hw
        subst hsel'
        exact isSome_of hw
    · cases h
      intro g hg
      cases hg

/-- If a copied part has a value, its source has one too. -/
theorem Base.copyOf_isSome (B : Base E v entry now hist) {n : SNode σ} (hn : n ∈ E.st.nodes) {c : String × SPath}
    (h : E.copyOf n = some c) (hs : (contentValue (evalAll σ v E.st) n.name).isSome = true) :
    (contentValue (evalAll σ v E.st) c.1).isSome = true := by
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 hs
  have content := B.content hn hw
  unfold Env.copyOf at h
  obtain ⟨h1, _⟩ := Option.filter_eq_some_iff.1 h
  obtain ⟨name, kind, ty⟩ := n
  dsimp only at h1
  split at h1
  · cases h1
    simp only [nodeContent, readContent] at content
    split at content
    · exact isSome_of content
    · obtain ⟨w0, h0, _⟩ := rel_bind_some content
      exact Option.isSome_iff_exists.2 ⟨w0, h0⟩
  · have impossible : (none : Option Held) = some (.owned w) := content
    cases impossible
  · cases h1
    simp only [nodeContent] at content
    exact isSome_of content
  · cases h1

theorem Base.copied_isSome (B : Base E v entry now hist) : ∀ (n : Nat) (x y : String), y ∈ E.copied n x →
    (contentValue (evalAll σ v E.st) x).isSome = true → (contentValue (evalAll σ v E.st) y).isSome = true := by
  intro n
  induction n with
  | zero =>
    intro x y hy hs
    unfold Env.copied at hy
    rw [List.mem_singleton.1 hy]
    exact hs
  | succ n ih =>
    intro x y hy hs
    unfold Env.copied at hy
    rcases List.mem_cons.1 hy with rfl | tail
    · exact hs
    · split at tail
      · next c hc =>
        obtain ⟨m, hm, hcm⟩ := rel_bind_some hc
        obtain ⟨hmem, hname⟩ := node?_mem hm
        rw [← hname] at hs
        exact ih c.1 y tail (B.copyOf_isSome hmem hcm hs)
      · cases tail

theorem Base.present_holds (B : Base E v entry now hist) {J : Interp} (hJ : Below E (frameOf σ E.st (evalAll σ v E.st) entry now hist) v (evalAll σ v E.st) J) {fact : Fact}
    (hf : fact ∈ E.st.facts) {c ls : List Lit} (h : presentTr E fact = .ok (c, ls)) (hc : ∀ d ∈ c, d.holds J) :
    ∀ l ∈ ls, l.holds J := by
  unfold presentTr at h
  split at h
  · next hs =>
    rw [Bool.and_eq_true] at hs
    obtain ⟨c', hcnd, h⟩ := bind_ok h
    cases pure_ok h
    intro l hl
    obtain ⟨x, hx, hl⟩ := List.mem_flatMap.1 hl
    split at hl
    · next hval =>
      rw [Bool.and_eq_true] at hval
      obtain ⟨y, hy, he⟩ := List.mem_filterMap.1 hl
      obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 he
      obtain ⟨k, h2, h3⟩ := findAt_spec ha
      rw [Key.same_eq h3] at h2
      have h4 : J.val a = if (contentValue (evalAll σ v E.st) y).isSome then 1 else 0 := by
        rw [B.key_at hJ h2]
        simp only [keyVal, B.holder_value]
      obtain ⟨n, hn, rfl, sv, hk⟩ := isVal_mem hval.1
      have h5 := (B.facts fact hf ((B.cond_iff hJ hcnd).1 hc)).2 (beq_iff_eq.1 hs.1) n.name hx hval.1
      obtain ⟨hh, h6⟩ := Option.isSome_iff_exists.1 h5
      have h7 : frameHeld σ (evalAll σ v E.st) n = some hh := by
        unfold frameHeld
        rw [h6]
      have hdd := hval.2
      rw [tyOf_of_mem B.names hn, Option.bind_some] at hdd
      obtain ⟨w, rfl⟩ := owned_of_default hdd (B.held_inRange hn hk h7)
      rw [holds_exists, h4, B.copied_isSome _ _ _ hy (isSome_of h6)]
      exact Int.le_refl _
    · cases hl
  · cases pure_ok h
    intro l hl
    cases hl

private theorem part_type_of_step {L : Labels} {s : Der.Step} {val : Nat → Int}
    {w : Owned} {ty t : σ.Ty} {step : ObservationStep} {path : Path}
    (h : partStep L (s.val val) = some step) (part : step.part σ w ty = some (path, t)) :
    readPartTy σ L ty s = some t := by
  cases s with
  | sub e =>
    simp only [Der.Step.val, partStep, Option.some.injEq] at h
    subst step
    cases he : σ.element ty <;> cases hk : σ.slot ty w (e.eval val) <;>
      simp [ObservationStep.part, he, hk] at part
    simp [readPartTy, he, part.2]
  | sel i =>
    cases hi : L[i]? with
    | none => simp [Der.Step.val, partStep, hi] at h
    | some label =>
      cases label <;> simp [Der.Step.val, partStep, hi] at h
      · subst step
        simp only [ObservationStep.part] at part
        obtain ⟨⟨_, _⟩, ht, he⟩ := rel_map_some part
        cases he
        simp [readPartTy, hi, ht]
      · subst step
        simp only [ObservationStep.part] at part
        split at part
        · next vs i el _ hp =>
          split at part <;> cases part
          simp [readPartTy, hi, hp]
        · cases part

/-- A nonzero answer below a path entails that the path reaches a value. -/
private theorem leaf_enclosing {L : Labels} {val : Nat → Int} {n : Nat}
    (hn : L[n]? = some .present) (p : List Der.Step) (q : List PathVal) (w : Owned) (ty : σ.Ty)
    (plain : plainPart σ L ty p = true)
    (hit : leaf σ L (p.map (Der.Step.val val) ++ q ++ [.sel n]) w ty = 1) :
    leaf σ L (p.map (Der.Step.val val) ++ [.sel n]) w ty = 1 := by
  induction p generalizing w ty with
  | nil =>
    simp only [plainPart, Bool.and_eq_true, Option.isNone_iff_eq_none] at plain
    simp [leaf, partStep, endLeaf, hn, inTypeRange, plain.1, plain.2]
  | cons s p ih =>
    simp only [List.map_cons, List.cons_append, leaf] at hit ⊢
    cases hs : partStep L (s.val val) with
    | none => simp [hs] at hit
    | some step =>
      cases hpart : step.part σ w ty with
      | none => simp [hs, hpart] at hit
      | some pair =>
        obtain ⟨path, t⟩ := pair
        cases hw : w.at? path with
        | none => simp [hs, hpart, hw] at hit
        | some next =>
          simp only [hs, hpart, hw] at hit ⊢
          simp only [plainPart, part_type_of_step hs hpart, Option.any_some] at plain
          exact ih next t plain hit

theorem Base.enclosing_holds (B : Base E v entry now hist) {J : Interp} {f : RelFrame σ.toRelSetting}
    (hJ : Below E f v (evalAll σ v E.st) J) (R : Reading E {} f J)
    {x : String} {o : Nat × List Der.Step} {a : Nat}
    (hx : (contentValue (evalAll σ v E.st) x).isSome = true)
    (ha : E.endAt {} o.1 o.2 .present = .ok a) (hit : J.val a = 1)
    {l : Lit} (hl : l ∈ E.enclosing x o) : l.holds J := by
  unfold Env.enclosing at hl
  split at hl
  · next y hy =>
    split at hl
    · next copied =>
      split at hl
      · next ty ht =>
        obtain ⟨k, _, hk⟩ := List.mem_filterMap.1 hl
        dsimp only at hk
        split at hk
        · next plain =>
          obtain ⟨b, hb, rfl⟩ := rel_map_some hk
          have hb' : E.endAt {} o.1 (o.2.take k) .present = .ok b := by
            cases h : E.endAt {} o.1 (o.2.take k) .present <;> rw [h] at hb <;> cases hb
            rfl
          obtain ⟨n, hn, hr⟩ := endAt_ok ha
          obtain ⟨m, hm, hr'⟩ := endAt_ok hb'
          rw [hn] at hm
          cases hm
          obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 (B.copied_isSome _ _ _ (by simpa using copied) hx)
          have mem : ∀ q, J.mem o.1 q = leaf σ E.labels q w ty := by
            intro q
            rw [hJ.mem, Env.versMem, hy]
            exact B.mem_named hw ht q
          rw [R.read hr, mem, List.map_append] at hit
          rw [holds_isOne, R.read hr', mem, List.map_append]
          refine leaf_enclosing (val := J.val) (labelAt_spec hn) (o.2.take k)
            ((o.2.drop k).map (Der.Step.val J.val)) w ty plain ?_
          rw [← List.map_append, List.take_append_drop]
          exact hit
        · cases hk
      · cases hl
    · cases hl
  · cases hl

theorem Base.copied_holds (B : Base E v entry now hist) {J : Interp} (hJ : Below E (frameOf σ E.st (evalAll σ v E.st) entry now hist) v (evalAll σ v E.st) J) {fact : Fact}
    (hf : fact ∈ E.st.facts) {c ls : List Lit} (h : copiedTr E fact = .ok (c, ls)) (hc : ∀ d ∈ c, d.holds J) :
    ∀ l ∈ ls, l.holds J := by
  unfold copiedTr at h
  split at h
  · next hs =>
    rw [Bool.and_eq_true] at hs
    obtain ⟨c', hcnd, h⟩ := bind_ok h
    obtain ⟨lss, hlss, h⟩ := bind_ok h
    cases pure_ok h
    intro l hl
    obtain ⟨l1, hl1, hl⟩ := List.mem_flatten.1 hl
    obtain ⟨x, hx, h1⟩ := tr_mapM_mem hlss hl1
    split at h1
    · next hval =>
      rw [Bool.and_eq_true] at hval
      obtain ⟨o, ho, h1⟩ := bind_ok h1
      split at h1
      · cases pure_ok h1
        cases hl
      · obtain ⟨a, ha, h1⟩ := bind_ok h1
        cases pure_ok h1
        obtain ⟨n, hn, rfl, sv, hk⟩ := isVal_mem hval.1
        have h5 := (B.facts fact hf ((B.cond_iff hJ hcnd).1 hc)).2 (beq_iff_eq.1 hs.1) n.name hx hval.1
        obtain ⟨hh, h6⟩ := Option.isSome_iff_exists.1 h5
        have h7 : frameHeld σ (evalAll σ v E.st) n = some hh := by
          unfold frameHeld
          rw [h6]
        have hdd := hval.2
        rw [tyOf_of_mem B.names hn, Option.bind_some] at hdd
        have hrange := B.held_inRange hn hk h7
        obtain ⟨w, rfl⟩ := owned_of_default hdd hrange
        have hsub : Sub σ E.labels J o.1 (o.2.map (Der.Step.val J.val)) w n.ty :=
          B.named_sub hJ hn h6 ho
        have R := (reading_of B (C := {}) (g := frameOf σ E.st (evalAll σ v E.st) entry now hist)
          { hJ with
            cond := rfl
            frame := rfl
            bound := fun _ => rfl
            locals := fun _ h => by cases h
            read := fun _ h => by cases h }).toReading
        have hit : J.val a = 1 := by rw [R.present ha hsub, ite_eq_left hrange]
        rcases List.mem_cons.1 hl with rfl | enclosed
        · exact holds_isOne.2 hit
        · exact B.enclosing_holds hJ R (isSome_of h6) ha hit enclosed
    · cases pure_ok h1
      cases hl
  · cases pure_ok h
    intro l hl
    cases hl

/-! ## Types and measures -/

/-- The part a name known to hold a value of its type is a copy of is
present. -/
theorem Base.typed_copies (B : Base E v entry now hist) {J : Interp}
    (hJ : Below E (frameOf σ E.st (evalAll σ v E.st) entry now hist) v (evalAll σ v E.st) J) {ls : List Lit}
    (h : typedCopies E = .ok ls) : ∀ l ∈ ls, l.holds J := by
  unfold typedCopies at h
  split at h
  · obtain ⟨lss, hlss, h⟩ := bind_ok h
    cases pure_ok h
    intro l hl
    obtain ⟨l1, hl1, hl⟩ := List.mem_flatten.1 hl
    obtain ⟨x, hx, h1⟩ := tr_mapM_mem hlss hl1
    obtain ⟨hx, hval⟩ := List.mem_filter.1 hx
    split at h1
    · next o ho =>
      split at h1
      · cases h1
        cases hl
      · obtain ⟨n, hn, rfl, hk⟩ := isVal_mem hval
        obtain ⟨w, hw, ht⟩ := B.typed n.name hx n (node?_of_mem B.names hn) hk
        have R := (B.reading hJ (c := []) rfl false).toReading
        rw [tyOf_of_mem B.names hn] at h1
        exact presentFacts_hold B.laws R h1 ht (B.named_sub hJ hn (Growing.contentValue_some hw) ho) l hl
    · cases h1
      cases hl
  · cases pure_ok h
    intro l hl
    cases hl

theorem Base.typed_facts (B : Base E v entry now hist) {J : Interp} (hJ : Below E (frameOf σ E.st (evalAll σ v E.st) entry now hist) v (evalAll σ v E.st) J) {ls : List Lit}
    (h : typedFacts E = .ok ls) : ∀ l ∈ ls, l.holds J := by
  unfold typedFacts at h
  obtain ⟨rs, hrs, h⟩ := bind_ok h
  obtain ⟨es, hes, h⟩ := bind_ok h
  obtain ⟨cs, hcs, h⟩ := bind_ok h
  cases pure_ok h
  intro l hl
  rcases List.mem_append.1 hl with hl | hl
  case inr => exact B.typed_copies hJ hcs l hl
  rcases List.mem_append.1 hl with hl | hl
  rcases List.mem_append.1 hl with hl | hl
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hl
    obtain ⟨r, hr, hy'⟩ := skipAll_mem hrs y hy
    obtain ⟨x, _, hr⟩ := List.mem_flatMap.1 hr
    have ht : evalRel σ.toRelSetting (frameOf σ E.st (evalAll σ v E.st) entry now hist) r = some true := by
      split at hr
      · next name sv ty hnode =>
        obtain ⟨hn, hname⟩ := node?_mem hnode
        obtain ⟨s, hs, he⟩ := List.mem_filterMap.1 hr
        have h1 := typeFacts_hold B.laws B.wf v entry now hist hn (sv := sv) rfl s (by rw [hname]; exact hs)
        split at he
        · cases he
          exact h1
        · cases he
      · cases hr
    exact ((relTr_den B.laws (B.reading hJ (c := []) rfl false) r y hy').truth (.inl rfl) true ht).1.2 rfl
  · obtain ⟨x, hx, he⟩ := List.mem_filterMap.1 hl
    obtain ⟨hx, hval⟩ := List.mem_filter.1 hx
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 he
    obtain ⟨y, h2, h3⟩ := findAt_spec ha
    rw [Key.same_eq h3] at h2
    have h4 : J.val a = if (contentValue (evalAll σ v E.st) x).isSome then 1 else 0 := by
      rw [B.key_at hJ h2]
      simp only [keyVal, B.holder_value]
    obtain ⟨n, hn, rfl, hk⟩ := isVal_mem hval
    have hw : ∃ w, contentValue (evalAll σ v E.st) n.name = some w := by
      rcases List.mem_append.1 hx with hx | hx
      · obtain ⟨w, hw, _⟩ := B.typed n.name hx n (node?_of_mem B.names hn) hk
        exact ⟨w, hw⟩
      · exact B.made n.name hx
    obtain ⟨w, hw⟩ := hw
    rw [holds_exists, h4, hw]
    exact Int.le_refl _
  · obtain ⟨r, hr, hl⟩ := List.mem_flatMap.1 hl
    obtain ⟨t, _, ht⟩ := skipAll_mem hes r hr
    exact (termTr_den B.laws (B.reading hJ (c := []) rfl true).toReading t r ht).2 l hl

theorem Base.measure_facts (B : Base E v entry now hist) {J : Interp} (hJ : Below E (frameOf σ E.st (evalAll σ v E.st) entry now hist) v (evalAll σ v E.st) J)
    {todo : List (Term × String)} {ls : List Lit} (h : measureFactsTr E todo = .ok ls) : ∀ l ∈ ls, l.holds J := by
  unfold measureFactsTr at h
  obtain ⟨visits, walk, h⟩ := bind_ok h
  obtain ⟨lss, hlss, h⟩ := bind_ok h
  cases pure_ok h
  intro l hl
  obtain ⟨l1, hl1, hl⟩ := List.mem_flatten.1 hl
  obtain ⟨item, mem, h1⟩ := skipAll_mem hlss l1 hl1
  unfold allMeasures at walk
  have visit := (closure_valued (visit := visitMeasure E { needs := true }) (fun _ => True)
    (fun _ _ _ _ _ _ => trivial) _ _ _ _ walk (fun _ _ => trivial) item mem).1
  cases got : item.2.result with
  | none => rw [got] at h1; cases h1
  | some r =>
  rw [got] at h1
  have hr := (visit_spec visit).1 r got
  obtain ⟨r', ok, h1⟩ := bind_ok h1
  cases ok
  obtain ⟨e, he, h1⟩ := bind_ok h1
  split at h1
  · cases h1
  · next ds hds =>
    obtain ⟨rs, hrs, h1⟩ := bind_ok h1
    cases pure_ok h1
    obtain ⟨l0, hl0, rfl⟩ := List.mem_map.1 hl
    rw [holds_under]
    intro hh
    have R := B.reading hJ (c := []) rfl true
    have R0 := B.reading hJ (c := []) rfl false
    obtain ⟨z, hz, hrange⟩ := measure_range B.laws R rfl hr hds hh
    have he' : r.num E { cond := [], needs := true } = .ok e := he
    have hez := (((termTr_den B.laws R.toReading _ r hr).num R.toReading he').val _ hz).2 z rfl
    rcases List.mem_append.1 hl0 with hl0 | hl0
    · split at hl0
      · next lo hi hint =>
        split at hl0
        · next hty =>
          have h2 := hrange hty
          unfold inTypeRange at h2
          rw [hint] at h2
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hl0
          rcases hl0 with rfl | rfl <;>
            simp only [Lit.holds, Der.Affine.sub_def, Der.Affine.eval_sub, Der.Affine.eval_ofConst, hez] <;> omega
        · cases hl0
      · cases hl0
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hl0
      obtain ⟨r', hr', hy'⟩ := skipAll_mem hrs y hy
      exact ((relTr_den B.laws R0 r' y hy').truth (.inl rfl) true
        (visit_holds B.laws R visit ⟨z, hz⟩ r' hr')).1.2 rfl

end Kernel.ObligationProblem
