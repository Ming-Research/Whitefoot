import Whitefoot.ObligationProblem.ModelProof
import Whitefoot.ObligationProblem.MeasureProof
import Whitefoot.ObligationProblem.SameProof
import Whitefoot.StateProof.Values

/-!
# The facts of a problem hold at an arrival

Each literal the translation makes of a state's facts, of its nodes'
definitions, of the types and of the measures holds under every
interpretation that reads the state's values, each under the literals of its
condition.
-/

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

/-- What a true relation gives with no clause holds. -/
theorem relFacts_hold (laws : StateLaws σ) (R : RelReading E C f I) {r : Rel} {ls : List Lit}
    (h : relFacts E C r = .ok ls) (ht : evalRel σ.toRelSetting f r = some true) : ∀ l ∈ ls, l.holds I := by
  unfold relFacts at h
  obtain ⟨x, hx, h⟩ := bind_ok h
  obtain ⟨ms, hms, h⟩ := bind_ok h
  cases pure_ok h
  intro l hl
  rcases List.mem_append.1 hl with hl | hl
  · exact trueTr_hold laws R r x hx ht l hl
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hl
    obtain ⟨r', hr', hy'⟩ := skipAll_mem hms y hy
    exact ((relTr_den laws R r' y hy').truth true (closure_holds laws R.agree ht r' hr')).1.2 rfl

/-- A route's test of a name whose type has a stand-in has a truth value. -/
theorem route_valued (R : RelReading E C f I) (hb : C.bound = [])
    (hnames : noRepeat (E.st.nodes.map (·.name)) = true) {x vn : String} {r : RelRes}
    (h : relTr E C (.isV (.name x) false vn) = .ok r)
    (hd : ∀ t, E.st.tyOf x = some t → (defaultHeld σ t).isSome = true) :
    ∃ b, evalRel σ.toRelSetting f (.isV (.name x) false vn) = some b := by
  unfold relTr at h
  obtain ⟨y, hy, h⟩ := bind_ok h
  have hl : C.bound.lookup x = none := by rw [hb]; rfl
  simp only [termTr, hl] at hy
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
      obtain ⟨h2, h3⟩ := (R.name hl hn).2 e he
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
          exact ⟨if false then tag != n else tag == n, by simp only [evalRel, hr1, hv1, hvs, hin, Owned.tag?]⟩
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
  unfold termTr at h
  obtain ⟨r0, hr0, h⟩ := bind_ok h
  have D0 := termTr_den laws R.toReading t r0 hr0
  cases hs : r0.shape with
  | num e => rw [hs] at h; cases h
  | «at» n p ty =>
    rw [hs] at h
    dsimp only at h
    obtain ⟨a, ha, h⟩ := bind_ok h
    obtain ⟨need, hneed, h⟩ := bind_ok h
    cases pure_ok h
    have A := D0.part hs
    have hx' := hx
    rw [rel_evalVal_measure] at hx'
    obtain ⟨⟨c, ty0, e⟩, hrd⟩ := read_of_measure hx'
    rw [hrd] at hx'
    obtain ⟨z, hz, he⟩ := rel_map_some (show (c.measure σ.toRelSetting ty0 m).map Val.int = some x from hx')
    cases he
    refine ⟨z, hx, fun hty => ?_⟩
    obtain ⟨hpl, rfl, hw⟩ := A.read _ _ _ hrd
    have hv : ∃ w, c.value? = some w ∧ σ.measure ty0 m w = some z := by
      rcases hpl with ⟨rt, hd', rfl⟩ | ⟨u, rfl⟩
      · exact rel_bind_some hz
      · exact rel_bind_some hz
    obtain ⟨w, hw1, hmz⟩ := hv
    have htw := (hw w hw1).2.2 hty
    unfold measureNeed at hneed
    rw [hn] at hneed
    dsimp only at hty hd
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hty] at hneed
    cases hneed
    split at hd
    · next hhm =>
      obtain ⟨z', h1, h2⟩ := laws.measure_present ty0 m w htw hhm
      rw [hmz] at h1
      cases h1
      exact h2
    · cases hd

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
      have hbt := ((relTr_den B.laws R _ y hy).truth b hb).1.1 hyl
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
    exact relFacts_hold B.laws (B.reading hJ hv false) hls ht l0 hl0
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
      (show ((args.mapM (contentValue (evalAll σ v E.st))).bind (σ.apply r)).map Held.owned = some h0 from h4)
    obtain ⟨ws, h7, h8⟩ := rel_bind_some h5
    have hargs : args.all E.st.isVal = true := by
      have hw' := B.wf
      simp only [State.WellFormed, Bool.and_eq_true] at hw'
      have hk := hw'.2.1.1.1
      unfold State.nodeKinds at hk
      have h := List.all_eq_true.1 (Bool.and_eq_true_iff.1 hk).2 _ hn
      exact (Bool.and_eq_true_iff.1 h).1
    have hvals : ∀ a ∈ args, E.st.isVal a = true := List.all_eq_true.1 hargs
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
          (termOf_value B.wf v entry now hist (hvals x (by simp)) g2)
          (termOf_value B.wf v entry now hist (hvals y (by simp)) g4)
        exact ⟨t, ht⟩
      · obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 h1
        obtain ⟨_, t, _, _, ht⟩ := B.laws.row_truth r k ws w hk h8
        exact ⟨t, ht⟩
      · obtain ⟨t, _, ht⟩ := B.laws.row_query r ws w _ _ h1 h8
          (evalVals_operands B.wf v entry now hist args ws hvals h7)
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

theorem tr_mapM_of {α β : Type} {g : α → Tr σ β} : ∀ {xs : List α} {ws : List β}, xs.mapM g = .ok ws →
    ∀ {x : α}, x ∈ xs → ∃ w ∈ ws, g x = .ok w
  | [], _, _, _, hx => by cases hx
  | y :: xs, ws, h, x, hx => by
    rw [List.mapM_cons] at h
    obtain ⟨w0, hw, h⟩ := bind_ok h
    obtain ⟨ws', hws, h⟩ := bind_ok h
    cases pure_ok h
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨w0, List.mem_cons_self, hw⟩
    · obtain ⟨w, h1, h2⟩ := tr_mapM_of hws hx
      exact ⟨w, List.mem_cons_of_mem _ h1, h2⟩

/-- The alternative a read through a reference takes holds what it says. -/
theorem Base.choice_holds (B : Base E v entry now hist) {J : Interp} (hJ : Below E (frameOf σ E.st (evalAll σ v E.st) entry now hist) v (evalAll σ v E.st) J)
    {n : SNode σ} (hn : n ∈ E.st.nodes) {w : Owned} (hw : contentValue (evalAll σ v E.st) n.name = some w)
    {x : Nat} {a : Der.Atom} (hver : E.ver (.node n.name) = .ok x) (ha : E.key (.read x []) = .ok a) {r : RefRead}
    (hs : (r.source.isNone && E.reaches r.version r.path n.ty) = true)
    (hcon : r.content σ v (evalAll σ v E.st) E.st.tyOf = some (.owned w)) {d : Lit}
    (h : E.choiceTr (Affine.var a) r = .ok d) : d.holds J := by
  unfold Env.choiceTr at h
  rw [Bool.and_eq_true] at hs
  obtain ⟨m, hm, h⟩ := bind_ok h
  obtain ⟨p, hp, h⟩ := bind_ok h
  obtain ⟨b, hb, h⟩ := bind_ok h
  cases pure_ok h
  obtain ⟨t, ht, hpt⟩ := reaches_ok B.laws hs.2
  have hsrc := Option.isNone_iff_eq_none.1 hs.1
  have hr : readContent σ (evalAll σ v E.st) E.st.tyOf r.version r.path = some (.owned w) := by
    unfold RefRead.content at hcon
    rw [hsrc] at hcon
    exact hcon
  have h2 := B.read_mem ht hpt hr (B.pathTr_val hJ hp) []
  rw [List.append_nil] at h2
  have h3 : J.val b = E.versMem v (evalAll σ v E.st) m (p.map (Der.Step.val J.val)) := B.key_val hJ hb
  rw [Env.mem_ok v _ hm] at h3
  refine eq_holds ?_
  rw [Der.Affine.eval_var, Der.Affine.eval_var, B.node_read hJ hver ha, B.mem_content hn hw [], h3]
  exact h2.symm

/-- What a read through a reference that has a value holds is what the
alternative taken gives. -/
theorem Base.read_taken (B : Base E v entry now hist) {name : String} {reads : List RefRead}
    {selection : RefSelection} {ty : σ.Ty} (hn : (⟨name, .val (.refRead reads selection), ty⟩ : SNode σ) ∈ E.st.nodes)
    (h : E.wholeReads ⟨name, .val (.refRead reads selection), ty⟩ reads = true) :
    ∃ r w, r ∈ reads ∧ v.holds r.target.cond = true ∧
      (r.source.isNone && E.reaches r.version r.path ty) = true ∧
      contentValue (evalAll σ v E.st) name = some w ∧
      r.content σ v (evalAll σ v E.st) E.st.tyOf = some (.owned w) := by
  unfold Env.wholeReads at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨hc, hall⟩ := h
  obtain ⟨h0, hh0⟩ := Option.isSome_iff_exists.1
    (B.valued_content (c := []) rfl hn (sv := .refRead reads selection) rfl hc.1)
  have hh1 : frameHeld σ (evalAll σ v E.st) ⟨name, .val (.refRead reads selection), ty⟩ = some h0 := by
    unfold frameHeld
    rw [hh0]
  obtain ⟨w, rfl⟩ := owned_of_default hc.2 (B.held_inRange hn (sv := .refRead reads selection) rfl hh1)
  have h1 := Growing.val_content B.wf hn (sv := .refRead reads selection) rfl hh0
  simp only [nodeContent] at h1
  split at h1
  · next r hf =>
    have hr : r ∈ reads.filter (RefRead.selected (selection.origin v.took) v (evalAll σ v E.st)) := by
      rw [hf]
      exact List.mem_singleton.2 rfl
    obtain ⟨hr, hs⟩ := List.mem_filter.1 hr
    unfold RefRead.selected RefTarget.selected at hs
    rw [Bool.and_eq_true, Bool.and_eq_true] at hs
    exact ⟨r, w, hr, hs.2.1, List.all_eq_true.1 hall r hr, Growing.contentValue_of hh0, h1⟩
  · cases h1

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
  · next reads selection =>
    split at h
    · next hc =>
      obtain ⟨n, hver, h⟩ := bind_ok h
      obtain ⟨a, ha, h⟩ := bind_ok h
      obtain ⟨ds, hds, h⟩ := bind_ok h
      cases pure_ok h
      intro l hl
      rw [List.mem_singleton.1 hl]
      obtain ⟨r, w, hr, _, hs, hw, hcon⟩ := B.read_taken hn hc
      obtain ⟨d, hd, hd'⟩ := tr_mapM_of hds hr
      exact holds_or.2 ⟨d, hd, B.choice_holds hJ hn hw hver ha hs hcon hd'⟩
    · cases h
      intro l hl
      cases hl
  · exact B.count_facts hJ hn h
  · exact B.count_facts hJ hn h
  · cases h
    intro l hl
    cases hl

/-- Where a computed truth value was computed it is the truth of the relation it
states. -/
theorem Base.opened_at (B : Base E v entry now hist) {n : SNode σ} (hn : n ∈ E.st.nodes) {c : Cond}
    (h : E.openedAt n = some c) (hv : v.holds c = true) :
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
      cases h
      exact hval
    · obtain ⟨f, hf, rfl⟩ := Option.map_eq_some_iff.1 h
      have hf' := List.find?_some hf
      rw [Bool.and_eq_true] at hf'
      unfold Env.valued
      rw [Bool.or_eq_true]
      refine Or.inr (List.any_eq_true.2 ⟨f, List.mem_of_find?_eq_some hf, ?_⟩)
      rw [Bool.and_eq_true, Bool.and_eq_true]
      exact ⟨⟨hf'.1, List.all_eq_true.2 fun t ht => by simpa using ht⟩, hf'.2⟩

/-- The atom of a relation has the variant the relation gives. -/
theorem Base.truth_holds (B : Base E v entry now hist) {J : Interp} (hJ : Below E (frameOf σ E.st (evalAll σ v E.st) entry now hist) v (evalAll σ v E.st) J) {n : SNode σ}
    {ts : List Der.TruthDef} (h : truthTr E n = .ok ts) : ∀ t ∈ ts, t.holds J := by
  unfold truthTr at h
  split at h
  · obtain ⟨x, _, h⟩ := bind_ok h
    obtain ⟨tag, htag, h⟩ := bind_ok h
    cases pure_ok h
    intro t ht
    rw [List.mem_singleton.1 ht]
    exact B.holds_val hJ htag
  · cases h
    intro t ht
    cases ht

/-- A truth value has the tag of its relation's atom where it was computed. -/
theorem Base.tag_facts (B : Base E v entry now hist) {J : Interp} (hJ : Below E (frameOf σ E.st (evalAll σ v E.st) entry now hist) v (evalAll σ v E.st) J) {n : SNode σ}
    (hn : n ∈ E.st.nodes) {fs : List (List Lit × Lit)} (h : tagTr E n = .ok fs) :
    ∀ g ∈ fs, (∀ c ∈ g.1, Lit.holds J c) → g.2.holds J := by
  unfold tagTr at h
  split at h
  · next c hc =>
    obtain ⟨ls, hls, h⟩ := bind_ok h
    obtain ⟨x, hver, h⟩ := bind_ok h
    obtain ⟨a, ha, h⟩ := bind_ok h
    obtain ⟨y, hy, h⟩ := bind_ok h
    obtain ⟨tag, htag, h⟩ := bind_ok h
    cases pure_ok h
    intro g hg hcs
    rw [List.mem_singleton.1 hg] at hcs ⊢
    have hv := (B.cond_iff hJ hls).1 hcs
    obtain ⟨b, hw, hrel⟩ := B.opened_at hn hc hv
    have hlit := ((relTr_den B.laws (B.reading hJ hv false) _ y hy).truth b hrel).1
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
  · cases h
    intro g hg
    cases hg

theorem Base.link_holds (B : Base E v entry now hist) {J : Interp} (hJ : Below E (frameOf σ E.st (evalAll σ v E.st) entry now hist) v (evalAll σ v E.st) J)
    (hr : ∀ n ∈ E.reached, n ∈ E.st.nodes) : ∀ g ∈ E.links, (∀ c ∈ g.1, Lit.holds J c) → g.2.holds J := by
  intro g hg
  obtain ⟨n, hn, h⟩ := List.mem_flatMap.1 hg
  cases ht : tagTr E n with
  | error m => rw [ht] at h; cases h
  | ok l =>
    rw [ht] at h
    exact B.tag_facts hJ (hr n hn) ht g h

/-- What a read through a reference holds where some branch was taken. -/
theorem Base.case_facts (B : Base E v entry now hist) {J : Interp} (hJ : Below E (frameOf σ E.st (evalAll σ v E.st) entry now hist) v (evalAll σ v E.st) J) {n : SNode σ}
    (hn : n ∈ E.st.nodes) {fs : List (List Lit × Lit)} (h : caseFacts E n = .ok fs) :
    ∀ g ∈ fs, (∀ c ∈ g.1, Lit.holds J c) → g.2.holds J := by
  have none_ : ∀ {l : List (List Lit × Lit)}, (.ok [] : Tr σ (List (List Lit × Lit))) = .ok l →
      ∀ g ∈ l, (∀ c ∈ g.1, Lit.holds J c) → g.2.holds J := by
    intro l h g hg
    cases h
    cases hg
  obtain ⟨name, kind, ty⟩ := n
  unfold caseFacts at h
  dsimp only at h
  split at h
  · next reads selection =>
    split at h
    · next hc =>
      obtain ⟨x, hver, h⟩ := bind_ok h
      obtain ⟨a, ha, h⟩ := bind_ok h
      intro g hg hcs
      obtain ⟨c, _, h1⟩ := tr_mapM_mem h hg
      obtain ⟨ls, hcnd, h1⟩ := bind_ok h1
      obtain ⟨ds, hds, h1⟩ := bind_ok h1
      cases pure_ok h1
      have hv := (B.cond_iff hJ hcnd).1 hcs
      obtain ⟨r, w, hr, hcond, hs, hw, hcon⟩ := B.read_taken hn hc
      have hag : (c.all fun t => agrees t r.target.cond) = true := by
        rw [List.all_eq_true]
        intro t htc
        have ht : v.took t.join = some t.input := beq_iff_eq.1 (List.all_eq_true.1 hv t htc)
        unfold agrees
        rw [List.all_eq_true]
        intro u hu
        have h2 : v.took u.join = some u.input := beq_iff_eq.1 (List.all_eq_true.1 hcond u hu)
        rw [Bool.or_eq_true]
        by_cases hj : u.join = t.join
        · rw [hj, ht] at h2
          exact Or.inr (beq_iff_eq.2 (Option.some.inj h2).symm)
        · exact Or.inl (bne_iff_ne.2 hj)
      obtain ⟨d, hd, hd'⟩ := tr_mapM_of hds (List.mem_filter.2 ⟨hr, hag⟩)
      exact holds_or.2 ⟨d, hd, B.choice_holds hJ hn hw hver ha hs hcon hd'⟩
    · exact none_ h
  · exact none_ h

/-! ## Range facts under a condition -/

/-- A condition holds where the literals of its atom do. -/
theorem Base.given_true (B : Base E v entry now hist) {J : Interp} (hJ : Below E (frameOf σ E.st (evalAll σ v E.st) entry now hist) v (evalAll σ v E.st) J) {c : Cond} {ls : List Lit}
    (h : givenTr E c = .ok ls) (hl : ∀ l ∈ ls, l.holds J) : v.holds c = true := by
  unfold givenTr at h
  split at h
  · next hc =>
    rw [List.isEmpty_iff.1 hc]
    rfl
  · obtain ⟨a, ha, rfl⟩ := map_ok h
    have h1 := holds_isOne.1 (hl _ (List.mem_singleton.2 rfl))
    have h2 : J.val a = if v.holds c then 1 else 0 := B.key_val hJ ha
    cases hv : v.holds c with
    | true => rfl
    | false =>
      rw [hv, h1] at h2
      cases h2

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

theorem Base.given_holds (B : Base E v entry now hist) {J : Interp} (hJ : Below E (frameOf σ E.st (evalAll σ v E.st) entry now hist) v (evalAll σ v E.st) J) {fact : Fact}
    {c ls : List Lit} (h : givenFact E fact = .ok (c, ls)) (hc : ∀ d ∈ c, d.holds J) : ∀ l ∈ ls, l.holds J := by
  unfold givenFact at h
  split at h
  · exact B.condFact_holds hJ h hc
  · cases h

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

theorem Base.present_holds (B : Base E v entry now hist) {J : Interp} (hJ : Below E (frameOf σ E.st (evalAll σ v E.st) entry now hist) v (evalAll σ v E.st) J) {fact : Fact}
    (hf : fact ∈ E.st.facts) {c ls : List Lit} (h : presentTr E fact = .ok (c, ls)) (hc : ∀ d ∈ c, d.holds J) :
    ∀ l ∈ ls, l.holds J := by
  unfold presentTr at h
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
    · next a hd ha hdd =>
      split at h1
      · next hval =>
        cases pure_ok h1
        rw [List.mem_singleton.1 hl, holds_exists]
        obtain ⟨y, h2, h3⟩ := findAt_spec ha
        rw [Key.same_eq h3] at h2
        have h4 : J.val a = if (contentValue (evalAll σ v E.st) x).isSome then 1 else 0 := B.key_at hJ h2
        obtain ⟨n, hn, rfl, sv, hk⟩ := isVal_mem hval
        have h5 := (B.facts fact hf ((B.cond_iff hJ hcnd).1 hc)).2 (beq_iff_eq.1 hs.1) n.name hx hval
        obtain ⟨hh, h6⟩ := Option.isSome_iff_exists.1 h5
        have h7 : frameHeld σ (evalAll σ v E.st) n = some hh := by
          unfold frameHeld
          rw [h6]
        rw [tyOf_of_mem B.names hn, Option.bind_some] at hdd
        obtain ⟨w, rfl⟩ := owned_of_default (by rw [hdd]; rfl) (B.held_inRange hn hk h7)
        rw [h4, isSome_of h6]
        exact Int.le_refl _
      · cases pure_ok h1
        cases hl
    · cases pure_ok h1
      cases hl
  · cases pure_ok h
    intro l hl
    cases hl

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
        rw [List.mem_singleton.1 hl, holds_isOne]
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
        have hsub : Sub σ E.labels J o.1 (o.2.map (Der.Step.val J.val)) w n.ty := fun q =>
          (B.origin_mem hJ _ n.name o ho q).symm.trans (B.mem_content hn (Growing.contentValue_of h6) q)
        have R := (reading_of B (C := {}) (g := frameOf σ E.st (evalAll σ v E.st) entry now hist)
          { hJ with
            cond := rfl
            frame := rfl
            bound := fun _ => rfl
            locals := fun _ h => by cases h
            read := fun _ h => by cases h }).toReading
        rw [R.present ha hsub, ite_eq_left hrange]
    · cases pure_ok h1
      cases hl
  · cases pure_ok h
    intro l hl
    cases hl

/-! ## Types and measures -/

theorem Base.typed_facts (B : Base E v entry now hist) {J : Interp} (hJ : Below E (frameOf σ E.st (evalAll σ v E.st) entry now hist) v (evalAll σ v E.st) J) {ls : List Lit}
    (h : typedFacts E = .ok ls) : ∀ l ∈ ls, l.holds J := by
  unfold typedFacts at h
  obtain ⟨rs, hrs, h⟩ := bind_ok h
  cases pure_ok h
  intro l hl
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
    exact ((relTr_den B.laws (B.reading hJ (c := []) rfl false) r y hy').truth true ht).1.2 rfl
  · obtain ⟨x, hx, he⟩ := List.mem_filterMap.1 hl
    obtain ⟨hx, hval⟩ := List.mem_filter.1 hx
    obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 he
    obtain ⟨y, h2, h3⟩ := findAt_spec ha
    rw [Key.same_eq h3] at h2
    have h4 : J.val a = if (contentValue (evalAll σ v E.st) x).isSome then 1 else 0 := by
      rw [B.key_at hJ h2]
      simp only [keyVal, B.holder_value]
    obtain ⟨n, hn, rfl, hk⟩ := isVal_mem hval
    obtain ⟨w, hw, _⟩ := B.typed n.name hx n (node?_of_mem B.names hn) hk
    rw [holds_exists, h4, hw]
    exact Int.le_refl _

theorem Base.measure_facts (B : Base E v entry now hist) {J : Interp} (hJ : Below E (frameOf σ E.st (evalAll σ v E.st) entry now hist) v (evalAll σ v E.st) J)
    {todo : List (Term × String)} {ls : List Lit} (h : measureFactsTr E todo = .ok ls) : ∀ l ∈ ls, l.holds J := by
  unfold measureFactsTr at h
  obtain ⟨lss, hlss, h⟩ := bind_ok h
  cases pure_ok h
  intro l hl
  obtain ⟨l1, hl1, hl⟩ := List.mem_flatten.1 hl
  obtain ⟨p, _, h1⟩ := skipAll_mem hlss l1 hl1
  obtain ⟨u, m⟩ := p
  obtain ⟨r, hr, h1⟩ := bind_ok h1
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
      exact ((relTr_den B.laws R0 r' y hy').truth true
        (measureRels_hold B.laws R0.agree ⟨z, hz⟩ r' hr')).1.2 rfl

end Kernel.ObligationProblem
