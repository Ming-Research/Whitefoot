import Whitefoot.ConcurrencyProof.ObjectEvents

/-! # The frozen values after the last child (#1601)

The shared statement is `JoinFrozenAgree` in `ConcurrencyLemmas.lean`: after
every child of a nested join, a frozen value that neither execution has
recorded dead agrees between the actual machine after the join and the
isolated machine after the replay.

A frozen root changes only where a step creates its object or the object is
dead afterwards (`ObjectRootSteps`). The creating origin `o.1` of the object
sorts every object into one of three cases.

* A child `z` of the join with `z <+: o.1`. The child's isolated run from the
  launch holds the creation. `MemberPosition.control` carries the actual
  join to the child's return, the replay's `written` and `untouched` carry
  that return to the replayed machine, and no later segment takes a step
  under the origin `o.1`.
* An origin under the starter, but under no child. The creation counts of the
  launches (`launchKeeps`, `JoinLaunch.counts`, `JoinStarted.outside`) say
  whether the object exists at the launch and at the join. An older object
  keeps its root on both runs (`FrozenRootKept`) and the pause's control
  compares the two launches. A younger object has no record on either side
  and so no root.
* An origin outside the starter. Steps outside the starter preserve the place
  (`OutsidePreserves`) and steps inside it do not change the root, on the
  actual run and on the isolated run alike.

The proofs read the one-step law of `MemberObjectPlaces.lean` through
`ObjectRootSteps` and `ObjectEvents.lean`. -/

namespace Kernel
namespace JoinFrozen

open ObjectPlaces

variable {C P Q : Type} [Code C P] {c : C}

/-! ## Agreement is an equivalence, and a frozen root decides it -/

theorem agrees_refl (s : Store) (p : Place) : PlaceAgrees s s p := ⟨rfl, fun _ _ => rfl⟩

theorem agrees_symm {s t : Store} {p : Place} (h : PlaceAgrees s t p) : PlaceAgrees t s p :=
  ⟨h.1.symm, fun q hq => (h.2 q hq).symm⟩

theorem agrees_trans {s t r : Store} {p : Place} (h : PlaceAgrees s t p)
    (h' : PlaceAgrees t r p) : PlaceAgrees s r p :=
  ⟨h.1.trans h'.1, fun q hq => (h.2 q hq).trans (h'.2 q hq)⟩

/-- Equal contents at the root of a frozen value or a word give agreement under it. -/
theorem agrees_of_root {s t : Store} {p : Place} {r : Root} {o : ObjId} (hp : p.root = r)
    (hr : r = .frozen o ∨ r = .word o) (eq : s.root? r = t.root? r) : PlaceAgrees s t p := by
  have eq' : s.root? p.root = t.root? p.root := by rw [hp]; exact eq
  rcases hr with h | h
  · exact agreesRoot (Or.inl (hp.trans h)) eq'
  · exact agreesRoot (Or.inr (hp.trans h)) eq'

theorem get_nil (s : Store) (r : Root) : s.get? ⟨r, []⟩ = s.root? r := by
  first | rfl | simp [Store.get?]

/-- A frozen value or a word is retained when neither execution has recorded its object dead. -/
theorem retained_obj {m n : Machine P} {t : Strand P} {p : Place} {o : ObjId}
    (hp : p.root = .frozen o ∨ p.root = .word o) : MemberRetained m n t p ↔ ObjectRetained m n o := by
  obtain ⟨root, path⟩ := p
  rcases hp with h | h
  · have h : root = .frozen o := h
    subst h
    exact Iff.rfl
  · have h : root = .word o := h
    subst h
    exact Iff.rfl

/-! ## Places -/

theorem overlaps_root {p q : Place} (h : p.overlaps q = true) : p.root = q.root := by
  unfold Place.overlaps Place.covers at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨h, _⟩ | ⟨h, _⟩
  · exact h.symm
  · exact h

theorem overlaps_false {p q : Place} (h : p.root ≠ q.root) : p.overlaps q = false := by
  unfold Place.overlaps Place.covers
  have h1 : (q.root == p.root) = false := by
    cases hb : (q.root == p.root)
    · rfl
    · exact absurd (beq_iff_eq.mp hb).symm h
  have h2 : (p.root == q.root) = false := by
    cases hb : (p.root == q.root)
    · rfl
    · exact absurd (beq_iff_eq.mp hb) h
  simp [h1, h2]

theorem apart_of {p q : Place} {r : Root} (hp : p.root = r) (hq : q.root ≠ r) :
    p.overlaps q = false :=
  overlaps_false (fun h => hq (by rw [← h]; exact hp))

/-! ## Liveness and the root along paths -/

variable {env : Env}

/-- A dead object stays dead along every path. -/
theorem deadAlong (roots : ObjectRootSteps) {env' : Env} {a x y : Machine P} {o : ObjId}
    (reach : Reaches c env (Machine.start c) a) (pa : Reaches c env' a x)
    (q : Reaches c env' x y) (dead : (x.obj? o).all Obj.live = false) :
    (y.obj? o).all Obj.live = false := by
  induction q with
  | refl => exact dead
  | step u u' w src step rest ih =>
    have d := (roots C P c env env' a u u' src o reach pa step).2.1 dead
    exact ih (appendPath pa (.step u u' u' src step (.refl u'))) d

/-- An object that is not dead at the end of a path is not dead on it. -/
theorem liveBack (roots : ObjectRootSteps) {env' : Env} {a x y : Machine P} {o : ObjId}
    (reach : Reaches c env (Machine.start c) a) (pa : Reaches c env' a x)
    (q : Reaches c env' x y) (live : (y.obj? o).all Obj.live = true) :
    (x.obj? o).all Obj.live = true := by
  have dead : (x.obj? o).all Obj.live = true := by
    cases hb : (x.obj? o).all Obj.live
    · have := deadAlong roots reach pa q hb
      exact absurd (this.symm.trans live) (by decide)
    · rfl
  exact dead

/-- A step whose origin is not the object's creator, to a machine at which the object is not
dead, keeps the frozen root. -/
theorem keepStep (roots : ObjectRootSteps) {env' : Env} {a u v : Machine P} {src : StepSource}
    {o : ObjId} (reach : Reaches c env (Machine.start c) a) (pa : Reaches c env' a u)
    (step : stepAt c env' u src = some v) (ne : o.1 ≠ u.originOf src.concerns)
    (live : (v.obj? o).all Obj.live = true) :
    u.store.root? (.frozen o) = v.store.root? (.frozen o) := by
  refine Classical.byContradiction fun diff => ?_
  obtain ⟨_, _, born, change, _⟩ := roots C P c env env' a u v src o reach pa step
  rcases change diff with ⟨absent, present⟩ | dead
  · exact ne (born absent present).1
  · exact absurd (dead.symm.trans live) (by decide)

/-- One strand's steps alone, none of them under the creating origin, keep the frozen root of
an object that is not dead at the end. -/
theorem keepSolo (roots : ObjectRootSteps) {env' : Env} {s : StrandId}
    {inside : Machine P → Prop} {a x e : Machine P} {o : ObjId}
    (reach : Reaches c env (Machine.start c) a) (pa : Reaches c env' a x)
    (ok : ObjectPlaces.Valid o (.frozen o) x)
    (blocked : ∀ w, ObjectPlaces.Valid o (.frozen o) w → inside w → o.1 ≠ w.originOf s)
    (path : StepsAlone c env' s inside x e) (live : (e.obj? o).all Obj.live = true) :
    x.store.root? (.frozen o) = e.store.root? (.frozen o) := by
  have law : StepLaw (P := P) c := ObjectPlaces.stepLaw c
  induction path with
  | refl => rfl
  | step u u' w go move rest ih =>
    have mv : stepAt c env' u (.strand s) = some u' := move
    have pa' : Reaches c env' a u' := appendPath pa (.step u u' u' (.strand s) mv (.refl u'))
    have liveU' : (u'.obj? o).all Obj.live = true :=
      liveBack roots reach pa' (StepsAlone.reaches rest) live
    have keep := keepStep roots reach pa mv (blocked u ok go) liveU'
    have ok' : ObjectPlaces.Valid o (.frozen o) u' := validStep law ok mv
    refine keep.trans ?_
    apply ih <;> assumption

/-- Outside a creator's subtree no step changes the frozen root. -/
theorem outsideFrozen (roots : ObjectRootSteps) {a x : Machine P} {z : StrandId} {o : ObjId}
    {p : Place} (hp : p.root = .frozen o) (hzo : z <+: o.1)
    (reach : Reaches c env (Machine.start c) a) (live : (x.obj? o).all Obj.live = true) :
    OutsidePreserves c env a x z p := by
  intro u v src hu step hv out
  have reachU : Reaches c env (Machine.start c) u := appendPath reach hu
  have reachV : Reaches c env (Machine.start c) v :=
    appendPath reachU (.step u v v src step (.refl v))
  have liveV : (v.obj? o).all Obj.live = true := liveBack roots reachV (.refl v) hv live
  exact agrees_of_root hp (Or.inl rfl)
    (keepStep roots reachU (.refl u) step (fun eq => out (by rw [← eq]; exact hzo)) liveV)

/-- An object created outside the starter: steps outside it preserve the place, steps inside it
do not change the root. -/
theorem outsideChain (roots : ObjectRootSteps) {st0 e : Machine P} {y : StrandId} {o : ObjId}
    {p : Place} (hp : p.root = .frozen o) (hyo : ¬ y <+: o.1)
    (out : OutsidePreserves c env st0 e y p) (x : Machine P)
    (reach : Reaches c env (Machine.start c) x) (r : Reaches c env st0 x)
    (path : Reaches c env x e) (live : (e.obj? o).all Obj.live = true) :
    PlaceAgrees x.store e.store p := by
  induction path with
  | refl => exact agrees_refl _ _
  | step u u' w src step rest ih =>
    have reach' : Reaches c env (Machine.start c) u' :=
      appendPath reach (.step u u' u' src step (.refl u'))
    have r' : Reaches c env st0 u' := appendPath r (.step u u' u' src step (.refl u'))
    have liveU' : (u'.obj? o).all Obj.live = true := liveBack roots reach' (.refl u') rest live
    have first : PlaceAgrees u.store u'.store p := by
      by_cases hin : y <+: u.originOf src.concerns
      · exact agrees_of_root hp (Or.inl rfl)
          (keepStep roots reach (.refl u) step (fun eq => hyo (by rw [eq]; exact hin)) liveU')
      · exact out u u' src r step rest hin
    refine agrees_trans first ?_
    apply ih <;> assumption

/-! ## Objects and creation counts -/

theorem absentCounts {a b : Machine P} {o : ObjId} (oka : ObjectPlaces.Valid o (.frozen o) a)
    (okb : ObjectPlaces.Valid o (.frozen o) b) (absent : a.obj? o = none)
    (same : (b.counts o.1).creations = (a.counts o.1).creations) : b.obj? o = none := by
  refine Classical.byContradiction fun h => ?_
  have lt := okb.bound ((life_ne b o).mpr h)
  have le := oka.unborn ((life_none a o).mpr absent)
  rw [same] at lt
  exact absurd lt (Nat.not_lt.mpr le)

theorem presentCounts {a b : Machine P} {o : ObjId} (oka : ObjectPlaces.Valid o (.frozen o) a)
    (okb : ObjectPlaces.Valid o (.frozen o) b) (present : a.obj? o ≠ none)
    (same : (b.counts o.1).creations = (a.counts o.1).creations) : b.obj? o ≠ none := by
  intro h
  have lt := oka.bound ((life_ne a o).mpr present)
  have le := okb.unborn ((life_none b o).mpr h)
  rw [same] at le
  exact absurd lt (Nat.not_lt.mpr le)

/-! ## Events -/

theorem eventsSplit {m n v : Machine P} (h1 : m.trace.toList <+: n.trace.toList)
    (h2 : n.trace.toList <+: v.trace.toList) :
    stepEvents m v = stepEvents m n ++ stepEvents n v := by
  obtain ⟨xs, ex⟩ := h1
  obtain ⟨ys, ey⟩ := h2
  have e1 : stepEvents m n = xs := by
    unfold stepEvents
    rw [← ex, show m.trace.size = m.trace.toList.length by simp, List.drop_left]
  have e2 : stepEvents n v = ys := by
    unfold stepEvents
    rw [← ey, show n.trace.size = n.trace.toList.length by simp, List.drop_left]
  have e3 : stepEvents m v = xs ++ ys := by
    unfold stepEvents
    rw [← ey, ← ex, show m.trace.size = m.trace.toList.length by simp, List.append_assoc,
      List.drop_left]
  rw [e1, e2, e3]

theorem tracePrefixInv {env' : Env} {a y : Machine P} (inv : FrameStep.Inv a)
    (path : Reaches c env' a y) : a.trace.toList <+: y.trace.toList := by
  induction path with
  | refl => exact List.prefix_refl _
  | step u u' w src step rest ih =>
    have rel := FrameStep.stepAt_rel inv step
    exact rel.trace.trans (ih rel.now)

/-- An event of the steps from one machine to another is recorded at an index of the later
trace from the earlier trace's length on. -/
theorem mem_stepEvents {m m' : Machine P} {e : Event} (h : e ∈ stepEvents m m') :
    ∃ i, m.trace.size ≤ i ∧ m'.trace[i]? = some e := by
  unfold stepEvents at h
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp h
  refine ⟨m.trace.size + j, Nat.le_add_right _ _, ?_⟩
  rw [List.getElem?_drop] at hj
  simpa only [Array.getElem?_toList] using hj

/-- A machine's root, no activation's binding, keeps its value along a path none of whose
events writes or consumes the root: a frozen value's, a word's. -/
theorem rootStable {r : Root} {env' : Env} {a y : Machine P} (inv : FrameStep.Inv a)
    (hr : ∀ act name, r ≠ .binding act name) (path : Reaches c env' a y)
    (quiet : ∀ e ∈ stepEvents a y, ∀ acc : Access, e.kind = .access acc → acc.writes = true →
      acc.place.root ≠ r) :
    a.store.root? r = y.store.root? r := by
  induction path with
  | refl => rfl
  | step u u' w src step rest ih =>
    have rel := FrameStep.stepAt_rel inv step
    have pre : u'.trace.toList <+: w.trace.toList := tracePrefixInv rel.now rest
    have split := eventsSplit rel.trace pre
    have first : u.store.root? r = u'.store.root? r := by
      refine Classical.byContradiction fun diff => ?_
      have diff' : u'.store.get? ⟨r, []⟩ ≠ u.store.get? ⟨r, []⟩ := by
        rw [get_nil, get_nil]
        exact fun h => diff h.symm
      rcases rel.store _ diff' with ⟨e, he, acc, hk, hw, hov⟩ | ⟨act, name, hr', _⟩
      · refine quiet e ?_ acc hk hw (overlaps_root hov)
        rw [split]
        exact List.mem_append_left _ he
      · exact (hr act name hr').elim
    refine first.trans (ih rel.now ?_)
    intro e he acc hk hw
    exact quiet e (by rw [split]; exact List.mem_append_right _ he) acc hk hw

/-- A write is not the release of an object. -/
theorem release_false {v : Machine P} {i : Nat} {e : Event} {acc : Access}
    (rec : v.trace[i]? = some e) (hk : e.kind = .access acc) (hw : acc.kind = .write) :
    v.objectReleaseAt i = false := by
  unfold Machine.objectReleaseAt
  rw [rec]
  obtain ⟨s, kind, origin, host⟩ := e
  simp only at hk
  subst hk
  obtain ⟨ak, pl, cl, ut⟩ := acc
  simp only at hw
  subst hw
  cases host <;> first | rfl | simp

/-! ## Children of one launch -/

theorem stepsAlone_mono {env' : Env} {s : StrandId} {inside inside' : Machine P → Prop}
    {a b : Machine P} (h : ∀ x, inside x → inside' x) (path : StepsAlone c env' s inside a b) :
    StepsAlone c env' s inside' a b := by
  induction path with
  | refl => exact .refl _
  | step _ _ _ here move _ ih => exact .step _ _ _ (h _ here) move ih

theorem stepsAlone_strand {env' : Env} {s s' : StrandId} {inside : Machine P → Prop}
    {a b : Machine P} (h : s = s') (path : StepsAlone c env' s inside a b) :
    StepsAlone c env' s' inside a b := by
  subst h
  exact path

section Join

variable {J : Judges Q} {V : Views Q} {den : Denotes Q} {T : Place → Owned → Prop}
  {m : Machine P} {y : StrandId} {k : MemberKey} {st : Strand P} {b : MemberSite P}
  {ids : List StrandId} {n start after next : Machine P} {t : Strand P}

/-- The replay's cuts are steps of the starter alone from the isolated launch. -/
theorem joinPrefix_alone {done rest : List StrandId} {q : Machine P}
    (pre : JoinPrefix c env T m st b ids after done rest q) (hy : b.starter.id = y) :
    StepsAlone c env.solo y (fun _ => True) after q := by
  subst hy
  induction pre with
  | launch => exact .refl _
  | extend _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rep _ ih =>
    exact StepsAlone.trans ih (stepsAlone_mono (fun _ _ => trivial) rep.path)

/-- No child's origin is the object's creator: the object has no record at any cut. -/
theorem absentThrough {o : ObjId} (law : StepLaw (P := P) c) (hnc : ∀ z ∈ ids, ¬ z <+: o.1)
    (okAfter : ObjectPlaces.Valid o (.frozen o) after) (absentAfter : after.obj? o = none)
    {done rest : List StrandId} {q : Machine P}
    (pre : JoinPrefix c env T m st b ids after done rest q) :
    q.obj? o = none ∧ ObjectPlaces.Valid o (.frozen o) q := by
  induction pre with
  | launch => exact ⟨absentAfter, okAfter⟩
  | extend done rest z q child key u varied v current frames out prev pos inp con rep link ih =>
    obtain ⟨hq, okQ⟩ := ih
    refine ⟨?_, (along law okQ (StepsAlone.reaches rep.path)).1⟩
    refine (life_none out o).mp (aloneNone law okQ ((life_none q o).mpr hq) ?_ rep.path)
    intro w hw eq
    exact hnc z inp.child (by rw [eq]; exact hw)

/-- No cell of the site is at a frozen root or a word: the reduction writes it, which neither
root admits. -/
theorem cellRoot (avail : JoinAvailable c env T m y st b ids) {cl : Cell} (hcl : cl ∈ b.cells)
    {o : ObjId} :
    (st.reached cl.cell).root ≠ .frozen o ∧ (st.reached cl.cell).root ≠ .word o := by
  obtain ⟨_, _, _, _, hdef⟩ := avail.targets cl hcl
  have mem : ({ kind := .write, place := st.reached cl.cell } : Access) ∈
      cl.reductionAccesses st.reach := by
    unfold Cell.reductionAccesses
    cases cl.family <;> simp [Strand.reached]
  have := hdef _ mem
  exact ⟨fun h => by simp [Access.defined, Access.admitted, h] at this,
    fun h => by simp [Access.defined, Access.admitted, h] at this⟩

theorem starterRoot (avail : JoinAvailable c env T m y st b ids) {cl : Cell} (hcl : cl ∈ b.cells)
    {o : ObjId} :
    (b.starter.reached cl.cell).root ≠ .frozen o ∧ (b.starter.reached cl.cell).root ≠ .word o := by
  have h := cellRoot avail hcl (o := o)
  unfold Strand.reached at h ⊢
  rw [avail.reach] at h
  exact h

variable {J : Judges Q} {V : Views Q} {den : Denotes Q}

/-- The member's actual launch, taken at the join machine. -/
theorem memberStartAt (inputs : JoinOrderInputs c env J V den T m y k st b ids n start after next t) :
    MemberStart c env m y k start := by
  obtain ⟨before, s0, reach0, step0, startB, notmem, mem, taken⟩ := inputs.paused.birth
  obtain ⟨_, _, _, _, _, _, _, step, rest⟩ := inputs.ready.wait.launch
  exact ⟨before, s0, reach0, step0,
    appendPath startB (.step _ _ _ (.strand _) step rest), notmem, mem, taken⟩

/-! ## An object created in a child's subtree -/

theorem childBorn (roots : ObjectRootSteps) (absent : AbsentRootsEmpty)
    (fresh : JoinChildrenFresh)
    (inputs : JoinOrderInputs c env J V den T m y k st b ids n start after next t)
    (toStart : Reaches c env (Machine.start c) start)
    (toAfter : StepsAlone c env.solo y (fun _ => True) start after)
    {z : StrandId} (hz : z ∈ ids) {o : ObjId} (hzo : z <+: o.1) {p : Place}
    (hp : p.root = .frozen o) (liveM : (m.obj? o).all Obj.live = true) {u : Machine P}
    (pre : JoinPrefix c env T m st b ids after ids [] u)
    (liveU : (u.obj? o).all Obj.live = true) : PlaceAgrees m.store u.store p := by
  have law : StepLaw (P := P) c := ObjectPlaces.stepLaw c
  have hid : b.starter.id = y := inputs.paused.id
  obtain ⟨reachB, _, _, _, _, _, _, step, toM⟩ := inputs.ready.wait.launch
  have reachBS : Reaches c env (Machine.start c) b.start :=
    appendPath reachB (.step _ _ _ (.strand _) step (.refl _))
  have facts := inputs.facts
  have hms : MemberStart c env m y k start := memberStartAt inputs
  have okStart : ObjectPlaces.Valid o (.frozen o) start :=
    (along law (ObjectPlaces.initial (P := P) c (o := o) (r := .frozen o) (Or.inl rfl))
      toStart).1
  have soloOf : ∀ done rest q, JoinPrefix c env T m st b ids after done rest q →
      StepsAlone c env.solo y (fun _ => True) start q :=
    fun _ _ _ pre => StepsAlone.trans toAfter (joinPrefix_alone pre hid)
  have emptyAt : ∀ x, StepsAlone c env.solo y (fun _ => True) start x → x.obj? o = none →
      x.store.root? (.frozen o) = none := fun x hx hn =>
    ((absent C P Q c env J V den T m facts o).2 y k start hms x hx hn).1
  have nd := inputs.launched.distinct
  have apart : ∀ cl ∈ b.cells, p.overlaps (b.starter.reached cl.cell) = false :=
    fun cl hcl => apart_of hp (starterRoot inputs.available hcl).1
  have main : ∀ done rest q, JoinPrefix c env T m st b ids after done rest q →
      done ++ rest = ids ∧
        (z ∈ done → (q.obj? o).all Obj.live = true → PlaceAgrees m.store q.store p) := by
    intro done rest q pre
    induction pre with
    | launch => exact ⟨rfl, fun h => nomatch h⟩
    | extend done rest z' q child key uz varied v current frames out prev pos inp con rep link ih =>
      obtain ⟨hdone, ihq⟩ := ih
      refine ⟨by rw [List.append_assoc, List.singleton_append]; exact hdone, ?_⟩
      intro hmem liveOut
      have soloQ := soloOf _ _ _ prev
      have repAlone : StepsAlone c env.solo y (fun _ => True) q out :=
        stepsAlone_strand hid (stepsAlone_mono (fun _ _ => trivial) rep.path)
      have soloOut : StepsAlone c env.solo y (fun _ => True) start out :=
        StepsAlone.trans soloQ repAlone
      rcases List.mem_append.mp hmem with hd | hzz
      · -- an earlier child
        have liveQ : (q.obj? o).all Obj.live = true :=
          liveBack roots toStart (StepsAlone.reaches soloQ) (StepsAlone.reaches rep.path) liveOut
        have agMQ := ihq hd liveQ
        have okQ : ObjectPlaces.Valid o (.frozen o) q :=
          (along law okStart (StepsAlone.reaches soloQ)).1
        have agQO : PlaceAgrees q.store out.store p := by
          by_cases hq : q.obj? o = none
          · have hout : out.obj? o = none := by
              refine (life_none out o).mp (aloneNone law okQ ((life_none q o).mpr hq) ?_ rep.path)
              intro w hw eq
              obtain ⟨j, _, zeq⟩ := launchIds inputs.launched hz
              obtain ⟨j', _, z'eq⟩ := launchIds inputs.launched inp.child
              have same := sameGeneration zeq z'eq hzo (by rw [eq]; exact hw)
              have nd' : (done ++ z' :: rest).Nodup := by rw [hdone]; exact nd
              exact (List.pairwise_append.mp nd').2.2 z hd z' List.mem_cons_self same
            exact agrees_of_root hp (Or.inl rfl)
              ((emptyAt q soloQ hq).trans (emptyAt out soloOut hout).symm)
          · exact agrees_of_root hp (Or.inl rfl)
              (frozenRootKept C P c env env.solo start q out o toStart
                (StepsAlone.reaches soloQ) (StepsAlone.reaches rep.path) hq liveOut).symm
        exact agrees_trans agMQ agQO
      · -- the child itself
        have hzz' : z = z' := List.mem_singleton.mp hzz
        have hzo' : z' <+: o.1 := by rw [← hzz']; exact hzo
        have hfresh := fresh C P Q c env J V den T m y k st b ids n start after next t inputs
          z' inp.child o hzo'
        have freshQ : q.obj? o = none := hfresh.2 done (z' :: rest) q prev List.mem_cons_self
        have freshS : b.start.obj? o = none := hfresh.1
        have rQ : q.store.root? (.frozen o) = none := emptyAt q soloQ freshQ
        have reachUz : Reaches c env.solo b.start uz := StepsAlone.reaches pos.alone
        obtain ⟨_, htrace, _, hobjs, _, hstore, _⟩ := con
        have objEq : uz.obj? o = v.obj? o := by
          unfold Machine.obj?
          rw [hobjs]
        have liveUz : (uz.obj? o).all Obj.live = true := by
          rw [objEq, ← rep.born o hzo']
          exact liveOut
        have agMU : PlaceAgrees m.store uz.store p := by
          obtain ⟨tz, _, _, agree⟩ := pos.control
          exact agree p ((retained_obj (Or.inl hp)).mpr ⟨liveM, liveUz⟩)
            (outsideFrozen roots hp hzo' reachBS liveM)
        have rootEq : v.store.root? (.frozen o) = uz.store.root? (.frozen o) := by
          have := hstore ⟨.frozen o, []⟩ (fun a n h => by cases h)
          rwa [get_nil, get_nil] at this
        have agUV : PlaceAgrees uz.store v.store p := agrees_of_root hp (Or.inl rfl) rootEq.symm
        have agVO : PlaceAgrees v.store out.store p := by
          by_cases W : ∃ e ∈ stepEvents b.start uz, ∃ acc : Access, e.kind = .access acc ∧
              acc.writes = true ∧ acc.place.root = .frozen o
          · obtain ⟨e, he, acc, hk, hw, hroot⟩ := W
            have nr : acc.kind ≠ .read := fun h => by simp [Access.writes, h] at hw
            obtain ⟨hwr, hpath, _⟩ := frozenEvents reachBS reachUz o liveUz e he acc hk hroot nr
            obtain ⟨i, hi, hrec⟩ := mem_stepEvents he
            have hrecV : v.trace[i]? = some e := by rw [htrace]; exact hrec
            exact rep.written p (by rw [hp]; exact fun h => h) apart
              (by rw [hp]; exact hzo') i e acc hi hrecV hk (release_false hrecV hk hwr) hw
              (by simp [Place.covers, hp, hroot, hpath])
          · have quiet : ∀ e ∈ stepEvents b.start uz, ∀ acc : Access, e.kind = .access acc →
                acc.writes = true → acc.place.root ≠ .frozen o :=
              fun e he acc hk hw hr => W ⟨e, he, acc, hk, hw, hr⟩
            have invS : FrameStep.Inv b.start :=
              FrameStep.inv_reaches reachBS (FrameStep.inv_start c)
            have stable := rootStable invS (fun _ _ h => by cases h) reachUz quiet
            have rS : b.start.store.root? (.frozen o) = none :=
              ((absent C P Q c env J V den T m facts o).1 b.start
                ⟨reachBS, toM⟩ freshS).1
            have rV : v.store.root? (.frozen o) = none := by
              rw [rootEq, ← stable, rS]
            have nf : ¬ InFootprint b.start v p := by
              rintro (⟨e, he, acc, hk, hw, hov⟩ | ⟨act, name, hr, _⟩)
              · refine W ⟨e, ?_, acc, hk, hw, (overlaps_root hov).trans hp⟩
                unfold stepEvents at he ⊢
                rw [htrace] at he
                exact he
              · rw [hp] at hr
                cases hr
            have agVQ : PlaceAgrees v.store q.store p := agrees_of_root hp (Or.inl rfl) (rV.trans rQ.symm)
            exact agrees_trans agVQ
              (rep.untouched p (by rw [hp]; exact fun h => h) apart
                (by rw [hp]; exact hzo') nf)
        exact agrees_trans agMU (agrees_trans agUV agVO)
  exact (main ids [] u pre).2 hz liveU

/-! ## An object of the starter's own subtree that no child creates -/

theorem middleCase (roots : ObjectRootSteps) (absent : AbsentRootsEmpty)
    (started : MemberJoinStart)
    (inputs : JoinOrderInputs c env J V den T m y k st b ids n start after next t)
    (toStart : Reaches c env (Machine.start c) start)
    (toAfter : StepsAlone c env.solo y (fun _ => True) start after)
    {o : ObjId} (hyo : y <+: o.1) (hnc : ∀ z ∈ ids, ¬ z <+: o.1) {p : Place}
    (hp : p.root = .frozen o) (liveM : (m.obj? o).all Obj.live = true)
    (liveN : (next.obj? o).all Obj.live = true) {u : Machine P}
    (pre : JoinPrefix c env T m st b ids after ids [] u)
    (liveU : (u.obj? o).all Obj.live = true)
    (hout : OutsidePreserves c env start next y p) : PlaceAgrees m.store u.store p := by
  have law : StepLaw (P := P) c := ObjectPlaces.stepLaw c
  have hid : b.starter.id = y := inputs.paused.id
  have hyo' : b.starter.id <+: o.1 := by rw [hid]; exact hyo
  have keeps := ObjectPlaces.launchKeeps (c := c) (env := env) (b := b) (m := m)
    inputs.ready.wait.launch
  obtain ⟨reachB, _, _, _, _, _, _, step, rest⟩ := inputs.ready.wait.launch
  have reachBS : Reaches c env (Machine.start c) b.start :=
    appendPath reachB (.step _ _ _ (.strand _) step (.refl _))
  have reachM : Reaches c env (Machine.start c) m := appendPath reachBS rest
  have bm : Reaches c env b.before m := .step _ _ _ (.strand _) step rest
  have bn : Reaches c env b.before next :=
    appendPath bm (.step m next next (.strand y) inputs.step (.refl next))
  have facts := inputs.facts
  have hms : MemberStart c env m y k start := memberStartAt inputs
  have st' := started C P Q c env J V den T m y k st b ids n start after next t inputs
  have cntStart : (b.start.counts o.1).creations = (b.before.counts o.1).creations := keeps.2 o.1
  have cntAfter : (after.counts o.1).creations = (b.start.counts o.1).creations := by
    rw [inputs.launched.counts o.1 hyo']
  have cntM : (m.counts o.1).creations = (after.counts o.1).creations := by
    rw [st'.outside o.1 hyo hnc]
  have cntN : n.counts o.1 = b.before.counts o.1 := (inputs.paused.counts o.1 hyo).symm
  have okStart : ObjectPlaces.Valid o (.frozen o) start :=
    (along law (ObjectPlaces.initial (P := P) c (o := o) (r := .frozen o) (Or.inl rfl))
      toStart).1
  have okB : ObjectPlaces.Valid o (.frozen o) b.before :=
    (along law (ObjectPlaces.initial (P := P) c (o := o) (r := .frozen o) (Or.inl rfl))
      reachB).1
  have okN : ObjectPlaces.Valid o (.frozen o) n :=
    (along law okStart (StepsAlone.reaches inputs.paused.alone)).1
  have toU : Reaches c env.solo n u :=
    appendPath (.step n after after (.strand y) inputs.launch (.refl after))
      (StepsAlone.reaches (joinPrefix_alone pre hid))
  have soloU : StepsAlone c env.solo y (fun _ => True) start u :=
    StepsAlone.trans toAfter (joinPrefix_alone pre hid)
  by_cases hab : b.before.obj? o = none
  · -- the object has no record at the launch, nor at the join, nor on the isolated run
    have absS : b.start.obj? o = none := (keeps.1 o).mpr hab
    have absM : m.obj? o = none := noBirth reachBS rest o (cntM.trans cntAfter) absS
    have rM : m.store.root? (.frozen o) = none :=
      ((absent C P Q c env J V den T m facts o).1 m ⟨reachM, .refl m⟩ absM).1
    have absN : n.obj? o = none := absentCounts okB okN hab (by rw [cntN])
    have okAfter : ObjectPlaces.Valid o (.frozen o) after :=
      validStep law okN (show stepAt c env.solo n (.strand y) = some after from inputs.launch)
    have absAfter : after.obj? o = none :=
      absentCounts okN okAfter absN (by rw [cntAfter, cntStart, cntN])
    have absU : u.obj? o = none := (absentThrough law hnc okAfter absAfter pre).1
    have rU : u.store.root? (.frozen o) = none :=
      ((absent C P Q c env J V den T m facts o).2 y k start hms u soloU absU).1
    exact agrees_of_root hp (Or.inl rfl) (rM.trans rU.symm)
  · -- the object is older than the launch
    have presN : n.obj? o ≠ none := presentCounts okB okN hab (by rw [cntN])
    have liveB : (b.before.obj? o).all Obj.live = true :=
      liveBack roots reachB (.refl b.before) bn liveN
    have liveNn : (n.obj? o).all Obj.live = true :=
      liveBack roots toStart (StepsAlone.reaches inputs.paused.alone) toU liveU
    have outB : OutsidePreserves c env start b.before y p :=
      fun u' v src hu step' hv ho => hout u' v src hu step' (appendPath hv bn) ho
    obtain ⟨tn, _, _, agreeN⟩ := inputs.paused.control
    have agBN : PlaceAgrees b.before.store n.store p :=
      agreeN p ((retained_obj (Or.inl hp)).mpr ⟨liveB, liveNn⟩) outB
    have rMB : m.store.root? (.frozen o) = b.before.store.root? (.frozen o) :=
      frozenRootKept C P c env env b.before b.before m o reachB (.refl b.before) bm hab liveM
    have rNU : u.store.root? (.frozen o) = n.store.root? (.frozen o) :=
      frozenRootKept C P c env env.solo start n u o toStart
        (StepsAlone.reaches inputs.paused.alone) toU presN liveU
    exact agrees_trans (agrees_of_root hp (Or.inl rfl) rMB)
      (agrees_trans agBN (agrees_of_root hp (Or.inl rfl) rNU.symm))

/-! ## An object created outside the starter -/

theorem outsideCase (roots : ObjectRootSteps)
    (inputs : JoinOrderInputs c env J V den T m y k st b ids n start after next t)
    (toStart : Reaches c env (Machine.start c) start)
    (toAfter : StepsAlone c env.solo y (fun _ => True) start after)
    {o : ObjId} (hyo : ¬ y <+: o.1) {p : Place} (hp : p.root = .frozen o)
    (liveN : (next.obj? o).all Obj.live = true) {u : Machine P}
    (pre : JoinPrefix c env T m st b ids after ids [] u)
    (liveU : (u.obj? o).all Obj.live = true)
    (hout : OutsidePreserves c env start next y p) : PlaceAgrees next.store u.store p := by
  have law : StepLaw (P := P) c := ObjectPlaces.stepLaw c
  have hid : b.starter.id = y := inputs.paused.id
  obtain ⟨_, _, _, _, startB, _⟩ := inputs.paused.birth
  obtain ⟨_, _, _, _, _, _, _, step, rest⟩ := inputs.ready.wait.launch
  have bm : Reaches c env b.before m := .step _ _ _ (.strand _) step rest
  have bn : Reaches c env b.before next :=
    appendPath bm (.step m next next (.strand y) inputs.step (.refl next))
  have sn : Reaches c env start next := appendPath startB bn
  have ag1 : PlaceAgrees start.store next.store p :=
    outsideChain roots hp hyo hout start toStart (.refl start) sn liveN
  have okStart : ObjectPlaces.Valid o (.frozen o) start :=
    (along law (ObjectPlaces.initial (P := P) c (o := o) (r := .frozen o) (Or.inl rfl))
      toStart).1
  have soloU : StepsAlone c env.solo y (fun _ => True) start u :=
    StepsAlone.trans toAfter (joinPrefix_alone pre hid)
  have r2 : start.store.root? (.frozen o) = u.store.root? (.frozen o) :=
    keepSolo roots toStart (.refl start) okStart
      (fun w ok _ eq => hyo (by rw [eq]; exact ok.origin y)) soloU liveU
  exact agrees_trans (agrees_symm ag1) (agrees_of_root hp (Or.inl rfl) r2)

end Join

end JoinFrozen

/-- #1601. After every child of a nested join, a frozen value neither execution has recorded
dead agrees. -/
theorem joinFrozenAgree : JoinFrozenAgree := by
  intro roots absent fresh started _paths C P Q _ c env J V den T m y k st b ids n start after next
    t inputs u pre _s _hs _ctl _cells o p hp ret hout
  have ret' : ObjectRetained next u o := (JoinFrozen.retained_obj (Or.inl hp)).mp ret
  obtain ⟨liveN, liveU⟩ := ret'
  have hid : b.starter.id = y := inputs.paused.id
  obtain ⟨before, s0, reach0, step0, startB, _⟩ := inputs.paused.birth
  have toStart : Reaches c env (Machine.start c) start :=
    ObjectPlaces.appendPath reach0 (.step _ _ _ (.strand s0) step0 (.refl _))
  have toAfter : StepsAlone c env.solo y (fun _ => True) start after :=
    StepsAlone.trans inputs.paused.alone (.step _ _ _ trivial inputs.launch (.refl _))
  obtain ⟨reachB, _, _, _, _, _, _, step, rest⟩ := inputs.ready.wait.launch
  have reachM : Reaches c env (Machine.start c) m :=
    ObjectPlaces.appendPath reachB (.step _ _ _ (.strand _) step rest)
  have liveM : (m.obj? o).all Obj.live = true :=
    JoinFrozen.liveBack roots reachM (.refl m)
      (.step m next next (.strand y) inputs.step (.refl next)) liveN
  have unchanged : PlaceAgrees m.store next.store p :=
    inputs.reduced.unchanged p (fun z _ name => by rw [hp]; exact fun h => by cases h)
      (fun cl hcl => JoinFrozen.apart_of hp (JoinFrozen.cellRoot inputs.available hcl).1)
  by_cases hchild : ∃ z ∈ ids, z <+: o.1
  · obtain ⟨z, hz, hzo⟩ := hchild
    exact JoinFrozen.agrees_trans (JoinFrozen.agrees_symm unchanged)
      (JoinFrozen.childBorn roots absent fresh inputs toStart toAfter hz hzo hp liveM pre liveU)
  · have hnc : ∀ z ∈ ids, ¬ z <+: o.1 := fun z hz h => hchild ⟨z, hz, h⟩
    by_cases hyo : y <+: o.1
    · exact JoinFrozen.agrees_trans (JoinFrozen.agrees_symm unchanged)
        (JoinFrozen.middleCase roots absent started inputs toStart toAfter hyo hnc hp liveM
          liveN pre liveU hout)
    · exact JoinFrozen.outsideCase roots inputs toStart toAfter hyo hp liveN pre liveU hout

end Kernel
