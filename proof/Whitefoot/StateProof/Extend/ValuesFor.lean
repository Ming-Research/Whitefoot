module

public import Whitefoot.StateStatements
public import Whitefoot.StateProof.Extend.Reads

/-!
# The reads of names in scope: `ValuesForExtends` and `LocalInvariantExtends`

`State.valuesFor` reads, for each name a clause needs, the name's value and,
where that value is a reference, its referent. Each read is quiet
(`Quiet`), and the private inputs it makes have names of their own.
`MapInv st (T, m)` states both of the state and the map built so far, and
each step of the building keeps it: the read of a name's own value, one leg
of a referent (`mapLeg_inv`), its guard (`guardRead_inv`), the two legs with
the captured length (`mapSelections_inv`) and a choice of targets
(`mapAlternatives_inv`). The last four take any state and map that keep
`MapInv` and both values of `activation`, so a call's continuation and a
loop's next header take them too. Only the first maps a name, and to a value
of the state (`valuesFor_name_isVal`). `valuesFor_empty` says what names read
with no request add, as a counted loop's header reads its endpoints.
-/

@[expose] public section


namespace Kernel
namespace StateProof
namespace Extend

open Growing ValueActs

variable {σ : StateSetting}

/-! ## What the steps keep -/

/-- A state and a map built from `st0` by reads: the state is quiet over
`st0` and well formed, and each private input is a node of its own that
`st0` does not have. -/
structure MapInv (st0 : State σ) (r : State σ × ReadMap) : Prop where
  quiet : Quiet st0 r.1
  wf : WF r.1
  nodup : (r.2.inputs.map (·.name)).Nodup
  here : ∀ i ∈ r.2.inputs, r.1.has i.name = true
  new : ∀ i ∈ r.2.inputs, st0.has i.name = false

theorem MapInv.start {st : State σ} (w : WF st) {m : ReadMap} (h : m.inputs = []) : MapInv st (st, m) := by
  refine ⟨Quiet.refl st, w, ?_, ?_, ?_⟩
  · show (m.inputs.map (·.name)).Nodup
    rw [h]
    exact List.nodup_nil
  · intro i hi
    have hi' : i ∈ m.inputs := hi
    rw [h] at hi'
    cases hi'
  · intro i hi
    have hi' : i ∈ m.inputs := hi
    rw [h] at hi'
    cases hi'

theorem MapInv.step {st0 st T : State σ} {m m' : ReadMap} (h : MapInv st0 (st, m)) (h' : QuietWF st T)
    (hi : m'.inputs = m.inputs) : MapInv st0 (T, m') := by
  refine ⟨h.quiet.trans h'.1, h'.2, ?_, ?_, ?_⟩
  · show (m'.inputs.map (·.name)).Nodup
    rw [hi]
    exact h.nodup
  · intro i hm
    have hm' : i ∈ m'.inputs := hm
    rw [hi] at hm'
    exact h'.1.adds.kept.has (h.here i hm')
  · intro i hm
    have hm' : i ∈ m'.inputs := hm
    rw [hi] at hm'
    exact h.new i hm'

theorem MapInv.input {st0 st T : State σ} {m m' : ReadMap} (h : MapInv st0 (st, m)) (h' : QuietWF st T)
    {i : ReadInput} (hn : st.has i.name = false) (ht : T.has i.name = true) (hi : m'.inputs = i :: m.inputs) :
    MapInv st0 (T, m') := by
  refine ⟨h.quiet.trans h'.1, h'.2, ?_, ?_, ?_⟩
  · show (m'.inputs.map (·.name)).Nodup
    rw [hi, List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, h.nodup⟩
    obtain ⟨j, hj, he⟩ := List.mem_map.1 hm
    have := h.here j hj
    rw [he] at this
    have hs : st.has i.name = true := this
    rw [hn] at hs
    cases hs
  · intro j hm
    have hm' : j ∈ m'.inputs := hm
    rw [hi] at hm'
    rcases List.mem_cons.1 hm' with hj | hj
    · rw [hj]
      exact ht
    · exact h'.1.adds.kept.has (h.here j hj)
  · intro j hm
    have hm' : j ∈ m'.inputs := hm
    rw [hi] at hm'
    rcases List.mem_cons.1 hm' with hj | hj
    · rw [hj]
      cases hh : st0.has i.name with
      | false => rfl
      | true =>
        have hs : st.has i.name = true := h.quiet.adds.kept.has hh
        rw [hn] at hs
        cases hs
    · exact h.new j hj

/-- What a leg of a referent's read gives of the state it is made in: the
invariant, a quiet step, and a name that is a node where it gives one. -/
structure LegInv (st0 st : State σ) (r : State σ × ReadMap × Option String) : Prop where
  inv : MapInv st0 (r.1, r.2.1)
  quiet : Quiet st r.1
  has : ∀ y, r.2.2 = some y → r.1.has y = true

/-- The same of a step that leaves the map as it was. -/
structure GuardInv (st0 st : State σ) (m : ReadMap) (r : State σ × Option String) : Prop where
  inv : MapInv st0 (r.1, m)
  quiet : Quiet st r.1
  has : ∀ y, r.2 = some y → r.1.has y = true

theorem some_has {T : State σ} {a : String} (h : T.has a = true) : ∀ y, some a = some y → T.has y = true := by
  intro y hy
  rw [← Option.some.inj hy]
  exact h

theorem none_has {T : State σ} : ∀ y, (none : Option String) = some y → T.has y = true := by
  intro y hy
  cases hy

/-! ## One leg -/

theorem mapLeg_inv (hl : StateLaws σ) {st0 st : State σ} {m : ReadMap} (h : MapInv st0 (st, m)) {x ref : String}
    {t : RefTarget} (ht : TargetOk st t) (href : st.has ref = true) (target : σ.Ty) (atEntry activation : Bool)
    (ver name : String) (hname : activation = false → Plain name.toList) :
    LegInv st0 st (st.mapLeg m x ref t target atEntry activation ver name) := by
  have w : WF st := h.wf
  have href' : st.has (st.canon ref) = true := by
    rw [w.canon href]
    exact href
  unfold State.mapLeg
  dsimp only
  split
  · exact ⟨h, Quiet.refl st, none_has⟩
  next h1 =>
  have hver : st.isVer ver = true := by
    cases hv : st.isVer ver with
    | true => rfl
    | false => exact absurd (by simp [hv]) h1
  split
  · exact ⟨h, Quiet.refl st, some_has href⟩
  split
  · have hk := unused_apart st ("observation " ++ name) []
    have hs := addVal_wf w (name := st.unused ("observation " ++ name)) (v := .own)
      (ty := if t.capture.isRun = true then σ.projectionTy target else target)
      fun _ => nodeOk_unused hl st [] (plain_pre (pre := "observation ") ⟨by decide, by decide⟩ name)
        (fun y hy => by cases hy) rfl
    exact ⟨h.input hs (i := ⟨_, x, atEntry⟩) hk.2.1 (addNode_has st _ _ _) rfl, hs.1,
      some_has (addNode_has st _ _ _)⟩
  next h3 =>
  split
  · have hs := addVal_wf w (name := st.unused ("projection " ++ name))
      (v := .projection ver (st.rangeSource t.root ref))
      (ty := σ.projectionTy target)
      fun _ => nodeOk_unused hl st [] (plain_pre (pre := "projection ") ⟨by decide, by decide⟩ name)
        (fun y hy => by
          have hy' : y ∈ ver :: (st.rangeSource t.root ref).ref :: (st.rangeSource t.root ref).projection.toList := hy
          rcases List.mem_cons.1 hy' with hy' | hy'
          · rw [hy']
            exact has_of_isVer hver
          · exact rangeSource_has w t.root href' y hy') rfl
    exact ⟨h.step hs rfl, hs.1, some_has (addNode_has st _ _ _)⟩
  next h4 =>
  have hrun : t.capture.isRun = false := by simpa using h4
  split
  · have hs := addVal_wf w (name := st.unused ("slot " ++ name))
      (v := .slot ver (st.rangeSource t.root (t.capture.source ref)) t.capture.below)
      (ty := target)
      fun _ => nodeOk_unused hl st [] (plain_pre (pre := "slot ") ⟨by decide, by decide⟩ name)
        (fun y hy => by
          have hy' : y ∈ ver :: (st.rangeSource t.root (t.capture.source ref)).ref ::
            ((st.rangeSource t.root (t.capture.source ref)).projection.toList ++ t.capture.below.subscripts) := hy
          have hr := rangeSource_has w t.root (ht.source w href')
          rcases List.mem_cons.1 hy' with hy' | hy'
          · rw [hy']
            exact has_of_isVer hver
          rcases List.mem_cons.1 hy' with hy' | hy'
          · exact hr y (by rw [hy']; exact List.mem_cons_self)
          rcases List.mem_append.1 hy' with hy' | hy'
          · exact hr y (List.mem_cons_of_mem _ hy')
          · exact ht.below y hy') rfl
    exact ⟨h.step hs rfl, hs.1, some_has (addNode_has st _ _ _)⟩
  next h5 =>
  have hplain : t.capture = .plain := by simpa using h5
  have hpt : st.placeTy ver t = (st.tyOf ver).bind fun base => pathTy σ base t.path := by
    unfold State.placeTy
    rw [hplain]
  have htyped : ((st.tyOf ver).bind fun base => pathTy σ base t.path).any (σ.sameTy target) = true := by
    rw [← hpt]
    cases ha : (st.placeTy ver t).any (σ.sameTy target) with
    | true => rfl
    | false =>
      refine absurd ?_ h3
      rw [ha, hrun, hplain]
      exact Bool.or_true _
  obtain ⟨sel, hsel, hsame⟩ : ∃ sel, (st.tyOf ver).bind (fun base => pathTy σ base t.path) = some sel ∧
      σ.sameTy target sel = true := by
    cases hs : (st.tyOf ver).bind (fun base => pathTy σ base t.path) with
    | none =>
      rw [hs] at htyped
      simp at htyped
    | some sel =>
      rw [hs] at htyped
      exact ⟨sel, rfl, htyped⟩
  split
  · next base hbase =>
    have hb := has_of_isVal (projectionOf_isVal w hbase)
    have hs := addVal_wf w (name := st.unused ("slot " ++ name))
      (v := .slot ver (st.rangeSource t.root base) t.path)
      (ty := target)
      fun _ => nodeOk_unused hl st [] (plain_pre (pre := "slot ") ⟨by decide, by decide⟩ name)
        (fun y hy => by
          have hy' : y ∈ ver :: (st.rangeSource t.root base).ref ::
            ((st.rangeSource t.root base).projection.toList ++ t.path.subscripts) := hy
          have hr := rangeSource_has w t.root (ref := base) (by rw [w.canon hb]; exact hb)
          rcases List.mem_cons.1 hy' with hy' | hy'
          · rw [hy']
            exact has_of_isVer hver
          rcases List.mem_cons.1 hy' with hy' | hy'
          · exact hr y (by rw [hy']; exact List.mem_cons_self)
          rcases List.mem_append.1 hy' with hy' | hy'
          · exact hr y (List.mem_cons_of_mem _ hy')
          · exact ht.path y hy') rfl
    exact ⟨h.step hs rfl, hs.1, some_has (addNode_has st _ _ _)⟩
  split
  · have hs := addVal_wf w (name := st.unused ("selection " ++ name)) (v := .read ver t.path)
      (ty := target)
      fun _ => nodeOk_unused hl st [] (plain_pre (pre := "selection ") ⟨by decide, by decide⟩ name)
        (fun y hy => by
          have hy' : y ∈ ver :: t.path.subscripts := hy
          rcases List.mem_cons.1 hy' with hy' | hy'
          · rw [hy']
            exact has_of_isVer hver
          · exact ht.path y hy') (by
          show (st.isVer ver && ((st.tyOf ver).bind fun ty => pathTy σ ty t.path).any fun ty =>
            σ.sameTy ty target) = true
          rw [hver, hsel, Bool.true_and]
          show σ.sameTy sel target = true
          rw [hl.same_ty _ _ hsame]
          exact hl.same_ty_refl sel)
    exact ⟨h.step hs rfl, hs.1, some_has (addNode_has st _ _ _)⟩
  · have hrn : ReadName st (if activation then st.readKey ver t.path else st.unused name) ver t.path := by
      cases activation with
      | true => exact readKey_name hl w ver t.path
      | false => exact readName_unused hl st [] ver t.path (hname rfl)
    have hr := readVer_wf hl w hrn hver (canonical_has_of_has w ht.path)
    refine ⟨h.step ⟨hr.quiet, hr.wf⟩ rfl, hr.quiet, some_has (has_of_isVal (hr.value ?_))⟩
    simp only [pathTy_canonical]
    rw [hsel]
    rfl

/-! ## The guard of a leg -/

theorem guardRead_inv (hl : StateLaws σ) {st0 st : State σ} {m : ReadMap} (h : MapInv st0 (st, m))
    {ts : List RefTarget} {src : Option String} (hts : ∀ t ∈ ts, TargetOk st t)
    (hsrc : ∀ y, src = some y → st.has y = true) : GuardInv st0 st m (st.guardRead ts src) := by
  have w : WF st := h.wf
  unfold State.guardRead
  cases ts with
  | nil => exact ⟨h, Quiet.refl st, hsrc⟩
  | cons u us =>
    cases hb : src.bind st.tyOf with
    | none => exact ⟨h, Quiet.refl st, none_has⟩
    | some ty =>
      have hs := addVal_wf w (name := st.unused ("guarded " ++ src.getD "")) (v := .guarded (u :: us) src)
        (ty := ty) fun _ => nodeOk_unused hl st [] (plain_pre (pre := "guarded ") ⟨by decide, by decide⟩ _)
          (fun y hy => by
            have hy' : y ∈ ((u :: us).flatMap fun t => choiceReads t.choice) ++ src.toList := hy
            rcases List.mem_append.1 hy' with hy' | hy'
            · obtain ⟨t, hm, hc⟩ := List.mem_flatMap.1 hy'
              exact choice_has (hts t hm) y hc
            · exact hsrc y (Option.mem_toList.1 hy')) rfl
      exact ⟨h.step hs rfl, hs.1, some_has (addNode_has st _ _ _)⟩

/-! ## The two legs of one target -/

/-- The entry leg of `State.mapSelections`. -/
def entryLeg (st : State σ) (m : ReadMap) (x ref : String) (t : RefTarget) (target : σ.Ty)
    (entry : Option (String × String)) (activation : Bool) : State σ × ReadMap × Option String :=
  match entry with
  | none => (st, m, none)
  | some (ev, en) => st.mapLeg m x ref t target true activation ev en

/-- The captured length `State.mapSelections` reads. -/
def capturedLength (st : State σ) (ref : String) (t : RefTarget) (current initial : Option String) :
    State σ × Option String :=
  if !t.capture.isRun || (current.isNone && initial.isNone) then (st, none)
  else lengthRead st ref

theorem lengthNode_wf (hl : StateLaws σ) {st : State σ} (w : WF st) {ref : String} (href : st.has ref = true) :
    QuietWF st (st.lengthNode ref).1 := by
  unfold State.lengthNode
  dsimp only
  split
  · exact ⟨Quiet.refl st, w⟩
  · exact addVal_wf w fun _ => nodeOk_unused hl st []
      (plain_pre (pre := "length ") ⟨by decide, by decide⟩ ref) (fun y hy => by
        have hy' : y ∈ [st.canon ref] := hy
        rw [List.mem_singleton.1 hy', w.canon href]
        exact href) rfl

theorem lengthNode_has (hl : StateLaws σ) (st : State σ) (ref : String) :
    (st.lengthNode ref).1.has (st.lengthNode ref).2 = true := has_of_mem (lengthNode_mem hl st ref)

theorem lengthRead_wf (hl : StateLaws σ) {st : State σ} (w : WF st) {ref : String} (href : st.has ref = true) :
    QuietWF st (lengthRead st ref).1 := by
  have h := lengthNode_wf hl w href
  exact h.trans (addTypeFacts_wf h.2 _ _ (h.2.isVal_of_kind (lengthNode_mem hl st ref) rfl)).quiet

/-- The targets that guard a selection of `t`. -/
def guardsOf (t : RefTarget) : List RefTarget := if t.choice.isNone && t.cond.isEmpty then [] else [t]

theorem mapSelections_eq {st : State σ} {m : ReadMap} {x ref : String} {t : RefTarget}
    {entry : Option (String × String)} {name : String} {activation : Bool} {ver : String} {target : σ.Ty}
    (hv : st.rootVer t.root = some ver) (hr : (st.tyOf (st.canon ref)).bind σ.referent = some target)
    {r1 r2 : State σ × ReadMap × Option String} {r3 g1 g2 g3 : State σ × Option String}
    (e1 : st.mapLeg m x ref t target false activation ver name = r1)
    (e2 : entryLeg r1.1 r1.2.1 x ref t target entry activation = r2)
    (e3 : capturedLength r2.1 ref t r1.2.2 r2.2.2 = r3)
    (e4 : r3.1.guardRead (guardsOf t) r1.2.2 = g1) (e5 : g1.1.guardRead (guardsOf t) r2.2.2 = g2)
    (e6 : g2.1.guardRead (guardsOf t) r3.2 = g3) :
    (st.mapSelections m x ref t entry name activation).1 = g3.1 ∧
      (st.mapSelections m x ref t entry name activation).2.inputs = r2.2.1.inputs := by
  subst e6
  subst e5
  subst e4
  subst e3
  subst e2
  subst e1
  unfold State.mapSelections
  rw [hv, hr]
  rcases entry with _ | ⟨ev, en⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

theorem mapSelections_step (hl : StateLaws σ) {st0 st : State σ} {m : ReadMap} (h : MapInv st0 (st, m))
    {x ref : String} {t : RefTarget} (ht : TargetOk st t) (href : st.has ref = true)
    (entry : Option (String × String)) (name : String) (activation : Bool)
    (hname : activation = false → Plain name.toList ∧ ∀ e, entry = some e → Plain e.2.toList) :
    MapInv st0 (st.mapSelections m x ref t entry name activation) ∧
      Quiet st (st.mapSelections m x ref t entry name activation).1 := by
  cases hv : st.rootVer t.root with
  | none =>
    unfold State.mapSelections
    rw [hv]
    exact ⟨h, Quiet.refl st⟩
  | some ver =>
    cases hr : (st.tyOf (st.canon ref)).bind σ.referent with
    | none =>
      unfold State.mapSelections
      rw [hv, hr]
      exact ⟨h, Quiet.refl st⟩
    | some target =>
      have L1 := mapLeg_inv hl h ht href (x := x) target false activation ver name fun ha => (hname ha).1
      generalize e1 : st.mapLeg m x ref t target false activation ver name = r1 at L1
      have t1 := ht.mono L1.quiet.adds.kept
      have ref1 := L1.quiet.adds.kept.has href
      have L2 : LegInv st0 r1.1 (entryLeg r1.1 r1.2.1 x ref t target entry activation) := by
        cases entry with
        | none => exact ⟨L1.inv, Quiet.refl _, none_has⟩
        | some e =>
          obtain ⟨ev, en⟩ := e
          exact mapLeg_inv hl L1.inv t1 ref1 target true activation ev en fun ha => (hname ha).2 _ rfl
      generalize e2 : entryLeg r1.1 r1.2.1 x ref t target entry activation = r2 at L2
      have t2 := t1.mono L2.quiet.adds.kept
      have ref2 := L2.quiet.adds.kept.has ref1
      have L3 : GuardInv st0 r2.1 r2.2.1 (capturedLength r2.1 ref t r1.2.2 r2.2.2) := by
        unfold capturedLength
        split
        · exact ⟨L2.inv, Quiet.refl _, none_has⟩
        · have hs := lengthRead_wf hl L2.inv.wf ref2
          exact ⟨L2.inv.step hs rfl, hs.1, some_has ((lengthRead_typed r2.1 ref).has (lengthNode_has hl r2.1 ref))⟩
      generalize e3 : capturedLength r2.1 ref t r1.2.2 r2.2.2 = r3 at L3
      have hg : ∀ {T : State σ}, TargetOk T t → ∀ u ∈ guardsOf t, TargetOk T u := by
        intro T hT u hu
        unfold guardsOf at hu
        split at hu
        · cases hu
        · rw [List.mem_singleton.1 hu]
          exact hT
      have t3 := t2.mono L3.quiet.adds.kept
      have G1 := guardRead_inv hl L3.inv (hg t3) (src := r1.2.2) fun y hy =>
        L3.quiet.adds.kept.has (L2.quiet.adds.kept.has (L1.has y hy))
      generalize e4 : r3.1.guardRead (guardsOf t) r1.2.2 = g1 at G1
      have t4 := t3.mono G1.quiet.adds.kept
      have G2 := guardRead_inv hl G1.inv (hg t4) (src := r2.2.2) fun y hy =>
        G1.quiet.adds.kept.has (L3.quiet.adds.kept.has (L2.has y hy))
      generalize e5 : g1.1.guardRead (guardsOf t) r2.2.2 = g2 at G2
      have t5 := t4.mono G2.quiet.adds.kept
      have G3 := guardRead_inv hl G2.inv (hg t5) (src := r3.2) fun y hy =>
        G2.quiet.adds.kept.has (G1.quiet.adds.kept.has (L3.has y hy))
      generalize e6 : g2.1.guardRead (guardsOf t) r3.2 = g3 at G3
      obtain ⟨q1, q2⟩ := mapSelections_eq hv hr e1 e2 e3 e4 e5 e6
      have hfin : MapInv st0 (g3.1, (st.mapSelections m x ref t entry name activation).2) :=
        G3.inv.step ⟨Quiet.refl _, G3.inv.wf⟩ q2
      have hquiet := ((((L1.quiet.trans L2.quiet).trans L3.quiet).trans G1.quiet).trans G2.quiet).trans G3.quiet
      rw [← q1] at hfin hquiet
      exact ⟨hfin, hquiet⟩

theorem mapSelections_inv (hl : StateLaws σ) {st0 st : State σ} {m : ReadMap} (h : MapInv st0 (st, m))
    {x ref : String} {t : RefTarget} (ht : TargetOk st t) (href : st.has ref = true)
    (entry : Option (String × String)) (name : String) (activation : Bool)
    (hname : activation = false → Plain name.toList ∧ ∀ e, entry = some e → Plain e.2.toList) :
    MapInv st0 (st.mapSelections m x ref t entry name activation) :=
  (mapSelections_step hl h ht href entry name activation hname).1

/-- A leg maps no name. -/
theorem mapLeg_name (st : State σ) (m : ReadMap) (x ref : String) (t : RefTarget) (target : σ.Ty)
    (atEntry activation : Bool) (ver name : String) :
    (st.mapLeg m x ref t target atEntry activation ver name).2.1.name = m.name := by
  unfold State.mapLeg
  dsimp only
  repeat' split
  all_goals rfl

/-- The reads of a referent map no name. -/
theorem mapSelections_name (st : State σ) (m : ReadMap) (x ref : String) (t : RefTarget)
    (entry : Option (String × String)) (name : String) (activation : Bool) :
    (st.mapSelections m x ref t entry name activation).2.name = m.name := by
  unfold State.mapSelections
  split
  · next ver target _ _ =>
    rcases entry with _ | ⟨ev, en⟩
    · exact mapLeg_name st m x ref t target false activation ver name
    · exact (mapLeg_name _ _ x ref t target true activation ev en).trans
        (mapLeg_name st m x ref t target false activation ver name)
  · rfl

/-! ## A choice of targets -/

/-- The captured length of `State.mapAlternatives`. -/
def alternativeLength (x ref : String) (ts : List RefTarget) (isRange : Bool) (r : State σ × ReadMap) :
    State σ × ReadMap :=
  let (s, m) := r
  if !isRange || ((m.deref x).isNone && (m.entryDeref x).isNone) then (s, m)
  else
    let z := s.lengthNode ref
    let len := z.1.guardRead ts (some z.2)
    (len.1, { m with length := fun y => if y == x then len.2 else m.length y })

theorem mapAlternatives_eq (st : State σ) (m : ReadMap) (x ref : String) (entryVers : String → Option String) :
    st.mapAlternatives m x ref entryVers =
      if !st.hasAlternatives ref then (st, m) else
      match (st.tyOf (st.canon ref)).bind σ.referent with
      | none => (st, m)
      | some ty =>
        let ts := st.targetsOf st.nodes.length ref
        let isRange := ts.all (·.capture.isRun)
        let ty := if isRange then σ.projectionTy ty else ty
        alternativeLength x ref ts isRange
          ([false, true].foldl (alternativeStep st ts x ref ty entryVers) (st, m)) := rfl

/-- A choice of targets is read from their versions, or observed. -/
theorem alternativeVal_ok (hl : StateLaws σ) {st s : State σ} (hq : Quiet st s) {known : RefTarget → Bool}
    {ts : List RefTarget}
    {version : String → Option String} {ty : σ.Ty} (hts : ∀ t ∈ ts, TargetOk st t)
    (hver : (ts.all fun u => (version u.root).any st.isVer) = true) (base : String) (hb : Plain base.toList) :
    NodeOk s ⟨s.unused base, .val (st.alternativeVal known ts version ty), ty⟩ := by
  unfold State.alternativeVal State.alternativeReads
  split
  · next reads hk =>
    split at hk
    · next hall =>
      cases hk
      have hone : ∀ t ∈ ts, ∃ ver, version t.root = some ver ∧ st.isVer ver = true ∧
          ((st.tyOf ver).bind fun b => pathTy σ b t.path).any (σ.sameTy ty) = true := by
        intro t ht
        have h1 := List.all_eq_true.1 hver t ht
        have h2 := List.all_eq_true.1 hall t ht
        simp only [Bool.and_eq_true, beq_iff_eq] at h2
        cases hv : version t.root with
        | none => rw [hv] at h1; cases h1
        | some ver =>
          rw [hv] at h1
          have h3 := h2.2
          rw [hv] at h3
          have h4 : (st.placeTy ver t).any (σ.sameTy ty) = true := h3
          unfold State.placeTy at h4
          rw [h2.1.1.1] at h4
          exact ⟨ver, rfl, h1, h4⟩
      refine nodeOk_unused hl s [] hb (fun y hy => ?_) ?_
      · have hy' : y ∈ (ts.map fun t => (⟨t, (version t.root).getD "", t.path, "", none⟩ : RefRead)).flatMap
            RefRead.operands := hy
        obtain ⟨r, hr, hy'⟩ := List.mem_flatMap.1 hy'
        obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hr
        obtain ⟨ver, hv, hi, _⟩ := hone t ht
        rw [hv] at hy'
        have hy2 : y ∈ ver :: (t.path.subscripts ++ choiceReads t.choice ++ []) := hy'
        rw [List.append_nil] at hy2
        rcases List.mem_cons.1 hy2 with rfl | hy2
        · exact hq.adds.kept.has (has_of_isVer hi)
        · rcases List.mem_append.1 hy2 with hy2 | hy2
          · exact hq.adds.kept.has ((hts t ht).path y hy2)
          · exact hq.adds.kept.has (choice_has (hts t ht) y hy2)
      · show ((ts.map fun t => (⟨t, (version t.root).getD "", t.path, "", none⟩ : RefRead)).all fun r =>
          s.isVer r.version && (r.source.isSome ||
            ((s.tyOf r.version).bind fun b => pathTy σ b r.path).any (σ.sameTy ty))) = true
        rw [List.all_eq_true]
        intro r hr
        obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hr
        obtain ⟨ver, hv, hi, hty⟩ := hone t ht
        rw [hv]
        show (s.isVer ver && (false || ((s.tyOf ver).bind fun b => pathTy σ b t.path).any (σ.sameTy ty))) = true
        rw [hq.adds.kept.isVer hi, Bool.true_and, Bool.false_or]
        cases hb : st.tyOf ver with
        | none => rw [hb] at hty; cases hty
        | some b =>
          rw [hb] at hty
          rw [hq.adds.kept.tyOf _ hb]
          exact hty
    · cases hk
  · exact nodeOk_unused hl s [] hb (fun y hy => by
      have hy' : y ∈ (ts.flatMap fun t => choiceReads t.choice) ++ (none : Option String).toList := hy
      rcases List.mem_append.1 hy' with hy' | hy'
      · obtain ⟨t, hm, hc⟩ := List.mem_flatMap.1 hy'
        exact hq.adds.kept.has (choice_has (hts t hm) y hc)
      · simp at hy') rfl

theorem alternativeStep_inv (hl : StateLaws σ) {st0 st s : State σ} {m : ReadMap} (hq : Quiet st s)
    (h : MapInv st0 (s, m)) {x ref : String} {entryVers : String → Option String} {ts : List RefTarget} {ty : σ.Ty}
    (hts : ∀ t ∈ ts, TargetOk st t) (atEntry : Bool) :
    Quiet st (alternativeStep st ts x ref ty entryVers (s, m) atEntry).1 ∧
      MapInv st0 (alternativeStep st ts x ref ty entryVers (s, m) atEntry) := by
  have w : WF s := h.wf
  have hk := unused_apart s ("observation " ++ ref) []
  have hs := fun (kn : RefTarget → Bool) (version : String → Option String) (hc : (ts.all fun u => (version u.root).any st.isVer) = true) =>
    addVal_wf w (name := s.unused ("observation " ++ ref)) (v := st.alternativeVal kn ts version ty) (ty := ty)
      fun _ => alternativeVal_ok hl hq hts hc _ (plain_pre (pre := "observation ") ⟨by decide, by decide⟩ ref)
  have one : ∀ (kn : RefTarget → Bool) (version : String → Option String) (m' : ReadMap),
      (ts.all fun u => (version u.root).any st.isVer) = true →
      m'.inputs = (if (st.alternativeReads kn ts version ty).isSome then m.inputs
        else ⟨s.unused ("observation " ++ ref), x, atEntry⟩ :: m.inputs) →
      Quiet st (s.addNode (s.unused ("observation " ++ ref)) (.val (st.alternativeVal kn ts version ty)) ty) ∧
        MapInv st0 (s.addNode (s.unused ("observation " ++ ref)) (.val (st.alternativeVal kn ts version ty)) ty, m') := by
    intro kn version m' hc hi
    refine ⟨hq.trans (hs kn version hc).1, ?_⟩
    split at hi
    · exact h.step (hs kn version hc) hi
    · exact h.input (hs kn version hc) (i := ⟨_, x, atEntry⟩) hk.2.1 (addNode_has s _ _ _) hi
  have known : ∀ {b c : Bool}, ¬ (b || !c) = true → c = true := by
    intro b c hc
    cases c
    · exact absurd (Bool.or_true b) hc
    · rfl
  cases atEntry with
  | false =>
    unfold alternativeStep
    simp only [Bool.false_eq_true, ↓reduceIte]
    split
    · exact ⟨hq, h⟩
    · next hc => exact one _ st.rootVer _ (known hc) rfl
  | true =>
    unfold alternativeStep
    simp only [↓reduceIte]
    split
    · exact ⟨hq, h⟩
    · next hc => exact one _ entryVers _ (known hc) rfl

theorem mapAlternatives_step (hl : StateLaws σ) {st0 st : State σ} {m : ReadMap} (h : MapInv st0 (st, m))
    (x : String) {ref : String} (href : st.has ref = true) (entryVers : String → Option String) :
    MapInv st0 (st.mapAlternatives m x ref entryVers) ∧ Quiet st (st.mapAlternatives m x ref entryVers).1 := by
  have w : WF st := h.wf
  rw [mapAlternatives_eq]
  split
  · exact ⟨h, Quiet.refl st⟩
  · split
    · exact ⟨h, Quiet.refl st⟩
    · next ty _ =>
      dsimp only
      have hts := targetsOf_ok w st.nodes.length ref
      generalize st.targetsOf st.nodes.length ref = ts at hts ⊢
      have hf := foldl_inv (fun r : State σ × ReadMap => Quiet st r.1 ∧ MapInv st0 r) [false, true]
        (g := alternativeStep st ts x ref
          (if (ts.all (·.capture.isRun)) = true then σ.projectionTy ty else ty) entryVers)
        (fun r b _ hr => by
          obtain ⟨s, m'⟩ := r
          exact alternativeStep_inv hl hr.1 hr.2 hts b) (st, m) ⟨Quiet.refl st, h⟩
      generalize List.foldl (alternativeStep st ts x ref
          (if (ts.all (·.capture.isRun)) = true then σ.projectionTy ty else ty) entryVers) (st, m) [false, true] = r at hf ⊢
      obtain ⟨s, m'⟩ := r
      obtain ⟨hq, hi⟩ := hf
      have hs' : WF s := hi.wf
      have hrs : s.has ref = true := hq.adds.kept.has href
      unfold alternativeLength
      dsimp only
      split
      · exact ⟨hi, hq⟩
      · have hs := lengthNode_wf hl hs' hrs
        have hz := lengthNode_has hl s ref
        have G := guardRead_inv hl (hi.step hs (m' := m') rfl) (ts := ts)
          (src := some (s.lengthNode ref).2)
          (fun t ht => (hts t ht).mono (hq.trans hs.1).adds.kept) (some_has hz)
        exact ⟨G.inv.step ⟨Quiet.refl _, G.inv.wf⟩ rfl, (hq.trans hs.1).trans G.quiet⟩

theorem mapAlternatives_inv (hl : StateLaws σ) {st0 st : State σ} {m : ReadMap} (h : MapInv st0 (st, m))
    (x : String) {ref : String} (href : st.has ref = true) (entryVers : String → Option String) :
    MapInv st0 (st.mapAlternatives m x ref entryVers) :=
  (mapAlternatives_step hl h x href entryVers).1

theorem alternativeStep_name (st : State σ) (x ref : String) (entryVers : String → Option String)
    (ts : List RefTarget) (ty : σ.Ty) (acc : State σ × ReadMap) (atEntry : Bool) :
    (alternativeStep st ts x ref ty entryVers acc atEntry).2.name = acc.2.name := by
  obtain ⟨s, m⟩ := acc
  unfold alternativeStep
  dsimp only
  repeat' (first | rfl | split)

theorem alternativeLength_name (x ref : String) (ts : List RefTarget) (isRange : Bool) (r : State σ × ReadMap) :
    (alternativeLength x ref ts isRange r).2.name = r.2.name := by
  obtain ⟨s, m⟩ := r
  unfold alternativeLength
  dsimp only
  split <;> rfl

/-- The reads of a choice of targets map no name. -/
theorem mapAlternatives_name (st : State σ) (m : ReadMap) (x ref : String) (entryVers : String → Option String) :
    (st.mapAlternatives m x ref entryVers).2.name = m.name := by
  rw [mapAlternatives_eq]
  split
  · rfl
  · split
    · rfl
    · dsimp only
      rw [alternativeLength_name, List.foldl_cons, List.foldl_cons, List.foldl_nil, alternativeStep_name,
        alternativeStep_name]

/-! ## Every name -/

/-- The step of `State.valuesFor` for one name. -/
def nameStep (entryVers : String → Option String) (acc : State σ × ReadMap) (x : String) : State σ × ReadMap :=
  let (st, m) := acc
  match st.names.lookup x with
  | some r =>
    match st.rootVer r with
    | some ver => if !st.isVer ver then acc else
      let vName := st.readKey ver []
      let st := st.readInto vName r []
      let ref := st.canon vName
      let m := { m with name := fun y => if y == x then some ref else m.name y }
      match st.singleTarget ref with
      | some t =>
        match st.rootVer t.root with
        | some tv =>
          let initial := (entryVers t.root).map fun ev => (ev, versionReadName ev t.path)
          st.mapSelections m x ref t initial (versionReadName tv t.path) true
        | none => (st, m)
      | none => st.mapAlternatives m x ref entryVers
    | none => acc
  | none => acc

theorem valuesFor_eq (st : State σ) (xs : List String) (entryVers : String → Option String)
    (requests : Option (List ReadUse)) (parts : Bool := false) :
    st.valuesFor xs entryVers requests parts = xs.eraseDups.foldl (nameStep entryVers)
      (st, { requests, shadowed := fun y => (st.names.lookup y).isSome, parts }) := rfl

/-- The whole of a version is a value of its type, so a read of it is named. -/
theorem whole_isSome {st : State σ} {root ver : String} (hr : st.rootVer root = some ver) (hv : st.isVer ver = true) :
    (((st.rootVer root).bind st.tyOf).bind fun t => pathTy σ t []).isSome = true := by
  obtain ⟨n, _, hn, _⟩ := isVer_iff.1 hv
  rw [hr]
  show ((st.tyOf ver).bind fun t => pathTy σ t []).isSome = true
  rw [tyOf_of_node? hn]
  rfl

/-- Each name the map gives stands for a value of the state. -/
def NamesInv (r : State σ × ReadMap) : Prop := ∀ y v, r.2.name y = some v → r.1.isVal v = true

theorem NamesInv.step {st : State σ} {m : ReadMap} {r : State σ × ReadMap} (h : NamesInv (st, m))
    (hq : Quiet st r.1) (hn : r.2.name = m.name) : NamesInv r := by
  intro y v hy
  rw [hn] at hy
  exact hq.adds.kept.isVal (h y v hy)

theorem nameStep_inv (hl : StateLaws σ) {st0 : State σ} (entryVers : String → Option String)
    {acc : State σ × ReadMap} (hacc : MapInv st0 acc ∧ NamesInv acc) (x : String) :
    MapInv st0 (nameStep entryVers acc x) ∧ NamesInv (nameStep entryVers acc x) := by
  obtain ⟨st, m⟩ := acc
  obtain ⟨h, hnames⟩ := hacc
  have w : WF st := h.wf
  unfold nameStep
  dsimp only
  cases hx : st.names.lookup x with
  | none => exact ⟨h, hnames⟩
  | some r =>
    dsimp only
    cases hr : st.rootVer r with
    | none => exact ⟨h, hnames⟩
    | some ver =>
      dsimp only
      split
      · exact ⟨h, hnames⟩
      next hv =>
      have hver : st.isVer ver = true := by
        cases hc : st.isVer ver with
        | true => rfl
        | false => exact absurd (by rw [hc]; rfl) hv
      have hp : st.projectionOf r = none := by
        unfold State.projectionOf
        rw [formal?_of_name hx]
        rfl
      have R := readInto_wf hl w (name := st.readKey ver []) (root := r) (path := [])
        (fun ver' hv' => by
          rw [hr] at hv'
          rw [← Option.some.inj hv']
          exact readKey_name hl w ver []) (Or.inl hp) (fun i hi => by cases hi)
      have hval := R.value (whole_isSome hr hver)
      generalize st.readInto (st.readKey ver []) r [] = st1 at R hval ⊢
      generalize st1.canon (st.readKey ver []) = ref at hval ⊢
      have w1 : WF st1 := R.wf
      have href := has_of_isVal hval
      have h1 : MapInv st0 (st1, { m with name := fun y => if y == x then some ref else m.name y }) :=
        h.step ⟨R.quiet, R.wf⟩ rfl
      have n1 : NamesInv (st1, { m with name := fun y => if y == x then some ref else m.name y }) := by
        intro y v hy
        have hy' : (if y == x then some ref else m.name y) = some v := hy
        split at hy'
        · rw [← Option.some.inj hy']
          exact hval
        · exact R.quiet.adds.kept.isVal (hnames y v hy')
      cases hs : st1.singleTarget ref with
      | none =>
        have h2 := mapAlternatives_step hl h1 x href entryVers
        exact ⟨h2.1, n1.step h2.2 (mapAlternatives_name st1 _ x ref entryVers)⟩
      | some t =>
        dsimp only
        cases ht : st1.rootVer t.root with
        | none => exact ⟨h1, n1⟩
        | some tv =>
          have h2 := mapSelections_step hl h1 (x := x) (singleTarget_ok w1 hs) href
            ((entryVers t.root).map fun ev => (ev, versionReadName ev t.path)) (versionReadName tv t.path) true
            fun ha => by cases ha
          exact ⟨h2.1, n1.step h2.2 (mapSelections_name st1 _ x ref t _ _ true)⟩

/-! ## The statements -/

theorem listSame_refl {α : Type} {eq : α → α → Bool} (h : ∀ a, eq a a = true) :
    ∀ l : List α, State.listSame eq l l = true
  | [] => rfl
  | a :: l => by
    show (eq a a && State.listSame eq l l) = true
    rw [h a, listSame_refl h l]
    rfl

theorem readUse_same_refl (u : ReadUse) : u.same u = true := by
  have h := listSame_refl (eq := fun (x y : Binder) => x.var == y.var && x.lo.beq y.lo && x.hi.beq y.hi)
    (fun b => by simp [term_beq_refl]) u.scope
  simp [ReadUse.same, term_beq_refl, h]

theorem formalReads_same_refl (d : FormalReads) : d.same d = true := by
  simp [FormalReads.same, listSame_refl readUse_same_refl]

theorem sameFormals_of_known {a b : State σ} (h : a.known = b.known) : a.sameFormals b = true := by
  unfold State.sameFormals
  rw [h]
  exact listSame_refl (fun e => by simp [formalReads_same_refl]) b.known

/-- The state and the map `State.valuesFor` gives of a well-formed state. -/
theorem valuesFor_step (hl : StateLaws σ) {st : State σ} (w : WF st) (xs : List String)
    (entryVers : String → Option String) (requests : Option (List ReadUse)) (parts : Bool := false) :
    MapInv st (st.valuesFor xs entryVers requests parts) ∧ NamesInv (st.valuesFor xs entryVers requests parts) := by
  rw [valuesFor_eq st xs entryVers requests parts]
  exact foldl_inv (fun r => MapInv st r ∧ NamesInv r) _ (fun r x _ hr => nameStep_inv hl entryVers hr x) _
    ⟨MapInv.start w rfl, fun _ _ h => by cases h⟩

theorem valuesFor_inv (hl : StateLaws σ) {st : State σ} (w : WF st) (xs : List String)
    (entryVers : String → Option String) (requests : Option (List ReadUse)) (parts : Bool := false) :
    MapInv st (st.valuesFor xs entryVers requests parts) := (valuesFor_step hl w xs entryVers requests parts).1

/-- Each name `State.valuesFor` maps stands for a value of the state it
gives. -/
theorem valuesFor_name_isVal (hl : StateLaws σ) {st : State σ} (w : WF st) (xs : List String)
    (entryVers : String → Option String) (requests : Option (List ReadUse)) :
    NamesInv (st.valuesFor xs entryVers requests) := (valuesFor_step hl w xs entryVers requests).2

/-! ## Names read with no request

A counted loop's header reads the names of its endpoints and requests no read
of a referent. Such a read adds nothing but the values of the names, under
names of a form `State.madeByTransfer` holds of, so a name of no such form
that was free stays free. -/

/-- The name is no node and no alias of the state. -/
structure Unused (st : State σ) (x : String) : Prop where
  new : st.has x = false
  free : st.aliases.lookup x = none

theorem has_eq_of_node? {st T : State σ} {x : String} (h : T.node? x = st.node? x) : T.has x = st.has x := by
  unfold State.has
  rw [h]

theorem Unused.same {st T : State σ} {x : String} (h : Unused st x) (hn : T.nodes = st.nodes)
    (ha : T.aliases = st.aliases) : Unused T x := by
  have hq : T.node? x = st.node? x := by
    unfold State.node?
    rw [hn]
  exact ⟨by rw [has_eq_of_node? hq]; exact h.new, by rw [ha]; exact h.free⟩

theorem Unused.addValue {st : State σ} {x : String} (h : Unused st x) {name : String} (hx : x ≠ name) (sv : SVal)
    (ty : σ.Ty) : Unused (st.addValue name sv ty) x :=
  ⟨by rw [has_eq_of_node? (addValue_node?_ne st name sv ty hx)]; exact h.new,
    by rw [addValue_aliases]; exact h.free⟩

theorem Unused.readVer {st : State σ} {x : String} (h : Unused st x) {name : String} (hx : x ≠ name) (ver : String)
    (path : SPath) : Unused (st.readVer name ver path) x := by
  rw [readVer_eq]
  split
  · exact h
  · split
    · next y _ =>
      have h1 : Unused (st.alias name y) x := by
        refine ⟨by rw [has_eq_of_node? (alias_node? st name y x)]; exact h.new, ?_⟩
        unfold State.alias
        split
        · exact h.free
        · show ((name, st.canon y) :: st.aliases).lookup x = none
          rw [List.lookup_cons, beq_eq_false_iff_ne.2 hx]
          exact h.free
      exact h1.same (addTypeFacts_nodes _ _ _ _) (addTypeFacts_aliases _ _ _ _)
    · exact h.addValue hx _ _

theorem Unused.readInto {st : State σ} {x : String} (h : Unused st x) {name : String} (hx : x ≠ name) (root : String)
    (path : SPath) : Unused (st.readInto name root path) x := by
  unfold State.readInto
  repeat' split
  all_goals first
    | exact h.readVer hx _ _
    | exact h.addValue hx _ _
    | exact h

theorem made_of_v {x : String} (h : x.startsWith "v " = true) : State.madeByTransfer x = true := by
  unfold State.madeByTransfer
  simp [h]

theorem made_of_alternate {x : String} (h : x.startsWith (State.alternateReadName "v ") = true) :
    State.madeByTransfer x = true := by
  unfold State.madeByTransfer
  simp [h]

/-- The name a read of a version is given has a form a transfer makes. -/
theorem readKey_made (st : State σ) (ver : String) (p : SPath) : State.madeByTransfer (st.readKey ver p) = true := by
  unfold State.readKey
  dsimp only
  split
  · apply made_of_alternate
    rw [String.startsWith_string_iff]
    generalize hk : versionReadName ver (p.canonical st.canon) = key
    have hv : key.startsWith "v " = true := by
      rw [← hk]
      exact versionReadName_v _ _
    obtain ⟨t, ht⟩ := String.startsWith_string_iff.1 hv
    obtain ⟨s, h1⟩ := unused_begins st (State.alternateReadName key) []
    refine ⟨t ++ s, ?_⟩
    rw [h1]
    unfold State.alternateReadName
    rw [String.toList_append, String.toList_append, ← ht]
    simp only [List.append_assoc]
  · exact made_of_v (versionReadName_v _ _)

/-- A map that requests no read, and so names no referent. -/
structure NoRequest (m : ReadMap) : Prop where
  requests : m.requests = some []
  deref : ∀ y, m.deref y = none
  entryDeref : ∀ y, m.entryDeref y = none

theorem NoRequest.empty {m : ReadMap} (h : NoRequest m) (x : String) (atEntry : Bool) :
    (m.requested x atEntry).any List.isEmpty = true := by
  unfold ReadMap.requested
  rw [h.requests]
  rfl

theorem mapLeg_none {st : State σ} {m : ReadMap} (h : NoRequest m) (x ref : String) (t : RefTarget) (target : σ.Ty)
    (atEntry activation : Bool) (ver name : String) :
    st.mapLeg m x ref t target atEntry activation ver name = (st, m, none) := by
  unfold State.mapLeg
  dsimp only
  rw [ite_eq_left (by rw [h.empty x atEntry, Bool.true_or])]

/-- A step that leaves the state as it is. -/
structure Idle (st : State σ) (r : State σ × ReadMap) : Prop where
  state : r.1 = st
  noRequest : NoRequest r.2

theorem mapSelections_idle {st : State σ} {m : ReadMap} (h : NoRequest m) (x ref : String) (t : RefTarget)
    (name : String) (activation : Bool) : Idle st (st.mapSelections m x ref t none name activation) := by
  unfold State.mapSelections
  split
  · dsimp only
    rw [mapLeg_none h]
    simp only [Option.isNone_none, Bool.and_self, Bool.or_true, ↓reduceIte, guardRead_unread]
    refine ⟨rfl, h.requests, fun y => ?_, fun y => ?_⟩
    · show (if (y == x) = true then none else m.deref y) = none
      split
      · rfl
      · exact h.deref y
    · show (if (y == x) = true then none else m.entryDeref y) = none
      split
      · rfl
      · exact h.entryDeref y
  · exact ⟨rfl, h⟩

theorem mapAlternatives_idle {st : State σ} {m : ReadMap} (h : NoRequest m) (x ref : String)
    (entryVers : String → Option String) : Idle st (st.mapAlternatives m x ref entryVers) := by
  rw [mapAlternatives_eq]
  split
  · exact ⟨rfl, h⟩
  · split
    · exact ⟨rfl, h⟩
    · dsimp only
      have hs : ∀ (ts : List RefTarget) (ty : σ.Ty) (b : Bool),
          alternativeStep st ts x ref ty entryVers (st, m) b = (st, m) := by
        intro ts ty b
        unfold alternativeStep
        dsimp only
        rw [ite_eq_left (by rw [h.empty x b, Bool.true_or])]
      rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, hs, hs]
      unfold alternativeLength
      dsimp only
      rw [ite_eq_left (by rw [h.deref, h.entryDeref]; simp)]
      exact ⟨rfl, h⟩

/-- What the reads of names with no request keep: a name no transfer makes
stays free. -/
structure EmptyInv (st0 : State σ) (r : State σ × ReadMap) : Prop where
  wf : WF r.1
  noRequest : NoRequest r.2
  unused : ∀ x, State.madeByTransfer x = false → Unused st0 x → Unused r.1 x
  places : r.1.nodeRoots = st0.nodeRoots

theorem EmptyInv.idle {st0 st : State σ} {m : ReadMap} (h : EmptyInv st0 (st, m)) {r : State σ × ReadMap}
    (i : Idle st r) : EmptyInv st0 r := by
  obtain ⟨s, n⟩ := r
  have hs : s = st := i.state
  subst hs
  exact ⟨h.wf, i.noRequest, h.unused, h.places⟩

private theorem readVer_places (st : State σ) (name ver : String) (path : SPath) :
    (st.readVer name ver path).nodeRoots = st.nodeRoots := by
  unfold State.readVer
  dsimp only
  split
  · rfl
  · split
    · rw [State.nodeRoots, addTypeFacts_nodes, alias_nodes]
      rfl
    · rw [State.nodeRoots, addValue_nodes]
      unfold State.addNode
      split <;> rfl

theorem nameStep_empty (hl : StateLaws σ) {st0 : State σ} {acc : State σ × ReadMap} (h : EmptyInv st0 acc)
    (x : String) : EmptyInv st0 (nameStep (fun _ => none) acc x) := by
  obtain ⟨st, m⟩ := acc
  have w : WF st := h.wf
  unfold nameStep
  dsimp only
  cases hx : st.names.lookup x with
  | none => exact h
  | some r =>
    dsimp only
    cases hr : st.rootVer r with
    | none => exact h
    | some ver =>
      dsimp only
      split
      · exact h
      next =>
      have hp : st.projectionOf r = none := by
        unfold State.projectionOf
        rw [formal?_of_name hx]
        rfl
      have R := readInto_wf hl w (name := st.readKey ver []) (root := r) (path := [])
        (fun ver' hv' => by
          rw [hr] at hv'
          rw [← Option.some.inj hv']
          exact readKey_name hl w ver []) (Or.inl hp) (fun i hi => by cases hi)
      have hun : ∀ y, State.madeByTransfer y = false → Unused st y →
          Unused (st.readInto (st.readKey ver []) r []) y := by
        intro y hy hu
        refine hu.readInto (fun he => ?_) r []
        rw [he, readKey_made] at hy
        cases hy
      have places : (st.readInto (st.readKey ver []) r []).nodeRoots = st0.nodeRoots := by
        rw [State.readInto, hr, hp]
        exact (readVer_places st _ _ _).trans h.places
      generalize st.readInto (st.readKey ver []) r [] = st1 at R hun places ⊢
      generalize st1.canon (st.readKey ver []) = ref
      have h1 : EmptyInv st0 (st1, { m with name := fun y => if y == x then some ref else m.name y }) := by
        exact ⟨R.wf, ⟨h.noRequest.requests, h.noRequest.deref, h.noRequest.entryDeref⟩,
          fun y hy hu => hun y hy (h.unused y hy hu), places⟩
      cases hs : st1.singleTarget ref with
      | none => exact h1.idle (mapAlternatives_idle h1.noRequest x ref _)
      | some t =>
        dsimp only
        cases ht : st1.rootVer t.root with
        | none => exact h1
        | some tv => exact h1.idle (mapSelections_idle h1.noRequest x ref t _ true)

/-- The names read with no request, over any well-formed state. -/
theorem valuesFor_empty (hl : StateLaws σ) {st : State σ} (w : WF st) (xs : List String) :
    EmptyInv st (st.valuesFor xs (fun _ => none) (some [])) := by
  rw [valuesFor_eq]
  refine foldl_inv (EmptyInv st) _ (fun r x _ hr => nameStep_empty hl hr x) _ ?_
  exact ⟨w, ⟨rfl, fun _ => rfl, fun _ => rfl⟩, fun _ _ h => h, rfl⟩

end Extend
end StateProof

open StateProof StateProof.Extend

theorem valuesForExtends : ValuesForExtends := by
  intro σ hl st xs ev us hw _
  have h := valuesFor_inv hl (wellFormed_iff.1 hw) xs ev us
  generalize st.valuesFor xs ev us = r at h ⊢
  obtain ⟨t, m⟩ := r
  exact ⟨h.quiet.adds.extends, h.wf.wellFormed, sameFormals_of_known h.quiet.known, h.nodup, h.new⟩

theorem localInvariantExtends : LocalInvariantExtends := by
  intro σ derives hl st inv site hw
  have w := wellFormed_iff.1 hw
  unfold State.localInvariant
  split
  · dsimp only
    have h := valuesFor_inv hl w (Stated.rel inv.rel).names (fun _ => none) (some (Stated.rel inv.rel).readUses)
    generalize st.valuesFor (Stated.rel inv.rel).names (fun _ => none) (some (Stated.rel inv.rel).readUses) = r at h ⊢
    obtain ⟨t, m⟩ := r
    dsimp only
    have h2 := addMapped_wf h.wf site (.rel inv.rel) m .invariant none (Or.inl rfl)
    exact ⟨(h.quiet.trans h2.1.quiet).adds.extends, h2.2.wellFormed⟩
  · exact ⟨extends_refl st, hw⟩

end Kernel
