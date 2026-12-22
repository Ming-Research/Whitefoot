import Whitefoot.StateStatements
import Whitefoot.StateProof.Extend.Reads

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
    have hs := addNode_wf w (name := st.unused ("observation " ++ name)) (k := .val .own)
      (ty := if (t.capture != .plain) = true then σ.projectionTy target else target)
      fun _ => nodeOk_unused hl st [] (plain_pre (pre := "observation ") ⟨by decide, by decide⟩ name)
        (fun y hy => by cases hy) rfl
    exact ⟨h.input hs (i := ⟨_, x, atEntry⟩) hk.2.1 (addNode_has st _ _ _) rfl, hs.1,
      some_has (addNode_has st _ _ _)⟩
  next h3 =>
  split
  · have hs := addNode_wf w (name := st.unused ("projection " ++ name))
      (k := .val (.projection ver (st.rangeSource t.root ref)))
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
  have hplain : (t.capture != .plain) = false := by
    cases hc : (t.capture != .plain) with
    | false => rfl
    | true => exact absurd hc h4
  have htyped : ((st.tyOf ver).bind fun base => pathTy σ base t.path).any (σ.sameTy target) = true := by
    cases ha : ((st.tyOf ver).bind fun base => pathTy σ base t.path).any (σ.sameTy target) with
    | true => rfl
    | false =>
      refine absurd ?_ h3
      rw [ha, hplain]
      simp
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
    have hs := addNode_wf w (name := st.unused ("slot " ++ name))
      (k := .val (.slot ver (st.rangeSource t.root base) t.path))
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
  · have hs := addNode_wf w (name := st.unused ("selection " ++ name)) (k := .val (.read ver t.path))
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
      have hs := addNode_wf w (name := st.unused ("guarded " ++ src.getD "")) (k := .val (.guarded (u :: us) src))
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
  if t.capture == .plain || (current.isNone && initial.isNone) then (st, none)
  else (st.addValue (st.unused ("length " ++ ref)) (.extent (st.canon ref)) (σ.int 64 false),
    some (st.unused ("length " ++ ref)))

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
        · have w2 : WF r2.1 := L2.inv.wf
          have hs := addValue_wf w2 (name := r2.1.unused ("length " ++ ref)) (sv := .extent (r2.1.canon ref))
            (ty := σ.int 64 false) fun _ => nodeOk_unused hl r2.1 []
              (plain_pre (pre := "length ") ⟨by decide, by decide⟩ ref) (fun y hy => by
                have hy' : y ∈ [r2.1.canon ref] := hy
                rw [List.mem_singleton.1 hy', w2.canon ref2]
                exact ref2) rfl
          exact ⟨L2.inv.step hs rfl, hs.1, some_has (addValue_has_name _ _ _ _)⟩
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

/-- One leg of `State.mapAlternatives`. -/
def alternativeStep (st : State σ) (x ref : String) (entryVers : String → Option String) (ts : List RefTarget)
    (ty : σ.Ty) (acc : State σ × ReadMap) (atEntry : Bool) : State σ × ReadMap :=
  let (s, m) := acc
  let version := if atEntry then entryVers else st.rootVer
  if (m.requested x atEntry).any List.isEmpty ||
      !ts.all (fun t => (version t.root).any st.isVer) then acc
  else
    let name := s.unused ("observation " ++ ref)
    let m := { m with inputs := ⟨name, x, atEntry⟩ :: m.inputs }
    let m := if atEntry then
        { m with entryDeref := fun y => if y == x then some name else m.entryDeref y }
      else { m with deref := fun y => if y == x then some name else m.deref y }
    (s.addNode name (.val (.guarded ts none)) ty, m)

/-- The captured length of `State.mapAlternatives`. -/
def alternativeLength (x ref : String) (ts : List RefTarget) (isRange : Bool) (r : State σ × ReadMap) :
    State σ × ReadMap :=
  let (s, m) := r
  if !isRange || ((m.deref x).isNone && (m.entryDeref x).isNone) then (s, m)
  else
    let z := s.unused ("length " ++ ref)
    let s := s.addNode z (.val (.extent (s.canon ref))) (σ.int 64 false)
    let (s, len) := s.guardRead ts (some z)
    (s, { m with length := fun y => if y == x then len else m.length y })

theorem mapAlternatives_eq (st : State σ) (m : ReadMap) (x ref : String) (entryVers : String → Option String) :
    st.mapAlternatives m x ref entryVers =
      if !st.hasAlternatives ref then (st, m) else
      match (st.tyOf (st.canon ref)).bind σ.referent with
      | none => (st, m)
      | some ty =>
        let ts := st.targetsOf st.nodes.length ref
        let isRange := ts.all (·.capture != .plain)
        let ty := if isRange then σ.projectionTy ty else ty
        alternativeLength x ref ts isRange
          ([false, true].foldl (alternativeStep st x ref entryVers ts ty) (st, m)) := rfl

theorem alternativeStep_inv (hl : StateLaws σ) {st0 st s : State σ} {m : ReadMap} (hq : Quiet st s)
    (h : MapInv st0 (s, m)) {x ref : String} {entryVers : String → Option String} {ts : List RefTarget} {ty : σ.Ty}
    (hts : ∀ t ∈ ts, TargetOk st t) (atEntry : Bool) :
    Quiet st (alternativeStep st x ref entryVers ts ty (s, m) atEntry).1 ∧
      MapInv st0 (alternativeStep st x ref entryVers ts ty (s, m) atEntry) := by
  have w : WF s := h.wf
  have hk := unused_apart s ("observation " ++ ref) []
  have hs := addNode_wf w (name := s.unused ("observation " ++ ref)) (k := .val (.guarded ts none)) (ty := ty)
    fun _ => nodeOk_unused hl s [] (plain_pre (pre := "observation ") ⟨by decide, by decide⟩ ref)
      (fun y hy => by
        have hy' : y ∈ (ts.flatMap fun t => choiceReads t.choice) ++ (none : Option String).toList := hy
        rcases List.mem_append.1 hy' with hy' | hy'
        · obtain ⟨t, hm, hc⟩ := List.mem_flatMap.1 hy'
          exact hq.adds.kept.has (choice_has (hts t hm) y hc)
        · simp at hy') rfl
  cases atEntry with
  | false =>
    unfold alternativeStep
    simp only [Bool.false_eq_true, ↓reduceIte]
    split
    · exact ⟨hq, h⟩
    · exact ⟨hq.trans hs.1, h.input hs (i := ⟨_, x, false⟩) hk.2.1 (addNode_has s _ _ _) rfl⟩
  | true =>
    unfold alternativeStep
    simp only [↓reduceIte]
    split
    · exact ⟨hq, h⟩
    · exact ⟨hq.trans hs.1, h.input hs (i := ⟨_, x, true⟩) hk.2.1 (addNode_has s _ _ _) rfl⟩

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
        (g := alternativeStep st x ref entryVers ts
          (if (ts.all (·.capture != .plain)) = true then σ.projectionTy ty else ty))
        (fun r b _ hr => by
          obtain ⟨s, m'⟩ := r
          exact alternativeStep_inv hl hr.1 hr.2 hts b) (st, m) ⟨Quiet.refl st, h⟩
      generalize List.foldl (alternativeStep st x ref entryVers ts
          (if (ts.all (·.capture != .plain)) = true then σ.projectionTy ty else ty)) (st, m) [false, true] = r at hf ⊢
      obtain ⟨s, m'⟩ := r
      obtain ⟨hq, hi⟩ := hf
      have hs' : WF s := hi.wf
      have hrs : s.has ref = true := hq.adds.kept.has href
      unfold alternativeLength
      dsimp only
      split
      · exact ⟨hi, hq⟩
      · have hs := addNode_wf hs' (name := s.unused ("length " ++ ref)) (k := .val (.extent (s.canon ref)))
          (ty := σ.int 64 false) fun _ => nodeOk_unused hl s []
            (plain_pre (pre := "length ") ⟨by decide, by decide⟩ ref) (fun y hy => by
              have hy' : y ∈ [s.canon ref] := hy
              rw [List.mem_singleton.1 hy', hs'.canon hrs]
              exact hrs) rfl
        have hz := addNode_has s (s.unused ("length " ++ ref)) (.val (.extent (s.canon ref))) (σ.int 64 false)
        have G := guardRead_inv hl (hi.step hs (m' := m') rfl) (ts := ts)
          (src := some (s.unused ("length " ++ ref)))
          (fun t ht => (hts t ht).mono (hq.trans hs.1).adds.kept) (some_has hz)
        exact ⟨G.inv.step ⟨Quiet.refl _, G.inv.wf⟩ rfl, (hq.trans hs.1).trans G.quiet⟩

theorem mapAlternatives_inv (hl : StateLaws σ) {st0 st : State σ} {m : ReadMap} (h : MapInv st0 (st, m))
    (x : String) {ref : String} (href : st.has ref = true) (entryVers : String → Option String) :
    MapInv st0 (st.mapAlternatives m x ref entryVers) :=
  (mapAlternatives_step hl h x href entryVers).1

theorem alternativeStep_name (st : State σ) (x ref : String) (entryVers : String → Option String)
    (ts : List RefTarget) (ty : σ.Ty) (acc : State σ × ReadMap) (atEntry : Bool) :
    (alternativeStep st x ref entryVers ts ty acc atEntry).2.name = acc.2.name := by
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
    (requests : Option (List ReadUse)) :
    st.valuesFor xs entryVers requests = xs.eraseDups.foldl (nameStep entryVers)
      (st, { requests, shadowed := fun y => (st.names.lookup y).isSome }) := rfl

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

mutual
theorem term_beq_refl : ∀ t : Term, Term.beq t t = true
  | .lit .. => by simp [Term.beq]
  | .name _ => by simp [Term.beq]
  | .entry t => by simp [Term.beq, term_beq_refl t]
  | .field t _ => by simp [Term.beq, term_beq_refl t]
  | .payload t _ _ => by simp [Term.beq, term_beq_refl t]
  | .deref t => by simp [Term.beq, term_beq_refl t]
  | .index t i => by simp [Term.beq, term_beq_refl t, term_beq_refl i]
  | .measure t _ => by simp [Term.beq, term_beq_refl t]
  | .row _ _ args => by simp [Term.beq, terms_beq_refl args]
  | .add a b => by simp [Term.beq, term_beq_refl a, term_beq_refl b]
  | .sub a b => by simp [Term.beq, term_beq_refl a, term_beq_refl b]
  | .mul a b => by simp [Term.beq, term_beq_refl a, term_beq_refl b]

theorem terms_beq_refl : ∀ ts : Terms, Terms.beq ts ts = true
  | .nil => rfl
  | .cons t r => by simp [Terms.beq, term_beq_refl t, terms_beq_refl r]
end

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
    (entryVers : String → Option String) (requests : Option (List ReadUse)) :
    MapInv st (st.valuesFor xs entryVers requests) ∧ NamesInv (st.valuesFor xs entryVers requests) := by
  rw [valuesFor_eq]
  exact foldl_inv (fun r => MapInv st r ∧ NamesInv r) _ (fun r x _ hr => nameStep_inv hl entryVers hr x) _
    ⟨MapInv.start w rfl, fun _ _ h => by cases h⟩

theorem valuesFor_inv (hl : StateLaws σ) {st : State σ} (w : WF st) (xs : List String)
    (entryVers : String → Option String) (requests : Option (List ReadUse)) :
    MapInv st (st.valuesFor xs entryVers requests) := (valuesFor_step hl w xs entryVers requests).1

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

theorem unused_begins (st : State σ) (base : String) (extra : List String) :
    ∃ s, (st.unused base extra).toList = base.toList ++ s :=
  go_prefix (extra ++ st.nodes.map (·.name) ++ st.aliases.map (·.1) ++
    st.roots.map (·.1) ++ st.facts.map (·.id)) ((extra ++ st.nodes.map (·.name) ++ st.aliases.map (·.1) ++
    st.roots.map (·.1) ++ st.facts.map (·.id)).length + 1) base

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

theorem guardRead_none (st : State σ) (ts : List RefTarget) : st.guardRead ts none = (st, none) := by
  cases ts <;> rfl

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
    simp only [Option.isNone_none, Bool.and_self, Bool.or_true, ↓reduceIte, guardRead_none]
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
          alternativeStep st x ref entryVers ts ty (st, m) b = (st, m) := by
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

theorem EmptyInv.idle {st0 st : State σ} {m : ReadMap} (h : EmptyInv st0 (st, m)) {r : State σ × ReadMap}
    (i : Idle st r) : EmptyInv st0 r := by
  obtain ⟨s, n⟩ := r
  have hs : s = st := i.state
  subst hs
  exact ⟨h.wf, i.noRequest, h.unused⟩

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
      generalize st.readInto (st.readKey ver []) r [] = st1 at R hun ⊢
      generalize st1.canon (st.readKey ver []) = ref
      have h1 : EmptyInv st0 (st1, { m with name := fun y => if y == x then some ref else m.name y }) := by
        exact ⟨R.wf, ⟨h.noRequest.requests, h.noRequest.deref, h.noRequest.entryDeref⟩,
          fun y hy hu => hun y hy (h.unused y hy hu)⟩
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
  exact ⟨w, ⟨rfl, fun _ => rfl, fun _ => rfl⟩, fun _ _ h => h⟩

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
