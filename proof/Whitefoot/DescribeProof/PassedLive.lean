import Whitefoot.DescribeProof.Forms.Acts
import Whitefoot.DescribeProof.Forms.Evaluating
import Whitefoot.DescribeProof.RootTypes.Writes
import Whitefoot.OwnProofs.Overlap

/-!
# A reference stays live while a call's arguments are evaluated (part L8, #2162)

The acts that evaluate arguments end no reference but by the move of a whole
binding (`Formed.OperandActs`). So a reference that selects nothing in the bindings
moved after it, and depends on nothing there (`Spared`), stays live to the call:
one an act of the statement made is not ended since (`live_made`), and one a
variable holds stays valid in its binding (`holder_kept`).
-/

namespace Kernel.DescribeProof.PassedLive

open StateProof StateProof.Extend _root_.Kernel.DescribeProof.Formed _root_.Kernel.DescribeProof.RootTypes

variable {σ : StateSetting}

/-! ## What an act of an evaluation does to the references -/

/-- An act of an evaluation moves a whole binding, or changes nothing and ends
nothing. -/
theorem operand_act_cases {act : Act σ} (h : operandAct act = true) :
    (∃ root ver, act = .write root [] .consumed ver) ∨
      act.quiet = true ∧ ∀ st v (a b : ArrivalAt σ), act.ends st v a = none ∧ (ActTaken σ st v a b act → b = a) := by
  cases act with
  | write root place w ver =>
    cases place with
    | cons s p => cases w <;> simp [operandAct] at h
    | nil =>
      cases w with
      | consumed => exact .inl ⟨root, ver, rfl⟩
      | value x => simp [operandAct] at h
      | effect => simp [operandAct] at h
  | lit | read | readThrough | measureAt | measureThrough | lengthOf | form | formRange | refPart | slice =>
    exact .inr ⟨rfl, fun st v a b => ⟨rfl, fun t => And.left t⟩⟩
  | _ => simp [operandAct] at h

/-- A whole binding that is moved is at its root's place, and holds nothing
after. -/
theorem move_taken {st : State σ} {v : SValuation} {a b : ArrivalAt σ} {root ver : String}
    (formed : (Act.write root [] .consumed ver).formedIn st = true)
    (taken : ActTaken σ st v a b (.write root [] .consumed ver)) (same : v.place = a.place) :
    ∃ p, a.place root = some p ∧ a.store.put p none = some b.store ∧ b.place = a.place ∧
      historyAfter st a b p none (.consume p) = true := by
  obtain ⟨p, h, _, at_, gives, put, keeps, _, _, _, after⟩ := taken
  obtain rfl : h = none := gives
  have plain : st.projectionOf root = none := by
    simp only [Act.formedIn, Bool.and_eq_true] at formed
    simpa using formed.1.2
  have at_ : placeAtPath σ st v root [] = some p := at_
  unfold placeAtPath at at_
  split at at_
  · next q ver here _ =>
    rw [plain] at at_
    have eq : q = p := by simpa using at_
    exact ⟨p, by rw [← same, here, eq], put, keeps.2.1, after⟩
  · cases at_

/-- Where a move names a place at all, it is its root's. -/
theorem move_ends {st : State σ} {v : SValuation} {a : ArrivalAt σ} {root ver : String} {ev : InvEv Place Root}
    (formed : (Act.write root [] .consumed ver).formedIn st = true)
    (ends : (Act.write root [] .consumed ver : Act σ).ends st v a = some ev) :
    ∃ p, v.place root = some p ∧ ev = .consume p := by
  have plain : st.projectionOf root = none := by
    simp only [Act.formedIn, Bool.and_eq_true] at formed
    simpa using formed.1.2
  obtain ⟨p, at_, rfl⟩ := Option.map_eq_some_iff.1
    (show (placeUnder σ st v root []).map (WriteKind.consumed.event ·) = some ev from ends)
  have at_ : placeAtPath σ st v root [] = some p := at_
  unfold placeAtPath at at_
  split at at_
  · next q ver here _ =>
    rw [plain] at at_
    have eq : q = p := by simpa using at_
    exact ⟨p, by rw [here, eq], rfl⟩
  · cases at_

/-- The bindings the acts move whole end nothing `h` selects or depends on. -/
def Spared (h : Held) (a : ArrivalAt σ) (acts : List (Act σ)) : Prop :=
  ∀ root ver p, Act.write root [] .consumed ver ∈ acts → a.place root = some p → h.endedBy (.consume p) = false

theorem Spared.later {h : Held} {a b : ArrivalAt σ} {act : Act σ} {acts : List (Act σ)} (s : Spared h a (act :: acts))
    (same : b.place = a.place) : Spared h b acts :=
  fun root ver p mem at_ => s root ver p (List.mem_cons_of_mem _ mem) (by rw [← same]; exact at_)

theorem Spared.within {h : Held} {a : ArrivalAt σ} {xs ys : List (Act σ)} (s : Spared h a xs)
    (sub : ∀ x ∈ ys, x ∈ xs) : Spared h a ys := fun root ver p mem => s root ver p (sub _ mem)

/-- An act of an evaluation leaves every root its place. -/
theorem operand_act_place {st : State σ} {v : SValuation} {a b : ArrivalAt σ} {act : Act σ}
    (is : operandAct act = true) (formed : act.formedIn st = true) (taken : ActTaken σ st v a b act)
    (same : v.place = a.place) : b.place = a.place := by
  rcases operand_act_cases is with ⟨root, ver, rfl⟩ | ⟨_, keeps⟩
  · obtain ⟨_, _, _, eq, _⟩ := move_taken formed taken same
    exact eq
  · rw [(keeps st v a b).2 taken]

/-- The acts of an evaluation end no reference that the bindings they move
spare. -/
theorem taken_sparing {h : Held} : ∀ {acts : List (Act σ)} {st : State σ} {a b : ArrivalAt σ}
    {prior out : SValuation → Prop}, OperandActs acts → st.actsFormed acts = true →
      (∀ v, prior v → CoversUnder σ st a v → Spared h a acts) → ActsTaken σ st acts a b prior out →
        TakenSparing h st acts a b prior out
  | [], _, _, _, _, _, _, _, _, taken => by
    cases taken
    exact .nil _ _ _
  | act :: acts, st, a, b, prior, out, evals, formed, spare, taken => by
    obtain ⟨one, rest⟩ := formed_cons formed
    cases taken with
    | cons _ _ _ _ a' _ _ _ here later =>
      refine .cons st act acts a a' b prior (FromAct st act a a' prior) out ?_
        (.cons st act [] a a' a' prior _ here (.nil _ _ _))
        (taken_sparing (fun x mem => evals x (List.mem_cons_of_mem _ mem)) rest ?_ later)
      · intro v holds covers ev ends
        rcases operand_act_cases (evals act List.mem_cons_self) with ⟨root, ver, rfl⟩ | ⟨_, keeps⟩
        · obtain ⟨p, at_, rfl⟩ := move_ends one ends
          exact spare v holds covers root ver p List.mem_cons_self (by rw [← covers.2.1]; exact at_)
        · rw [(keeps st v a a).1] at ends
          cases ends
      · rintro w ⟨v, batch, holds, covers, _, took, _⟩ _
        exact (spare v holds covers).later
          (operand_act_place (evals act List.mem_cons_self) one took (show v.place = a.place from covers.2.1))

/-! ## A reference an act of the statement made -/

/-- A name an act gives a reference, new to the state it is taken in, is live
after later acts of the evaluation that spare it. -/
theorem live_made (laws : StateLaws σ) {st : State σ} (w : WF st) {before since : List (Act σ)} {act : Act σ}
    {a0 b c a : ArrivalAt σ} {inputs there after out : SValuation → Prop} {v : SValuation} {name : String} {h : Held}
    (formed : st.actsFormed (before ++ act :: since) = true) (first : ActsTaken σ st before a0 b inputs there)
    (made : ActsTaken σ (st.applyAll before) [act] b c there after)
    (rest : ActsTaken σ ((st.applyAll before).perform act) since c a after out)
    (gives : act.givesReference = true) (new : (st.applyAll before).has name = false)
    (now : ((st.applyAll before).perform act).has name = true)
    (parent : ∀ ref, act.parentRun? = some ref → ∀ u, there u → CoversUnder σ (st.applyAll before) b u →
      LiveReference st a0 inputs before b there u ref)
    (content : contentIn (evalAll σ v (st.applyAll (before ++ act :: since))) name = some h)
    (evals : OperandActs since)
    (spare : ∀ u, after u → CoversUnder σ ((st.applyAll before).perform act) c u → Spared h c since) :
    LiveReference st a0 inputs (before ++ act :: since) a out v name := by
  obtain ⟨_, tail⟩ := formed_append formed
  have wf := applyAll_wf laws w formed
  have has : (st.applyAll (before ++ act :: since)).has name = true := by
    cases is : (st.applyAll (before ++ act :: since)).has name with
    | true => rfl
    | false =>
      rw [contentIn_of_not_has is] at content
      cases content
  have same : (st.applyAll (before ++ act :: since)).canon name = name := wf.canon has
  exact .made before since act b c a there after out v name h first made gives (by rw [same]; exact new)
    (by rw [same]; exact now) parent (by rw [same]; exact content)
    (taken_sparing evals (formed_cons tail).2 spare rest)

/-- What the formation of a reference names is new to the state before it and a
value of the one after. -/
theorem form_names {st : State σ} {act : Act σ} {name : String} (formed : act.formedIn st = true)
    (is : (∃ root path ty, act = .form name root path ty none) ∨
      (∃ len root path ty sel e, act = .formRange name len root path ty sel e) ∨
      (∃ ref path ty, act = .refPart name ref path ty) ∨
      ∃ len ref mode lo hi ty e, act = .slice name len ref mode lo hi ty e) :
    act.givesReference = true ∧ st.has name = false ∧ (st.perform act).has name = true := by
  have fresh : ∀ {x : String}, st.fresh x = true → st.has x = false := fun h => by
    simp only [State.fresh, Bool.and_eq_true, Bool.not_eq_true'] at h
    exact h.1.1.1
  have rooted : ∀ {root : String} {path : SPath}, (st.versionType root path).isSome = true →
      ∃ ver, st.rootVer root = some ver := fun {root path} h => by
    unfold State.versionType at h
    cases at_ : st.rootVer root with
    | some ver => exact ⟨ver, rfl⟩
    | none => rw [at_] at h; cases h
  have twice : ∀ (s : State σ) (len : String) (sv sv' : SVal) (ty ty' : σ.Ty) (id : String) (r : Stated),
      (((s.addValue name sv ty).addValue len sv' ty').addFact id [] r .formation).has name = true := by
    intro s len sv sv' ty ty' id r
    have kept : ∀ (T : State σ) (n : SNode σ), n ∈ T.nodes → n ∈ (T.addFact id [] r .formation).nodes := by
      intro T n mem
      rw [(addFact_facts T id [] r .formation none).nodes]
      exact mem
    obtain ⟨n, mem, rfl⟩ := has_iff.1 (addValue_has_name s name sv ty)
    exact has_of_mem (kept _ n ((addValue_keeps _ len sv' ty').1 n mem))
  rcases is with ⟨root, path, ty, rfl⟩ | ⟨len, root, path, ty, sel, e, rfl⟩ | ⟨ref, path, ty, rfl⟩ |
    ⟨len, ref, mode, lo, hi, ty, e, rfl⟩
  · simp only [Act.formedIn, Bool.and_eq_true] at formed
    refine ⟨rfl, fresh formed.1.1, ?_⟩
    have ref := formed.1.2
    unfold State.referencePath at ref
    obtain ⟨ver, at_⟩ := rooted (root := root) (path := path) (by
      cases is : st.versionType root path with
      | some t => rfl
      | none => rw [is] at ref; simp at ref)
    show (st.formRef name root path ty none).has name = true
    unfold State.formRef
    rw [at_]
    exact addValue_has_name _ _ _ _
  · simp only [Act.formedIn, Bool.and_eq_true] at formed
    refine ⟨rfl, fresh formed.1.1.1.1.1.1, ?_⟩
    have ref := formed.1.1.1.2
    unfold State.referenceRange at ref
    obtain ⟨ver, at_⟩ := rooted (root := root) (path := path) (by
      cases is : st.versionType root path with
      | some t => rfl
      | none => cases cells : σ.rangeCells <;> simp [is, cells] at ref)
    show (st.formRange name len root path ty sel (st.canonTerm e)).has name = true
    unfold State.formRange
    rw [at_]
    exact twice _ _ _ _ _ _ _ _
  · simp only [Act.formedIn, Bool.and_eq_true] at formed
    exact ⟨rfl, fresh formed.1.1.1.1.1, addValue_has_name _ _ _ _⟩
  · simp only [Act.formedIn, Bool.and_eq_true] at formed
    exact ⟨rfl, fresh formed.1.1.1.1.1.1.1.1, twice _ _ _ _ _ _ _ _⟩

/-! ## A reference a variable holds -/

/-- Acts that lead to some valuation were taken from one. -/
theorem taken_from {acts : List (Act σ)} {st : State σ} {a b : ArrivalAt σ} {prior out : SValuation → Prop}
    (taken : ActsTaken σ st acts a b prior out) (some_ : ∃ v, out v) : ∃ v, prior v := by
  induction taken with
  | nil => exact some_
  | cons _ _ _ _ _ _ _ _ _ _ ih =>
    obtain ⟨_, v, _, holds, _⟩ := ih some_
    exact ⟨v, holds⟩

/-- Another root keeps its version where a whole binding is moved. -/
theorem move_rootVer (st : State σ) {root r ver : String} (ne : r ≠ root) :
    (st.perform (.write root [] .consumed ver)).rootVer r = st.rootVer r := by
  show (st.write root _ _ ver).rootVer r = _
  cases at_ : st.rootVer root with
  | none =>
    unfold State.write
    rw [at_]
  | some old =>
    cases ty : st.tyOf old with
    | none =>
      unfold State.write
      rw [at_]
      dsimp only
      rw [ty]
    | some t =>
      obtain ⟨k, eq, _⟩ := Writes.write_shape at_ ty _ _
      rw [eq, setRoot_rootVer_ne _ _ ne, addNode_rootVer]

/-- A binding that holds a reference keeps it, valid, while the acts of an
evaluation move only bindings that the reference has nothing in, and not it. -/
theorem holder_kept (laws : StateLaws σ) {r : String} {q : Place} {h : Held} :
    ∀ {acts : List (Act σ)} {st : State σ} {a c : ArrivalAt σ} {prior out : SValuation → Prop}, WF st →
      st.actsFormed acts = true → OperandActs acts → ActsTaken σ st acts a c prior out → (∃ v, out v) →
        (st.rootVer r).isSome = true → a.place r = some q → a.store.get? q = some h → h.targets.isSome = true →
          σ.refValid a.history q.root = true → Spared h a acts →
            (∀ root ver p, Act.write root [] .consumed ver ∈ acts → a.place root = some p → p.root ≠ q.root) →
              c.place = a.place ∧ c.store.get? q = some h ∧ σ.refValid c.history q.root = true ∧
                (st.applyAll acts).rootVer r = st.rootVer r
  | [], _, _, _, _, _, _, _, _, taken, _, _, _, stored, _, valid, _, _ => by
    cases taken
    exact ⟨rfl, stored, valid, rfl⟩
  | act :: acts, st, a, c, prior, out, w, formed, evals, taken, some_, root, at_, stored, refers, valid, spare, own => by
    obtain ⟨one, rest⟩ := formed_cons formed
    cases taken with
    | cons _ _ _ _ a' _ _ _ here later =>
      obtain ⟨_, v, batch, holds, covers, _, took, _⟩ := taken_from later some_
      have places := operand_act_place (evals act List.mem_cons_self) one took
        (show v.place = a.place from covers.2.1)
      have step : a'.store.get? q = some h ∧ σ.refValid a'.history q.root = true ∧
          (st.perform act).rootVer r = st.rootVer r := by
        rcases operand_act_cases (evals act List.mem_cons_self) with ⟨moved, ver, rfl⟩ | ⟨quiet, keeps⟩
        · obtain ⟨p, there, put, _, after⟩ := move_taken one took (show v.place = a.place from covers.2.1)
          have ne : p.root ≠ q.root := own moved ver p List.mem_cons_self there
          have other : r ≠ moved := by
            rintro rfl
            rw [at_] at there
            exact ne (congrArg Place.root (Option.some.inj there)).symm
          refine ⟨(get?_put_apart put (ov_overlaps_of_root ne)).trans stored, ?_, move_rootVer st other⟩
          obtain ⟨ver', isVer⟩ := Option.isSome_iff_exists.1 root
          have mem : (r, ver') ∈ st.roots := mem_of_lookup _ isVer
          unfold historyAfter validAfter at after
          have each := List.all_eq_true.1 (Bool.and_eq_true_iff.1 after).1 (r, ver') mem
          simp only [at_, Option.all_some, stored] at each
          have skip : (q == p) = false := by
            rw [beq_eq_false_iff_ne]
            exact fun eq => ne (by rw [eq])
          have some_ : h.targets.isNone = false := by
            cases is : h.targets with
            | none => rw [is] at refers; cases refers
            | some _ => rfl
          rw [skip, some_, Bool.false_or, Bool.false_or, beq_iff_eq] at each
          rw [each]
          simp [valid, spare moved ver p List.mem_cons_self there]
        · obtain rfl := (keeps st _ a a').2 took
          exact ⟨stored, valid, (perform_quiet laws w act one quiet).1.rootVer r⟩
      obtain ⟨h1, h2, h3, h4⟩ := holder_kept laws (RootTypes.perform_wf laws w one) rest
        (fun x mem => evals x (List.mem_cons_of_mem _ mem)) later some_ (by rw [step.2.2]; exact root)
        (by rw [places]; exact at_) step.1 refers step.2.1 (spare.later places)
        (fun root ver p mem there => own root ver p (List.mem_cons_of_mem _ mem) (by rw [← places]; exact there))
      exact ⟨h1.trans places, h2, h3, h4.trans step.2.2⟩

end Kernel.DescribeProof.PassedLive
