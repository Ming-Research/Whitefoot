module

public import Whitefoot.DescribeProof.Forms.Acts
public import Whitefoot.DescribeProof.Forms.Evaluating
public import Whitefoot.DescribeProof.Forms.Names
public import Whitefoot.DescribeProof.Expressions.ActsRead
public import Whitefoot.DescribeProof.RootTypes.Writes
public import Whitefoot.OwnProofs.Overlap
public import Whitefoot.OwnProofs.Store
public import Whitefoot.ConcurrencyProof.FrameStep

/-!
# A reference stays live while a call's arguments are evaluated (part L8, #2162)

The acts that evaluate arguments end no reference but by the move of a whole
binding (`Formed.ArgumentActs`). So a reference that selects nothing in the bindings
moved after it, and depends on nothing there (`Spared`), stays live to the call:
one an act of the statement made is not ended since (`live_made`), and one a
variable holds stays valid in its binding (`holder_kept`).
-/

@[expose] public section


namespace Kernel.DescribeProof.PassedLive

open StateProof StateProof.Extend _root_.Kernel.DescribeProof.Formed _root_.Kernel.DescribeProof.RootTypes

variable {σ : StateSetting}

/-! ## What an act of an evaluation does to the references -/

/-- An act of an evaluation moves a whole binding, or changes nothing and ends
nothing. -/
theorem argument_act_cases {act : Act σ} (h : argumentAct act = true) :
    (∃ root ver, act = .write root [] .consumed ver) ∨
      act.quiet = true ∧ ∀ st v (a b : ArrivalAt σ), act.ends st v a = none ∧ (ActTaken σ st v a b act → b = a) := by
  cases act with
  | write root place w ver =>
    cases place with
    | cons s p => cases w <;> simp [argumentAct] at h
    | nil =>
      cases w with
      | consumed => exact .inl ⟨root, ver, rfl⟩
      | value x => simp [argumentAct] at h
      | effect => simp [argumentAct] at h
  | own | lit | read | readThrough | measureAt | measureThrough | lengthOf | form | formRange | refPart | slice | entries =>
    exact .inr ⟨rfl, fun st v a b => ⟨rfl, fun t => And.left t⟩⟩
  | _ => simp [argumentAct] at h

/-- A whole binding that is moved is at its root's place, and holds nothing
after. -/
theorem move_taken {st : State σ} {v : SValuation} {a b : ArrivalAt σ} {root ver : String}
    (formed : (Act.write root [] .consumed ver).formedIn st = true)
    (taken : ActTaken σ st v a b (.write root [] .consumed ver)) (same : v.place = a.place) :
    ∃ p, a.place root = some p ∧ a.store.put p none = some b.store ∧ b.place = a.place ∧
      historyAfter st a b p none (.consume p) = true := by
  obtain ⟨p, h, _, at_, gives, put, keeps, _, _, _, after, _⟩ := taken
  obtain rfl : h = none := gives
  have plain : st.projectionOf root = none := by
    simp only [Act.formedIn, Bool.and_eq_true] at formed
    have both : st.projectionOf root = none ∧ st.writtenKept root = true := by simpa using formed.1.2
    exact both.1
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
    have both : st.projectionOf root = none ∧ st.writtenKept root = true := by simpa using formed.1.2
    exact both.1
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
    (is : argumentAct act = true) (formed : act.formedIn st = true) (taken : ActTaken σ st v a b act)
    (same : v.place = a.place) : b.place = a.place := by
  rcases argument_act_cases is with ⟨root, ver, rfl⟩ | ⟨_, keeps⟩
  · obtain ⟨_, _, _, eq, _⟩ := move_taken formed taken same
    exact eq
  · rw [(keeps st v a b).2 taken]

/-- The acts of an evaluation end no reference that the bindings they move
spare. -/
theorem taken_sparing {h : Held} : ∀ {acts : List (Act σ)} {st : State σ} {a b : ArrivalAt σ}
    {prior out : SValuation → Prop}, ArgumentActs acts → st.actsFormed acts = true →
      (∀ v, prior v → CoversUnder σ st a v → Spared h a acts) → ActsTaken σ st acts a b prior out →
        TakenSparing h st acts a b prior out
  | [], _, _, _, _, _, _, _, _, taken => by
    cases taken
    exact .nil _ _ _
  | act :: acts, st, a, b, prior, out, evals, formed, spare, taken => by
    obtain ⟨one, rest⟩ := formed_cons formed
    obtain ⟨a', mid, head, later⟩ := FormsProof.taken_split [act] (ys := acts) taken
    refine .cons st act acts a a' b prior mid out ?_ head
      (taken_sparing (fun x mem => evals x (List.mem_cons_of_mem _ mem)) rest ?_ later)
    · intro v holds covers ev ends
      rcases argument_act_cases (evals act List.mem_cons_self) with ⟨root, ver, rfl⟩ | ⟨_, keeps⟩
      · obtain ⟨p, at_, rfl⟩ := move_ends one ends
        exact spare v holds covers root ver p List.mem_cons_self (by rw [← covers.2.1]; exact at_)
      · rw [(keeps st v a a).1] at ends
        cases ends
    · intro w admitted _
      obtain ⟨v, batch, holds, covers, _, took, _⟩ := FormsProof.from_one head w admitted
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
    (parent : ∀ ref ∈ act.divides, ∀ u, there u → CoversUnder σ (st.applyAll before) b u →
      LiveReference st a0 inputs before b there u ref)
    (content : contentIn (evalAll σ v (st.applyAll (before ++ act :: since))) name = some h)
    (evals : ArgumentActs since)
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
      (∃ len ref mode lo hi ty e, act = .slice name len ref mode lo hi ty e) ∨
      ∃ len map set ty e, act = .entries name len map set ty e) :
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
    ⟨len, ref, mode, lo, hi, ty, e, rfl⟩ | ⟨len, map, set, ty, e, rfl⟩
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
  · simp only [Act.formedIn, Bool.and_eq_true] at formed
    exact ⟨rfl, fresh formed.1.1.1.1.1.1.1.1.1, twice _ _ _ _ _ _ _ _⟩

/-! ## A reference a variable holds -/

/-- Acts that lead to some valuation were taken from one. -/
theorem taken_from {acts : List (Act σ)} {st : State σ} {a b : ArrivalAt σ} {prior out : SValuation → Prop}
    (taken : ActsTaken σ st acts a b prior out) (some_ : ∃ v, out v) : ∃ v, prior v := by
  induction taken with
  | nil => exact some_
  | cons _ _ _ _ _ _ _ _ _ _ ih =>
    obtain ⟨_, v, _, holds, _⟩ := ih some_
    exact ⟨v, holds⟩
  | known _ _ _ _ _ _ _ _ _ _ _ _ _ ih =>
    obtain ⟨_, ⟨v, _, holds, _⟩, _⟩ := ih some_
    exact ⟨v, holds⟩

/-- An act that led to some valuation was taken from a covered one. -/
theorem one_covered {st : State σ} {act : Act σ} {a b : ArrivalAt σ} {prior out : SValuation → Prop}
    (taken : ActsTaken σ st [act] a b prior out) (some_ : ∃ v, out v) :
    ∃ v, ∃ batch : List (String × Option Held), prior v ∧ CoversUnder σ st a v ∧
      (∀ n ∈ st.nodes, batch.lookup n.name = none) ∧ ActTaken σ st (v.supply batch) a b act := by
  obtain ⟨w, admitted⟩ := some_
  obtain ⟨v, batch, holds, covers, fresh, took, _⟩ := FormsProof.from_one taken w admitted
  exact ⟨v, batch, holds, covers, fresh, took⟩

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

/-- Replay an observation backwards through argument evaluation. Only
a consumption needs a store-specific argument. -/
theorem operands_before (P : Store → Prop)
    (back : ∀ {s u : Store} {p : Place}, s.put p none = some u → p.path = [] → P u → P s) :
    ∀ {acts : List (Act σ)} {st : State σ} {a b : ArrivalAt σ} {prior out : SValuation → Prop},
      ArgumentActs acts → st.actsFormed acts = true → ActsTaken σ st acts a b prior out →
      (∃ v, out v) →
        (∀ root ver p, Act.write root [] .consumed ver ∈ acts → a.place root = some p → p.path = []) →
          P b.store → P a.store
  | [], _, _, _, _, _, _, _, taken, _, _, stored => by
    cases taken
    exact stored
  | act :: acts, st, a, b, prior, out, evals, formed, taken, some_, whole, stored => by
    obtain ⟨one, rest⟩ := formed_cons formed
    obtain ⟨a', mid, head, later⟩ := FormsProof.taken_split [act] (ys := acts) taken
    obtain ⟨v, batch, _, covers, _, took⟩ := one_covered head (taken_from later some_)
    have same : v.place = a.place := covers.2.1
    have places := operand_act_place (evals act List.mem_cons_self) one took same
    have stored := operands_before P back (fun x mem => evals x (List.mem_cons_of_mem _ mem)) rest later some_
      (fun root ver p mem at_ => whole root ver p (List.mem_cons_of_mem _ mem) (by rw [← places]; exact at_)) stored
    rcases argument_act_cases (evals act List.mem_cons_self) with ⟨moved, ver, rfl⟩ | ⟨_, keeps⟩
    · obtain ⟨p, there, put, _⟩ := move_taken one took same
      exact back put (whole moved ver _ List.mem_cons_self there) stored
    · rw [← (keeps st _ a a').2 took]
      exact stored

/-- What a place holds after the acts of an evaluation it held before them: a
binding they move holds nothing after. -/
theorem operands_back {q : Place} {h : Held} : ∀ {acts : List (Act σ)} {st : State σ} {a b : ArrivalAt σ}
    {prior out : SValuation → Prop}, ArgumentActs acts → st.actsFormed acts = true → ActsTaken σ st acts a b prior out →
      (∃ v, out v) →
        (∀ root ver p, Act.write root [] .consumed ver ∈ acts → a.place root = some p → p.path = []) →
          b.store.get? q = some h → a.store.get? q = some h := by
  intro acts st a b prior out evals formed taken some_ full
  refine operands_before (fun s => s.get? q = some h) ?_ evals formed taken some_ full
  intro s u p put whole stored
  by_cases eq : p.root = q.root
  · exfalso
    obtain ⟨r, path⟩ := p
    obtain rfl : path = [] := whole
    have after : s.setRoot r none = u := Option.some.inj put
    have eq : r = q.root := eq
    have gone : u.root? q.root = none := by
      rw [← after, ← eq]
      exact Store.root?_setRoot_self _ _ _
    rw [FrameStep.get?_of_root?_none gone] at stored
    cases stored
  · exact (get?_put_apart put (ov_overlaps_of_root eq)).symm.trans stored

/-- A binding that holds a reference keeps it, valid, while the acts of an
evaluation move only bindings that the reference has nothing in, and not it. -/
theorem holder_kept (laws : StateLaws σ) {r : String} {q : Place} {h : Held} :
    ∀ {acts : List (Act σ)} {st : State σ} {a c : ArrivalAt σ} {prior out : SValuation → Prop}, WF st →
      st.actsFormed acts = true → ArgumentActs acts → ActsTaken σ st acts a c prior out → (∃ v, out v) →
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
    obtain ⟨a', mid, head, later⟩ := FormsProof.taken_split [act] (ys := acts) taken
    obtain ⟨v, batch, _, covers, _, took⟩ := one_covered head (taken_from later some_)
    have places := operand_act_place (evals act List.mem_cons_self) one took
      (show v.place = a.place from covers.2.1)
    have step : a'.store.get? q = some h ∧ σ.refValid a'.history q.root = true ∧
        (st.perform act).rootVer r = st.rootVer r := by
      rcases argument_act_cases (evals act List.mem_cons_self) with ⟨moved, ver, rfl⟩ | ⟨quiet, keeps⟩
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

section Read

open StateProof.Growing StateProof.ValueActs

/-- An act of an evaluation keeps the names in scope and what is known of the
formals. -/
theorem argument_scope (laws : StateLaws σ) {st : State σ} (w : WF st) {act : Act σ} (is : argumentAct act = true)
    (formed : act.formedIn st = true) :
    (st.perform act).names = st.names ∧ (st.perform act).known = st.known := by
  rcases argument_act_cases is with ⟨root, ver, rfl⟩ | ⟨quiet, _⟩
  · show (st.write root _ _ ver).names = st.names ∧ (st.write root _ _ ver).known = st.known
    cases at_ : st.rootVer root with
    | none =>
      unfold State.write
      rw [at_]
      exact ⟨rfl, rfl⟩
    | some old =>
      cases ty : st.tyOf old with
      | none =>
        unfold State.write
        rw [at_]
        dsimp only
        rw [ty]
        exact ⟨rfl, rfl⟩
      | some t =>
        obtain ⟨k, eq, _⟩ := Writes.write_shape at_ ty _ _
        rw [eq]
        exact ⟨addNode_names _ _ _ _, addNode_known _ _ _ _⟩
  · have q := (perform_quiet laws w act formed quiet).1
    exact ⟨q.names, q.known⟩

theorem argument_naming {act : Act σ} (is : argumentAct act = true) : FormsProof.naming act = true := by
  cases act <;> first | rfl | exact absurd is (by simp [argumentAct])

/-- The acts of an evaluation keep the scope, the nodes and what each known name
stands for. -/
theorem operands_keep (laws : StateLaws σ) : ∀ {acts : List (Act σ)} {st : State σ}, WF st →
    st.actsFormed acts = true → ArgumentActs acts →
      (st.applyAll acts).names = st.names ∧ (st.applyAll acts).known = st.known ∧
        (∀ n ∈ st.nodes, n ∈ (st.applyAll acts).nodes) ∧
          ∀ y, FormsProof.Known st y → (st.applyAll acts).canon y = st.canon y
  | [], _, _, _, _ => ⟨rfl, rfl, fun _ h => h, fun _ _ => rfl⟩
  | act :: acts, st, w, formed, evals => by
    obtain ⟨one, rest⟩ := formed_cons formed
    have is := evals act List.mem_cons_self
    have extends_ := ((transfersExtend σ (fun _ _ => false) laws).2.1 st act w.wellFormed one).1
    obtain ⟨names, known⟩ := argument_scope laws w is one
    obtain ⟨names', known', nodes, canon⟩ := operands_keep laws (RootTypes.perform_wf laws w one) rest
      fun x mem => evals x (List.mem_cons_of_mem _ mem)
    refine ⟨names'.trans names, known'.trans known, fun n mem => nodes n (extends_.1.1 n mem), fun y is_ => ?_⟩
    have looks := FormsProof.act_names laws w.wellFormed one (argument_naming is) is_
    have here : (st.perform act).canon y = st.canon y := by
      unfold State.canon
      rw [looks]
    refine (canon y ?_).trans here
    rcases is_ with has | alias_
    · obtain ⟨n, mem, rfl⟩ := has_iff.1 has
      exact .inl (has_of_mem (extends_.1.1 n mem))
    · exact .inr (by rw [looks]; exact alias_)

/-- The value `x` is what the version `ver` holds: the read of it whole, or what
was written to it. -/
def HeldBy (st : State σ) (ver x : String) : Prop :=
  ∃ n ∈ st.nodes, n.name = x ∧
    (n.kind = .val (.read ver []) ∨ ∃ m ∈ st.nodes, m.name = ver ∧ m.kind = .ver (.value x))

theorem HeldBy.later {st T : State σ} {ver x : String} (h : HeldBy st ver x) (nodes : ∀ n ∈ st.nodes, n ∈ T.nodes) :
    HeldBy T ver x := by
  obtain ⟨n, mem, called, kind⟩ := h
  refine ⟨n, nodes n mem, called, kind.imp_right ?_⟩
  rintro ⟨m, memm, named, is⟩
  exact ⟨m, nodes m memm, named, is⟩

/-- The version has the content of the value it holds. -/
theorem HeldBy.content {st : State σ} (wf : st.WellFormed = true) {v : SValuation} {ver x : String} {h : Held}
    (held : HeldBy st ver x) (value : contentIn (evalAll σ v st) x = some h) :
    contentIn (evalAll σ v st) ver = some h := by
  obtain ⟨n, mem, rfl, kind | ⟨m, memm, rfl, kind⟩⟩ := held
  · obtain ⟨nm, k, ty⟩ := n
    cases kind
    exact val_content wf mem rfl value
  · rw [node_content wf v memm]
    obtain ⟨nm, k, ty⟩ := m
    cases kind
    exact value

/-- The read of a whole version names what the version holds. -/
theorem readVer_heldBy (laws : StateLaws σ) {st : State σ} (w : WF st) {name ver : String} {k : SNode σ}
    (fresh : st.fresh name = true) (found : st.node? ver = some k) :
    HeldBy (st.readVer name ver []) ver ((st.readVer name ver []).canon name) := by
  obtain ⟨new, alias_, _⟩ := fresh_parts fresh
  have type : st.tyOf ver = some k.ty := by simp [State.tyOf, found]
  obtain ⟨n, mem, is, _, _, holds⟩ := readVer_found (name := name) (path := []) (ver := ver) (ty := k.ty) laws
    (readable_of_wf w.wellFormed) new (Option.isNone_iff_eq_none.mp alias_) (by rw [type]; rfl)
  rw [← is]
  exact ⟨n, mem, rfl, holds.whole_cases rfl⟩

/-- A binding that is read whole has a version of the state. -/
theorem read_version {st : State σ} {name r : String} (formed : (Act.read (σ := σ) name r []).formedIn st = true) :
    ∃ ver k, st.rootVer r = some ver ∧ st.node? ver = some k := by
  simp only [Act.formedIn, Bool.and_eq_true] at formed
  have typed := (Bool.and_eq_true_iff.1 formed.1.2).1
  unfold State.versionType at typed
  cases is : st.rootVer r with
  | none =>
    rw [is] at typed
    cases typed
  | some ver =>
    rw [is, Option.bind_some] at typed
    cases found : st.node? ver with
    | none =>
      rw [found] at typed
      cases typed
    | some k => exact ⟨ver, k, rfl, found⟩

/-- A read of a whole binding of the function's own names what its version
holds. -/
theorem read_heldBy (laws : StateLaws σ) {st : State σ} (w : WF st) {name r ver : String}
    (formed : (Act.read (σ := σ) name r []).formedIn st = true) (plain : st.formal? r = none)
    (at_ : st.rootVer r = some ver) :
    HeldBy (st.perform (.read name r [])) ver ((st.perform (.read name r [])).canon name) := by
  obtain ⟨ver', k, is, found⟩ := read_version formed
  obtain rfl : ver' = ver := Option.some.inj (is.symm.trans at_)
  have performed : st.perform (.read name r []) = st.readVer name ver' [] := by
    show st.readPlace name r [] = _
    unfold State.readPlace State.readInto State.projectionOf
    rw [ite_eq_left (versionRead_none [] plain), at_, plain]
    rfl
  simp only [Act.formedIn, Bool.and_eq_true] at formed
  rw [performed]
  exact readVer_heldBy laws w formed.1.1 found

/-- A read of a whole root gives a value a name of its own, or names what the
root's version holds. -/
theorem read_names (laws : StateLaws σ) {st : State σ} (w : WF st) {name r : String}
    (formed : (Act.read (σ := σ) name r []).formedIn st = true) :
    (st.perform (.read name r [])).has name = true ∨ ∃ ver, st.rootVer r = some ver ∧
      HeldBy (st.perform (.read name r [])) ver ((st.perform (.read name r [])).canon name) := by
  obtain ⟨ver, k, is, found⟩ := read_version formed
  have type : st.tyOf ver = some k.ty := by simp [State.tyOf, found]
  simp only [Act.formedIn, Bool.and_eq_true] at formed
  change (st.readPlace name r []).has name = true ∨ ∃ ver, st.rootVer r = some ver ∧
    HeldBy (st.readPlace name r []) ver ((st.readPlace name r []).canon name)
  unfold State.readPlace
  split
  · unfold State.readInto
    rw [is]
    dsimp only
    split
    · exact .inr ⟨ver, rfl, readVer_heldBy laws w formed.1.1 found⟩
    · rw [type, Option.bind_some]
      exact .inl (addValue_has_name _ _ _ _)
  · rw [is, Option.bind_some, type, Option.bind_some]
    exact .inl (addValue_has_name _ _ _ _)

/-- A root whose version holds a value is one of the value's holders. -/
theorem heldBy_holder {st : State σ} (wf : st.WellFormed = true) {ref r ver : String}
    (held : HeldBy st ver (st.canon ref)) (mem : (r, ver) ∈ st.roots) : (r, ver) ∈ st.holdersOf ref := by
  unfold State.holdersOf
  refine List.mem_filter.2 ⟨mem, ?_⟩
  obtain ⟨n, memn, called, kind⟩ := held
  have found := node?_of_mem (wf_parts wf).1 memn
  rw [called] at found
  rcases kind with kind | ⟨m, memm, named, kind⟩
  · obtain ⟨nm, k, ty⟩ := n
    cases kind
    simp [found]
  · have foundm := node?_of_mem (wf_parts wf).1 memm
    rw [named] at foundm
    obtain ⟨nm, k, ty⟩ := m
    cases kind
    simp [foundm]

/-- A reference value is held, valid, where the version of a binding holds it,
the binding is valid and its place has the value's content. -/
theorem holder_valid {st : State σ} {a : ArrivalAt σ} {v : SValuation} {ref r ver : String} {q : Place} {h : Held}
    (holder : (r, ver) ∈ st.holdersOf ref) (at_ : a.place r = some q) (valid : σ.refValid a.history q.root = true)
    (stored : a.store.get? q = some h) (value : contentIn (evalAll σ v st) (st.canon ref) = some h) :
    heldReferenceValid st a v ref = true := by
  unfold heldReferenceValid validReferenceSource
  dsimp only
  split
  · next empty =>
    rw [List.isEmpty_iff.1 empty] at holder
    cases holder
  · refine List.any_eq_true.2 ⟨(r, ver), holder, ?_⟩
    simp [at_, valid, stored, value, sameHeld, held_same_refl]

/-- At the end of evaluation the reference still has a valid holder. -/
theorem held_at_end (laws : StateLaws σ) {st : State σ} (w : WF st) {before since : List (Act σ)} {name r : String}
    {b c a : ArrivalAt σ} {there after out : SValuation → Prop} {v : SValuation} {h : Held} {q : Place}
    (formed : st.actsFormed (before ++ .read name r [] :: since) = true)
    (read : ActsTaken σ (st.applyAll before) [.read name r []] b c there after)
    (rest : ActsTaken σ ((st.applyAll before).perform (.read name r [])) since c a after out) (holds : out v)
    (covers : CoversUnder σ (st.applyAll (before ++ .read name r [] :: since)) a v)
    (plain : (st.applyAll before).formal? r = none) (evals : ArgumentActs since)
    (content : contentIn (evalAll σ v (st.applyAll (before ++ .read name r [] :: since)))
      ((st.applyAll (before ++ .read name r [] :: since)).canon name) = some h)
    (refers : h.targets.isSome = true) (at_ : b.place r = some q) (spare : Spared h b since)
    (own : b.store.get? q = some h → ∀ root ver p, Act.write root [] .consumed ver ∈ since → b.place root = some p →
      p.root ≠ q.root) :
    heldReferenceValid (st.applyAll (before ++ .read name r [] :: since)) a v name = true ∧
      (st.applyAll (before ++ .read name r [] :: since)).holdersOf name ≠ [] := by
  obtain ⟨first, tail⟩ := formed_append formed
  obtain ⟨one, later⟩ := formed_cons tail
  have wb : WF (st.applyAll before) := applyAll_wf laws w first
  rw [RootTypes.applyAll_append] at content covers ⊢
  change contentIn (evalAll σ v (((st.applyAll before).perform (.read name r [])).applyAll since))
    ((((st.applyAll before).perform (.read name r [])).applyAll since).canon name) = some h at content
  change CoversUnder σ (((st.applyAll before).perform (.read name r [])).applyAll since) a v at covers
  show heldReferenceValid (((st.applyAll before).perform (.read name r [])).applyAll since) a v name = true ∧
    (((st.applyAll before).perform (.read name r [])).applyAll since).holdersOf name ≠ []
  generalize st.applyAll before = s at *
  have ws := RootTypes.perform_wf laws wb one
  have wf := applyAll_wf laws ws later
  obtain ⟨ver, k, isVer, foundVer⟩ := read_version one
  have held := read_heldBy laws wb one plain isVer
  -- what the binding's place holds there
  have after_ := taken_from rest ⟨v, holds⟩
  obtain ⟨u0, batch, _, covers0, fresh, took⟩ := one_covered read after_
  obtain ⟨rfl, _, _, valid, _, some_, _⟩ := took
  obtain ⟨h', content'⟩ := Option.isSome_iff_exists.1 some_
  have quiet := (perform_quiet laws wb _ one rfl).1
  have there_ : c.store.get? q = some h' := by
    obtain ⟨p, atp, agrees⟩ := (coversUnder_supply batch fresh covers0).2.2.2.1 (r, ver)
      (StateProof.mem_of_lookup _ isVer)
    rw [at_] at atp
    cases atp
    unfold RootAgreement at agrees
    rw [plain] at agrees
    have inside := held.content ws.wellFormed content'
    obtain ⟨memk, called⟩ := node_of_node? foundVer
    rw [agrees.1, ← called, ← content_sub (u0.supply batch) wb.wellFormed ws.wellFormed quiet.adds.nodes k memk, called]
    exact inside
  -- every valuation gives the name that value, there and at the call
  have named := (named_after (a := c) (prior := there) fun v' _ covers' =>
    whole_named laws wb.wellFormed one plain isVer covers' at_ there_ valid).2
  have kept := FormsProof.value_kept laws rest ws.wellFormed later (fun act mem => argument_naming (evals act mem))
    (fun w' admitted _ => (named w' (FormsProof.from_one read w' admitted)).1) v holds covers
  obtain rfl : h' = h := Option.some.inj (kept.symm.trans content)
  have isValid : σ.refValid c.history q.root = true := by
    unfold holderValid at valid
    rw [at_] at valid
    simp only [Option.all_some, there_, Bool.or_eq_true] at valid
    rcases valid with none_ | valid
    · cases is : h'.targets with
      | none => rw [is] at refers; cases refers
      | some _ => rw [is] at none_; cases none_
    · exact valid
  obtain ⟨places, stored, still, version⟩ := holder_kept laws ws later evals rest ⟨v, holds⟩
    (by rw [quiet.rootVer r, isVer]; rfl) at_ there_ refers isValid spare (own there_)
  obtain ⟨_, _, nodes, canon⟩ := operands_keep laws ws later evals
  have known : FormsProof.Known (s.perform (.read name r [])) name := by
    cases alias_ : (s.perform (.read name r [])).aliases.lookup name with
    | some z => exact .inr (by rw [alias_]; rfl)
    | none =>
      obtain ⟨n, mem, called, _⟩ := held
      rw [canon_unaliased alias_] at called
      have has := has_of_mem mem
      rw [called] at has
      exact .inl has
  have holder := heldBy_holder wf.wellFormed (ref := name) (by rw [canon name known]; exact held.later nodes)
    (StateProof.mem_of_lookup _ (version.trans ((quiet.rootVer r).trans isVer)))
  exact ⟨holder_valid holder (by rw [places]; exact at_) still stored content, fun none_ => by
    rw [none_] at holder
    cases holder⟩

/-- The reference a variable holds, read whole, is live after later acts of the
evaluation that spare it and leave its binding. -/
theorem live_held (laws : StateLaws σ) {st : State σ} (w : WF st) {before since : List (Act σ)} {name r : String}
    {a0 b c a : ArrivalAt σ} {inputs there after out : SValuation → Prop} {v : SValuation} {h : Held} {q : Place}
    (formed : st.actsFormed (before ++ .read name r [] :: since) = true)
    (read : ActsTaken σ (st.applyAll before) [.read name r []] b c there after)
    (rest : ActsTaken σ ((st.applyAll before).perform (.read name r [])) since c a after out) (holds : out v)
    (covers : CoversUnder σ (st.applyAll (before ++ .read name r [] :: since)) a v)
    (plain : (st.applyAll before).formal? r = none) (evals : ArgumentActs since)
    (content : contentIn (evalAll σ v (st.applyAll (before ++ .read name r [] :: since)))
      ((st.applyAll (before ++ .read name r [] :: since)).canon name) = some h)
    (refers : h.targets.isSome = true) (at_ : b.place r = some q) (spare : Spared h b since)
    (own : b.store.get? q = some h → ∀ root ver p, Act.write root [] .consumed ver ∈ since → b.place root = some p →
      p.root ≠ q.root) :
    LiveReference st a0 inputs (before ++ .read name r [] :: since) a out v name := by
  obtain ⟨valid, holder⟩ := held_at_end laws w formed read rest holds covers plain evals content refers at_ spare own
  exact .held _ _ _ _ _ valid holder

end Read

end Kernel.DescribeProof.PassedLive
