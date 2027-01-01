module

public import Whitefoot.DescribeProof.MeasureBound
public import Whitefoot.DescribeProof.Expressions.FoundReads
public import Whitefoot.DescribeProof.Expressions.PayloadVariants
public import Whitefoot.DescribeProof.Expressions.RunStops
public import Whitefoot.DescribeProof.Expressions.ThroughMeasures
public import Whitefoot.DescribeProof.Forms.AddedTaken
public import Whitefoot.StateProof.AlikeViews

/-!
# What is judged of the value at a place (part L8, #2200)

Acceptance judges the steps of a place in a view of the state that reads the value
before the step. What is derived in the view holds at an arrival the state covers:

- a payload step asks the variant of the value there (`State.bindPlace`), which is the one
  the store has (`PlaceBased`, from `based_root` and `based_through`), so the variant is the
  value's (`PlaceBased.variant`);
- a subscript asks the length there (`State.bindMeasured`). Where the state knows only the
  length of the place, the value read is the version's own, which has the length of what the
  store has (`LengthBased`, from `length_root` and `length_through`). So a comparison of an
  operand with the length holds of the operand's value and that length (`LengthBased.bound`).
-/

@[expose] public section


namespace Kernel

namespace FormsProof

open DescribeProof StateProof StateProof.Growing StateProof.ValueActs StateProof.Extend

variable {σ : StateSetting}

/-! ## The view that reads a place -/

/-- The name the base of a judged step is read by is new to the state. -/
theorem base_fresh (laws : StateLaws σ) (st : State σ) : st.fresh (st.unused "the base read") = true := by
  have new := versionName_unused laws st (base := "the base read") [] ⟨by decide, by decide⟩
  obtain ⟨s, starts⟩ := unused_begins st "the base read" []
  have starts : (st.unused "the base read").toList = "the base read".toList ++ s := starts
  rw [show "the base read".toList = 't' :: ['h', 'e', ' ', 'b', 'a', 's', 'e', ' ', 'r', 'e', 'a', 'd'] by decide,
    List.cons_append] at starts
  unfold State.fresh State.madeByTransfer
  rw [new.new, new.free, new.noConst,
    startsWith_apart starts (show "entry ".toList = 'e' :: ['n', 't', 'r', 'y', ' '] by decide) (by decide),
    startsWith_apart starts (show "v ".toList = 'v' :: [' '] by decide) (by decide),
    startsWith_apart starts (show "&".toList = '&' :: [] by decide) (by decide),
    startsWith_apart starts (show "K ".toList = 'K' :: [' '] by decide) (by decide),
    startsWith_apart starts (show "exit ".toList = 'e' :: ['x', 'i', 't', ' '] by decide) (by decide),
    startsWith_apart starts
      (show (State.alternateReadName "v ").toList = 'r' :: ['e', 'a', 'd', ' ', 'v', ' '] by decide) (by decide)]
  rfl

/-- A view `S` of a state reads the value `U` of the type `ty` under the new name: with values
for new nodes alone it covers the arrival and has the operands' values. -/
def ViewReads (σ : StateSetting) (st S : State σ) (a : ArrivalAt σ) (v : SValuation) (U : Owned) (ty : σ.Ty) : Prop :=
  ∃ batch : List (String × Option Held), (∀ n ∈ st.nodes, batch.lookup n.name = none) ∧ S.WellFormed = true ∧
    CoversUnder σ S a (v.supply batch) ∧
      contentIn (evalAll σ (v.supply batch) S) (S.canon (st.unused "the base read")) = some (.owned U) ∧
        S.tyOf (S.canon (st.unused "the base read")) = some ty ∧
          ∀ x h, OperandHolds σ st v x h → OperandHolds σ S (v.supply batch) x h

/-- The judgments of a place's steps read there the value `U` of the type `ty`, in a
state that covers the arrival and has the operands' values. -/
def PlaceBased (σ : StateSetting) (st : State σ) (a : ArrivalAt σ) (v : SValuation) (p : ActPath) (U : Owned)
    (ty : σ.Ty) : Prop :=
  ViewReads σ st (baseView st p) a v U ty

theorem PlaceBased.bound {st : State σ} {a : ArrivalAt σ} {v : SValuation} {p : ActPath} {U : Owned} {ty : σ.Ty}
    (based : PlaceBased σ st a v p U ty) :
    st.bindPlace p = some (viewed (baseView st p) (st.unused "the base read") ty) := by
  obtain ⟨_, _, _, _, _, type, _⟩ := based
  rw [bindPlace_view, type]
  rfl

/-- What the judgments have at a place, with the state they have it in and its valuation not
said: a client that computes on a given state need not unfold them. -/
theorem PlaceBased.view {st : State σ} {a : ArrivalAt σ} {v : SValuation} {p : ActPath} {U : Owned} {ty : σ.Ty}
    (based : PlaceBased σ st a v p U ty) : ∃ (S : State σ) (w : SValuation) (y : String), S.WellFormed = true ∧
      CoversUnder σ S a w ∧ contentIn (evalAll σ w S) (S.canon y) = some (.owned U) ∧ S.tyOf (S.canon y) = some ty ∧
        (∀ x h, OperandHolds σ st v x h → OperandHolds σ S w x h) ∧
          st.bindPlace p = some ((S.bindOperand "the base" "the base's version" y).1,
            (S.bindOperand "the base" "the base's version" y).2, ty) := by
  have read := based.bound
  obtain ⟨_, _, well, covers, content, type, keeps⟩ := based
  exact ⟨_, _, _, well, covers, content, type, keeps, read⟩

/-- What a view reads in a state it reads in one that differs from it in the facts alone,
where that covers the arrival too. -/
theorem ViewReads.moved (laws : StateLaws σ) {st st' S S' : State σ} {a : ArrivalAt σ} {v : SValuation} {U : Owned}
    {ty : σ.Ty} (alike : FactsDiffer st st') (well : st'.WellFormed = true) (covers : CoversUnder σ st' a v)
    (next : FactsDiffer S S') (wellS : S'.WellFormed = true) (spec : ReadSpec st' (st'.unused "the base read") S')
    (h : ViewReads σ st S a v U ty) : ViewReads σ st' S' a v U ty := by
  obtain ⟨batch, fresh, _, _, content, type, keeps⟩ := h
  have content' : contentIn (evalAll σ (v.supply batch) S') (S'.canon (st'.unused "the base read")) =
      some (.owned U) := by
    rw [alike.base_read, next.canon, next.evalAll_eq]
    exact content
  have fresh' : ∀ n ∈ st'.nodes, batch.lookup n.name = none := by
    rw [alike.nodes]
    exact fresh
  refine ⟨batch, fresh', wellS, readSpec_covers laws well wellS spec (by rw [content']; rfl)
    (coversUnder_supply batch fresh' covers), content', ?_, fun x h holds => ?_⟩
  · rw [alike.base_read, next.canon, next.tyOf]
    exact type
  · have before : OperandHolds σ st v x h := by
      unfold OperandHolds at holds ⊢
      rw [alike.canon, alike.evalAll_eq, alike.tyOf] at holds
      exact holds
    have after := keeps x h before
    unfold OperandHolds at after ⊢
    rw [next.canon, next.evalAll_eq, next.tyOf]
    exact after

/-- The offsets of a path that have a type have nodes, in a state alike too. -/
private theorem offsets_has {st st' : State σ} (alike : FactsDiffer st st') {path : SPath}
    (known : ∀ y ∈ SPath.subscripts path, ∃ ty, st.tyOf (st.canon y) = some ty) :
    ∀ i ∈ (path.canonical st'.canon).subscripts, st'.has i = true :=
  canonical_has fun y mem => by
    obtain ⟨_, typed⟩ := known y mem
    rw [alike.has, alike.canon]
    exact has_of_tyOf typed

theorem PlaceBased.moved (laws : StateLaws σ) {st st' : State σ} {a : ArrivalAt σ} {v : SValuation} {p : ActPath}
    {U : Owned} {ty : σ.Ty} (based : PlaceBased σ st a v p U ty) (alike : FactsDiffer st st')
    (well : st'.WellFormed = true) (covers : CoversUnder σ st' a v)
    (known : ∀ y ∈ SPath.subscripts p.path, ∃ ty, st.tyOf (st.canon y) = some ty) : PlaceBased σ st' a v p U ty := by
  have fresh := base_fresh laws st'
  have made := versionName_unused laws st' (base := "the base read") [] ⟨by decide, by decide⟩
  have next := alike.baseView p
  have readable := readable_of_wf well
  obtain ⟨base, path⟩ := p
  cases base with
  | root r =>
    exact ViewReads.moved laws alike well covers next
      (readPlace_wf laws (wellFormed_iff.1 well) (root := r) made (offsets_has alike known)).wf.wellFormed
      (readPlace_named laws readable made.new made.free (fresh_ne_entry fresh) r path).spec based
  | through ref =>
    exact ViewReads.moved laws alike well covers next
      (readThrough_wf laws (wellFormed_iff.1 well) (ref := ref) (path := path) made).2.wellFormed
      (readThrough_named laws readable made.new made.free (fresh_ne_entry fresh) ref path).spec based

/-- A place read under a new name has there what the store holds, and the operands keep
their values. -/
theorem read_named (laws : StateLaws σ) {st : State σ} (well : st.WellFormed = true) (runs : RunsListed σ st)
    {a : ArrivalAt σ} {v : SValuation} (covers : CoversUnder σ st a v) {q : PlaceAt} {name : String} {act : Act σ}
    (fresh : st.fresh name = true) (reading : q.reading name = some act) (formed : act.formedIn st = true) {p : Place}
    {U : Owned} (got : a.store.get? p = some (.owned U)) (names : q.Names st a v p) (reads : ReadsAt st a v q p U) :
    (st.perform act).WellFormed = true ∧ ∃ batch : List (String × Option Held),
      (∀ n ∈ st.nodes, batch.lookup n.name = none) ∧ CoversUnder σ (st.perform act) a (v.supply batch) ∧
        contentIn (evalAll σ (v.supply batch) (st.perform act)) ((st.perform act).canon name) = some (.owned U) ∧
          ∀ x h, OperandHolds σ st v x h → OperandHolds σ (st.perform act) (v.supply batch) x h := by
  have quiet : DescribeProof.Formed.rooting act = false ∧ ReadSpec st name (st.perform act) := by
    cases root : q.root with
    | some r =>
      simp only [PlaceAt.reading, root, Option.some.injEq] at reading
      subst reading
      exact ⟨rfl, (readPlace_named laws (readable_of_wf well) (fresh_parts fresh).1 (fresh_alias fresh)
        (fresh_ne_entry fresh) r q.path).spec⟩
    | none =>
      cases through : q.through with
      | none => simp [PlaceAt.reading, root, through] at reading
      | some ref =>
        simp only [PlaceAt.reading, root, through, Option.map_some, Option.some.injEq] at reading
        subst reading
        exact ⟨rfl, (readThrough_named laws (readable_of_wf well) (fresh_parts fresh).1 (fresh_alias fresh)
          (fresh_ne_entry fresh) ref q.path).spec⟩
  have next : (st.perform act).WellFormed = true :=
    wellFormed_iff.2 (perform_addsWF laws (wellFormed_iff.1 well) _ formed).2
  obtain ⟨taken, named⟩ := place_read_from laws well runs (prior := fun u => u = v) reading formed got
    (fun u is_ _ => by
      subst is_
      exact ⟨names, reads⟩)
  obtain ⟨batch, new, step⟩ := prepare_one taken v rfl covers
  have out : FromAct st act a a (fun u => u = v) (v.supply batch) :=
    ⟨v, batch, rfl, covers, new, step, fun _ _ => rfl, fun _ _ => rfl⟩
  have content := named _ out
  have covers' := readSpec_covers laws well next quiet.2 (by rw [content]; rfl) (coversUnder_supply batch new covers)
  refine ⟨next, batch, new, covers', content, fun x h holds => ?_⟩
  obtain ⟨here, t, type, typed⟩ := holds
  exact operand_held laws taken well (by simp [State.actsFormed, formed])
    (fun b mem => by rw [List.mem_singleton.1 mem]; exact quiet.1) type
    (fun u is_ _ => by
      subst is_
      exact ⟨here, typed⟩) _ out covers'

/-- The judgments of a place below a root read there what the store has. -/
theorem based_root (laws : StateLaws σ) {st : State σ} (well : st.WellFormed = true) (runs : RunsListed σ st)
    {a : ArrivalAt σ} {v : SValuation} (covers : CoversUnder σ st a v) {q : PlaceAt} {root : String}
    (atRoot : q.root = some root)
    (formed : ∀ name, st.fresh name = true → (Act.read name root q.path : Act σ).formedIn st = true) {p : Place}
    {U : Owned} (got : a.store.get? p = some (.owned U)) (names : q.Names st a v p) (reads : ReadsAt st a v q p U)
    {ty : σ.Ty} (type : st.versionType root q.path = some ty) : PlaceBased σ st a v ⟨.root root, q.path⟩ U ty := by
  obtain ⟨name, called⟩ : ∃ name, st.unused "the base read" = name := ⟨_, rfl⟩
  have fresh := base_fresh laws st
  rw [called] at fresh
  obtain ⟨next, batch, new, covers', content, keeps⟩ := read_named laws well runs covers fresh
    (act := .read name root q.path) (by simp only [PlaceAt.reading, atRoot]) (formed name fresh) got names reads
  obtain ⟨ver, at_, typeVer⟩ : ∃ ver, st.rootVer root = some ver ∧ (st.tyOf ver).bind (fun t => pathTy σ t q.path) = some ty := by
    unfold State.versionType at type
    cases at_ : st.rootVer root with
    | none => rw [at_] at type; simp at type
    | some ver =>
      rw [at_, Option.bind_some] at type
      cases node : st.node? ver with
      | none => rw [node] at type; simp at type
      | some n =>
        obtain ⟨_, kind, base⟩ := n
        rw [node] at type
        cases kind with
        | val _ => simp at type
        | ver _ =>
          refine ⟨ver, rfl, ?_⟩
          unfold State.tyOf
          rw [node]
          exact type
  obtain ⟨m, mem, is_, ofType, _⟩ := readPlace_found laws (readable_of_wf well) (fresh_parts fresh).1 (fresh_alias fresh)
    at_ typeVer
  have next : (st.readPlace name root q.path).WellFormed = true := next
  have typeName : (st.readPlace name root q.path).tyOf ((st.readPlace name root q.path).canon name) = some ty := by
    rw [← is_, ← ofType]
    exact tyOf_of_mem (wf_parts next).1 mem
  subst called
  exact ⟨batch, new, next, covers', content, typeName, keeps⟩

/-- The judgments of a place whose root the code does not know read there what the store
has where the reference leads. -/
theorem based_through (laws : StateLaws σ) {st : State σ} (well : st.WellFormed = true) (runs : RunsListed σ st)
    {a : ArrivalAt σ} {v : SValuation} (covers : CoversUnder σ st a v) {q : PlaceAt} {ref : String}
    (unknown : q.root = none) (through : q.through = some ref)
    (formed : ∀ name, st.fresh name = true → (Act.readThrough name ref q.path : Act σ).formedIn st = true) {p : Place}
    {U : Owned} (got : a.store.get? p = some (.owned U)) (names : q.Names st a v p) (reads : ReadsAt st a v q p U)
    {ty : σ.Ty} (type : ((st.tyOf (st.canon ref)).bind σ.referent).bind (fun t => pathTy σ t q.path) = some ty) :
    PlaceBased σ st a v ⟨.through ref, q.path⟩ U ty := by
  obtain ⟨name, called⟩ : ∃ name, st.unused "the base read" = name := ⟨_, rfl⟩
  have fresh := base_fresh laws st
  rw [called] at fresh
  have formed := formed name fresh
  obtain ⟨next, batch, new, covers', content, keeps⟩ := read_named laws well runs covers fresh
    (act := .readThrough name ref q.path) (by simp only [PlaceAt.reading, unknown, through, Option.map_some]) formed got
    names reads
  obtain ⟨u, leads, valued⟩ := RootTypes.value_readThrough laws (wellFormed_iff.1 well) formed
  have same : u = ty := Option.some.inj (leads.symm.trans type)
  subst same
  have typeName : (st.readThrough name ref q.path).tyOf ((st.readThrough name ref q.path).canon name) = some u := valued
  subst called
  exact ⟨batch, new, next, covers', content, typeName, keeps⟩

/-- The value at a place has the variant that is derived of it. -/
theorem PlaceBased.variant (laws : StateLaws σ) {derives : State σ → Obligation → Bool} (sound : DerivesSound σ derives)
    {st : State σ} {a : ArrivalAt σ} (folds : StoresFold a) {v : SValuation} {p : ActPath} {U : Owned} {ty : σ.Ty}
    (based : PlaceBased σ st a v p U ty) (typed : σ.typed U ty = true) {variant f : String} {idx : String → Option Int}
    {view : State σ} {enum : Term} {t : σ.Ty} (bound : st.bindPlace p = some (view, enum, t))
    (asked : askRel derives view (.isV enum false variant) = []) : StepHolds σ idx U ty (.payload variant f) := by
  rw [based.bound] at bound
  unfold viewed at bound
  obtain ⟨_, _, well, covers, content, type, _⟩ := based
  cases bound
  exact asked_variant laws sound well covers folds content type typed asked

/-! ## The length of a value -/

/-- A comparison with the length is the length instance of the measure bound. -/
theorem asked_bound (laws : StateLaws σ) {derives : State σ → Obligation → Bool} (sound : DerivesSound σ derives)
    {st : State σ} (well : st.WellFormed = true) {a : ArrivalAt σ} {v : SValuation} (covers : CoversUnder σ st a v)
    (folds : StoresFold a) {op : Cmp} {y x root ver : String} {U : Owned} {ty : σ.Ty} {b : Nat} {g : Bool} {z n : Int}
    (content : contentIn (evalAll σ v st) (st.canon y) = some (.owned U)) (type : st.tyOf (st.canon y) = some ty)
    (typed : σ.typed U ty = true) (noInt : ∀ b s z, U ≠ .int b s z) (holds : OperandHolds σ st v x (.owned (.int b g z)))
    (measure : σ.measure ty "len" U = some n) (made : MadeName root) (made' : MadeName ver) {len : Term}
    (is_ : fixedLen σ ty (st.bindOperand "the base" "the base's version" y).2 = some len ∨
      len = .measure (st.bindOperand "the base" "the base's version" y).2 "len")
    (asked : askRel derives ((st.bindOperand "the base" "the base's version" y).1.bindOperand root ver x).1
      (.cmp op ((st.bindOperand "the base" "the base's version" y).1.bindOperand root ver x).2 len) = []) :
    op.eval z n = true :=
  asked_measure_bound laws sound well covers folds content type typed noInt holds measure made made'
    (is_.imp_left fun h => ⟨rfl,h⟩) asked

/-- The length of a base no run starts in is that of the value there. -/
theorem lengthAt_whole {st : State σ} {base : PathBase} {path : SPath} {r : State σ × Term}
    (h : st.lengthAt ⟨base, path⟩ = some r) (whole : path ≠ [] ∨ st.startsInRun base = false) :
    ∃ t ty, st.bindMeasured ⟨base, path⟩ "len" = some (r.1, t, ty) ∧
      (fixedLen σ ty t = some r.2 ∨ r.2 = .measure t "len") := by
  have go : ((st.bindMeasured ⟨base, path⟩ "len").bind fun (view, t, ty) =>
      match fixedLen σ ty t with
      | some n => some (view, n)
      | none => if σ.hasMeasure ty "len" then some (view, .measure t "len") else none) = some r →
      ∃ t ty, st.bindMeasured ⟨base, path⟩ "len" = some (r.1, t, ty) ∧
        (fixedLen σ ty t = some r.2 ∨ r.2 = .measure t "len") := by
    intro is_
    obtain ⟨⟨view, t, ty⟩, bound, is_⟩ := Option.bind_eq_some_iff.1 is_
    dsimp only at is_
    split at is_
    · next fixed =>
      cases is_
      exact ⟨t, ty, bound, .inl fixed⟩
    · split at is_
      · cases is_
        exact ⟨t, ty, bound, .inr rfl⟩
      · cases is_
  have quiet : ∀ ts : List RefTarget, ts.any (·.capture.isRun) = false → ts.isEmpty = false →
      ts.all (·.capture.isRun) = false ∧ ts.all (!·.capture.isRun) = true := by
    intro ts none_ some_
    rw [List.any_eq_false] at none_
    refine ⟨?_, List.all_eq_true.2 fun t inside => by simpa using none_ t inside⟩
    cases ts with
    | nil => cases some_
    | cons t ts =>
      rw [List.all_cons, Bool.eq_false_iff.2 (none_ t List.mem_cons_self), Bool.false_and]
  cases path with
  | cons s rest => exact go h
  | nil =>
    have whole : st.startsInRun base = false := whole.resolve_left fun no => no rfl
    cases base with
    | through ref =>
      have none_ : (st.targetsOf st.nodes.length ref).any (·.capture.isRun) = false := whole
      unfold State.lengthAt at h
      dsimp only at h
      cases some_ : (st.targetsOf st.nodes.length ref).isEmpty with
      | true => rw [some_] at h; cases h
      | false =>
        obtain ⟨one, two⟩ := quiet _ none_ some_
        rw [some_, one, two] at h
        exact go h
    | root x =>
      unfold State.lengthAt at h
      dsimp only at h
      cases projected : st.projectionOf x with
      | none =>
        rw [projected] at h
        exact go h
      | some ref =>
        have none_ : (st.targetsOf st.nodes.length ref).any (·.capture.isRun) = false := by
          unfold State.startsInRun at whole
          dsimp only at whole
          rw [projected] at whole
          exact whole
        rw [projected] at h
        dsimp only at h
        cases some_ : (st.targetsOf st.nodes.length ref).isEmpty with
        | true => rw [some_] at h; cases h
        | false =>
          obtain ⟨one, two⟩ := quiet _ none_ some_
          rw [some_, one, two] at h
          exact go h

/-- The judgments of a subscript below a place read there a value of the type `ty` whose
length is `n`, in a state that covers the arrival and has the operands' values. -/
def LengthBased (σ : StateSetting) (st : State σ) (a : ArrivalAt σ) (v : SValuation) (p : ActPath) (n : Int)
    (ty : σ.Ty) : Prop :=
  ∃ V : Owned, ViewReads σ st (lengthView st p) a v V ty ∧ σ.typed V ty = true ∧ σ.measure ty "len" V = some n

/-- It does in a state that differs in the facts alone. -/
theorem LengthBased.moved (laws : StateLaws σ) {st st' : State σ} {a : ArrivalAt σ} {v : SValuation} {p : ActPath}
    {n : Int} {ty : σ.Ty} (based : LengthBased σ st a v p n ty) (alike : FactsDiffer st st')
    (well : st'.WellFormed = true) (covers : CoversUnder σ st' a v)
    (known : ∀ y ∈ SPath.subscripts p.path, ∃ ty, st.tyOf (st.canon y) = some ty) : LengthBased σ st' a v p n ty := by
  obtain ⟨V, reads, typed, long⟩ := based
  refine ⟨V, ?_, typed, long⟩
  have fresh := base_fresh laws st'
  have made := versionName_unused laws st' (base := "the base read") [] ⟨by decide, by decide⟩
  have next := alike.lengthView p
  have readable := readable_of_wf well
  obtain ⟨base, path⟩ := p
  cases base with
  | root r =>
    exact ViewReads.moved laws alike well covers next
      (readMeasured_wf laws (wellFormed_iff.1 well) (root := r) made (offsets_has alike known) "len").2.wellFormed
      (readMeasured_named laws readable made.new made.free (fresh_ne_entry fresh) r path "len").spec reads
  | through ref =>
    exact ViewReads.moved laws alike well covers next
      (readMeasuredThrough_wf laws (wellFormed_iff.1 well) (ref := ref) (path := path) made "len").2.wellFormed
      (readMeasuredThrough_named laws readable made.new made.free (fresh_ne_entry fresh) ref path "len").spec reads

/-- Where the measure is read of the value at the place, the length is that value's. -/
theorem PlaceBased.length {st : State σ} {a : ArrivalAt σ} {v : SValuation} {p : ActPath} {U : Owned} {ty : σ.Ty}
    (based : PlaceBased σ st a v p U ty) (typed : σ.typed U ty = true) {n : Int}
    (long : σ.measure ty "len" U = some n) (same : lengthView st p = baseView st p) :
    LengthBased σ st a v p n ty :=
  ⟨U, by rw [same]; exact based, typed, long⟩

/-- A read of a value the state gives by itself leaves the arrival covered and the operands
their values. -/
theorem length_read (laws : StateLaws σ) {st : State σ} (well : st.WellFormed = true) {a : ArrivalAt σ}
    {v : SValuation} (covers : CoversUnder σ st a v) {S : State σ} {p : ActPath} (view : lengthView st p = S)
    (new : st.has (st.unused "the base read") = false) (free : st.aliases.lookup (st.unused "the base read") = none)
    (named : ReadNamed st (st.unused "the base read") S) (wellS : S.WellFormed = true) {node : SNode σ}
    {V : Owned} (mem : node ∈ S.nodes) (called : node.name = S.canon (st.unused "the base read")) {ty : σ.Ty}
    (ofType : node.ty = ty) (content : contentIn (evalAll σ v S) node.name = some (.owned V))
    (typed : σ.typed V ty = true) {n : Int} (long : σ.measure ty "len" V = some n) : LengthBased σ st a v p n ty := by
  have type : S.tyOf (S.canon (st.unused "the base read")) = some ty := by
    rw [← called, ← ofType]
    exact tyOf_of_mem (wf_parts wellS).1 mem
  rw [called] at content
  subst view
  refine ⟨V, ⟨[], fun _ _ => rfl, wellS, readSpec_covers laws well wellS named.spec
    (show (contentIn (evalAll σ v _) _).isSome = true by rw [content]; rfl) covers, content, type, fun x h holds => ?_⟩,
    typed, long⟩
  obtain ⟨here, t, typeX, typedX⟩ := holds
  have has_ := has_of_tyOf typeX
  have apart : x ≠ st.unused "the base read" := by
    intro same
    rw [same, canon_unaliased free, new] at has_
    cases has_
  refine ⟨?_, t, ?_, typedX⟩
  · show contentIn (evalAll σ v _) _ = _
    rw [named.spec.canon x apart, content_cases v well wellS named.spec.sub (.inl has_)]
    exact here
  · rw [named.spec.canon x apart, tyOf_cases well wellS named.spec.sub (.inl has_)]
    exact typeX

/-- The judgments of a subscript below a root read the length of what the store has there. -/
theorem length_root (laws : StateLaws σ) {st : State σ} (well : st.WellFormed = true) {a : ArrivalAt σ}
    {v : SValuation} (covers : CoversUnder σ st a v) {root : String} {path : SPath} {U : Owned} {ty : σ.Ty}
    (based : PlaceBased σ st a v ⟨.root root, path⟩ U ty) (typed : σ.typed U ty = true) {n : Int}
    (long : σ.measure ty "len" U = some n) (subs : path.subscripts.all st.readsVal = true)
    (type : st.versionType root path = some ty) (held : MeasureHeld st v root path "len" U) :
    LengthBased σ st a v ⟨.root root, path⟩ n ty := by
  by_cases reads : (st.versionRead root path || !st.measureKnown root path "len") = true
  · have same : st.readMeasured (st.unused "the base read") root path "len" =
        st.readPlace (st.unused "the base read") root path := by
      unfold State.readMeasured
      rw [ite_eq_left reads]
    exact based.length typed long same
  · obtain ⟨unread, known⟩ : st.versionRead root path = false ∧ st.measureKnown root path "len" = true := by
      cases one : st.versionRead root path <;> cases two : st.measureKnown root path "len" <;>
        simp [one, two] at reads ⊢
    have fresh := base_fresh laws st
    have made := versionName_unused laws st (base := "the base read") [] ⟨by decide, by decide⟩
    have named := readMeasured_named laws (readable_of_wf well) made.new made.free (fresh_ne_entry fresh) root path "len"
    have wellS := (readMeasured_wf laws (wellFormed_iff.1 well) (root := root) made (subscripts_has subs) "len").2.wellFormed
    obtain ⟨ver, _, at_, _, _⟩ := versionType_spec type
    obtain ⟨node, V, mem, called, ofType, content, typedV, same⟩ :=
      private_held laws well made.new made.free named wellS (subscripts_has subs) at_ type unread known held
    exact length_read laws well covers (p := ⟨.root root, path⟩)
      (S := st.readMeasured (st.unused "the base read") root path "len") rfl made.new made.free named wellS mem called
      ofType content typedV (same.trans long)

/-- The judgments of a subscript below a place a reference leads to read the length of what
the store has there. -/
theorem length_through (laws : StateLaws σ) {st : State σ} (well : st.WellFormed = true) (runs : RunsListed σ st)
    {a : ArrivalAt σ} {v : SValuation} (covers : CoversUnder σ st a v) {ref : String} {path : SPath} {h : Held}
    {rty : σ.Ty} (held : contentIn (evalAll σ v st) (st.canon ref) = some h)
    (refers : (st.tyOf (st.canon ref)).bind σ.referent = some rty) {t : RefTarget}
    (one : (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)) = [t])
    (resolves : targetAt σ st v a.store t h rty = true) (kept : InputsKept st t.cond) {q : Place}
    (leads : throughPlace σ st v a.store ref t path = some q) {U : Owned} (got : a.store.get? q = some (.owned U))
    (version : VersionTyped st v t.root) {ty : σ.Ty} (type : pathTy σ rty (path.canonical st.canon) = some ty)
    (typed : σ.typed U ty = true) {n : Int} (long : σ.measure ty "len" U = some n)
    (based : (st.refReads ref path).isSome = true → PlaceBased σ st a v ⟨.through ref, path⟩ U ty)
    (binds : (st.bindMeasured ⟨.through ref, path⟩ "len").isSome = true) :
    LengthBased σ st a v ⟨.through ref, path⟩ n ty := by
  cases whole : st.refReads ref path with
  | some all =>
    have same : st.readMeasuredThrough (st.unused "the base read") ref path "len" =
        st.readThrough (st.unused "the base read") ref path := by
      unfold State.readMeasuredThrough
      rw [whole]
      rfl
    exact (based (by rw [whole]; rfl)).length typed long same
  | none =>
    have fresh := base_fresh laws st
    have made := versionName_unused laws st (base := "the base read") [] ⟨by decide, by decide⟩
    cases measured : st.refReads ref path (some "len") with
    | none =>
      have same : st.readMeasuredThrough (st.unused "the base read") ref path "len" = st := by
        unfold State.readMeasuredThrough
        rw [whole, measured]
        rfl
      have none_ : st.tyOf (st.canon (st.unused "the base read")) = none := by
        unfold State.canon State.tyOf
        rw [fresh_alias fresh]
        show (st.node? (st.unused "the base read")).map _ = none
        rw [node?_none_of_has made.new]
        rfl
      unfold State.bindMeasured at binds
      dsimp only at binds
      rw [same, none_] at binds
      cases binds
    | some all =>
      obtain ⟨ty', selection, reads⟩ := all
      obtain rfl : ty' = ty := by
        obtain ⟨⟨rty', refers', type'⟩, _⟩ := refReads_parts measured
        rw [refers] at refers'
        cases refers'
        exact Option.some.inj (type'.symm.trans type)
      have named := readMeasuredThrough_named laws (readable_of_wf well) made.new made.free (fresh_ne_entry fresh) ref path "len"
      have wellS := (readMeasuredThrough_wf laws (wellFormed_iff.1 well) (ref := ref) (path := path) made
        "len").2.wellFormed
      obtain ⟨node, V, mem, called, ofType, content, typedV, same⟩ :=
        through_private laws well runs covers made.new made.free named wellS held refers one resolves kept leads got version
          measured whole typed long
      exact length_read laws well covers (p := ⟨.through ref, path⟩)
        (S := st.readMeasuredThrough (st.unused "the base read") ref path "len") rfl made.new made.free named wellS mem called
        ofType content typedV (same.trans long)

/-- A comparison of an operand with the length at a place holds of the operand's value and
the length of what the store has there. -/
theorem LengthBased.bound (laws : StateLaws σ) {derives : State σ → Obligation → Bool} (sound : DerivesSound σ derives)
    {st : State σ} {a : ArrivalAt σ} (folds : StoresFold a) {v : SValuation} {base : PathBase} {path : SPath} {n : Int}
    {ty : σ.Ty} (based : LengthBased σ st a v ⟨base, path⟩ n ty)
    (noInt : ∀ b s z, σ.typed (.int b s z) ty = true → σ.measure ty "len" (.int b s z) = none)
    (whole : path ≠ [] ∨ st.startsInRun base = false) {op : Cmp} {x root ver : String}
    {b : Nat} {g : Bool} {z : Int} (holds : OperandHolds σ st v x (.owned (.int b g z)))
    (made : MadeName root) (made' : MadeName ver) {r : State σ × Term}
    (len : st.lengthAt ⟨base, path⟩ = some r)
    (asked : askRel derives (r.1.bindOperand root ver x).1 (.cmp op (r.1.bindOperand root ver x).2 r.2) = []) :
    op.eval z n = true := by
  obtain ⟨V, ⟨_, _, well, covers, content, type, keeps⟩, typed, long⟩ := based
  obtain ⟨t, ty', bound, term⟩ := lengthAt_whole len whole
  obtain ⟨view, len⟩ := r
  rw [bindMeasured_view, type] at bound
  have bound : some (((lengthView st ⟨base, path⟩).bindOperand "the base" "the base's version" _).1,
      ((lengthView st ⟨base, path⟩).bindOperand "the base" "the base's version" _).2, ty) = some (view, t, ty') := bound
  cases bound
  exact asked_bound laws sound well covers folds content type typed (fun b s z same => by
    subst same
    rw [noInt b s z typed] at long
    cases long) (keeps x _ holds) long made made' term asked

end FormsProof

end Kernel
