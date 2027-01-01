module

public import Whitefoot.DescribeProof.Forms.Names

/-!
# Every transfer keeps what a name stands for (part L8, #1994)

`act_names` says that an act keeps what an older name stands for. The other
transfers do as well (`KeepsNames`): a transfer makes another name for an
older value only where nothing has that name yet, `State.readKey` and
`State.unused` choosing one, and a join takes the names of its inputs, two of
which never give one name to different values (`joinFormed`). So a name that a
state reads stands for the same value after an act of any form
(`keepsNames_act`), a header (`keepsNames_header`), a call's continuation
(`keepsNames_call`), a local invariant (`keepsNames_invariant`), the reads of
measures at a point (`keepsNames_readMeasures`) and a join of an input the
basis does not leave out (`keepsNames_join`).
-/

@[expose] public section


namespace Kernel

namespace FormsProof

open StateProof StateProof.Growing StateProof.ValueActs

variable {σ : StateSetting}

/-- `T` has the nodes `st` has by name, and each name `st` reads stands for the
same value in both. -/
structure KeepsNames (st T : State σ) : Prop where
  has : ∀ y, st.has y = true → T.has y = true
  aliases : ∀ y, Known st y → T.aliases.lookup y = st.aliases.lookup y

theorem KeepsNames.refl (st : State σ) : KeepsNames st st := ⟨fun _ h => h, fun _ _ => rfl⟩

theorem KeepsNames.known {st T : State σ} (h : KeepsNames st T) {y : String} (known : Known st y) : Known T y := by
  rcases known with node | other
  · exact .inl (h.has y node)
  · exact .inr (by rw [h.aliases y (.inr other)]; exact other)

theorem KeepsNames.trans {st T U : State σ} (h : KeepsNames st T) (h' : KeepsNames T U) : KeepsNames st U :=
  ⟨fun y node => h'.has y (h.has y node), fun y known => (h'.aliases y (h.known known)).trans (h.aliases y known)⟩

theorem KeepsNames.canon {st T : State σ} (h : KeepsNames st T) {y : String} (known : Known st y) :
    T.canon y = st.canon y := by
  unfold State.canon
  rw [h.aliases y known]

/-! ## What a state is made larger by -/

theorem keepsNames_same {st T : State σ} (nodes : ∀ n ∈ st.nodes, n ∈ T.nodes) (same : T.aliases = st.aliases) :
    KeepsNames st T :=
  ⟨fun _ node => has_of_sub nodes node, fun _ _ => by rw [same]⟩

theorem keepsNames_addNode (st : State σ) (name : String) (k : NodeKind) (ty : σ.Ty) :
    KeepsNames st (st.addNode name k ty) :=
  keepsNames_same (addNode_keeps st name k ty) (addNode_aliases st name k ty)

theorem keepsNames_setRoot (st : State σ) (r ver : String) : KeepsNames st (st.setRoot r ver) :=
  ⟨fun _ h => h, fun _ _ => rfl⟩

theorem keepsNames_names (st : State σ) (names : List (String × String)) :
    KeepsNames st { st with names := names } :=
  ⟨fun _ h => h, fun _ _ => rfl⟩

theorem keepsNames_addFact (st : State σ) (id : String) (c : Cond) (s : Stated) (src : FactSource)
    (route : Option (String × String)) : KeepsNames st (st.addFact id c s src route) := by
  unfold State.addFact
  split
  · exact .refl st
  · exact ⟨fun _ h => h, fun _ _ => rfl⟩

theorem keepsNames_foldl {α : Type} {g : State σ → α → State σ} (each : ∀ s a, KeepsNames s (g s a)) :
    ∀ (l : List α) (s : State σ), KeepsNames s (l.foldl g s)
  | [], s => .refl s
  | a :: l, s => by
    rw [List.foldl_cons]
    exact (each s a).trans (keepsNames_foldl each l (g s a))

/-- The same of a fold that carries something beside the state. -/
theorem keepsNames_folded {α β : Type} {g : State σ × β → α → State σ × β}
    (each : ∀ s a, KeepsNames s.1 (g s a).1) :
    ∀ (l : List α) (s : State σ × β), KeepsNames s.1 (l.foldl g s).1
  | [], s => .refl s.1
  | a :: l, s => by
    rw [List.foldl_cons]
    exact (each s a).trans (keepsNames_folded each l (g s a))

theorem keepsNames_addTypeFacts (st : State σ) (site x : String) (ty : σ.Ty) :
    KeepsNames st (st.addTypeFacts site x ty) := by
  unfold State.addTypeFacts
  refine keepsNames_foldl (fun s a => ?_) _ _
  obtain ⟨t, i⟩ := a
  exact keepsNames_addFact _ _ _ _ _ _

theorem keepsNames_addValue (st : State σ) (name : String) (sv : SVal) (ty : σ.Ty) :
    KeepsNames st (st.addValue name sv ty) := by
  unfold State.addValue
  split
  · exact .refl st
  · exact (keepsNames_addNode _ _ _ _).trans (keepsNames_addTypeFacts _ _ _ _)

/-- A name that is no older value's keeps every other. -/
theorem keepsNames_alias (st : State σ) {name : String} (free : st.aliases.lookup name = none) (x : String) :
    KeepsNames st (st.alias name x) := by
  unfold State.alias
  split
  · exact .refl st
  · next taken =>
    refine ⟨fun _ h => h, fun y known => ?_⟩
    have ne : (y == name) = false := by
      rw [beq_eq_false_iff_ne]
      rintro rfl
      rcases known with node | other
      · simp [node] at taken
      · rw [free] at other
        cases other
    show ((name, st.canon x) :: st.aliases).lookup y = _
    rw [List.lookup_cons, ne]

/-! ## Reads -/

theorem unused_free (st : State σ) (base : String) (extra : List String) :
    st.aliases.lookup (st.unused base extra) = none :=
  (unused_apart st base extra).2.2

theorem readKey_free (st : State σ) (ver : String) (p : SPath) : st.aliases.lookup (st.readKey ver p) = none := by
  unfold State.readKey
  dsimp only
  split
  · exact unused_free _ _ _
  · next none_ =>
    exact Option.not_isSome_iff_eq_none.1 none_

theorem keepsNames_readVer (st : State σ) {name : String} (free : st.aliases.lookup name = none) (ver : String)
    (path : SPath) : KeepsNames st (st.readVer name ver path) := by
  rw [readVer_eq]
  split
  · exact .refl st
  · split
    · exact (keepsNames_alias st free _).trans (keepsNames_addTypeFacts _ _ _ _)
    · exact keepsNames_addValue _ _ _ _

theorem keepsNames_readInto (st : State σ) {name : String} (free : st.aliases.lookup name = none) (root : String)
    (path : SPath) : KeepsNames st (st.readInto name root path) := by
  unfold State.readInto
  split
  · split
    · exact keepsNames_readVer st free _ _
    · split
      · exact keepsNames_addValue _ _ _ _
      · exact .refl st
  · exact .refl st

theorem keepsNames_measureRead (st : State σ) (name x m : String) (linked := true) (base : String := st.canon x) : KeepsNames st (st.measureRead name x m linked base) := by
  unfold State.measureRead
  dsimp only
  split
  · refine (keepsNames_addValue _ _ _ _).trans (keepsNames_foldl (fun s a => ?_) _ _)
    obtain ⟨f, i⟩ := a
    exact keepsNames_addFact _ _ _ _ _ _
  · exact .refl st

theorem keepsNames_lengthNode (st : State σ) (ref : String) : KeepsNames st (st.lengthNode ref).1 := by
  unfold State.lengthNode
  dsimp only
  split
  · exact .refl st
  · exact keepsNames_addNode _ _ _ _

theorem keepsNames_guardRead (st : State σ) (ts : List RefTarget) (src : Option String) :
    KeepsNames st (st.guardRead ts src).1 := by
  unfold State.guardRead
  split
  · exact .refl st
  · exact .refl st
  · exact keepsNames_addNode _ _ _ _

theorem legKey_free (st : State σ) (activation : Bool) (ver name : String) (p : SPath) :
    st.aliases.lookup (if activation then st.readKey ver p else st.unused name) = none := by
  split
  · exact readKey_free _ _ _
  · exact unused_free _ _ _

theorem keepsNames_mapLeg (st : State σ) (m : ReadMap) (x ref : String) (t : RefTarget) (target : σ.Ty)
    (atEntry activation : Bool) (ver name : String) :
    KeepsNames st (st.mapLeg m x ref t target atEntry activation ver name).1 := by
  have free := legKey_free st activation ver name t.path
  unfold State.mapLeg
  dsimp only
  generalize (if activation = true then st.readKey ver t.path else st.unused name) = key at free ⊢
  split
  · exact .refl st
  · split
    · exact .refl st
    · split
      · exact keepsNames_addNode _ _ _ _
      · split
        · exact keepsNames_addNode _ _ _ _
        · split
          · exact keepsNames_addNode _ _ _ _
          · split
            · exact keepsNames_addNode _ _ _ _
            · split
              · exact keepsNames_addNode _ _ _ _
              · exact keepsNames_readVer st free _ _

theorem keepsNames_entryLeg (st : State σ) (m : ReadMap) (x ref : String) (t : RefTarget) (target : σ.Ty)
    (entry : Option (String × String)) (activation : Bool) :
    KeepsNames st (Extend.entryLeg st m x ref t target entry activation).1 := by
  rcases entry with _ | ⟨ev, en⟩
  · exact .refl st
  · exact keepsNames_mapLeg _ _ _ _ _ _ _ _ _ _

theorem keepsNames_capturedLength (st : State σ) (ref : String) (t : RefTarget) (current initial : Option String) :
    KeepsNames st (Extend.capturedLength st ref t current initial).1 := by
  unfold Extend.capturedLength
  split
  · exact .refl st
  · exact (keepsNames_lengthNode st ref).trans (keepsNames_addTypeFacts _ _ _ _)

theorem keepsNames_mapSelections (st : State σ) (m : ReadMap) (x ref : String) (t : RefTarget)
    (entry : Option (String × String)) (name : String) (activation : Bool) :
    KeepsNames st (st.mapSelections m x ref t entry name activation).1 := by
  cases version : st.rootVer t.root with
  | none =>
    unfold State.mapSelections
    rw [version]
    exact .refl st
  | some ver =>
    cases referent : (st.tyOf (st.canon ref)).bind σ.referent with
    | none =>
      unfold State.mapSelections
      rw [version, referent]
      exact .refl st
    | some target =>
      rw [(Extend.mapSelections_eq version referent rfl rfl rfl rfl rfl rfl).1]
      exact (keepsNames_mapLeg _ _ _ _ _ _ _ _ _ _).trans
        ((keepsNames_entryLeg _ _ _ _ _ _ _ _).trans
          ((keepsNames_capturedLength _ _ _ _ _).trans
            ((keepsNames_guardRead _ _ _).trans
              ((keepsNames_guardRead _ _ _).trans (keepsNames_guardRead _ _ _)))))

theorem keepsNames_alternativeStep (st : State σ) (ts : List RefTarget) (x ref : String) (ty : σ.Ty)
    (entryVers : String → Option String) (acc : State σ × ReadMap) (atEntry : Bool) :
    KeepsNames acc.1 (StateProof.alternativeStep st ts x ref ty entryVers acc atEntry).1 := by
  obtain ⟨s, m⟩ := acc
  unfold StateProof.alternativeStep
  dsimp only
  split <;> split <;> first
    | exact .refl s
    | exact keepsNames_addNode _ _ _ _

theorem keepsNames_alternativeLength (x ref : String) (ts : List RefTarget) (isRange : Bool)
    (r : State σ × ReadMap) : KeepsNames r.1 (Extend.alternativeLength x ref ts isRange r).1 := by
  obtain ⟨s, m⟩ := r
  unfold Extend.alternativeLength
  dsimp only
  split
  · exact .refl s
  · exact (keepsNames_lengthNode _ _).trans (keepsNames_guardRead _ _ _)

theorem keepsNames_mapAlternatives (st : State σ) (m : ReadMap) (x ref : String)
    (entryVers : String → Option String) : KeepsNames st (st.mapAlternatives m x ref entryVers).1 := by
  rw [Extend.mapAlternatives_eq]
  split
  · exact .refl st
  · split
    · exact .refl st
    · dsimp only
      refine KeepsNames.trans ?_ (keepsNames_alternativeLength _ _ _ _ _)
      exact keepsNames_folded (fun acc a => keepsNames_alternativeStep st _ x ref _ entryVers acc a)
        [false, true] (st, m)

theorem keepsNames_nameStep (entryVers : String → Option String) (acc : State σ × ReadMap) (x : String) :
    KeepsNames acc.1 (Extend.nameStep entryVers acc x).1 := by
  obtain ⟨st, m⟩ := acc
  unfold Extend.nameStep
  dsimp only
  split
  · split
    · split
      · exact .refl st
      · next r _ _ ver _ _ =>
        have read := keepsNames_readInto st (readKey_free st ver []) r []
        split
        · split
          · exact read.trans (keepsNames_mapSelections _ _ _ _ _ _ _ _)
          · exact read
        · exact read.trans (keepsNames_mapAlternatives _ _ _ _ _)
    · exact .refl st
  · exact .refl st

theorem keepsNames_valuesFor (st : State σ) (xs : List String) (entryVers : String → Option String)
    (requests : Option (List ReadUse)) : KeepsNames st (st.valuesFor xs entryVers requests).1 := by
  rw [Extend.valuesFor_eq]
  exact keepsNames_folded (keepsNames_nameStep entryVers) _ (st, _)

theorem keepsNames_addRead (st : State σ) (id : String) (c : Cond) (s : Stated) (src : FactSource)
    (route : Option (String × String)) : KeepsNames st (st.addRead id c s src route) := by
  unfold State.addRead
  split
  · exact keepsNames_addFact _ _ _ _ _ _
  · exact .refl st

theorem keepsNames_addMapped (st : State σ) (id : String) (s : Stated) (m : ReadMap) (src : FactSource)
    (route : Option (String × String)) : KeepsNames st (st.addMapped id s m src route) := by
  unfold State.addMapped
  split
  · exact keepsNames_addRead _ _ _ _ _ _
  · exact .refl st

theorem keepsNames_addWritten (t st batch : State σ) (info : CallInfo σ)
    (id : String) (body : Stated) (m : ReadMap) (tag : Option String) :
    KeepsNames t (t.addWritten st batch info id body m tag) := by
  unfold State.addWritten
  split
  · unfold State.publishFact State.addFact
    split <;> exact ⟨fun _ h => h, fun _ _ => rfl⟩
  · exact keepsNames_addMapped _ _ _ _ _ _

/-! ## The reads of measures, and a local invariant -/

theorem keepsNames_measuresRead : ∀ (n : Nat) (todo : List (String × String)) (st : State σ),
    KeepsNames st (st.measuresRead n todo)
  | 0, _, st => .refl st
  | _ + 1, [], st => .refl st
  | n + 1, (y, m) :: todo, st => by
    unfold State.measuresRead
    dsimp only
    split
    · exact (keepsNames_measureRead _ _ _ _ true (st.scalarBase y m)).trans (keepsNames_measuresRead n _ _)
    · exact keepsNames_measuresRead n _ _

theorem keepsNames_measuresRestated (st : State σ) : KeepsNames st st.measuresRestated := by
  unfold State.measuresRestated
  refine keepsNames_foldl (fun s f => ?_) _ _
  dsimp only
  split
  · split
    · exact keepsNames_addFact _ _ _ _ _ _
    · exact .refl s
  · exact .refl s

theorem keepsNames_readMeasures (st : State σ) : KeepsNames st st.readMeasures := by
  unfold State.readMeasures
  split
  · exact .refl st
  · exact (keepsNames_measuresRead _ _ st).trans (keepsNames_measuresRestated _)

theorem keepsNames_invariant (derives : State σ → Obligation → Bool) (st : State σ) (inv : LocalInvariant)
    (site : String) : KeepsNames st (st.localInvariant derives inv site) := by
  unfold State.localInvariant
  split
  · exact (keepsNames_valuesFor st (Stated.rel inv.rel).names (fun _ => none)
      (some (Stated.rel inv.rel).readUses)).trans (keepsNames_addMapped _ _ _ _ _ _)
  · exact .refl st

/-! ## Every act -/

/-- What a name of the state stands for is kept by an act formed in it,
whatever the act. -/
theorem keepsNames_act (laws : StateLaws σ) {st : State σ} (wf : st.WellFormed = true) {act : Act σ}
    (formed : act.formedIn st = true) : KeepsNames st (st.perform act) := by
  cases named : naming act with
  | true =>
    have extends_ := ((transfersExtend σ (fun _ _ => false) laws).2.1 st act wf formed).1
    exact ⟨fun _ node => has_of_sub extends_.1.1 node, fun _ known => act_names laws wf formed named known⟩
  | false =>
    cases act with
    | atomic root ver ty site =>
      simp only [Act.formedIn, Bool.and_eq_true] at formed
      have free : st.aliases.lookup (versionReadName ver []) = none := lookup_none_of_isNone formed.1.2
      show KeepsNames st (st.atomicEntry root ver ty site)
      unfold State.atomicEntry
      dsimp only
      have placed : KeepsNames st
          { (st.addNode ver (.ver .base) ty).setRoot root ver with
            known := ((st.addNode ver (.ver .base) ty).setRoot root ver).known.filter (·.1 != root) } :=
        ⟨(keepsNames_addNode st ver (.ver .base) ty).has, (keepsNames_addNode st ver (.ver .base) ty).aliases⟩
      refine placed.trans (KeepsNames.trans (keepsNames_readInto _ ?_ root []) (keepsNames_foldl (fun s a => ?_) _ _))
      · show (st.addNode ver (.ver .base) ty).aliases.lookup (versionReadName ver []) = none
        rw [addNode_aliases]
        exact free
      · obtain ⟨c, i⟩ := a
        dsimp only
        split
        · exact keepsNames_addRead _ _ _ _ _ _
        · exact .refl s
    | binder x upper inside site =>
      show KeepsNames st (st.binderEdge x upper inside site)
      unfold State.binderEdge
      have read := keepsNames_valuesFor st [x, upper] (fun _ => none) (some [])
      dsimp only
      split
      · exact read.trans (keepsNames_addFact _ _ _ _ _ _)
      · exact read
    | _ => cases named

theorem keepsNames_acts (laws : StateLaws σ) : ∀ (acts : List (Act σ)) {st : State σ}, st.WellFormed = true →
    st.actsFormed acts = true → KeepsNames st (st.applyAll acts)
  | [], st, _, _ => .refl st
  | act :: rest, st, wf, formed => by
    simp only [State.actsFormed, Bool.and_eq_true] at formed
    exact (keepsNames_act laws wf formed.1).trans
      (keepsNames_acts laws rest ((transfersExtend σ (fun _ _ => false) laws).2.1 st act wf formed.1).2 formed.2)

/-! ## A loop's header -/

theorem keepsNames_headerBases (st : State σ) (h : HeaderInfo) : KeepsNames st (headerBases st h) := by
  unfold headerBases
  dsimp only
  refine KeepsNames.trans (keepsNames_foldl (fun s r => ?_) h.overlayRoots st)
    (keepsNames_foldl (fun s key => keepsNames_addNode _ _ _ _) h.indices _)
  split
  · split
    · exact (keepsNames_addNode _ _ _ _).trans (keepsNames_setRoot _ _ _)
    · exact .refl s
  · exact .refl s

theorem keepsNames_headerSummaries (st : State σ) (h : HeaderInfo) : KeepsNames st (headerSummaries st h) := by
  unfold headerSummaries
  dsimp only
  refine (keepsNames_headerBases st h).trans (keepsNames_foldl (fun s a => ?_) h.summaries _)
  obtain ⟨r, ts⟩ := a
  dsimp only
  split
  · exact (keepsNames_foldl (fun s key => keepsNames_addNode _ _ _ _) _ _).trans
      ((keepsNames_addValue _ _ _ _).trans ((keepsNames_addNode _ _ _ _).trans (keepsNames_setRoot _ _ _)))
  · exact .refl s

theorem keepsNames_headerValues (derives : State σ → Obligation → Bool) (st : State σ) (h : HeaderInfo) :
    KeepsNames st (headerValues σ derives st h) := by
  unfold headerValues
  dsimp only
  refine (keepsNames_headerSummaries st h).trans ?_
  split
  · next b _ =>
    have read := keepsNames_valuesFor (headerSummaries st h) [b.lower, b.upper] (fun _ => none) (some [])
    split
    · split
      · next ty _ =>
        have valued := read.trans (keepsNames_addValue _ b.value .own ty)
        have placed := (valued.trans (keepsNames_addNode _ b.ver (.ver (.value b.value)) ty)).trans
          (keepsNames_setRoot _ b.root b.ver)
        have named := fun names => placed.trans (keepsNames_names _ names)
        split
        · exact ((named _).trans (keepsNames_addFact _ _ _ _ _ _)).trans (keepsNames_addFact _ _ _ _ _ _)
        · exact (named _).trans (keepsNames_addFact _ _ _ _ _ _)
      · exact read
    · exact read
  · exact .refl _

theorem keepsNames_header (derives : State σ → Obligation → Bool) (st : State σ) (h : HeaderInfo) :
    KeepsNames st (header σ derives st h) := by
  unfold header
  dsimp only
  refine (keepsNames_headerValues derives st h).trans ?_
  split
  · refine (keepsNames_valuesFor _ _ (fun _ => none) _).trans (keepsNames_foldl (fun s a => ?_) _ _)
    obtain ⟨c, i⟩ := a
    exact keepsNames_addMapped _ _ _ _ _ _
  · exact .refl _

/-! ## A call's continuation -/

theorem keepsNames_writeThrough (st : State σ) (ref : String) (targets : List RefTarget) (place : SPath)
    (w : WriteKind) (ver : String) (region : State.ThroughSource) :
    KeepsNames st (st.writeThrough ref targets place w ver region) := by
  unfold State.writeThrough
  refine keepsNames_foldl (fun s a => ?_) _ _
  obtain ⟨t, i⟩ := a
  dsimp only
  split
  · split
    · exact (keepsNames_addNode _ _ _ _).trans ((keepsNames_addNode _ _ _ _).trans (keepsNames_setRoot _ _ _))
    · exact .refl s
  · exact .refl s

theorem keepsNames_callValued (st : State σ) (info : CallInfo σ) : KeepsNames st (callValued σ st info) := by
  have written : KeepsNames st (callWritten σ st info) := by
    unfold callWritten
    dsimp only
    refine keepsNames_foldl (fun s a => ?_) _ _
    obtain ⟨⟨r, row⟩, i⟩ := a
    exact keepsNames_writeThrough _ _ _ _ _ _ _
  unfold callValued
  split
  · dsimp only
    refine written.trans (keepsNames_foldl (fun s x => ?_) _ _)
    unfold storedStep
    split
    · split
      · exact (keepsNames_addNode _ _ _ _).trans (keepsNames_setRoot _ _ _)
      · exact .refl s
    · exact .refl s
  · exact written

theorem keepsNames_callReadMap (st : State σ) (info : CallInfo σ) : KeepsNames st (callReadMap σ st info).1 := by
  unfold callReadMap
  dsimp only
  refine (keepsNames_callValued st info).trans ((keepsNames_addValue _ info.result (callResult σ st info)
    info.resultTy).trans (keepsNames_folded (fun acc a => ?_) info.refs (_, _)))
  obtain ⟨s, m⟩ := acc
  obtain ⟨p, r⟩ := a
  dsimp only
  split
  · exact .refl s
  · split
    · exact keepsNames_mapSelections _ _ _ _ _ _ _ _
    · exact keepsNames_mapAlternatives _ _ _ _ _

theorem keepsNames_addPost (st : State σ) (bs : List ContractMeasures.Binding) (id : String) (s : Stated)
    (m : ReadMap) (route : Option (String × String)) : KeepsNames st (ContractMeasures.addPost st bs id s m route) := by
  unfold ContractMeasures.addPost
  split
  · exact keepsNames_addRead _ _ _ _ _ _
  · exact .refl st

theorem keepsNames_posts (st before batch : State σ) (info : CallInfo σ) (m : ReadMap) (bs : List ContractMeasures.Binding) :
    KeepsNames st (ContractMeasures.posts st before batch info m bs) := by
  unfold ContractMeasures.posts
  dsimp only
  refine KeepsNames.trans (keepsNames_foldl (fun s a => ?_) _ _) (keepsNames_foldl (fun s a => ?_) _ _)
  · obtain ⟨e, k⟩ := a
    dsimp only
    unfold ContractMeasures.addEnsured
    split
    · unfold State.publishFact State.addFact
      split <;> exact ⟨fun _ h => h, fun _ _ => rfl⟩
    · exact keepsNames_addPost _ _ _ _ _ _
  · obtain ⟨c, k⟩ := a
    exact keepsNames_addPost _ _ _ _ _ _

theorem keepsNames_prepare (st : State σ) (m : ReadMap) (versions : String → Option String) (uses : List ReadUse) :
    KeepsNames st (ContractMeasures.prepare st m versions uses).1 := by
  refine Extend.prepare_rel (R := KeepsNames) KeepsNames.refl KeepsNames.trans (fun s hint kind ty _ => ?_) st m versions uses
  unfold State.privateNode
  split
  · exact .refl s
  · exact keepsNames_addNode _ _ _ _

/-- The clauses keep what the names of the state they are read in stand for. -/
theorem keepsNames_clauses (st : State σ) (info : CallInfo σ) :
    KeepsNames (callReadMap σ st info).1 (callContinuation σ st info) :=
  (keepsNames_prepare (callReadMap σ st info).1 (callReadMap σ st info).2 st.rootVer
    (info.returnClauses.flatMap fun p => p.1.readUses)).trans (keepsNames_posts _ st (callReadMap σ st info).1 info (callReadMap σ st info).2 _)

theorem keepsNames_call (st : State σ) (info : CallInfo σ) : KeepsNames st (callContinuation σ st info) :=
  (keepsNames_callReadMap st info).trans (keepsNames_clauses st info)

/-! ## A join -/

theorem lookup_agreed {y z : String} : ∀ (l : List (String × String)), (y, z) ∈ l → (∀ p ∈ l, p.1 = y → p.2 = z) →
    l.lookup y = some z
  | [], mem, _ => absurd mem List.not_mem_nil
  | (k, u) :: l, mem, agree => by
    rw [List.lookup_cons]
    by_cases same : y = k
    · subst same
      simp only [beq_self_eq_true]
      exact congrArg some (agree (y, u) List.mem_cons_self rfl)
    · have ne : (y == k) = false := beq_eq_false_iff_ne.2 same
      rw [ne]
      refine lookup_agreed l ?_ fun p mem' => agree p (List.mem_cons_of_mem _ mem')
      rcases List.mem_cons.1 mem with eq | mem
      · injection eq with first _
        exact absurd first same
      · exact mem

theorem lookup_absent {y : String} : ∀ (l : List (String × String)), (∀ p ∈ l, p.1 ≠ y) → l.lookup y = none
  | [], _ => rfl
  | (k, u) :: l, off => by
    have ne : (y == k) = false := beq_eq_false_iff_ne.2 fun e => off (k, u) List.mem_cons_self e.symm
    rw [List.lookup_cons, ne]
    exact lookup_absent l fun p mem => off p (List.mem_cons_of_mem _ mem)

theorem keepsNames_joinVersions (j : String) (inputs : List (State σ)) (joined : List (String × String))
    (st : State σ) : KeepsNames st (joinVersions j inputs joined st) := by
  have made := JoinStages.joinVersions_made j inputs joined st
  exact keepsNames_same (fun n mem => made.nodes.subset mem) made.aliases

theorem keepsNames_joinPlaces (j : String) (fork : State σ) (remaining : List (Nat × State σ))
    (joined : List (String × String)) (st : State σ) :
    KeepsNames st (joinPlaces j fork remaining joined st).1 := by
  have binding : ∀ (acc : JoinPlaced σ) (r : String) (ty : σ.Ty),
      KeepsNames acc.1 (bindingPlace j fork remaining acc r ty).1 := by
    intro acc r ty
    unfold bindingPlace
    dsimp only
    split
    · split
      · exact keepsNames_readInto _ (unused_free _ _ _) _ _
      · exact .refl _
    · exact .refl _
  have length : ∀ (acc : JoinPlaced σ) (r : String),
      KeepsNames acc.1 (lengthPlace j fork remaining r acc).1 := by
    intro acc r
    unfold lengthPlace
    dsimp only
    split
    · split
      · exact (keepsNames_readInto _ (unused_free _ _ _) _ _).trans (keepsNames_addValue _ _ _ _)
      · exact .refl _
    · exact .refl _
  have measure : ∀ (r : String) (acc : JoinPlaced σ) (pm : SPath × String),
      KeepsNames acc.1 (measurePlace j fork remaining r acc pm).1 := by
    intro r acc pm
    unfold measurePlace
    dsimp only
    split
    · exact (keepsNames_readInto _ (unused_free _ _ _) _ _).trans (keepsNames_measureRead _ _ _ _ false)
    · exact .refl _
  unfold joinPlaces
  refine keepsNames_folded (fun acc rv => ?_) joined (st, _, _)
  unfold joinPlace
  split
  · next ty _ =>
    exact (binding acc rv.1 ty).trans ((length _ rv.1).trans (keepsNames_folded (measure rv.1) _ _))
  · exact .refl _

theorem keepsNames_verParts (fork : State σ) (remaining : List (Nat × State σ)) (st : State σ) (ver : JoinedVer σ) :
    KeepsNames st (verParts σ fork remaining st ver) := by
  unfold verParts
  split
  · exact .refl st
  · refine KeepsNames.trans (keepsNames_folded (fun acc k => ?_) _ (st, []))
      (keepsNames_foldl (fun s b => keepsNames_addRead _ _ _ _ _ _) _ _)
    unfold placePart
    dsimp only
    repeat' split
    all_goals first
      | exact .refl _
      | exact keepsNames_addNode _ _ _ _

/-- What a join takes from its inputs has the names of each input it is made
from, two inputs giving one name to no different values. -/
theorem keepsNames_joinBase (laws : StateLaws σ) {j : String} {fork : State σ} {inputs : List (State σ)}
    (formed : joinFormed j fork inputs = true) (wf : ∀ s ∈ inputs, s.WellFormed = true) {i k : Nat}
    {s first : State σ} (live : (i, s) ∈ liveInputs σ inputs) (from_ : (k, first) ∈ liveInputs σ inputs) :
    KeepsNames s (joinBase j fork inputs (joinRemaining σ inputs) (liveInputs σ inputs) first) := by
  have member : ∀ {n : Nat} {t : State σ}, (n, t) ∈ liveInputs σ inputs → t ∈ inputs := fun mem =>
    List.mem_of_getElem? (JoinStages.mem_liveInputs mem)
  have wf' : ∀ t ∈ inputs, Extend.WF t := fun t mem => Extend.wellFormed_iff.1 (wf t mem)
  have grown := Extend.base_extends (Bounds.formed_of laws formed) (Extend.inputs_of laws formed wf') wf'
    from_ (member live) live
  refine ⟨fun _ node => has_of_sub grown.1 node, fun y known => ?_⟩
  have agree : ∀ t ∈ inputs, ∀ p ∈ t.aliases, s.has p.1 = false ∧ ∀ z, s.aliases.lookup p.1 = some z → z = p.2 := by
    intro t mem p other
    simp only [joinFormed, Bool.and_eq_true, List.all_eq_true] at formed
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, _⟩, pairs⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := formed
    have here := (pairs t mem s (member live)).1.1.2 p other
    refine ⟨by simpa using here.1, fun z found => ?_⟩
    have same := here.2
    rw [found] at same
    simpa using same
  have shared : ∀ p, p ∈ (joinBase j fork inputs (joinRemaining σ inputs) (liveInputs σ inputs) first).aliases ↔
      ∃ q ∈ liveInputs σ inputs, p ∈ q.2.aliases := by
    intro p
    show p ∈ ((liveInputs σ inputs).flatMap fun (_, st) => st.aliases).eraseDups ↔ _
    rw [List.mem_eraseDups, List.mem_flatMap]
  cases found : s.aliases.lookup y with
  | some z =>
    refine lookup_agreed _ ((shared (y, z)).2 ⟨(i, s), live, mem_of_lookup _ found⟩) fun p mem same => ?_
    obtain ⟨⟨n, t⟩, here, other⟩ := (shared p).1 mem
    subst same
    exact ((agree t (member here) p other).2 z found).symm
  | none =>
    have node : s.has y = true := by
      rcases known with node | other
      · exact node
      · rw [found] at other
        cases other
    refine lookup_absent _ fun p mem same => ?_
    obtain ⟨⟨n, t⟩, here, other⟩ := (shared p).1 mem
    have off := (agree t (member here) p other).1
    rw [same, node] at off
    cases off

/-- A name an input that a join is made from reads stands for the same value
after the join. -/
theorem keepsNames_live (laws : StateLaws σ) {j : String} {fork : State σ} {inputs : List (State σ)}
    (formed : joinFormed j fork inputs = true) (wf : ∀ s ∈ inputs, s.WellFormed = true) {i : Nat} {s : State σ}
    (live : (i, s) ∈ liveInputs σ inputs) : KeepsNames s (join σ j fork inputs) := by
  have input := JoinStages.mem_liveInputs live
  obtain ⟨k, first, from_, stages⟩ := JoinStages.join_stages (j := j) (fork := fork) (inputs := inputs)
    fun none_ => by rw [none_] at input; cases input
  have placed : KeepsNames s (JoinStages.placesOf j fork inputs first).1 :=
    (keepsNames_joinBase laws formed wf live from_).trans
      ((keepsNames_joinVersions j inputs _ _).trans (keepsNames_joinPlaces j fork _ _ _))
  have whole : KeepsNames s (joinWhole σ j fork inputs) := by
    rw [stages]
    split
    · exact placed
    · exact placed.trans (keepsNames_same (fun n mem => by rw [JoinStages.joinBounds_nodes]; exact mem)
        (StateProof.Bounds.joinBounds_aliases _ _ _ _ _ _))
  exact whole.trans (keepsNames_foldl (keepsNames_verParts fork (joinRemaining σ inputs)) _ _)

/-- So does one an input reads that the basis does not leave out. -/
theorem keepsNames_join (laws : StateLaws σ) {j : String} {fork : State σ} {inputs : List (State σ)}
    (formed : joinFormed j fork inputs = true) (wf : ∀ s ∈ inputs, s.WellFormed = true) {i : Nat} {s : State σ}
    (input : inputs[i]? = some s) (possible : basisContradictory σ s = false) :
    KeepsNames s (join σ j fork inputs) :=
  keepsNames_live laws formed wf (Extend.mem_live input (.inl possible))

end FormsProof

end Kernel
