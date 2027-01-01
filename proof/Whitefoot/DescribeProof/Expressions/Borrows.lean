module

public import Whitefoot.ConcurrencyProof.MemberPlaceFrame
public import Whitefoot.DescribeProof.Expressions.BindingKeys
public import Whitefoot.DescribeProof.Expressions.AtomShapes
public import Whitefoot.DescribeProof.Expressions.LaterUses
public import Whitefoot.DescribeProof.Expressions.WholeEdge
public import Whitefoot.DescribeProof.Expressions.SelectedEntries
public import Whitefoot.DescribeProof.Expressions.PlaceWalks

/-!
# The atoms that borrow, and the step for every atom (part L8, #2182)

A borrow of a run of elements is the run (`PlacesTo.runs`). A borrow of a place
finds the place and forms a reference to it (`borrow_taken`): the acts find it
too, where the store has one there and a whole root holds an owned value, and one more act forms the reference below
its root or through the reference it is reached by. What that act takes of the
state beside the place is `ReferencesForm`.

A borrow of the length of selected entries finds no such place: its row walks the
holder of the selection and reads it, and the act forms the reference through
what the read names (`length_taken`). What that takes is `EntriesForm`, of the
state after the read, before the reference is formed.

A borrow of the entries of a map that a key set selects finds two places. A
reference is formed to each (`formation_taken`, which a borrow of one place uses too),
the row reads the set once, and the acts read its length and select
(`selection_taken`). What that takes is `SelectionForm`.

With the literal and the `move` (`AtomForms.lean`) that is every atom but one
that reads a place (`atoms_taken`), and with the step for places the induction
(`operands_taken`).
-/

@[expose] public section


namespace Kernel
namespace DescribeProof

open FormsProof RootTypes

section Forming

variable {σ : StateSetting} {st : State σ} {at_ : PlaceAt} {name : String} {ty : σ.Ty} {act : Act σ}

/-- A reference that an act forms has the type of one. -/
theorem forming_refers (forming : at_.forming name ty = some act) (formed : act.formedIn st = true) :
    ∃ rty, σ.referent ty = some rty := by
  cases root : at_.root with
  | some r =>
    simp only [PlaceAt.forming, PlaceAt.formationRoot, root, Option.some.injEq] at forming
    subst forming
    simp only [Act.formedIn, Bool.and_eq_true] at formed
    obtain ⟨⟨_, leads⟩, _⟩ := formed
    unfold State.referencePath at leads
    rw [Bool.and_eq_true, Option.any_eq_true] at leads
    obtain ⟨_, _, _, same⟩ := leads
    obtain ⟨rty, refers, _⟩ := (Option.any_eq_true _ _).1 same
    exact ⟨rty, refers⟩
  | none =>
    cases through : at_.through with
    | none => simp [PlaceAt.forming, PlaceAt.formationRoot, root, through] at forming
    | some ref =>
      simp only [PlaceAt.forming, PlaceAt.formationRoot, root, through, Option.map_some, Option.some.injEq] at forming
      subst forming
      simp only [Act.formedIn, Bool.and_eq_true, List.all_eq_true] at formed
      obtain ⟨⟨⟨⟨_, _⟩, some_⟩, _⟩, parts⟩ := formed
      obtain ⟨t, mem⟩ : ∃ t, t ∈ st.targetsOf st.nodes.length ref := by
        cases h : st.targetsOf st.nodes.length ref with
        | nil => simp [h] at some_
        | cons t _ => exact ⟨t, List.mem_cons_self⟩
      obtain ⟨_, _, fits⟩ := (Option.any_eq_true _ _).1 (parts t mem).2
      unfold State.placeFormed at fits
      split at fits
      · unfold State.referencePath at fits
        rw [Bool.and_eq_true, Option.any_eq_true] at fits
        obtain ⟨_, _, _, same⟩ := fits
        obtain ⟨rty, refers, _⟩ := (Option.any_eq_true _ _).1 same
        exact ⟨rty, refers⟩
      · rw [Bool.and_eq_true, Option.any_eq_true] at fits
        obtain ⟨_, _, _, same⟩ := fits
        obtain ⟨rty, refers, _⟩ := (Option.any_eq_true _ _).1 same
        exact ⟨rty, refers⟩
      · cases fits

/-- The act goes to the place. -/
theorem forming_goes (forming : at_.forming name ty = some act) :
    ∃ p, act.place? = some p ∧ p ∈ at_.paths := by
  cases root : at_.root with
  | some r =>
    simp only [PlaceAt.forming, PlaceAt.formationRoot, root, Option.some.injEq] at forming
    subst forming
    exact ⟨⟨.root r, at_.path⟩, rfl, by simp [PlaceAt.paths, root]⟩
  | none =>
    cases through : at_.through with
    | none => simp [PlaceAt.forming, PlaceAt.formationRoot, root, through] at forming
    | some ref =>
      simp only [PlaceAt.forming, PlaceAt.formationRoot, root, through, Option.map_some, Option.some.injEq] at forming
      subst forming
      exact ⟨⟨.through ref, at_.path⟩, rfl, by simp [PlaceAt.paths, through]⟩

/-- A place that the next act forms a reference to is in use. -/
theorem forming_inUse (forming : at_.forming name ty = some act) (formed : act.formedIn st = true)
    {later : List (Act σ)} : at_.InUse st (act :: later) := by
  obtain ⟨p, goes, mem⟩ := forming_goes forming
  refine ⟨fun _ r root => ?_, .inr ⟨act, rfl, p, mem, [], by rw [goes, List.append_nil]⟩,
    fun root ref through => ?_⟩
  · simp only [PlaceAt.forming, PlaceAt.formationRoot, root, Option.some.injEq] at forming
    subst forming
    simp only [Act.formedIn, Bool.and_eq_true] at formed
    obtain ⟨⟨_, leads⟩, _⟩ := formed
    unfold State.referencePath at leads
    rw [Bool.and_eq_true, Option.any_eq_true] at leads
    obtain ⟨_, _, type, _⟩ := leads
    cases now : st.rootVer r with
    | some _ => rfl
    | none => simp [State.versionType, now] at type
  · simp only [PlaceAt.forming, PlaceAt.formationRoot, root, through, Option.map_some, Option.some.injEq] at forming
    subst forming
    simp only [Act.formedIn, Bool.and_eq_true] at formed
    exact formed.1.2

/-- It gives no root a version. -/
theorem forming_roots (forming : at_.forming name ty = some act) : (st.perform act).roots = st.roots := by
  cases root : at_.root with
  | some r =>
    simp only [PlaceAt.forming, PlaceAt.formationRoot, root, Option.some.injEq] at forming
    subst forming
    show (st.formRef name r at_.path ty none).roots = _
    unfold State.formRef
    split
    · exact StateProof.addValue_roots _ _ _ _
    · rfl
  | none =>
    cases through : at_.through with
    | none => simp [PlaceAt.forming, PlaceAt.formationRoot, root, through] at forming
    | some ref =>
      simp only [PlaceAt.forming, PlaceAt.formationRoot, root, through, Option.map_some, Option.some.injEq] at forming
      subst forming
      exact StateProof.addValue_roots _ _ _ _

/-- A reference has each type that is one of references. -/
theorem reference_typed (laws : StateLaws σ) {rty : σ.Ty} (refers : σ.referent ty = some rty) (p : Place)
    (keys : List Place) : typedHeld σ (.ref p keys) ty = true := by
  have inRange : inTypeRange σ (.ref p keys) ty = true := by
    unfold inTypeRange
    rw [(laws.referent_plain ty rty refers).1, (laws.referent_plain ty rty refers).2]
  unfold typedHeld
  rw [inRange, Bool.true_and]
  show (σ.referent ty).isSome = true
  rw [refers]
  rfl

open StateProof StateProof.Extend in
/-- Quiet acts give no root a version. -/
theorem quiet_roots (laws : StateLaws σ) : ∀ {acts : List (Act σ)} {st : State σ}, st.WellFormed = true →
    st.actsFormed acts = true → (∀ act ∈ acts, act.quiet = true) → (st.applyAll acts).roots = st.roots
  | [], _, _, _, _ => rfl
  | act :: acts, st, wf, formed, quiet => by
    simp only [State.actsFormed, Bool.and_eq_true] at formed
    have here := perform_quiet laws (wellFormed_iff.1 wf) act formed.1 (quiet act List.mem_cons_self)
    exact (quiet_roots laws (st := st.perform act) (wellFormed_iff.2 here.2) formed.2
      fun a mem => quiet a (List.mem_cons_of_mem _ mem)).trans here.1.roots

/-- A run has each type that is one of references. -/
theorem range_refers (laws : StateLaws σ) {rty : σ.Ty} (refers : σ.referent ty = some rty) (r : RunBase)
    (es keys : List Place) : typedHeld σ (.range r es keys) ty = true := by
  have inRange : inTypeRange σ (.range r es keys) ty = true := by
    unfold inTypeRange
    rw [(laws.referent_plain ty rty refers).1, (laws.referent_plain ty rty refers).2]
  unfold typedHeld
  rw [inRange, Bool.true_and]
  show (σ.referent ty).isSome = true
  rw [refers]
  rfl

open StateProof StateProof.Growing StateProof.ValueActs in
/-- A read gives no root a version. -/
theorem read_roots (laws : StateLaws σ) (wf : st.WellFormed = true) {r : String}
    (formed : (Act.read name r [] : Act σ).formedIn st = true) :
    (st.perform (.read name r [])).roots = st.roots := by
  simp only [Act.formedIn, Bool.and_eq_true] at formed
  obtain ⟨new, alias_, made, _⟩ := fresh_parts formed.1.1
  exact (readPlace_named laws (readable_of_wf wf) new (Option.isNone_iff_eq_none.mp alias_)
    (ne_entry_of_made made) r []).spec.kept.roots

end Forming

/-! ## What a reference is formed of -/

/-- The facts about the root and the selected target that are independent of
the binding read. For a formal root, #2199 supplies validity before the walk
and at formation, #2191 supplies the path agreement and #2193 the capture.
For an indirect target the place step needs its projection and the parent
of a selected element. Either way the version of a parameter's referent has the
store's tags above the place (`tagsAlike`). -/
structure FormationFacts {σ : StateSetting} (start : State σ) (b : ArrivalAt σ)
    (st : State σ) (a : ArrivalAt σ) (v : SValuation) (q : PlaceAt) (keys : List Place) : Prop where
  counted : PathCounted σ st v q.path
  root : ∀ r, q.root = some r → formalValid start b r = true ∧ formalValid st a r = true ∧
    leadsAlike σ st v a r q.path = true ∧
    (q.path = [] → st.projectionOf r = none → ∃ V, (st.rootVer r).bind (contentValue (evalAll σ v st)) = some V) ∧
    (∀ ref, st.projectionOf r = some ref →
      ((contentIn (evalAll σ v st) ref).map Held.selectors).getD [] = rootKeys st a r) ∧
    tagsAlike σ st v a r ((placeUnder σ st v r q.path).map (.ref · [])) = true
  through : q.root = none → ∀ ref, q.through = some ref →
    ∀ t ∈ st.targetsOf st.nodes.length ref, t.selected v (evalAll σ v st) = true →
      (t.capture.isRun = false → t.capture.isSaved = false → t.projection = st.projectionOf t.root) ∧
      (t.path ++ q.path = [] → st.projectionOf t.root = none →
        ∃ V, (st.rootVer t.root).bind (contentValue (evalAll σ v st)) = some V) ∧
      (∀ own : Option Held, (own.map Held.selectors).getD [] = keys →
        partKeys st (evalAll σ v st) (st.canon ref) own t = keys) ∧
      ∀ p, throughPlace σ st v a.store ref t q.path = some p → tagsAlike σ st v a t.root (some (.ref p [])) = true

/-- What remains to be supplied for formation after the acts that find a
place. At each cut the standing row and edge give an `InRow` by
`EdgePremises.inRow` for #2199. The equality between the root's keys and the keys of the binding
read on the way is proved separately by `BindingKeys.at_formation`. -/
def ReferencesFormAt {R : Reader} {src : SourceProgram} {f : Frame SourcePt} {Q : Type} {E : Prop}
    (K : Walking (R.setting src) Q f.readAct E) (fn : SourceFn) (rd : ActReads (R.setting src)) (q : SPos)
    (written : Tree → Tree) : Prop :=
  ∀ p, p.prod = "place" → Walked fn q written p →
  ∀ fuel name acts at_, placeActs rd name fuel p = some (acts, at_) →
  ∀ ty act later, at_.forming name ty = some act →
  ∀ st b held, K.Edge (acts ++ act :: later) st b held → NamesPlaced rd.names f.readAct st b held →
  ∀ c out, ActsTaken (R.setting src) st acts b c held out →
  ∀ acc events first next, K.Stands first acc st b → K.Stands next (acc ++ events) (st.applyAll acts) c →
  ∀ v, out v → CoversUnder (R.setting src) (st.applyAll acts) c v →
  ∀ place keys, c.store.borrowedThere place = true → at_.Is (st.applyAll acts) c v place →
    at_.Keys (st.applyAll acts) v keys → FormationFacts st b (st.applyAll acts) c v at_ keys

/-- `ReferencesFormAt` of every walk of a described execution. -/
def ReferencesForm : Prop :=
  ∀ (R : Reader) (src : SourceProgram) (env : Env) (start : EntryStart) (received : start.Formed)
    (m : Machine SourcePt) (prior : List (Machine SourcePt)) (s : StrandId) (f : Frame SourcePt)
    (Q : Type) (E : Prop) (K : Walking (R.setting src) Q f.readAct E)
    (fn : SourceFn) (rd : ActReads (R.setting src)) (q : SPos) (written : Tree → Tree),
    OperandPremises env start received m prior s f K fn rd q written →
    ReferencesFormAt K fn rd q written

/-- What remains to be supplied for a reference to the length of selected entries:
of the state after the read of the selection's holder, whose value the walk and the
state agree on, that the reference is valid and resolves, that the map has its table,
and that the one target the reference selects is a run whose number its root's
version gives (`EntriesFacts`). The word is there, as for `ReferencesForm`. Nothing
is said of the act that forms the reference, or of what it makes. #2259 proves it. -/
def EntriesFormAt {R : Reader} {src : SourceProgram} {f : Frame SourcePt} {Q : Type} {E : Prop}
    (K : Walking (R.setting src) Q f.readAct E) (rd : ActReads (R.setting src)) : Prop :=
  ∀ x r, List.lookup x rd.names = some r →
  ∀ name ref step ty later st b held,
    K.Edge (.read ref r [] :: .refPart name ref [step] ty :: later) st b held →
    NamesPlaced rd.names f.readAct st b held →
  ∀ out, ActsTaken (R.setting src) st [.read ref r []] b b held out →
  ∀ acc events first next, K.Stands first acc st b →
    K.Stands next (acc ++ events) (st.perform (.read ref r [])) b →
  ∀ v, out v → CoversUnder (R.setting src) (st.perform (.read ref r [])) b v →
  ∀ map es ks,
    contentIn (evalAll (R.setting src) v (st.perform (.read ref r [])))
      ((st.perform (.read ref r [])).canon ref) = some (.range ⟨map, none⟩ es ks) →
    b.store.placeExists (map.below [Layout.lengths, es.length]) = true →
    EntriesFacts (st.perform (.read ref r [])) b v ref map es ks

/-- `EntriesFormAt` of every walk of a described execution. -/
def EntriesForm : Prop :=
  ∀ (R : Reader) (src : SourceProgram) (env : Env) (start : EntryStart) (received : start.Formed)
    (m : Machine SourcePt) (prior : List (Machine SourcePt)) (s : StrandId) (f : Frame SourcePt)
    (Q : Type) (E : Prop) (K : Walking (R.setting src) Q f.readAct E)
    (fn : SourceFn) (rd : ActReads (R.setting src)) (q : SPos) (written : Tree → Tree),
    OperandPremises env start received m prior s f K fn rd q written →
    EntriesFormAt K rd

/-- What remains to be supplied for a borrow of the entries that a key set selects,
beside `ReferencesForm`, which gives the two references.

- A reference can be formed of the map's place where the walk finds it
  (`Store.borrowedThere`). The entries of an empty selection need no value there, so
  the row does not read it, and what the ownership judgment says of a formed place is
  said at the end of the row.
- In the state in which both references are formed and before the set is read again:
  `SelectionFacts`, where the store holds a key set at the set's place.

Nothing is said of the acts that select, or of what they make. -/
def SelectionFormAt {R : Reader} {src : SourceProgram} {f : Frame SourcePt} {Q : Type} {E : Prop}
    (K : Walking (R.setting src) Q f.readAct E) (fn : SourceFn) (rd : ActReads (R.setting src)) (q : SPos)
    (written : Tree → Tree) : Prop :=
  ∀ o p map set, runBorrow? p = none → entriesBorrow? rd.key p = some (map, set) →
    (q, written (placeExpr p)) ∈ typedExprs fn →
  ∀ fuel name acts x, atomActs rd name fuel (.node "atom" [.node "borrow_expr" [o, p]]) = some (acts, x) →
  ∀ later st b held, K.Edge (acts ++ later) st b held → NamesPlaced rd.names f.readAct st b held →
  ∀ steps acc k, K.Stands (withAtom (R.params src) (R.source src) f.readAct rd.names (steps + 1)
      (.node "atom" [.node "borrow_expr" [o, p]]) k) acc st b →
    (∀ t evs y, K.Ends b.store (withPlace (R.params src) (R.source src) f.readAct rd.names steps map)
      (.gives t evs y) →
      t.borrowedThere y.place = true) ∧
    ∀ ty pre, acts = pre ++ selectionActs name (name ++ " map") (name ++ " set") ty →
      ∀ c out, ActsTaken (R.setting src) st pre b c held out →
      ∀ events next, K.Stands next (acc ++ events) (st.applyAll pre) c →
      ∀ v, out v → CoversUnder (R.setting src) (st.applyAll pre) c v →
      ∀ place ms selecting ss u keys,
        contentIn (evalAll (R.setting src) v (st.applyAll pre)) ((st.applyAll pre).canon (name ++ " map")) =
          some (.ref place ms) →
        contentIn (evalAll (R.setting src) v (st.applyAll pre)) ((st.applyAll pre).canon (name ++ " set")) =
          some (.ref selecting ss) →
        c.store.get? selecting = some (.owned u) → Prelude.KeySet.ofOwned u = some keys →
        SelectionFacts (st.applyAll pre) c v (name ++ " map") (name ++ " set") ty place selecting u keys

/-- `SelectionFormAt` of every walk of a described execution. -/
def SelectionForm : Prop :=
  ∀ (R : Reader) (src : SourceProgram) (env : Env) (start : EntryStart) (received : start.Formed)
    (m : Machine SourcePt) (prior : List (Machine SourcePt)) (s : StrandId) (f : Frame SourcePt)
    (Q : Type) (E : Prop) (K : Walking (R.setting src) Q f.readAct E)
    (fn : SourceFn) (rd : ActReads (R.setting src)) (q : SPos) (written : Tree → Tree),
    OperandPremises env start received m prior s f K fn rd q written →
    SelectionFormAt K fn rd q written

/-! ## The walks and the acts of a borrow -/

section Shapes

variable {σ : StateSetting} {Q : Type} {act : ActId} {prm : RowParams} {source : Source}
  {names : List (String × String)} {fuel : Nat} {n o p : Tree}

theorem withAtom_run (kids : n.kids = [.node "borrow_expr" [o, p]]) {run : RunBorrow} (is : runBorrow? p = some run)
    (k : Held → Row Q) :
    withAtom prm source act names (fuel + 1) n k = withRunOf prm source act names fuel run k := by
  rw [withAtom, kids]
  split
  · grind
  · grind
  · rename_i same
    simp only [List.cons.injEq, Tree.node.injEq, and_true, true_and] at same
    obtain ⟨_, rfl⟩ := same
    rw [is]
  · grind
  · grind

/-- A borrow of a place, which is not the length of selected entries. -/
theorem withAtom_borrow (kids : n.kids = [.node "borrow_expr" [o, p]]) (none_ : runBorrow? p = none)
    (one : entriesBorrow? (prm.key source) p = none)
    (single : descriptorBorrow? (prm.storage source) p = none)
    (measure : ∀ b, measured? prm source p ≠ some (b, .entries)) (k : Held → Row Q) :
    withAtom prm source act names (fuel + 1) n k =
      withPlace prm source act names fuel p fun q => k q.borrowed := by
  rw [withAtom, kids]
  split
  · grind
  · grind
  · rename_i same
    simp only [List.cons.injEq, Tree.node.injEq, and_true, true_and] at same
    obtain ⟨_, rfl⟩ := same
    rw [none_]
    dsimp only
    rw [one]
    dsimp only
    split
    · rename_i b is
      exact absurd is (measure b)
    · rw [single]
  · grind
  · grind

theorem withAtom_descriptor (kids : n.kids = [.node "borrow_expr" [o, p]]) (none_ : runBorrow? p = none)
    (one : entriesBorrow? (prm.key source) p = none)
    {d : DescriptorBorrow} (desc : descriptorBorrow? (prm.storage source) p = some d)
    (measure : ∀ b, measured? prm source p ≠ some (b, .entries)) (k : Held → Row Q) :
    withAtom prm source act names (fuel + 1) n k =
      descriptorRow prm source act names fuel d k := by
  rw [withAtom, kids]
  split
  · grind
  · grind
  · rename_i same
    simp only [List.cons.injEq, Tree.node.injEq, and_true, true_and] at same
    obtain ⟨_, rfl⟩ := same
    rw [none_]
    dsimp only
    rw [one]
    dsimp only
    split
    · rename_i b is
      exact absurd is (measure b)
    · rw [desc]
      unfold descriptorRow descriptorInputs
      apply congrArg (withPlace prm source act names fuel d.base)
      funext q
      cases e : d.index <;> simp only [withDescriptor,descriptorSlots] <;> rfl
  · grind
  · grind

/-- A place whose last step names a measure ends in a field step. -/
theorem measured_last {b : Tree} {how : MeasureRead} (h : measured? prm source p = some (b, how)) :
    ∃ l s u f, p.kids = l ++ [s] ∧ s.kids = [.leaf u, .leaf f] ∧ b = .node p.prod l := by
  unfold measured? at h
  obtain ⟨⟨base, s⟩, last, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨_, _, eq⟩ := Option.map_eq_some_iff.1 h
  cases eq
  unfold namedLast? at last
  split at last
  · next l hl =>
    split at last
    · next u v hk =>
      cases last
      obtain ⟨ks, e⟩ := List.getLast?_eq_some_iff.1 hl
      exact ⟨ks, _, u, v, e, hk, by rw [e, List.dropLast_concat]⟩
    · cases last
  · cases last

/-- A place that ends in a measure ends in no subscript, so no borrow of it selects
entries by a key set. -/
theorem measured_unselected {key : Tree → Option KeyOffset} {b : Tree} {how : MeasureRead}
    (h : measured? prm source p = some (b, how)) : entriesBorrow? key p = none := by
  cases found : entriesBorrow? key p with
  | none => rfl
  | some r =>
    obtain ⟨l, s, _, _, last, pair, _⟩ := measured_last h
    obtain ⟨s', _, _, _, last', three, _⟩ := entriesBorrow?_last found
    have same : s = s' := by
      rw [last, List.getLast?_append, List.getLast?_singleton, Option.some_or, Option.some.injEq] at last'
      exact last'
    subst same
    cases pair.symm.trans three

/-- Borrowing the declared length walks the holder and reads its capture.
There is no read of an entry, even for a nonempty selection. -/
theorem withAtom_entries (kids : n.kids = [.node "borrow_expr" [o, p]]) (none_ : runBorrow? p = none)
    {base holder : Tree} (measure : measured? prm source p = some (base, .entries))
    (held : referentHolder? base = some holder) (k : Held → Row Q) :
    withAtom prm source act names (fuel + 1) n k =
      withPlace prm source act names fuel holder fun q =>
        .read q.place (withEntriesLength fun word keys => k (.ref word keys)) := by
  rw [withAtom, kids]
  split
  · grind
  · grind
  · rename_i same
    simp only [List.cons.injEq, Tree.node.injEq, and_true, true_and] at same
    obtain ⟨_, rfl⟩ := same
    rw [none_]
    simp only [measured_unselected (key := prm.key source) measure, measure, held]
  · grind
  · grind

variable {rd : ActReads σ} {name x : String} {acts : List (Act σ)}

theorem atomActs_run {run : RunBorrow} (is : runBorrow? p = some run)
    (gives : atomActs rd name (fuel + 1) (.node "atom" [.node "borrow_expr" [o, p]]) = some (acts, x)) :
    x = name ∧ ∃ made,
      runActs rd name fuel run (atomExpr (.node "atom" [.node "borrow_expr" [o, p]])) = some (acts, made) := by
  have h : (match runBorrow? p with
      | some run => (runActs rd name fuel run (atomExpr (.node "atom" [.node "borrow_expr" [o, p]]))).map
          fun (as, _) => (as, name)
      | none =>
        match entriesBorrow? rd.key p with
        | some (m, set) => do
          let (as, p') ← placeActs rd (name ++ " map") fuel m
          let (bs, q) ← placeActs rd (name ++ " set") fuel set
          return (← selectingActs rd name m set (atomExpr (.node "atom" [.node "borrow_expr" [o, p]])) as p' bs q, name)
        | none => do
          let (as, q) ← placeActs rd name fuel p
          let ty ← rd.exprTy (atomExpr (.node "atom" [.node "borrow_expr" [o, p]]))
          match rd.descriptorFor p with
          | some d =>
            let (root, path) ← q.storageRoot
            let (base, i) ← d.selector.target path
            return (as ++ descriptorActs name root base ty d.selector i, name)
          | none =>
            let form ← q.forming name ty (rd.measure p)
            return (as ++ [form], name)) = some (acts, x) := by
    unfold atomActs at gives
    exact gives
  rw [is] at h
  obtain ⟨⟨as, made⟩, found, e⟩ := Option.map_eq_some_iff.1 h
  cases e
  exact ⟨rfl, made, found⟩

theorem atomActs_borrow (none_ : runBorrow? p = none) (one : entriesBorrow? rd.key p = none)
    (single : rd.descriptorFor p = none)
    (gives : atomActs rd name (fuel + 1) (.node "atom" [.node "borrow_expr" [o, p]]) = some (acts, x)) :
    x = name ∧ ∃ as at_ ty form, placeActs rd name fuel p = some (as, at_) ∧
      rd.exprTy (atomExpr (.node "atom" [.node "borrow_expr" [o, p]])) = some ty ∧
        at_.forming name ty (rd.measure p) = some form ∧
        acts = as ++ [form] := by
  have h : (match runBorrow? p with
      | some run => (runActs rd name fuel run (atomExpr (.node "atom" [.node "borrow_expr" [o, p]]))).map
          fun (as, _) => (as, name)
      | none =>
        match entriesBorrow? rd.key p with
        | some (m, set) => do
          let (as, p') ← placeActs rd (name ++ " map") fuel m
          let (bs, q) ← placeActs rd (name ++ " set") fuel set
          return (← selectingActs rd name m set (atomExpr (.node "atom" [.node "borrow_expr" [o, p]])) as p' bs q, name)
        | none => do
          let (as, q) ← placeActs rd name fuel p
          let ty ← rd.exprTy (atomExpr (.node "atom" [.node "borrow_expr" [o, p]]))
          match rd.descriptorFor p with
          | some d =>
            let (root, path) ← q.storageRoot
            let (base, i) ← d.selector.target path
            return (as ++ descriptorActs name root base ty d.selector i, name)
          | none =>
            let form ← q.forming name ty (rd.measure p)
            return (as ++ [form], name)) = some (acts, x) := by
    unfold atomActs at gives
    exact gives
  rw [none_] at h
  dsimp only at h
  rw [one] at h
  obtain ⟨⟨as, at_⟩, found, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨ty, given, h⟩ := Option.bind_eq_some_iff.1 h
  dsimp only at h
  rw [single] at h
  obtain ⟨form, made, h⟩ := Option.bind_eq_some_iff.1 h
  cases h
  exact ⟨rfl, as, at_, ty, form, found, given, made, rfl⟩

theorem atomActs_descriptor (none_ : runBorrow? p = none) (one : entriesBorrow? rd.key p = none)
    {d} (desc : rd.descriptorFor p = some d)
    (gives : atomActs rd name (fuel + 1) (.node "atom" [.node "borrow_expr" [o, p]]) = some (acts, x)) :
    x = name ∧ ∃ as at_ ty root path base i, placeActs rd name fuel p = some (as, at_) ∧
      rd.exprTy (atomExpr (.node "atom" [.node "borrow_expr" [o, p]])) = some ty ∧
        at_.storageRoot = some (root,path) ∧ d.selector.target path = some (base,i) ∧
        acts = as ++ descriptorActs name root base ty d.selector i := by
  have h : (match runBorrow? p with
      | some run => (runActs rd name fuel run (atomExpr (.node "atom" [.node "borrow_expr" [o, p]]))).map
          fun (as, _) => (as, name)
      | none =>
        match entriesBorrow? rd.key p with
        | some (m, set) => do
          let (as, p') ← placeActs rd (name ++ " map") fuel m
          let (bs, q) ← placeActs rd (name ++ " set") fuel set
          return (← selectingActs rd name m set (atomExpr (.node "atom" [.node "borrow_expr" [o, p]])) as p' bs q, name)
        | none => do
          let (as, q) ← placeActs rd name fuel p
          let ty ← rd.exprTy (atomExpr (.node "atom" [.node "borrow_expr" [o, p]]))
          match rd.descriptorFor p with
          | some d =>
            let (root, path) ← q.storageRoot
            let (base, i) ← d.selector.target path
            return (as ++ descriptorActs name root base ty d.selector i, name)
          | none =>
            let form ← q.forming name ty (rd.measure p)
            return (as ++ [form], name)) = some (acts, x) := by
    unfold atomActs at gives
    exact gives
  rw [none_] at h
  dsimp only at h
  rw [one] at h
  obtain ⟨⟨as, at_⟩, found, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨ty, given, h⟩ := Option.bind_eq_some_iff.1 h
  dsimp only at h
  rw [desc] at h
  obtain ⟨⟨root,path⟩,rooted,h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨base,i⟩,selected,h⟩ := Option.bind_eq_some_iff.1 h
  cases h
  exact ⟨rfl,as,at_,ty,root,path,base,i,found,given,rooted,selected,rfl⟩

/-- The acts of a borrow of the entries of a map that a key set selects: those of the
map's place and of the set's, a reference to each, the number of keys the set holds, and
the selection (`selectingActs`). -/
theorem atomActs_selection (none_ : runBorrow? p = none) {map set : Tree}
    (chosen : entriesBorrow? rd.key p = some (map, set))
    (gives : atomActs rd name (fuel + 1) (.node "atom" [.node "borrow_expr" [o, p]]) = some (acts, x)) :
    x = name ∧ ∃ as at_ bs at', placeActs rd (name ++ " map") fuel map = some (as, at_) ∧
      placeActs rd (name ++ " set") fuel set = some (bs, at') ∧
      ∃ rty sty ty toMap toSet, rd.exprTy (borrowOf map) = some rty ∧ rd.exprTy (borrowOf set) = some sty ∧
        rd.exprTy (atomExpr (.node "atom" [.node "borrow_expr" [o, p]])) = some ty ∧
        at_.forming (name ++ " map") rty = some toMap ∧ at'.forming (name ++ " set") sty = some toSet ∧
        acts = as ++ [toMap] ++ (bs ++ [toSet]) ++
          [.measureThrough (name ++ " count") (name ++ " set") [] "len",
            .entries name (name ++ " length") (name ++ " map") (name ++ " set") ty (.name (name ++ " count"))] := by
  have h : (match runBorrow? p with
      | some run => (runActs rd name fuel run (atomExpr (.node "atom" [.node "borrow_expr" [o, p]]))).map
          fun (as, _) => (as, name)
      | none =>
        match entriesBorrow? rd.key p with
        | some (m, set) => do
          let (as, p') ← placeActs rd (name ++ " map") fuel m
          let (bs, q) ← placeActs rd (name ++ " set") fuel set
          return (← selectingActs rd name m set (atomExpr (.node "atom" [.node "borrow_expr" [o, p]])) as p' bs q, name)
        | none => do
          let (as, q) ← placeActs rd name fuel p
          let ty ← rd.exprTy (atomExpr (.node "atom" [.node "borrow_expr" [o, p]]))
          match rd.descriptorFor p with
          | some d =>
            let (root, path) ← q.storageRoot
            let (base, i) ← d.selector.target path
            return (as ++ descriptorActs name root base ty d.selector i, name)
          | none =>
            let form ← q.forming name ty (rd.measure p)
            return (as ++ [form], name)) = some (acts, x) := by
    unfold atomActs at gives
    exact gives
  rw [none_] at h
  dsimp only at h
  rw [chosen] at h
  obtain ⟨⟨as, at_⟩, first, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨bs, at'⟩, second, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨all, made, h⟩ := Option.bind_eq_some_iff.1 h
  cases h
  unfold selectingActs at made
  obtain ⟨_, _, made⟩ := Option.bind_eq_some_iff.1 made
  obtain ⟨rty, typedMap, made⟩ := Option.bind_eq_some_iff.1 made
  obtain ⟨toMap, forMap, made⟩ := Option.bind_eq_some_iff.1 made
  obtain ⟨sty, typedSet, made⟩ := Option.bind_eq_some_iff.1 made
  obtain ⟨toSet, forSet, made⟩ := Option.bind_eq_some_iff.1 made
  obtain ⟨ty, typed, made⟩ := Option.bind_eq_some_iff.1 made
  cases made
  exact ⟨rfl, as, at_, bs, at', first, second, rty, sty, ty, toMap, toSet, typedMap, typedSet, typed,
    forMap, forSet, rfl⟩

/-- A borrow of the entries that a key set selects walks the map's place and the set's,
and reads the set once. -/
theorem withAtom_selection (kids : n.kids = [.node "borrow_expr" [o, p]]) (none_ : runBorrow? p = none)
    {map set : Tree} (chosen : entriesBorrow? (prm.key source) p = some (map, set)) (k : Held → Row Q) :
    withAtom prm source act names (fuel + 1) n k =
      withPlace prm source act names fuel map fun q =>
        withPlace prm source act names fuel set fun s => Row.mapEntries q.borrowed s.borrowed k := by
  rw [withAtom, kids]
  split
  · grind
  · grind
  · rename_i same
    simp only [List.cons.injEq, Tree.node.injEq, and_true, true_and] at same
    obtain ⟨_, rfl⟩ := same
    rw [none_]
    dsimp only
    rw [chosen]
  · grind
  · grind

/-- The map and the set of such a borrow are the two parts of its place. -/
theorem entries_parts {key : Tree → Option KeyOffset} {map set : Tree}
    (found : entriesBorrow? key p = some (map, set)) :
    (∃ step, placedLast? p = some (map, step, set)) ∧ map.prod = p.prod ∧ set.prod = "place" := by
  unfold entriesBorrow? at found
  obtain ⟨⟨map', step, set'⟩, last, found⟩ := Option.bind_eq_some_iff.1 found
  dsimp only at found
  split at found
  · cases found
    refine ⟨⟨step, last⟩, ?_⟩
    unfold placedLast? at last
    split at last
    · split at last
      · cases last
        exact ⟨rfl, rfl⟩
      · cases last
    · cases last
  · cases found

/-- Go on from the keys that a place read as a key set holds (`Row.readKeySet`). -/
def keysRead (h : Held) (k : Prelude.KeySet → Row Q) : Row Q :=
  match h with
  | .owned value =>
    match Prelude.KeySet.ofOwned value with
    | some keys => k keys
    | none => .outside "the selecting key set is malformed"
  | _ => .outside "the selector must name a key set"

theorem readKeySet_eq (at_ : Place) (k : Prelude.KeySet → Row Q) :
    Row.readKeySet at_ k = .read at_ fun h => keysRead h k := by
  unfold Row.readKeySet
  refine congrArg (Row.read at_) (funext fun h => ?_)
  cases h with
  | owned v =>
    unfold keysRead
    cases Prelude.KeySet.ofOwned v <;> rfl
  | ref => rfl
  | range => rfl

/-! ### The length of selected entries -/

/-- A borrow of a length below no referent step. -/
theorem withAtom_unheld (kids : n.kids = [.node "borrow_expr" [o, p]]) (none_ : runBorrow? p = none)
    {base : Tree} (measure : measured? prm source p = some (base, .entries))
    (unheld : referentHolder? base = none) (k : Held → Row Q) :
    withAtom prm source act names (fuel + 1) n k = .outside "a length of a place that selects no entries" := by
  rw [withAtom, kids]
  split
  · grind
  · grind
  · rename_i same
    simp only [List.cons.injEq, Tree.node.injEq, and_true, true_and] at same
    obtain ⟨_, rfl⟩ := same
    rw [none_]
    simp only [measured_unselected (key := prm.key source) measure, measure, unheld]
  · grind
  · grind

/-- The walk of a borrow of the length of the entries that `holder` selects. -/
def entriesRow (prm : RowParams) (source : Source) (act : ActId) (names : List (String × String)) (fuel : Nat)
    (holder : Tree) (k : Held → Row Q) : Row Q :=
  withPlace prm source act names fuel holder fun q =>
    .read q.place (withEntriesLength fun word keys => k (.ref word keys))

section Holder

variable {t : Tok} {r pr : String}

theorem entriesRow_zero {holder : Tree} :
    (entriesRow prm source act names 0 holder : (Held → Row Q) → Row Q) =
      fun _ => .outside "a place nested deeper than its tokens" := by
  funext k
  unfold entriesRow
  rw [withPlace]

theorem entriesRow_one (scope : List.lookup t.text names = some r) :
    (entriesRow prm source act names (0 + 1) (.node pr [.node "pbase" [.leaf t]]) : (Held → Row Q) → Row Q) =
      fun _ => .outside "a place nested deeper than its tokens" := by
  funext k
  unfold entriesRow
  simp only [withPlace, Tree.kids, scope, withSteps]

theorem entriesRow_name (scope : List.lookup t.text names = some r) :
    (entriesRow prm source act names (fuel + 1 + 1) (.node pr [.node "pbase" [.leaf t]]) : (Held → Row Q) → Row Q) =
      fun k => .read (Place.binding act r) (withEntriesLength fun word keys => k (.ref word keys)) := by
  funext k
  unfold entriesRow
  rw [withPlace_name scope]

end Holder

theorem referent_kids {s : Tree} (h : isReferentStep s = true) : ∃ u, s.kids = [.leaf u] := by
  unfold isReferentStep at h
  split at h
  · next u hk => exact ⟨u, hk⟩
  · cases h

/-- An element before the two last of a list is one of them or has the first of them after it. -/
theorem before_last {A : Type} {mid above rest : List A} {r s c : A}
    (same : mid ++ [r] ++ [s] = above ++ c :: rest) : c = s ∨ c = r ∨ r ∈ rest := by
  rcases List.eq_nil_or_concat rest with rfl | ⟨init, z, rfl⟩
  · exact .inl (List.cons.inj (List.append_inj' same rfl).2).1.symm
  · have same : (mid ++ [r]) ++ [s] = (above ++ c :: init) ++ [z] := same.trans (by simp)
    have same := (List.append_inj' same rfl).1
    rcases List.eq_nil_or_concat init with rfl | ⟨init', z', rfl⟩
    · exact .inr (.inl (List.cons.inj (List.append_inj' same rfl).2).1.symm)
    · have same : mid ++ [r] = (above ++ c :: init') ++ [z'] := same.trans (by simp)
      have is := (List.cons.inj (List.append_inj' same rfl).2).1
      exact .inr (.inr (by simp [is]))

/-- Steps that have acts take no referent step. -/
theorem steps_plain : ∀ (fuel j : Nat) (ss : List Tree) (as : List (Act σ)) (path : SPath),
    stepsActs rd name fuel j ss = some (as, path) → ∀ s ∈ ss, isReferentStep s = false
  | 0, _, _, _, _, h => by
    unfold stepsActs at h
    cases h
  | fuel + 1, _, [], _, _, _ => fun _ mem => by cases mem
  | fuel + 1, j, s :: rest, as, path, h => by
    unfold stepsActs at h
    split at h
    · next o a more hk =>
      have here : isReferentStep s = false := by
        unfold isReferentStep
        rw [hk] <;> rfl
      have tail : ∀ s' ∈ rest, isReferentStep s' = false := by
        split at h
        · split at h
          · cases h
          · split at h
            · next as' i bs path' _ hs => exact steps_plain fuel _ _ _ _ hs
            · cases h
        · split at h
          · cases h
          · cases h
          · obtain ⟨⟨as', path'⟩, hs, _⟩ := Option.map_eq_some_iff.1 h
            exact steps_plain fuel _ _ _ _ hs
      intro s' mem
      rcases List.mem_cons.1 mem with is | mem
      · rw [is]
        exact here
      · exact tail s' mem
    · cases h

/-- One field step reads nothing, and is no offset. -/
theorem steps_field {j : Nat} {s : Tree} {u f : Tok} {as : List (Act σ)} {path : SPath}
    (kids : s.kids = [.leaf u, .leaf f]) (h : stepsActs rd name fuel j [s] = some (as, path)) :
    as = [] ∧ ∃ step, path = [step] ∧ ∀ i, step ≠ .index i := by
  cases fuel with
  | zero =>
    unfold stepsActs at h
    cases h
  | succ fuel =>
    unfold stepsActs at h
    split at h
    · next u' a more hk =>
      cases kids.symm.trans hk
      split at h
      · next hc =>
        rw [show (Tree.leaf f).prod = "" from rfl] at hc
        simp at hc
      · split at h
        · cases h
        · cases h
        · next st notIndex hw =>
          obtain ⟨⟨as', path'⟩, hs, h⟩ := Option.map_eq_some_iff.1 h
          have rest : as' = [] ∧ path' = [] := by
            cases fuel with
            | zero =>
              unfold stepsActs at hs
              cases hs
            | succ fuel =>
              unfold stepsActs at hs
              cases hs
              exact ⟨rfl, rfl⟩
          obtain ⟨rfl, rfl⟩ := rest
          cases h
          exact ⟨rfl, _, rfl, fun i e => notIndex i e⟩
    · cases h

/-- The place of the length of selected entries is `x^.len`: its holder is the name `x`,
and its acts read that binding and take one field step below what it holds. -/
theorem entries_shape {base holder : Tree} {as : List (Act σ)} {at_ : PlaceAt}
    (found : placeActs rd name fuel p = some (as, at_)) {how : MeasureRead}
    (measure : measured? prm source p = some (base, how)) (held : referentHolder? base = some holder) :
    ∃ (x : Tok) (r : String) (step : SStep), List.lookup x.text rd.names = some r ∧
      holder = .node p.prod [.node "pbase" [.leaf x]] ∧ as = [.read (name ++ " reference") r []] ∧
      at_ = { root := rd.referent r, path := [step], through := some (name ++ " reference"), referent := rd.place r } ∧
      ∀ i, step ≠ .index i := by
  obtain ⟨l, s, u, f, last, pair, rfl⟩ := measured_last measure
  unfold referentHolder? at held
  split at held
  rotate_left
  · cases held
  next ends =>
  cases held
  have ends : (l.drop 1).getLast?.any isReferentStep = true := ends
  obtain ⟨r0, at0, isRef⟩ := (Option.any_eq_true _ _).1 ends
  obtain ⟨mid, eq⟩ := List.getLast?_eq_some_iff.1 at0
  cases l with
  | nil => simp at eq
  | cons hd tl =>
  have eq : tl = mid ++ [r0] := eq
  subst eq
  obtain ⟨u0, kids0⟩ := referent_kids isRef
  cases fuel with
  | zero =>
    unfold placeActs at found
    cases found
  | succ fuel =>
  unfold placeActs at found
  split at found
  rotate_left
  · cases found
  next x steps kids =>
  have same : hd :: (mid ++ [r0] ++ [s]) = .node "pbase" [.leaf x] :: steps := last.symm.trans kids
  obtain ⟨rfl, tails⟩ := List.cons.inj same
  obtain ⟨r, scope, found⟩ := Option.bind_eq_some_iff.1 found
  cases steps with
  | nil => simp at tails
  | cons first rest =>
  dsimp only at found
  split at found
  · next s' tail cut =>
    obtain ⟨⟨formed, suffix⟩, selected, found⟩ := Option.bind_eq_some_iff.1 found
    obtain ⟨_, _, found⟩ := Option.bind_eq_some_iff.1 found
    obtain ⟨_, _, found⟩ := Option.bind_eq_some_iff.1 found
    obtain ⟨⟨bs, path⟩, made, _⟩ := Option.bind_eq_some_iff.1 found
    obtain ⟨above, step, cutAt, _, ranged⟩ := placeSuffix_parts kids cut selected
    have many := ranged (by simpa using (cut_first _ (first :: rest) cut).2)
    rcases before_last (tails.trans cutAt) with is | is | mem
    · rw [is, pair, show hasNode [Tree.leaf u, Tree.leaf f] "range_tail" = false from rfl] at many
      cases many
    · rw [is, kids0, show hasNode [Tree.leaf u0] "range_tail" = false from rfl] at many
      cases many
    · rw [steps_plain _ _ _ _ _ made _ mem] at isRef
      cases isRef
  · split at found
    · obtain ⟨⟨as', path⟩, made, found⟩ := Option.map_eq_some_iff.1 found
      cases found
      cases mid with
      | nil =>
        have same : r0 :: [s] = first :: rest := tails
        cases same
        obtain ⟨rfl, step, rfl, plain⟩ := steps_field pair made
        exact ⟨x, r, step, scope, rfl, rfl, rfl, plain⟩
      | cons y mid =>
        have same : y :: (mid ++ [r0] ++ [s]) = first :: rest := tails
        rw [steps_plain _ _ _ _ _ made r0 (by rw [← (List.cons.inj same).2]; simp)] at isRef
        cases isRef
    · obtain ⟨⟨as', path⟩, made, _⟩ := Option.map_eq_some_iff.1 found
      rw [steps_plain _ _ _ _ _ made r0 (by rw [← tails]; simp)] at isRef
      cases isRef

/-- The trees of an atom that has acts. -/
theorem acts_kids {ak : List Tree} (gives : atomActs rd name fuel (.node "atom" ak) = some (acts, x)) :
    (∃ t, ak = [.leaf t]) ∨ (∃ o p, ak = [.node "borrow_expr" [o, p]]) ∨ (∃ o p, ak = [.leaf o, p]) ∨
      ∃ p, ak = [p] ∧ (∀ t, p ≠ .leaf t) ∧ ∀ l, p ≠ .node "borrow_expr" l := by
  cases fuel with
  | zero =>
    unfold atomActs at gives
    cases gives
  | succ fuel =>
    unfold atomActs at gives
    split at gives
    · next t kids => exact .inl ⟨t, kids⟩
    · next o p kids => exact .inr (.inl ⟨o, p, kids⟩)
    · cases gives
    · next o p kids => exact .inr (.inr (.inl ⟨o, p, kids⟩))
    · next p leaf _ borrow kids =>
      refine .inr (.inr (.inr ⟨p, kids, fun t is => ?_, fun l is => ?_⟩))
      · exact leaf t is
      · exact borrow l is
    · cases gives

end Shapes

/-! ## The atoms -/

section TheAtoms

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {m : Machine SourcePt} {prior : List (Machine SourcePt)} {s : StrandId} {W : EdgeSource (R.setting src)}
  {f : Frame SourcePt} {Q : Type} {E : Prop}
  {K : Walking (R.setting src) Q f.readAct E} {fn : SourceFn} {rd : ActReads (R.setting src)} {q : SPos}
  {written : Tree → Tree}

/-- Supply the two cuts of the parameter rule for a known-root borrow, including
an empty path. The record lists come from the walker independently
because a guard emits neither list. -/
theorem OperandPremises.formationCuts
    (given : OperandPremises env start received m prior s f K fn rd q written)
    {p fuel name steps at_ r path ty extent later st b held c out acc events first next}
    (place : placeActs rd name fuel p = some (steps, at_))
    (edge : K.Edge (steps ++ .form name r path ty extent :: later) st b held)
    (taken : ActsTaken (R.setting src) st steps b c held out)
    (before : K.Stands first acc st b) (after : K.Stands next (acc ++ events) (st.applyAll steps) c) :
    ∃ pre post, InRow R src m prior s f pre (steps ++ .form name r path ty extent :: later) st b held ∧
      ValidWith m s f.readAct post (st.applyAll steps) c := by
  obtain ⟨_, initial⟩ := given.inRow edge before
  obtain ⟨_, final⟩ := given.inRow (K.edge_after (Formed.place_rootless place) (place_rowFree place) edge taken) after
  exact ⟨_, _, initial, final.2.1⟩

/-- A borrow of the length of selected entries. The holder is read, and the act reads
it too; what it holds is the selection, and the act forms the reference to its length
through that, which names the same word with the same key sets. The word has no
ordinary place in the state (`PlaceAt.Is`), so the proof is not that of a place. -/
theorem length_taken (entries : EntriesFormAt K rd) (given : EdgePremises W K fn rd q written)
    {fuel fuel' : Nat} {p base holder e : Tree} {name : String} {as : List (Act (R.setting src))} {at_ : PlaceAt}
    {ty : (R.setting src).Ty} {form : Act (R.setting src)}
    (measure : measured? (R.params src) (R.source src) p = some (base, .entries))
    (selected : referentHolder? base = some holder) (found : placeActs rd name fuel' p = some (as, at_))
    (forming : at_.forming name ty (some (base, .entries)) = some form) (typed : rd.exprTy e = some ty)
    {later st b held acc k} (edge : K.Edge (as ++ [form] ++ later) st b held)
    (placed : NamesPlaced rd.names f.readAct st b held)
    (stands : K.Stands (entriesRow (R.params src) (R.source src) f.readAct rd.names fuel holder k) acc st b) :
    (∃ t evs word ks, K.Ends b.store (entriesRow (R.params src) (R.source src) f.readAct rd.names fuel holder)
        (.gives t evs (.ref word ks)) ∧ t.placeExists word = false) ∨
      Evaluated K (entriesRow (R.params src) (R.source src) f.readAct rd.names fuel holder) k (as ++ [form])
        (fun st _ v h => StandsFor rd st e name v h) (Alike E) [] acc st b held := by
  have h := given.facts.toEdgeTyping
  obtain ⟨tree, top, listed⟩ := given.reads
  obtain ⟨x, r, step, scope, rfl, rfl, rfl, plain⟩ := entries_shape found measure selected
  have same : some (Act.refPart name (name ++ " reference") [step] ty) = some form := forming
  cases same
  cases fuel with
  | zero =>
    rw [entriesRow_zero]
    exact .inr (.outside (by decide +kernel))
  | succ fuel =>
  cases fuel with
  | zero =>
    rw [entriesRow_one scope]
    exact .inr (.outside (by decide +kernel))
  | succ fuel =>
  rw [entriesRow_name scope] at stands ⊢
  have edge_ : K.Edge ([.read (name ++ " reference") r []] ++
    .refPart name (name ++ " reference") [step] ty :: later) st b held := edge
  have along := (given.edge edge_).next
  obtain ⟨wf, formed⟩ := along.formed h
  have formed : (Act.read (σ := R.setting src) (name ++ " reference") r []).formedIn st = true := by
    simp only [State.actsFormed, Bool.and_eq_true] at formed
    exact formed.1
  obtain ⟨own, _⟩ := along.named h listed scope
  have captured : st.capturePath r [] = true := by
    have formed := formed
    simp only [Act.formedIn, Bool.and_eq_true] at formed
    exact formed.1.2
  obtain ⟨ver, version⟩ := version_of_captured captured
  rcases K.read stands with ⟨why, owner, walk⟩ | ⟨evs, y, z, there, _, walk, alike, next, left, valid⟩
  · exact .inr (.stops why (K.bind_stops
      (V := fun y (k : Held → Row Q) => withEntriesLength (fun word keys => k (.ref word keys)) y) walk)
      fun operation => absurd operation owner)
  by_cases is : ∃ map es ks, y = .range ⟨map, none⟩ es ks
  rotate_left
  · have stop : (fun k : Held → Row Q => withEntriesLength (fun word keys => k (.ref word keys)) y) =
        fun _ => .outside "a length of a value that is no reference to selected entries" := by
      funext k
      cases y with
      | owned _ => rfl
      | ref _ _ => rfl
      | range run es ks =>
        obtain ⟨map, keyed⟩ := run
        cases keyed with
        | some _ => rfl
        | none => exact absurd ⟨map, es, ks, rfl⟩ is
    have ends : K.Ends (α := Held) b.store
        (fun k => withEntriesLength (fun word keys => k (.ref word keys)) y)
        (.stops "a length of a value that is no reference to selected entries") := by
      rw [stop]
      exact K.outside _ _
    exact .inr (.stops "a length of a value that is no reference to selected entries"
      (K.bind (V := fun y (k : Held → Row Q) => withEntriesLength (fun word keys => k (.ref word keys)) y) walk ends)
      fun operation => absurd operation (by decide +kernel))
  obtain ⟨map, es, ks, rfl⟩ := is
  have same := alike.leaf rfl
  subst same
  rw [K.own] at there
  obtain ⟨taken, holds⟩ := named_after (prior := held) (a := b) fun u ⟨v, before, first, _⟩ covers =>
    whole_named h.laws wf formed own version covers (placed v before first _ _ scope) there
      (valid r [] (K.own _) ⟨ver, StateProof.mem_of_lookup _ version⟩ (placed v before first _ _ scope))
  have roots := read_roots h.laws wf formed
  have after : K.Stands (k (.ref (map.below [Layout.lengths, es.length]) ks)) (acc ++ evs)
    (st.perform (.read (name ++ " reference") r [])) b := K.stands_kept next roots
  have ends : K.Ends (α := Held) b.store
      (fun k => .read (Place.binding f.readAct r) (withEntriesLength fun word keys => k (.ref word keys)))
      (.gives b.store evs (.ref (map.below [Layout.lengths, es.length]) ks)) := by
    have plain_ : (WalkEnd.gives b.store [] (Held.ref (map.below [Layout.lengths, es.length]) ks)).after evs =
        .gives b.store evs (.ref (map.below [Layout.lengths, es.length]) ks) := by
      simp only [WalkEnd.after, List.append_nil]
    rw [← plain_]
    exact K.bind (V := fun y (k : Held → Row Q) => withEntriesLength (fun word keys => k (.ref word keys)) y) walk
      (K.here b.store (Held.ref (map.below [Layout.lengths, es.length]) ks))
  cases present : b.store.placeExists (map.below [Layout.lengths, es.length]) with
  | false => exact .inl ⟨b.store, evs, _, _, ends, present⟩
  | true =>
    obtain ⟨wf', formed'⟩ := (given.edge (K.edge_after (DescribeProof.Formed.rootless_one rfl) (rowFree_one rfl) edge_ taken)).formed
      h
    have formed' : (Act.refPart name (name ++ " reference") [step] ty : Act (R.setting src)).formedIn
        (st.perform (.read (name ++ " reference") r [])) = true := by
      simp only [State.actsFormed, Bool.and_eq_true] at formed'
      exact formed'.1
    obtain ⟨last, made, names⟩ := entries_formed h.laws wf' formed' fun v out covers =>
      have content := (holds v out).1
      have facts := entries x.text r scope name (name ++ " reference") step ty
        later st b held edge_ placed _ taken acc evs _ _ stands after v out covers map es ks content present
      ⟨facts.step formed' plain, content, facts⟩
    obtain ⟨rty, refers⟩ := forming_refers (name := name) (ty := ty)
      (at_ := { root := none, path := [step], through := some (name ++ " reference") }) rfl formed'
    have still : ((st.perform (.read (name ++ " reference") r [])).perform
        (.refPart name (name ++ " reference") [step] ty)).roots =
          (st.perform (.read (name ++ " reference") r [])).roots := StateProof.addValue_roots _ _ _ _
    exact .inr (.gives evs _ _ b last ends (taken.append made) (left _ (still.trans roots))
      (fun v out _ => ⟨names v out, fun t is => by
        cases typed.symm.trans is
        exact reference_typed h.laws refers _ _⟩) (.refl _) (K.stands_kept after still))

/-- Where the code knows the root of the selection, the key sets it has there are those
of the holder's selection, which the new reference has. -/
theorem length_keys (given : EdgePremises W K fn rd q written)
    {p : Tree} {fuel : Nat} {name ref : String} {as : List (Act (R.setting src))} {at_ : PlaceAt}
    (found : placeActs rd name fuel p = some (as, at_)) (through : at_.through = some ref) {st b c held out}
    (edge : W.At as st b held) (placed : NamesPlaced rd.names f.readAct st b held)
    (taken : ActsTaken (R.setting src) st as b c held out) {v : SValuation} (holds : out v)
    (covers : CoversUnder (R.setting src) (st.applyAll as) c v) {map : RunBase} {es ks : List Place}
    (content : contentIn (evalAll (R.setting src) v (st.applyAll as)) ((st.applyAll as).canon ref) =
      some (.range map es ks)) {root : String} (known : at_.root = some root)
    (before : formalValid st b root = true) (after : formalValid (st.applyAll as) c root = true) :
    rootKeys (st.applyAll as) c root = ks := by
  refine BindingKeys.of_binding given found edge placed taken holds covers (fun ref' through' value read => ?_) ?_
    known before after
  · cases through.symm.trans through'
    cases content.symm.trans read
    rfl
  · unfold PlaceAt.Keys
    rw [through]
    show (contentIn (evalAll (R.setting src) v (st.applyAll as)) ((st.applyAll as).canon ref)).map Held.selectors = _
    rw [content]
    rfl

/-- The read of a selecting key set stops for a fault that is no operation's, or gives
the keys the arrival's store has there. The row reads the same ones: a value read as a
key set has every part (`keys_whole`). -/
theorem set_read (given : EdgePremises W K fn rd q written) {at_ : Place}
    {k : Prelude.KeySet → Row Q} {acc : List RowEvent} {st : State (R.setting src)} {a : ArrivalAt (R.setting src)}
    (stands : K.Stands (Row.readKeySet at_ k) acc st a) :
    (∃ why, stuckOwner why ≠ some .operations ∧
      K.Ends (α := Prelude.KeySet) a.store (fun k => Row.readKeySet at_ k) (.stops why)) ∨
    ∃ evs u keys, a.store.get? at_ = some (.owned u) ∧ a.store.placeExists at_ = true ∧
      Prelude.KeySet.ofOwned u = some keys ∧
      K.Ends (α := Prelude.KeySet) a.store (fun k => Row.readKeySet at_ k) (.gives a.store evs keys) ∧
      K.Stands (k keys) (acc ++ evs) st a ∧
      ∀ st1 : State (R.setting src), st1.roots = st.roots → K.Left acc evs st a st1 a := by
  have same : (fun k : Prelude.KeySet → Row Q => Row.readKeySet at_ k) = fun k => .read at_ fun h => keysRead h k :=
    funext (readKeySet_eq at_)
  rw [same]
  rw [readKeySet_eq] at stands
  rcases K.read stands with ⟨why, owner, walk⟩ | ⟨evs, x, y, there, exists_, walk, alike, next, left, _⟩
  · exact .inl ⟨why, owner, K.bind_stops (V := fun h (k : Prelude.KeySet → Row Q) => keysRead h k) walk⟩
  rw [K.stays] at there exists_
  have stop : ∀ why, stuckOwner why ≠ some .operations →
      ((fun k : Prelude.KeySet → Row Q => keysRead x k) = fun _ => .outside why) →
      ∃ why, stuckOwner why ≠ some .operations ∧
        K.Ends (α := Prelude.KeySet) a.store (fun k => .read at_ fun h => keysRead h k) (.stops why) := by
    intro why owner is
    have ends : K.Ends (α := Prelude.KeySet) a.store (fun k => keysRead x k) (.stops why) := by
      rw [is]
      exact K.outside _ _
    exact ⟨why, owner, K.bind (V := fun h (k : Prelude.KeySet → Row Q) => keysRead h k) walk ends⟩
  cases x with
  | ref => exact .inl (stop "the selector must name a key set" (by decide +kernel) rfl)
  | range => exact .inl (stop "the selector must name a key set" (by decide +kernel) rfl)
  | owned u =>
    cases read : Prelude.KeySet.ofOwned u with
    | none =>
      refine .inl (stop "the selecting key set is malformed" (by decide +kernel) (funext fun k => ?_))
      unfold keysRead
      simp only [read]
    | some keys =>
      have given_ : ∀ k : Prelude.KeySet → Row Q, keysRead (.owned u) k = k keys := fun k => by
        unfold keysRead
        simp only [read]
      have one : Held.owned u = y := by
        by_cases e : E
        · exact alike.same e
        cases whole : y.complete with
        | true => exact alike.whole whole
        | false =>
          cases y with
          | ref => cases whole
          | range => cases whole
          | owned u' =>
            have none_ : Prelude.KeySet.ofOwned u' = none := by
              cases found : Prelude.KeySet.ofOwned u' with
              | none => rfl
              | some keys' => exact absurd ((keys_whole found).symm.trans whole) (by decide)
            have malformed : keysRead (.owned u') k = .outside "the selecting key set is malformed" := by
              unfold keysRead
              simp only [none_]
            rw [malformed] at next
            exact absurd next (given.sets e)
      subst one
      rw [given_] at next
      refine .inr ⟨evs, u, keys, there, exists_, read, ?_, next, left⟩
      have ends : K.Ends (α := Prelude.KeySet) a.store (fun k => keysRead (.owned u) k) (.gives a.store [] keys) := by
        rw [show (fun k : Prelude.KeySet → Row Q => keysRead (.owned u) k) = fun k => k keys from funext given_]
        exact K.here _ _
      have both := K.bind (V := fun h (k : Prelude.KeySet → Row Q) => keysRead h k) walk ends
      simpa only [WalkEnd.after, List.append_nil] using both

/-- A place whose steps the reading speaks of is walked and a reference to it formed.
Where no reference can be formed of what the walk finds (`Store.borrowedThere`), no
more is said than that the walker stands beside the arrival after the place's acts. -/
theorem formation_taken (forms : ReferencesFormAt K fn rd q written)
    (given : EdgePremises W K fn rd q written)
    {n fuel : Nat} (le : fuel ≤ n) (places : PlacesTo K fn rd q written n) {p : Tree} (isPlace : p.prod = "place")
    (walked : Walked fn q written p) (origin : RowOrigin R src f fn rd q written p) {fuel' : Nat} {name : String} {as : List (Act (R.setting src))} {at_ : PlaceAt}
    {ty : (R.setting src).Ty} {form : Act (R.setting src)} (found : placeActs rd name fuel' p = some (as, at_))
    (forming : at_.forming name ty = some form) {later st b held acc} {k : KeyedPlace → Row Q}
    (edge : K.Edge (as ++ form :: later) st b held) (placed : NamesPlaced rd.names f.readAct st b held)
    (stands : K.Stands (withPlace (R.params src) (R.source src) f.readAct rd.names fuel p k) acc st b) :
    (∃ c events y, K.Ends b.store (withPlace (R.params src) (R.source src) f.readAct rd.names fuel p)
        (.gives c.store events y) ∧ c.store.borrowedThere y.place = false ∧
        K.Stands (k y) (acc ++ events) (st.applyAll as) c) ∨
      Evaluated K (withPlace (R.params src) (R.source src) f.readAct rd.names fuel p) k (as ++ [form])
        (fun st _ v y => contentIn (evalAll (R.setting src) v st) (st.canon name) = some y.borrowed ∧
          typedHeld (R.setting src) y.borrowed ty = true) Eq [] acc st b held := by
  have h := given.facts.toEdgeTyping
  have first := places.places fuel le p isPlace walked origin fuel' name as at_ found (form :: later) st b held acc k edge
    placed stands
  have rootless : Formed.Rootless as := Formed.place_rootless found
  cases first with
  | stops why ends undefined =>
    obtain ⟨goes, at_place, mem⟩ := forming_goes forming
    exact .inr (.stops why ends (undefined.used at_place mem _ _ _))
  | gives events y z c out ends taken left value alike row =>
    subst alike
    cases there : c.store.borrowedThere y.place with
    | false => exact .inl ⟨c, events, y, ends, there, row⟩
    | true =>
      obtain ⟨wf, formed⟩ := (given.edge (K.edge_after rootless (place_rowFree found) edge taken)).formed h
      have formed : form.formedIn (st.applyAll as) = true := by
        simp only [State.actsFormed, Bool.and_eq_true] at formed
        exact formed.1
      obtain ⟨rty, refers⟩ := forming_refers forming formed
      obtain ⟨last, acts, names⟩ := place_formed h.laws wf forming formed (prior := out) (p := y.place)
        (keys := y.keys) fun v holds covers => by
          have says := value v holds covers
          rcases says.1 (Bool.and_eq_true_iff.mp there).1 (forming_inUse forming formed) with is | number
          rotate_left
          · exact .inr number
          have facts := forms p isPlace walked fuel' name as at_
            found ty form later forming st b held edge placed c out taken acc events _ _ stands row
            v holds covers y.place y.keys there is says.2
          exact .inl ⟨is, {
            counted := facts.counted
            root := fun r known => by
              obtain ⟨before, valid, leads, whole, capture, tags⟩ := facts.root r known
              have keys := BindingKeys.at_formation given found (given.edge edge).next placed taken holds covers
                is says.2 known before valid
              exact ⟨valid, leads, whole, keys, fun ref proj => (capture ref proj).trans keys, tags⟩
            through := fun unknown ref through => by
              have keys := says.2
              unfold PlaceAt.Keys at keys
              rw [through] at keys
              exact ⟨(is.2 ref through).2.1, keys, facts.through unknown ref through⟩ }⟩
      have roots := forming_roots (st := st.applyAll as) forming
      have after : st.applyAll (as ++ [form]) = (st.applyAll as).perform form := by
        rw [State.applyAll_append] <;> rfl
      refine .inr (.gives events y y c last ends (taken.append acts) ?_ (fun v holds covers => ?_) rfl ?_)
      · rw [after]
        have both := K.left_after left (K.left_kept row roots)
        rwa [List.append_nil] at both
      · rw [after]
        exact ⟨names v holds, reference_typed h.laws refers _ _⟩
      · rw [after]
        exact K.stands_kept row roots

/-- A borrow of the entries of a map that a key set selects. The walk finds the map's
place and the set's and reads the set; the acts form a reference to each place, read the
set's length and select. Both have the entries at the same keys, in the same order, with
the key sets of both places and the set's own. -/
theorem selection_taken (forms : ReferencesFormAt K fn rd q written) (selections : SelectionFormAt K fn rd q written)
    (given : EdgePremises W K fn rd q written)
    {n fuel : Nat} (le : fuel ≤ n) (places : PlacesTo K fn rd q written n) {o p map set : Tree}
    (plain : runBorrow? p = none) (chosen : entriesBorrow? rd.key p = some (map, set)) (isPlace : p.prod = "place")
    (typed : (q, written (placeExpr p)) ∈ typedExprs fn) (origin : RowOrigin R src f fn rd q written p) {fuel' : Nat} {name x : String}
    {acts : List (Act (R.setting src))}
    (gives : atomActs rd name (fuel' + 1) (.node "atom" [.node "borrow_expr" [o, p]]) = some (acts, x))
    {later st b held acc} {k : Held → Row Q} (edge : K.Edge (acts ++ later) st b held)
    (placed : NamesPlaced rd.names f.readAct st b held)
    (stands : K.Stands (withAtom (R.params src) (R.source src) f.readAct rd.names (fuel + 1)
      (.node "atom" [.node "borrow_expr" [o, p]]) k) acc st b) :
    Evaluated K (withAtom (R.params src) (R.source src) f.readAct rd.names (fuel + 1)
        (.node "atom" [.node "borrow_expr" [o, p]])) k acts
      (fun st _ v h => StandsFor rd st (atomExpr (.node "atom" [.node "borrow_expr" [o, p]])) x v h)
      (Alike E) [] acc st b held := by
  have h := given.facts.toEdgeTyping
  obtain ⟨tree, top, listed⟩ := given.reads
  obtain ⟨⟨step, last⟩, mapPlace, setPlace⟩ := entries_parts chosen
  have parts : RowOrigin R src f fn rd q written map ∧ RowOrigin R src f fn rd q written set := by
    have shape := last
    unfold placedLast? at shape
    split at shape
    · rename_i suffix hs
      split at shape
      · rename_i l ks r kids
        cases shape
        refine ⟨RowOrigin.node (by rw [isPlace]; decide) (fun u hu => origin.kid (List.dropLast_subset _ hu)), ?_⟩
        have atom := (origin.kid (List.mem_of_getLast? hs)).kid (u := .node "atom" [.node "place" ks])
          (by rw [kids]; exact List.mem_cons_of_mem _ List.mem_cons_self)
        exact atom.kid List.mem_cons_self
      · cases shape
    · cases shape
  have mapPlace := mapPlace.trans isPlace
  have chosen' : entriesBorrow? ((R.params src).key (R.source src)) p = some (map, set) := by
    rw [← reading_key listed]
    exact chosen
  obtain ⟨present, facts⟩ := selections o p map set plain chosen typed
    (fuel' + 1) name acts x gives later st b held edge placed fuel acc k stands
  have whole := Formed.atom_rootless gives
  obtain ⟨named, as, at_, bs, at', firstAt, secondAt, rty, sty, ty, toMap, toSet, _, _, typedE, forMap, forSet, is⟩ :=
    atomActs_selection plain chosen gives
  have setTyped : (q, written (placeExpr set)) ∈ typedExprs fn := by
    have base : ∃ x steps, map.kids = .node "pbase" [.leaf x] :: steps := by
      cases fuel' with
      | zero => cases firstAt
      | succ n =>
        obtain ⟨x, _, steps, kids, _⟩ := place_cases firstAt
        exact ⟨x, steps, kids⟩
    obtain ⟨x, steps, kids⟩ := base
    unfold placedLast? at last
    split at last
    · next suffix hs =>
      split at last
      · next l ks r shape =>
        cases last
        obtain ⟨front, eq⟩ := List.getLast?_eq_some_iff.1 hs
        have all : p.kids = .node "pbase" [.leaf x] :: (steps ++ [step]) := by
          change p.kids.dropLast = _ at kids
          rw [eq, List.dropLast_concat] at kids
          rw [eq, kids, List.cons_append]
        exact (walked_steps given isPlace (.inl typed) all).1 step
          (List.mem_append_right _ List.mem_cons_self) (.node "atom" [.node "place" ks])
          (by rw [shape]; exact List.mem_cons_of_mem _ List.mem_cons_self) rfl
      · cases last
    · cases last
  have is : acts = (as ++ [toMap]) ++ ((bs ++ [toSet]) ++ selectionActs name (name ++ " map") (name ++ " set") ty) :=
    is.trans (List.append_assoc _ _ _)
  rw [named]
  have rootless₁ : Formed.Rootless (as ++ [toMap]) := fun act mem => whole act (by
    rw [is]
    exact List.mem_append_left _ mem)
  have rootless₂ : Formed.Rootless (bs ++ [toSet]) := fun act mem => whole act (by
    rw [is]
    exact List.mem_append_right _ (List.mem_append_left _ mem))
  have free := atom_rowFree gives
  have free₁ : RowFree (as ++ [toMap]) := fun act mem => free act (by
    rw [is]
    exact List.mem_append_left _ mem)
  have free₂ : RowFree (bs ++ [toSet]) := fun act mem => free act (by
    rw [is]
    exact List.mem_append_right _ (List.mem_append_left _ mem))
  have edge₁ : K.Edge ((as ++ [toMap]) ++
      ((bs ++ [toSet]) ++ (selectionActs name (name ++ " map") (name ++ " set") ty ++ later))) st b held := by
    rw [is] at edge
    simpa only [List.append_assoc] using edge
  have walk : (withAtom (R.params src) (R.source src) f.readAct rd.names (fuel + 1)
      (.node "atom" [.node "borrow_expr" [o, p]]) : (Held → Row Q) → Row Q) =
      fun k => withPlace (R.params src) (R.source src) f.readAct rd.names fuel map fun y =>
        withPlace (R.params src) (R.source src) f.readAct rd.names fuel set fun z =>
          Row.mapEntries y.borrowed z.borrowed k :=
    funext fun k => withAtom_selection rfl plain chosen' k
  rw [walk] at stands ⊢
  rw [is]
  rcases formation_taken forms given le places mapPlace (.inr (.inr ⟨p, step, set, typed, last⟩))
    parts.1 firstAt forMap
    (later := (bs ++ [toSet]) ++ (selectionActs name (name ++ " map") (name ++ " set") ty ++ later))
    (by simpa only [List.append_assoc, List.singleton_append] using edge₁) placed
    (k := fun y => withPlace (R.params src) (R.source src) f.readAct rd.names fuel set fun z =>
      Row.mapEntries y.borrowed z.borrowed k) stands with ⟨c, evs, y, ends, absent, _⟩ | first
  · rw [present _ _ _ ends] at absent
    cases absent
  refine Evaluated.bind (V := fun y (k : Held → Row Q) =>
    withPlace (R.params src) (R.source src) f.readAct rd.names fuel set fun z =>
      Row.mapEntries y.borrowed z.borrowed k) first fun evs y y' c out taken _ says same row => ?_
  subst same
  have edge₂ := K.edge_after rootless₁ free₁ edge₁ taken
  have placed₂ := placed.after taken rootless₁
  obtain ⟨wf₁, formed₁⟩ := (given.edge edge₂).formed h
  rw [actsFormed_append, Bool.and_eq_true] at formed₁
  -- What the read of the set goes on with.
  let sel : KeyedPlace → Prelude.KeySet → Held := fun z keys =>
    (Sel.entries y.place keys).capture (y.keys ++ z.keys ++ [z.place])
  rcases formation_taken forms given le places setPlace (.inl setTyped)
    parts.2 secondAt forSet (later := selectionActs name (name ++ " map") (name ++ " set") ty ++ later)
    (by simpa only [List.append_assoc, List.singleton_append] using edge₂) placed₂
    (k := fun z => Row.mapEntries y.borrowed z.borrowed k) row with ⟨d, more, z, ends, absent, next⟩ | second
  · have next : K.Stands (Row.readKeySet z.place fun keys => k (sel z keys)) _ _ _ := next
    rcases set_read given next with ⟨why, owner, stop⟩ | ⟨_, _, _, got, exists_, _⟩
    · have stop' : K.Ends (α := Held) d.store (fun k => Row.mapEntries y.borrowed z.borrowed k) (.stops why) :=
        K.bind_stops (V := fun keys (k : Held → Row Q) => k (sel z keys)) stop
      have stopped := K.bind (V := fun z (k : Held → Row Q) => Row.mapEntries y.borrowed z.borrowed k) ends stop'
      exact .stops why stopped fun operation => absurd operation owner
    · rw [(PlaceFrame.borrowed_iff _ _).2 ⟨exists_, fun _ => by simp [Store.ownsValue, got]⟩] at absent
      cases absent
  refine Evaluated.bind (V := fun z (k : Held → Row Q) => Row.mapEntries y.borrowed z.borrowed k) second
    fun more z z' d out' taken' _ says' same row' => ?_
  subst same
  have row' : K.Stands (Row.readKeySet z.place fun keys => k (sel z keys)) _ _ _ := row'
  show Evaluated K (fun k : Held → Row Q => Row.mapEntries y.borrowed z.borrowed k) k _ _ _ _ _ _ _ _
  rcases set_read given row' with ⟨why, owner, stop⟩ | ⟨ev, u, keys, got, _, read, walk', next, left⟩
  · exact .stops why (K.bind_stops (V := fun keys (k : Held → Row Q) => k (sel z keys)) stop)
      fun operation => absurd operation owner
  have edge₃ := K.edge_after rootless₂ free₂ edge₂ taken'
  obtain ⟨wf₂, formed₂⟩ := (given.edge edge₃).formed h
  rw [actsFormed_append, Bool.and_eq_true] at formed₂
  have kept := rootless_kept h.laws taken' wf₁ formed₁.1 rootless₂ (x := name ++ " map") (h := y.borrowed)
    fun v holds covers => (says v holds covers).1
  have facts' := facts ty ((as ++ [toMap]) ++ (bs ++ [toSet])) (is.trans (List.append_assoc _ _ _).symm) d out'
    (taken.append taken') (evs ++ more) _ (by
      rw [← List.append_assoc, State.applyAll_append]
      exact row')
  rw [State.applyAll_append st (as ++ [toMap]) (bs ++ [toSet])] at facts'
  obtain ⟨final, steps, names⟩ := selection_named h.laws h.reads.counts wf₂ formed₂.1 (p := y.place) (q := z.place)
    (ms := y.keys) (ss := z.keys) got read fun v holds covers =>
      ⟨kept v holds covers, (says' v holds covers).1,
        facts' v holds covers _ _ _ _ _ _ (kept v holds covers) (says' v holds covers).1 got read⟩
  have still := quiet_roots h.laws wf₂ formed₂.1 (by
    intro act mem
    simp only [selectionActs, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl <;> rfl)
  obtain ⟨target, refers, _⟩ : ∃ target, (R.setting src).referent ty = some target ∧
      ((R.setting src).entryElement target).isSome = true := by
    have formed := formed₂.1
    simp only [selectionActs, State.actsFormed, Bool.and_eq_true] at formed
    exact entries_refers formed.2.1
  have ends : K.Ends (α := Held) d.store (fun k => Row.mapEntries y.borrowed z.borrowed k)
      (.gives d.store ev (sel z keys)) := by
    have both := K.bind (V := fun keys (k : Held → Row Q) => k (sel z keys)) walk' (K.here d.store (sel z keys))
    simp only [WalkEnd.after, List.append_nil] at both
    exact both
  refine .gives ev (sel z keys) (sel z keys) d final ends steps (left _ still) (fun v holds _ => ⟨names v holds, ?_⟩)
    (.refl _) (K.stands_kept next still)
  intro t gives_
  cases typedE.symm.trans gives_
  exact range_refers h.laws refers _ _ _

/-- A borrow, of a run or of a place. -/
theorem borrow_taken (forms : ReferencesFormAt K fn rd q written) (entries : EntriesFormAt K rd)
    (selections : SelectionFormAt K fn rd q written)
    (given : EdgePremises W K fn rd q written)
    {n fuel : Nat} (le : fuel ≤ n) (places : PlacesTo K fn rd q written n) {o p : Tree}
    (typed : (q, written (atomExpr (.node "atom" [.node "borrow_expr" [o, p]]))) ∈ typedExprs fn)
    (origin : RowOrigin R src f fn rd q written (.node "atom" [.node "borrow_expr" [o, p]])) :
    AtomTaken K rd fuel (.node "atom" [.node "borrow_expr" [o, p]]) := by
  intro fuel' name acts x gives later st b held acc k edge placed stands
  have h := given.facts.toEdgeTyping
  obtain ⟨tree, top, listed⟩ := given.reads
  have hf : fn ∈ (R.source src).fns := List.mem_of_find?_eq_some given.facts.fn_
  obtain ⟨mv, held_, back, _, _⟩ := reading_written h.reads hf listed
  have kids : (Tree.node "atom" [.node "borrow_expr" [o, p]]).kids = [.node "borrow_expr" [o, p]] := rfl
  cases fuel with
  | zero =>
    have walk : (withAtom (R.params src) (R.source src) f.readAct rd.names 0
        (.node "atom" [.node "borrow_expr" [o, p]]) : (Held → Row Q) → Row Q) =
        fun _ => .outside "an atom nested deeper than its tokens" := by
      funext k
      rw [withAtom]
    rw [walk]
    exact .inr (.outside (by decide +kernel))
  | succ fuel =>
  cases fuel' with
  | zero =>
    unfold atomActs at gives
    cases gives
  | succ fuel' =>
  cases run : runBorrow? p with
  | some run_ =>
    obtain ⟨named, made, found⟩ := atomActs_run run gives
    rw [named]
    have walk : (withAtom (R.params src) (R.source src) f.readAct rd.names (fuel + 1)
        (.node "atom" [.node "borrow_expr" [o, p]]) : (Held → Row Q) → Row Q) =
        withRunOf (R.params src) (R.source src) f.readAct rd.names fuel run_ :=
      funext fun k => withAtom_run kids run k
    rw [walk] at stands ⊢
    exact .inr (places.runs fuel (by omega) (atomExpr (.node "atom" [.node "borrow_expr" [o, p]])) run_ run typed (origin.wrap (by decide)) fuel' name
      acts made found later st b held acc k edge placed stands)
  | none =>
    have mem := typed
    rw [back] at mem
    obtain ⟨isPlace, plain⟩ := borrow_back h.reads hf held_ mem
    obtain ⟨plain, typedPlace⟩ := plain run
    rw [← back] at typedPlace
    have placeOrigin : RowOrigin R src f fn rd q written p :=
      (origin.kid (u := .node "borrow_expr" [o, p]) List.mem_cons_self).kid (List.mem_cons_of_mem _ List.mem_cons_self)
    cases chosen : entriesBorrow? rd.key p with
    | some ends =>
      obtain ⟨map, set⟩ := ends
      exact .inr (selection_taken forms selections given (by omega) places run chosen isPlace typedPlace placeOrigin gives edge
        placed stands)
    | none =>
    have one : entriesBorrow? ((R.params src).key (R.source src)) p = none := by
      rw [← reading_key listed]
      exact chosen
    have how : rd.measure = measured? (R.params src) (R.source src) := by
      unfold rowReads at listed
      split at listed
      · cases listed
      · dsimp only at listed
        rcases List.mem_cons.1 listed with is | listed
        · cases is; rfl
        · rcases List.mem_append.1 listed with listed | listed
          · obtain ⟨_, _, is⟩ := List.mem_map.1 listed
            cases is; rfl
          · split at listed
            · cases List.mem_singleton.1 listed; rfl
            · cases listed
    cases selector : rd.descriptorFor p with
    | some d =>
      obtain ⟨named,as,at_,ty,root,path,base,i,found,given_,rooted,selected,rfl⟩ :=
        atomActs_descriptor run chosen selector gives
      have desc := selector
      unfold ActReads.descriptorFor at desc
      rw [how, reading_storage listed] at desc
      split at desc
      · cases desc
      · rename_i noEntries
        have walk : (withAtom (R.params src) (R.source src) f.readAct rd.names (fuel + 1)
            (.node "atom" [.node "borrow_expr" [o,p]]) : (Held → Row Q) → Row Q) =
            descriptorRow (R.params src) (R.source src) f.readAct rd.names fuel d :=
          funext fun k => withAtom_descriptor kids run one desc noEntries k
        rw [walk] at stands ⊢
        rw [named]
        exact .inr (places.descriptors fuel (by omega) o p d run chosen selector typed placeOrigin fuel'
          name as at_ ty root path base i found given_ rooted selected later st b held acc k edge placed stands)
    | none =>
    obtain ⟨named, as, at_, ty, form, found, given_, forming, rfl⟩ := atomActs_borrow run chosen selector gives
    have outright : borrowedOutright (atomExpr (.node "atom" [.node "borrow_expr" [o, p]])) = some p := by
      show (if (runBorrow? p).isSome = true then none else some p) = _
      rw [run] <;> rfl
    by_cases is : ∃ e, measured? (R.params src) (R.source src) p = some (e, .entries)
    · obtain ⟨base, is⟩ := is
      cases selected : referentHolder? base with
      | none =>
        have walk : (withAtom (R.params src) (R.source src) f.readAct rd.names (fuel + 1)
            (.node "atom" [.node "borrow_expr" [o, p]]) : (Held → Row Q) → Row Q) =
            fun _ => .outside "a length of a place that selects no entries" :=
          funext fun k => withAtom_unheld kids run is selected k
        rw [walk]
        exact .inr (.outside (by decide +kernel))
      | some holder =>
        have walk : (withAtom (R.params src) (R.source src) f.readAct rd.names (fuel + 1)
            (.node "atom" [.node "borrow_expr" [o, p]]) : (Held → Row Q) → Row Q) =
            entriesRow (R.params src) (R.source src) f.readAct rd.names fuel holder :=
          funext fun k => withAtom_entries kids run is selected k
        rw [walk] at stands ⊢
        rw [named]
        rw [how, is] at forming
        rcases length_taken entries given is selected found forming given_ edge placed stands with
          ⟨t, evs, word, ks, ends, absent⟩ | done
        · exact .inl ⟨by rw [outright]; simp, t, evs, word, ks, ends, by
            unfold Store.borrowedThere
            rw [absent, Bool.false_and]⟩
        · exact .inr done
    have measure := fun e is' => is ⟨e, is'⟩
    have ordinary : at_.forming name ty = some form := by
      rw [how] at forming
      have same : at_.formationRoot (measured? (R.params src) (R.source src) p) = at_.root := by
        unfold PlaceAt.formationRoot
        split
        · next b is => exact (measure b is).elim
        · rfl
      unfold PlaceAt.forming at forming
      rw [same] at forming
      exact forming
    clear forming
    have forming := ordinary
    have walk : (withAtom (R.params src) (R.source src) f.readAct rd.names (fuel + 1)
        (.node "atom" [.node "borrow_expr" [o, p]]) : (Held → Row Q) → Row Q) =
        fun k => withPlace (R.params src) (R.source src) f.readAct rd.names fuel p fun y => k y.borrowed :=
      funext fun k => withAtom_borrow kids run one (by
        unfold ActReads.descriptorFor at selector
        rw [how, reading_storage listed] at selector
        split at selector
        · next b e => exact (measure b e).elim
        · exact selector) measure k
    rw [walk] at stands ⊢
    have edge_ : K.Edge (as ++ form :: later) st b held := by
      rw [show as ++ form :: later = as ++ [form] ++ later by simp]
      exact edge
    rcases formation_taken forms given (by omega) places isPlace (.inl typedPlace) placeOrigin found forming edge_ placed
      (k := fun y => k y.borrowed) stands with ⟨c, events, y, ends, there, _⟩ | done
    · exact .inl ⟨by rw [outright]; simp, c.store, events, y.place, y.keys, K.map KeyedPlace.borrowed ends, there⟩
    · rw [named]
      refine .inr (done.map (g := KeyedPlace.borrowed) (g' := KeyedPlace.borrowed) (fun _ _ _ y says => ?_)
        fun _ _ same => same ▸ .refl _)
      refine ⟨says.1, fun t is => ?_⟩
      cases given_.symm.trans is
      exact says.2

/-- Every atom is taken, walked with a fuel that gives the places. -/
theorem atoms_taken (forms : ReferencesFormAt K fn rd q written) (entries : EntriesFormAt K rd)
    (selections : SelectionFormAt K fn rd q written)
    (given : EdgePremises W K fn rd q written) {n : Nat}
    (places : PlacesTo K fn rd q written n) : AtomsTo K fn rd q written n := by
  rintro fuel le a is ⟨typed, origin⟩ fuel' name acts x gives
  have h := given.facts.toEdgeTyping
  obtain ⟨tree, top, listed⟩ := given.reads
  have hf : fn ∈ (R.source src).fns := List.mem_of_find?_eq_some given.facts.fn_
  obtain ⟨mv, held_, back, _, _⟩ := reading_written h.reads hf listed
  obtain ⟨ak, rfl⟩ := node_of is (by decide)
  rcases acts_kids gives with ⟨t, rfl⟩ | ⟨o, p, rfl⟩ | ⟨o, p, rfl⟩ | ⟨p, rfl, leaf, borrow⟩
  · exact literal_taken given typed fuel' name acts x gives
  · exact borrow_taken forms entries selections given le places typed origin fuel' name acts x gives
  · exact move_taken given typed fuel' name acts x gives
  · have isPlace : p.prod = "place" := by
      rw [back, written_expr, written_single] at typed
      rcases atom_shape h.reads hf typed with ⟨t, e⟩ | ⟨_, _, e⟩ | ⟨_, e, is⟩ | ⟨o, p', e, _⟩
      · exact absurd (written_to_leaf held_ (List.cons.inj e).1) (leaf t)
      · exact absurd (List.cons.inj e).2 (by simp)
      · cases e
        exact (written_prod held_ p).symm.trans is
      · have e : mv.written p = .node "borrow_expr" [o, p'] := (List.cons.inj e).1
        have is : p.prod = "borrow_expr" := (written_prod held_ p).symm.trans (by rw [e] <;> rfl)
        obtain ⟨l, rfl⟩ := node_of is (by decide)
        exact absurd rfl (borrow l)
    exact places.reads fuel le p isPlace typed (origin.kid List.mem_cons_self) fuel' name acts x gives

/-- Atoms and places are taken, whatever fuel they are walked with, along whatever edge the
walker goes. -/
theorem operands_taken_of (places : ∀ n, AtomsTo K fn rd q written n → PlacesTo K fn rd q written (n + 1))
    (forms : ReferencesFormAt K fn rd q written) (entries : EntriesFormAt K rd)
    (selections : SelectionFormAt K fn rd q written) (given : EdgePremises W K fn rd q written) :
    ∀ n, PlacesTo K fn rd q written n ∧ AtomsTo K fn rd q written n
  | 0 => ⟨placesTo_zero, atoms_taken forms entries selections given placesTo_zero⟩
  | n + 1 =>
    have here := places n (operands_taken_of places forms entries selections given n).2
    ⟨here, atoms_taken forms entries selections given here⟩

/-- So they are in every walk of a described execution. -/
theorem operands_taken (places : PlacesStep) (forms : ReferencesForm) (entries : EntriesForm)
    (selections : SelectionForm)
    (given : OperandPremises env start received m prior s f K fn rd q written) :
    ∀ n, PlacesTo K fn rd q written n ∧ AtomsTo K fn rd q written n :=
  operands_taken_of (places _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ given) (forms _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ given)
    (entries _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ given) (selections _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ given) given.cut

end TheAtoms

end DescribeProof
end Kernel
