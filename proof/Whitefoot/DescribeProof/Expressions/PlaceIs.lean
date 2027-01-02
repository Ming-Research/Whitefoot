module

public import Whitefoot.DescribeProof.Expressions.PlaceWalks
public import Whitefoot.DescribeProof.Expressions.ReadsFound
public import Whitefoot.DescribeProof.Expressions.ThroughFound
public import Whitefoot.OwnProofs.RowLastBinding
public import Whitefoot.StateProof.JudgedViews

/-!
# The place a walk finds is the one its acts name (part L8, #2200)

`Reached` says from where a walk's steps lead to the place it finds. `Reached.is` turns
that into what a statement's acts use of the place (`PlaceAt.Is`), at one state and
arrival:

- the steps the row takes select, from the base's typed value, the same place in the
  state's way (`steps_select`, `element_select`);
- below an ordinary root that is the place the root's version names (`own_placed`);
- through a reference it is the one place its one selected target names (`is_through`).

A reference can also refer to the readonly number of the entries a map's key set selects
(`NumberRef`), which a read alone finds (`PlaceAt.IsNumber`). A walk through such a
reference finds the number with the key sets of the selection (`Reached.number`).

What is asked of a root is `OwnBase`, and of a reference `RefBase`: what the state and the
store have of it at the cut, that acceptance settled the steps, and that the target's
address is the place. Neither says that the place found is the one named.
-/

@[expose] public section


namespace Kernel

namespace FormsProof

open DescribeProof StateProof StateProof.Growing StateProof.ValueActs StateProof.Extend DescribeProof.ReferencesSelect

variable {σ : StateSetting}

/-- A path walks the same with its offsets named by what they stand for. -/
theorem walk_renamed {idx : String → Option Int} {f : String → String} : ∀ (path : SPath) (w : Owned) (ty : σ.Ty),
    walkPath σ idx w ty (path.canonical f) = walkPath σ (fun x => idx (f x)) w ty path
  | [], _, _ => by
    show walkPath σ idx _ _ [] = _
    rw [walkPath, walkPath]
  | s :: rest, w, ty => by
    have go : ∀ s' : SStep, Writes.stepAt idx s' = Writes.stepAt (fun x => idx (f x)) s →
        walkPath σ idx w ty (s' :: SPath.canonical rest f) = walkPath σ (fun x => idx (f x)) w ty (s :: rest) := by
      intro s' same
      have empty : (SPath.canonical rest f).isEmpty = rest.isEmpty := by cases rest <;> rfl
      rw [walk_cons, walk_cons, same, empty]
      refine congrArg (Option.bind _) (funext fun e => ?_)
      cases w.at? e.1 with
      | none => rfl
      | some c =>
        dsimp only
        rw [walk_renamed rest c e.2]
    cases s with
    | field g => exact go _ rfl
    | payload u g => exact go _ rfl
    | index x => exact go _ rfl

section Select

variable {prm : RowParams} {source : Source} {st : State σ} {b : ArrivalAt σ} {v : SValuation}

/-- The place the row's steps lead to from a typed value is the one the acts' path selects
there, and has a typed value. -/
theorem steps_select (laws : StateLaws σ)
    {base kp : KeyedPlace} {steps : List Tree} {path : SPath} {w : Owned} {ty : σ.Ty} {ks : List Place}
    (says : StepsSay prm source base steps path st b v kp) (here : ownedAt b.store base.place = some w)
    (typed : σ.typed w ty = true) (selects : StepsSelected prm source σ ty steps) (leads : (pathTy σ ty path).isSome = true)
    (holds : StepsHold σ (DescribeProof.offsetAt σ st v) w ty path) :
    selectedPlace σ b.store (contentIndex (evalAll σ v st)) ty (.ref base.place ks) (path.canonical st.canon) =
        some kp.place ∧ ∃ c, ownedAt b.store kp.place = some c := by
  obtain ⟨_, more, place, _, row, _⟩ := says
  have got := ownedAt_get here
  obtain ⟨t, c, walk, at_, _⟩ := selects.walk laws typed (row w got) leads holds
  rw [place]
  exact ⟨selected_of_walk here ((walk_renamed path w ty).trans walk), c, owned_of_get (get_part got at_)⟩

/-- An offset within a run selects what the rest of the path selects from the element. -/
theorem selected_element {S : Store} {idx : String → Option Int} {ty el : σ.Ty} {rb : RunBase} {e p : Place}
    {es ks : List Place} {x : String} {tail : SPath} {z : Int} (at_ : idx x = some z) (low : 0 ≤ z) (element : σ.element ty = some el)
    (here : es[z.toNat]? = some e) (rest : selectedPlace σ S idx el (.ref e ks) tail = some p) :
    selectedPlace σ S idx ty (.range rb es ks) (.index x :: tail) = some p := by
  simpa [selectedPlace, at_, low, guard, element, derefStep, here] using rest

end Select

/-! ## A reference -/

/-- A path from a spot of the selected root to each place of the reference. -/
def SpotPaths (σ : StateSetting) (st : State σ) (v : SValuation) (a : ArrivalAt σ)
    (ref : String) (h : Held) (ty : σ.Ty) : Prop :=
  ∀ t, (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)) = [t] →
    ∀ x ∈ h.typedPlaces ty, ∃ u ∈ rootSpots σ st v a t.root, LedFrom σ a.store u.1 u.2 x.1 x.2

theorem spot_present {s : Store} {h : Held} {ty : σ.Ty} (there : ReferentThere σ s ty h) :
    ∀ x ∈ h.typedPlaces ty, (ownedAt s x.1).isSome = true := by
  obtain ⟨w, got, typed⟩ := there
  intro x mem
  cases h with
  | owned _ => cases mem
  | ref p ks =>
    obtain rfl := List.mem_singleton.mp mem
    change ownedAt s p = some w at got
    exact Option.isSome_iff_exists.mpr ⟨w, got⟩
  | range b es ks =>
    obtain ⟨_, _, el, elem, all⟩ := typed
    rw [Held.typedPlaces, elem] at mem
    simp only [Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil] at mem
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp mem
    obtain ⟨u, hu, _⟩ := all p hp
    exact Option.isSome_iff_exists.mpr ⟨u, hu⟩

/-- A place selected from what a reference refers to is the one the reference's selected
target names. -/
theorem is_through (laws : StateLaws σ) {st : State σ} (well : st.WellFormed = true)
    {a : ArrivalAt σ} {v : SValuation} (covers : CoversUnder σ st a v) {ref : String} {path : SPath} {p : Place}
    {u : Owned} {h : Held} {refTy ty : σ.Ty} (content : contentIn (evalAll σ v st) (st.canon ref) = some h)
    (type : st.tyOf (st.canon ref) = some refTy) (refers : σ.referent refTy = some ty)
    (valid : referenceValid st a v ref = true) (source : SelectedSource σ st v a.store ref h ty)
    (kept : TargetKept σ st v ref) (there : ReferentThere σ a.store ty h)
    (paths : st.holdersOf ref = [] → SpotPaths σ st v a ref h ty)
    (selected : selectedPlace σ a.store (contentIndex (evalAll σ v st)) ty h (path.canonical st.canon) = some p)
    (got : ownedAt a.store p = some u)
    (alike : ∀ t, (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)) = [t] →
      PlainAlike σ st v a t path)
    (address : ∀ t, (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)) = [t] →
      t.capture ≠ .plain → (rangeAddress σ st v (st.rangeSource t.root (t.capture.source (st.canon ref)))
          (t.capture.below ++ path.canonical st.canon)).map Prod.fst = some p ∧
        heldWithin σ st v t (t.capture.source (st.canon ref)) = true) :
    (∃ t, (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)) = [t] ∧
        throughPlace σ st v a.store ref t path = some p) ∧
      referenceValid st a v ref = true ∧ TemporaryResolves σ st v a ref := by
  refine ⟨?_, valid, fun unheld h' t' ty' content' type' refers' => ?_⟩
  · obtain ⟨t, one, resolves⟩ := source
    have among : t ∈ (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)) := by
      rw [one]
      exact List.mem_singleton.2 rfl
    obtain ⟨mem, chosen⟩ := List.mem_filter.1 among
    have refers_ : (st.tyOf (st.canon ref)).bind σ.referent = some ty := by rw [type, Option.bind_some, refers]
    refine ⟨t, one, ?_⟩
    by_cases plain : t.capture = .plain
    · exact through_plain laws well covers (targetsOf_ok (wellFormed_iff.1 well) _ _ t mem) plain chosen content
        refers_ resolves selected got (alike t one)
    · obtain ⟨named, within⟩ := address t one plain
      exact through_led plain chosen content refers_ selected named within
  · rw [content] at content'
    cases content'
    rw [type] at type'
    cases type'
    rw [refers] at refers'
    cases refers'
    obtain ⟨t, one, at_⟩ := source
    exact ⟨t, one, at_, kept t one, fun x mem => ⟨spot_present there x mem, paths unheld t one x mem⟩⟩

/-! ## A reference to a number of selected entries -/

/-- The one target the reference selects names the readonly number `w` of a map, which no
path leads to for a write. -/
def NumberRef (σ : StateSetting) (st : State σ) (v : SValuation) (s : Store) (ref : String) (w : EntriesWord) : Prop :=
  ∃ t ver, (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)) = [t] ∧
    t.capture ≠ .plain ∧ t.writable = false ∧ NumberAt st v s ref t [] ver w

/-- A map with its table holds the number there. -/
theorem number_stored {s : Store} {w : EntriesWord} (table : (ownedAt s w.map).any w.inMap = true) :
    ownedAt s w.place = some w.value := by
  obtain ⟨map, stored, inside⟩ := (Option.any_eq_true _ _).1 table
  unfold EntriesWord.inMap at inside
  split at inside
  · change ownedAt s ⟨w.map.root, w.map.path ++ [Layout.lengths, w.count]⟩ = _
    rw [ownedAt_suffix, stored]
    exact eq_of_beq inside
  · cases inside

section Number

variable {st : State σ} {a : ArrivalAt σ} {v : SValuation} {s : Store} {ref : String} {w : EntriesWord}

/-- Such a reference holds the number's place, with the key sets of the selection. -/
theorem NumberRef.content (n : NumberRef σ st v s ref w) : contentIn (evalAll σ v st) (st.canon ref) = some w.held := by
  obtain ⟨_, _, _, _, _, found⟩ := n
  obtain ⟨h, ty, content, _, selected, keys⟩ := found.physical
  have selected : selectedReadPlace σ s (contentIndex (evalAll σ v st)) ty h [] = some w.place := selected
  have none_ : EntriesWord.ofView σ ty h [] = none := by
    have no : σ.entriesLength ty [] = false := Bool.and_false _
    unfold EntriesWord.ofView
    rw [no]
    rfl
  unfold selectedReadPlace at selected
  rw [none_] at selected
  have selected : selectedPlace σ s (contentIndex (evalAll σ v st)) ty h [] = some w.place := selected
  cases h with
  | owned _ => exact nomatch (show (none : Option Place) = some w.place from selected)
  | range _ _ _ => exact nomatch (show (none : Option Place) = some w.place from selected)
  | ref p ks =>
    have here : p = w.place := Option.some.inj (show some p = some w.place from selected)
    have keys : w.keys = ks := keys
    rw [content, here, ← keys]
    rfl

theorem NumberRef.table (n : NumberRef σ st v s ref w) : (ownedAt s w.map).any w.inMap = true := by
  obtain ⟨_, _, _, _, _, found⟩ := n
  exact found.table

theorem _root_.Kernel.PlaceAt.IsNumber.numberRef {q : PlaceAt} (is_ : q.IsNumber st a v w) :
    q.path = [] ∧ ∃ ref, q.through = some ref ∧ NumberRef σ st v a.store ref w := by
  obtain ⟨_, empty, ref, through, t, ver, mark, found⟩ := is_
  exact ⟨empty, ref, through, t, ver, found.one, found.other, mark, found.number⟩

/-- A place that storage paths lead to is no such number. -/
theorem _root_.Kernel.PlaceAt.Is.ordinary {q : PlaceAt} {p : Place} (is_ : q.Is st a v p) (through : q.through = some ref)
    (empty : q.path = []) (n : NumberRef σ st v a.store ref w) : False := by
  obtain ⟨⟨t, one, place⟩, _⟩ := is_.2 ref through
  obtain ⟨t', _, one', _, _, found⟩ := n
  rw [one] at one'
  cases one'
  rw [empty, found.immutable] at place
  cases place

end Number

end FormsProof

namespace DescribeProof

open FormsProof StateProof StateProof.Growing StateProof.ValueActs

section Found

variable {R : Reader} {src : SourceProgram}

/-- A place is found with the keys of the reference it is reached through. -/
theorem Reached.keys {prm : RowParams} {source : Source} {act : ActId} {at_ : PlaceAt} {steps : List Tree}
    {st : State (R.setting src)} {b : ArrivalAt (R.setting src)} {v : SValuation} {kp : KeyedPlace}
    (says : Reached prm source act at_ steps st b v kp) : at_.Keys st v kp.keys := by
  unfold PlaceAt.Keys
  rcases says with ⟨r, direct, _, says⟩ | ⟨ref, through, ⟨p, ks, content, says⟩ |
    ⟨base, es, ks, content, s, rest, i, tail, z, el, _, _, _, _, _, says⟩⟩
  · rw [direct]
    exact says.1
  · rw [through]
    dsimp only
    rw [content]
    exact congrArg some says.1.symm
  · rw [through]
    dsimp only
    rw [content]
    exact congrArg some says.1.symm

/-- A walk through a reference to a number, with no step after it, finds the number. -/
theorem Reached.number {prm : RowParams} {source : Source} {act : ActId} {at_ : PlaceAt} {steps : List Tree}
    {st : State (R.setting src)} {b : ArrivalAt (R.setting src)} {v : SValuation} {kp : KeyedPlace}
    (says : Reached prm source act at_ steps st b v kp) {ref : String} (through : at_.through = some ref)
    (empty : at_.path = []) {w : EntriesWord} (n : NumberRef (R.setting src) st v b.store ref w) :
    kp.place = w.place ∧ kp.keys = w.keys := by
  rcases says with ⟨_, none_, _⟩ | ⟨ref', goes, ⟨p, ks, content, says⟩ | ⟨rb, es, ks, content, _⟩⟩
  · rw [through] at none_
    cases none_
  · rw [through] at goes
    cases goes
    have same : Held.ref w.place w.keys = .ref p ks := Option.some.inj (n.content.symm.trans content)
    injection same with here keys_
    subst here
    subst keys_
    obtain ⟨keys, more, place, _, row, _⟩ := says
    have leads := row _ (ownedAt_get (number_stored n.table))
    rw [empty] at leads
    have none_ : more = [] := by
      cases steps with
      | nil => exact leads.2
      | cons k rest =>
        obtain ⟨_, _, _, _, is, _⟩ := leads
        cases is
    subst none_
    rw [List.append_nil] at place
    exact ⟨place, keys⟩
  · rw [through] at goes
    cases goes
    exact nomatch (show Held.ref w.place w.keys = .range rb es ks from Option.some.inj (n.content.symm.trans content))

/-- What a cut has of an ordinary root a place's steps lead on from: its version and its
typed value, that the setting takes the steps, and that acceptance settled them. -/
structure OwnBase (σ : StateSetting) (prm : RowParams) (source : Source) (act : ActId) (r : String) (steps : List Tree)
    (path : SPath) (st : State σ) (a : ArrivalAt σ) (v : SValuation) (ver : String) (base : σ.Ty) (w : Owned) : Prop where
  own : st.formal? r = none
  direct : RootsMade.PlainRoot r
  version : st.rootVer r = some ver
  type : st.tyOf ver = some base
  placed : v.place r = some (rootPlace act r)
  here : ownedAt a.store (rootPlace act r) = some w
  typed : σ.typed w base = true
  selects : StepsSelected prm source σ base steps
  leads : (pathTy σ base path).isSome = true
  holds : StepsHold σ (offsetAt σ st v) w base path

/-- What a cut has of a reference a place's steps lead on from: that it may be used, that
it refers to typed values and selects one target, that the setting takes the steps and
acceptance settled them, and that the target's address, and the root a parameter's
referent is, name the place its content leads to. -/
structure RefBase (σ : StateSetting) (prm : RowParams) (source : Source) (at_ : PlaceAt) (ref : String)
    (steps : List Tree) (st : State σ) (a : ArrivalAt σ) (v : SValuation) (h : Held) (refTy ty : σ.Ty) : Prop where
  type : st.tyOf (st.canon ref) = some refTy
  refers : σ.referent refTy = some ty
  valid : referenceValid st a v ref = true
  there : ReferentThere σ a.store ty h
  selected : SelectedSource σ st v a.store ref h ty
  kept : TargetKept σ st v ref
  paths : st.holdersOf ref = [] → SpotPaths σ st v a ref h ty
  leads : (pathTy σ ty at_.path).isSome = true
  /-- The steps from a reference to one place. -/
  one : ∀ p ks w, h = .ref p ks → ownedAt a.store p = some w →
    StepsSelected prm source σ ty steps ∧ StepsHold σ (offsetAt σ st v) w ty at_.path
  /-- The steps from an element of a run. -/
  element : ∀ b es ks el i tail z e w, h = .range b es ks → σ.element ty = some el → at_.path = .index i :: tail →
    offsetAt σ st v i = some z → es[z.toNat]? = some e → ownedAt a.store e = some w →
    0 ≤ z ∧ StepsSelected prm source σ el (steps.drop 1) ∧ StepsHold σ (offsetAt σ st v) w el tail
  alike : ∀ t p u, (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)) = [t] →
    selectedPlace σ a.store (contentIndex (evalAll σ v st)) ty h (at_.path.canonical st.canon) = some p →
    ownedAt a.store p = some u → PlainAlike σ st v a t at_.path
  address : ∀ t p u, (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)) = [t] →
    t.capture ≠ .plain →
    selectedPlace σ a.store (contentIndex (evalAll σ v st)) ty h (at_.path.canonical st.canon) = some p →
    ownedAt a.store p = some u →
    (rangeAddress σ st v (st.rangeSource t.root (t.capture.source (st.canon ref)))
      (t.capture.below ++ at_.path.canonical st.canon)).map Prod.fst = some p
  within : ∀ t, (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)) = [t] →
    t.capture ≠ .plain → heldWithin σ st v t (t.capture.source (st.canon ref)) = true
  root : ∀ r p u, at_.root = some r →
    selectedPlace σ a.store (contentIndex (evalAll σ v st)) ty h (at_.path.canonical st.canon) = some p →
    ownedAt a.store p = some u → placeUnder σ st v r at_.path = some p

/-- What a walk from a reference finds is what the acts' path selects from the
reference's content. -/
theorem RefBase.found {σ : StateSetting} (laws : StateLaws σ) {prm : RowParams} {source : Source} {at_ : PlaceAt} {ref : String}
    {steps : List Tree} {st : State σ} {a : ArrivalAt σ} {v : SValuation} {h : Held} {refTy ty : σ.Ty}
    (base : RefBase σ prm source at_ ref steps st a v h refTy ty) {kp : KeyedPlace}
    (says : (∃ p ks, h = .ref p ks ∧ StepsSay prm source { place := p, keys := ks } steps at_.path st a v kp) ∨
      ∃ b es ks, h = .range b es ks ∧ ∃ s rest i tail z el, steps = s :: rest ∧ at_.path = .index i :: tail ∧
        contentIn (evalAll σ v st) (st.canon i) = some (.owned (.int 64 false z)) ∧ ValueTyped st v i ∧
          es[z.toNat]? = some el ∧
          StepsSay prm source { place := el, keys := ks } rest tail st a v kp) :
    selectedPlace σ a.store (contentIndex (evalAll σ v st)) ty h (at_.path.canonical st.canon) = some kp.place ∧
      ∃ c, ownedAt a.store kp.place = some c := by
  rcases says with ⟨p, ks, rfl, says⟩ | ⟨b, es, ks, rfl, s, rest, i, tail, z, e, split, path, offset, _, at_e, says⟩
  · obtain ⟨w, here, typed⟩ := base.there
    have here : ownedAt a.store p = some w := here
    obtain ⟨selects, holds⟩ := base.one p ks w rfl here
    exact steps_select laws says here (typedHeld_owned (show typedHeld σ (.owned w) ty = true from typed)) selects base.leads holds
  · obtain ⟨_, _, _, _, el, element, each⟩ := base.there
    obtain ⟨w, here, typed⟩ := each e (List.mem_of_getElem? at_e)
    have index : offsetAt σ st v i = some z := by
      unfold offsetAt contentIndex contentValue
      rw [offset]
    obtain ⟨low, selects, holds⟩ := base.element b es ks el i tail z e w rfl element path index at_e here
    rw [split] at selects
    have leads := base.leads
    rw [path] at leads ⊢
    simp only [pathTy, element, Option.bind_some] at leads
    obtain ⟨found, value⟩ := steps_select laws (ks := ks) says here (typedHeld_owned typed) selects leads holds
    exact ⟨selected_element index low element at_e found, value⟩

/-- A place exists in the store, or holds a value of its own there. A row that reads the
place has the first, and the premise of a measure read of no place gives the second. -/
def PlaceThere (s : Store) (p : Place) : Prop := s.placeExists p = true ∨ ∃ u, s.get? p = some (.owned u)

/-- The place a root stands for is a whole storage. -/
theorem rootPlace_whole (act : ActId) (r : String) : ∃ root, rootPlace act r = ⟨root, []⟩ := by
  cases constant : constantOfRoot r with
  | none => exact ⟨.binding act r, rootPlace_binding act constant⟩
  | some c => exact ⟨.constant c, rootPlace_of act constant⟩

/-- Where an ordinary root holds no value of its own, as where it holds a reference or has
been moved from, a place that is there and starts from it is the root itself. -/
theorem StepsSay.whole {σ : StateSetting} {prm : RowParams} {source : Source} {act : ActId} {r : String}
    {steps : List Tree} {path : SPath} {st : State σ} {a : ArrivalAt σ} {v : SValuation} {kp : KeyedPlace}
    (says : StepsSay prm source { place := rootPlace act r } steps path st a v kp)
    (there : PlaceThere a.store kp.place) (empty : ownedAt a.store (rootPlace act r) = none) :
    path = [] ∧ kp.place = rootPlace act r := by
  obtain ⟨_, more, place, whole, _⟩ := says
  obtain ⟨root, eq⟩ := rootPlace_whole act r
  dsimp only at place
  rw [eq] at place empty ⊢
  rw [place] at there
  have none_ : more = [] := by
    cases more with
    | nil => rfl
    | cons i rest =>
      obtain ⟨w, here⟩ : ∃ w, a.store.get? ⟨root, []⟩ = some (.owned w) := by
        rcases there with there | ⟨u, got⟩
        · exact RowLastBinding.owned_prefix (p := i :: rest) there 0 (Nat.zero_lt_succ _)
        · obtain ⟨w, here, _⟩ := rel_get?_owned got
          exact ⟨w, here⟩
      rw [owned_of_get here] at empty
      cases empty
  subst none_
  exact ⟨whole rfl, place⟩

/-- The place a walk finds is the one its acts name. -/
theorem Reached.is (laws : StateLaws (R.setting src)) {prm : RowParams}
    {source : Source} {act : ActId}
    {at_ : PlaceAt} {steps : List Tree} {st : State (R.setting src)} (well : st.WellFormed = true)
    {a : ArrivalAt (R.setting src)} {v : SValuation} (covers : CoversUnder (R.setting src) st a v) {kp : KeyedPlace}
    (says : Reached prm source act at_ steps st a v kp) (there : PlaceThere a.store kp.place)
    (root_ : at_.through = none → ∀ r, at_.root = some r → st.formal? r = none ∧ RootsMade.PlainRoot r ∧
      (st.rootVer r).isSome = true ∧ v.place r = some (rootPlace act r))
    (direct : at_.through = none → ∀ r, at_.root = some r → ∀ w, ownedAt a.store (rootPlace act r) = some w →
      ∃ ver base, OwnBase (R.setting src) prm source act r steps at_.path st a v ver base w)
    (through : ∀ ref h, at_.through = some ref → contentIn (evalAll (R.setting src) v st) (st.canon ref) = some h →
      ∃ refTy ty, RefBase (R.setting src) prm source at_ ref steps st a v h refTy ty) : at_.Is st a v kp.place := by
  have by_ref : ∀ ref h, at_.through = some ref → contentIn (evalAll (R.setting src) v st) (st.canon ref) = some h →
      ((∃ p ks, h = .ref p ks ∧ StepsSay prm source { place := p, keys := ks } steps at_.path st a v kp) ∨
        ∃ b es ks, h = .range b es ks ∧ ElementSays prm source es ks steps at_.path st a v kp) →
      at_.Is st a v kp.place := by
    intro ref h goes content says
    obtain ⟨refTy, ty, base⟩ := through ref h goes content
    obtain ⟨selected, u, got⟩ := base.found laws says
    refine ⟨fun r root => ⟨base.root r _ u root selected got, fun none_ => ?_⟩, fun ref' goes' => ?_⟩
    · rw [goes] at none_
      cases none_
    · rw [goes] at goes'
      cases goes'
      exact is_through laws well covers content base.type base.refers base.valid base.selected base.kept base.there base.paths selected got
        (fun t one => base.alike t _ u one selected got) fun t one other => ⟨base.address t _ u one other selected got, base.within t one other⟩
  rcases says with ⟨r, none_, root, says⟩ | ⟨ref, goes, ⟨p, ks, content, says⟩ | ⟨b, es, ks, content, says⟩⟩
  · cases empty : ownedAt a.store (rootPlace act r) with
    | none =>
      obtain ⟨own, plain, version, placed⟩ := root_ none_ r root
      obtain ⟨ver, at_ver⟩ := Option.isSome_iff_exists.1 version
      obtain ⟨path, place⟩ := says.whole there empty
      refine ⟨fun r' root' => ?_, fun ref goes => ?_⟩
      · rw [root] at root'
        cases root'
        refine ⟨?_, fun _ => plain⟩
        rw [path, place]
        show placeAtPath (R.setting src) st v r [] = some (rootPlace act r)
        unfold placeAtPath
        rw [placed, at_ver]
        dsimp only
        rw [unprojected own]
        rfl
      · rw [none_] at goes
        cases goes
    | some w =>
    obtain ⟨ver, base, own⟩ := direct none_ r root w empty
    obtain ⟨selected, u, got⟩ := steps_select laws (ks := []) says own.here own.typed own.selects own.leads own.holds
    refine ⟨fun r' root' => ?_, fun ref goes => ?_⟩
    · rw [root] at root'
      cases root'
      exact ⟨own_placed laws covers own.own own.version own.type own.placed selected got, fun _ => own.direct⟩
    · rw [none_] at goes
      cases goes
  · exact by_ref ref _ goes content (.inl ⟨p, ks, rfl, says⟩)
  · exact by_ref ref _ goes content (.inr ⟨b, es, ks, rfl, says⟩)

end Found

end DescribeProof

end Kernel
