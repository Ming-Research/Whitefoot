module

public import Whitefoot.DescribeProof.Expressions.ExchangeThrough
public import Whitefoot.DescribeProof.Expressions.ReachedBase
public import Whitefoot.DescribeProof.Expressions.ReadRoutes
public import Whitefoot.DescribeProof.HeldReferences.KeptContent
public import Whitefoot.DescribeProof.HeldReferences.TypedRuns

/-!
# The elements of the run an operand goes on from

The acts of a place below a range step name a run and go on from it. The run that name
holds at the end is the one its forming act captured (`run_captured`), and each element
is a slot of the place the run was formed of (`formRange_elements`). Where that place has its
type, so has each element (`slots_typed`), and then so does what a path selects from the
run (`run_same`).
-/

@[expose] public section


namespace Kernel
namespace DescribeProof

open StateProof StateProof.Growing StateProof.Extend StateProof.ValueActs HeldReferences

namespace RowReach

theorem size_canonical (f : String → String) : ∀ path : SPath, size (path.canonical f) = size path
  | [] => rfl
  | .index _ :: tail => by
    show 2 + size (SPath.canonical tail f) = 2 + size tail
    rw [size_canonical f tail]
  | .field _ :: tail => by
    show 1 + size (SPath.canonical tail f) = 1 + size tail
    rw [size_canonical f tail]
  | .payload _ _ :: tail => by
    show 1 + size (SPath.canonical tail f) = 1 + size tail
    rw [size_canonical f tail]

/-- The names of a path's offsets say nothing of how far it leads. -/
theorem Reached.canonical {h : Held} {path : SPath} {a : Place} (f : String → String) (row : Reached h path a) :
    Reached h (path.canonical f) a := by
  rcases row with ⟨g, ks, rel, same, at_, long, slot⟩ | ⟨b, es, ks, i, tail, e, rel, same, split, mem, at_, long⟩
  · refine .inl ⟨g, ks, rel, same, at_, long.trans (size_canonical f path).symm, fun i tail eq => ?_⟩
    cases path with
    | nil => cases eq
    | cons s rest =>
      cases s with
      | index j => exact slot j rest rfl
      | field _ => cases eq
      | payload _ _ => cases eq
  · subst split
    exact .inr ⟨b, es, ks, f i, SPath.canonical tail f, e, rel, same, rfl, mem, at_, long.trans (size_canonical f tail).symm⟩

end RowReach

namespace SelectedTypes

open RowReach StateProof.Writes ReferencesSelect

variable {σ : StateSetting} {Ty : Type} {sp : SourceStateParams σ} {tc : TypeCells Ty} {ownType placeTy : σ.Ty → Option Ty}
  {T : Root → Option σ.Ty} {idx : String → Option Int}

/-- An element of a value that has a type of chapter 7 has one too. -/
theorem element_has (types : TypesMatch sp tc ownType) (within : StepsWithin σ tc placeTy) {t l : σ.Ty} {v : Ty}
    (here : Same ownType placeTy t v) (elem : σ.element t = some l) : ∃ v', Same ownType placeTy l v' := by
  obtain ⟨own, placed⟩ := here
  obtain ⟨v₁, known, names⟩ := types.elements t l v own elem
  obtain ⟨v', is, _, at_⟩ := within t v none _ _ placed (.slot 0 l elem)
  rcases at_ with ⟨_, _, none_, _⟩ | ⟨_, _, names'⟩
  · rw [none_] at names
    cases names
  · exact ⟨v₁, known, is.trans (names'.symm.trans names)⟩

/-- A slot is two parts below its base. -/
theorem slot_size (types : TypesMatch sp tc ownType) (within : StepsWithin σ tc placeTy) {t l : σ.Ty} {v : Ty}
    (here : Same ownType placeTy t v) (elem : σ.element t = some l) (k : Nat) :
    (σ.toRelSetting.slotPath t k).length = 2 := by
  obtain ⟨own, placed⟩ := here
  obtain ⟨_, _, names⟩ := types.elements t l v own elem
  obtain ⟨_, _, _, at_⟩ := within t v none _ _ placed (.slot k l elem)
  rcases at_ with ⟨_, _, none_, _⟩ | ⟨_, is, _⟩
  · rw [none_] at names
    cases names
  · rw [is]
    rfl

/-- The base of a run formed below a root the source knows has its type, where the row comes
from the reference to a place below an element. -/
theorem known_base (types : TypesMatch sp tc ownType) (within : StepsWithin σ tc placeTy) (law : LawfulCells tc)
    {w e : Store} {top t u el : σ.Ty} {h source : Held} {front path tail : SPath}
    {i : String} {b x pl : Place} {k : Nat}
    (here : ∀ x ∈ h.typedPlaces t, x.1.covers pl = true → TypedHere σ tc ownType placeTy T e x.1 x.2)
    (row : RowReach.Reached h (path ++ .index i :: tail) pl) (some_ : path ≠ [])
    (sel : selectedPlace σ w idx top source (front ++ path) = some b) (fields : KnownReferents.Unindexed front)
    (type : pathTy σ top front = some t) (last : pathTy σ t path = some u) (elem : σ.element u = some el)
    (slot : x = b.below (σ.toRelSetting.slotPath u k))
    (over : x.covers pl = true)
    (deep : ∀ v, Same ownType placeTy el v → pl.path.length = x.path.length + size tail) (tags : TagsAbove w e b) :
    TypedHere σ tc ownType placeTy T e b u := by
  subst slot
  refine base_typed types within law here row some_ sel fields type last
    (covers_through (below_covers _ _) over) (fun v same => ?_) tags
  obtain ⟨v', one⟩ := element_has types within same elem
  have deep := deep v' one
  have two := slot_size types within same elem k
  show pl.path.length = b.path.length + (2 + size tail)
  simp only [Place.below, List.length_append, two] at deep
  omega

/-- What the acts name through a run has one type with the place, where the run's element that the
path goes through has the type of the run's elements. -/
theorem run_same (laws : StateLaws σ) [DecidableEq Ty] {rt : Root → Option Ty} (types : TypesMatch sp tc ownType)
    (within : StepsWithin σ tc placeTy) (law : LawfulCells tc) (cover : StepsCover σ tc placeTy) (beside : WordsApart σ)
    (roots : WaysKept.RootsMatch placeTy rt T) {w e : Store} {target el ty : σ.Ty} {b : RunBase} {es ks : List Place}
    {path : SPath} {pl : Place} {want : Ty} (sel : selectedPlace σ w idx target (.range b es ks) path = some pl)
    (elem : σ.element target = some el) (last : pathTy σ target path = some ty)
    (each : ∀ i tail x, path = .index i :: tail → x ∈ es → selectedPlace σ w idx el (.ref x []) tail = some pl →
      TypedHere σ tc ownType placeTy T e x el)
    (tags : TagsAbove w e pl) (placed : RowEdit.selectionPlaced tc e rt want (.one pl) = true) :
    Same ownType placeTy ty want := by
  obtain ⟨i, tail, z, el', x, rfl, _, _, elem', at_, goes⟩ := selected_run.1 sel
  obtain rfl : el = el' := Option.some.inj (elem.symm.trans elem')
  have typed := each i tail x rfl (List.mem_of_getElem? at_) goes
  have last : pathTy σ el tail = some ty := by simpa only [pathTy, elem, Option.bind_some] using last
  refine (TypedHere.selected types within law (h := .ref x []) (fun y mem _ => ?_) goes last tags).same laws cover beside
    roots placed
  obtain rfl := List.mem_singleton.1 mem
  exact typed

/-- The slots of a place that has its type have the type of its elements. -/
theorem slots_typed (types : TypesMatch sp tc ownType) (within : StepsWithin σ tc placeTy) (law : LawfulCells tc)
    {e : Store} {b x : Place} {t l : σ.Ty} (here : TypedHere σ tc ownType placeTy T e b t) (elem : σ.element t = some l)
    (slot : ∃ k, x = b.below (σ.toRelSetting.slotPath t k)) : TypedHere σ tc ownType placeTy T e x l := by
  obtain ⟨k, rfl⟩ := slot
  exact here.slot types within law elem k

end SelectedTypes

/-! ## The run its forming act captured -/

section Formed

variable {σ : StateSetting} {S : State σ} {v w : SValuation} {a c : ArrivalAt σ}

/-- The name an act gives a run holds the run of the act's valuation. -/
theorem run_captured (laws : StateLaws σ) (wf : S.WellFormed = true) {act : Act σ} (formed : act.formedIn S = true)
    (quiet : act.quiet = true) (output : ActOutput S act v w) {name : String} {ts : List RefTarget} {t : σ.Ty}
    (node : (S.perform act).node? name = some ⟨name, .val (.ref ts), t⟩) (runs : ∀ tg ∈ ts, tg.capture.isRun = true)
    {g : Held} (own : v.own name = some g) :
    (S.perform act).has name = true ∧ (S.perform act).canon name = name ∧
      ∀ h, contentIn (evalAll σ w (S.perform act)) name = some h → h = g := by
  have well := (perform_quiet laws (wellFormed_iff.1 wf) act formed quiet).2.wellFormed
  have mem := (node?_mem node).1
  have has_ : (S.perform act).has name = true := has_of_mem mem
  refine ⟨has_, canon_of_has well has_, fun h content => ?_⟩
  have isVal : (S.perform act).isVal name = true := isVal_iff.2 ⟨_, _, node, rfl⟩
  have value := val_content well mem rfl ((output.2 name isVal).trans content)
  unfold nodeContent at value
  dsimp only at value
  split at value
  · next tg found => exact given_run (runs tg (List.mem_of_find?_eq_some found)) own value
  · cases value

/-- The name of a run formed below a root holds the run the act captured. -/
theorem formRange_given (laws : StateLaws σ) (wf : S.WellFormed = true) {name len root lo hi : String} {path : SPath}
    {mode : RangeMode} {parent : Option String} {t : σ.Ty} {e : Term}
    (formed : (Act.formRange name len root path t (.interval mode lo hi parent) e : Act σ).formedIn S = true)
    (taken : ActTaken σ S v a c (.formRange name len root path t (.interval mode lo hi parent) e))
    (output : ActOutput S (.formRange name len root path t (.interval mode lo hi parent) e) v w) {g : Held}
    (own : v.own name = some g) :
    let N := S.perform (.formRange name len root path t (.interval mode lo hi parent) e)
    N.has name = true ∧ N.canon name = name ∧ ∀ h, contentIn (evalAll σ w N) name = some h → h = g := by
  have ok := formed
  simp only [Act.formedIn, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨fresh, _⟩, ne⟩, _⟩, _⟩, _⟩, _⟩ := ok
  obtain ⟨_, ver, _, _, _, _, _, _, hr, _⟩ := rangeAt_parts taken.2.2.1
  have node : (S.perform (.formRange name len root path t (.interval mode lo hi parent) e)).node? name =
      some ⟨name, .val (.ref [⟨[], root, ver, path.canonical S.canon, (Capture.interval mode lo hi parent).canonical S.canon,
        S.projectionOf root, none, false, false, (S.formal? root).isNone⟩]), t⟩ := by
    show (S.formRange name len root path t (.interval mode lo hi parent) (S.canonTerm e)).node? name = _
    unfold State.formRange
    rw [hr]
    exact RootTypes.node_formed (fresh_name fresh) (bne_iff_ne.1 ne) _ _ _ _ _ _ _ _
  refine run_captured laws wf formed rfl output node (fun tg mem => ?_) own
  rw [List.mem_singleton.1 mem]
  rfl

/-- What a name of a run holds is a run. -/
theorem run_content (wf : S.WellFormed = true) {name : String} {t : σ.Ty} (has : RootTypes.HasRun S name t) {h : Held}
    (content : contentIn (evalAll σ v S) (S.canon name) = some h) : ∃ b es ks, h = .range b es ks := by
  obtain ⟨_, ts, t', node, _, runs⟩ := has
  have mem := (node?_mem node).1
  rw [canon_of_has wf (has_of_mem mem)] at content
  have value := val_content wf mem rfl content
  unfold nodeContent at value
  dsimp only at value
  split at value
  · next tg found =>
    unfold RefTarget.given at value
    rw [ite_eq_left (runs tg (List.mem_of_find?_eq_some found))] at value
    split at value
    · next b es ks _ =>
      split at value
      · exact ⟨b, es, ks, (Option.some.inj value).symm⟩
      · cases value
    · cases value
  · cases value

/-- Each element of a run formed below a root's path is a slot of the place the path leads to. -/
theorem formRange_elements {name len root lo hi : String} {path : SPath} {mode : RangeMode} {t : σ.Ty} {e : Term}
    (taken : ActTaken σ S v a c (.formRange name len root path t (.interval mode lo hi none) e)) :
    ∃ ver top base el source b es ks, S.rootVer root = some ver ∧ S.tyOf ver = some top ∧
      pathTy σ top path = some base ∧ σ.element base = some el ∧ (σ.referent t).bind σ.element = some el ∧
      rootSource S a root = some source ∧
      (path = [] ∧ a.place root = some b.toPlace ∨
        path ≠ [] ∧ selectedPlace σ a.store (contentIndex (evalAll σ v S)) top source (path.canonical S.canon) =
          some b.toPlace) ∧
      v.own name = some (.range b es ks) ∧ ∀ x ∈ es, ∃ k, x = b.toPlace.below (σ.toRelSetting.slotPath base k) := by
  obtain ⟨_, _, ranged, slots, _⟩ := taken
  obtain ⟨tc, ver, bt, p, source, b0, g, _, hr, hbt, at_, hs, hb, _, own, target, _, _, _, captured⟩ := rangeAt_parts ranged
  obtain ⟨top, hty, _⟩ := Option.bind_eq_some_iff.1 hbt
  obtain ⟨⟨base, el, b, es, ks, versioned, elemB, elemT, run, each⟩, _⟩ := slots fun _ _ _ _ parent => by cases parent
  obtain ⟨ver', top', hr', hty', way⟩ := versionType_spec versioned
  obtain rfl : ver = ver' := Option.some.inj (hr.symm.trans hr')
  obtain rfl : top = top' := Option.some.inj (hty.symm.trans hty')
  obtain rfl : g = .range b es ks := Option.some.inj (own.symm.trans run)
  obtain rfl : b0 = b.toPlace := by
    have h : captureTyped σ target (some mode) a.store b0 (.range b es ks) = true := captured
    simp only [captureTyped, Bool.and_eq_true, beq_iff_eq] at h
    exact h.1.1.1.2
  refine ⟨ver, top, base, el, source, b, es, ks, hr, hty, way, elemB, elemT, hs, ?_, run, each⟩
  unfold runBase at hb
  by_cases empty : path = []
  · subst empty
    rw [ite_eq_left (show (SPath.canonical ([] : SPath) S.canon).isEmpty = true from rfl)] at hb
    exact .inl ⟨rfl, at_.trans hb⟩
  · rw [ite_eq_right (show ¬ (path.canonical S.canon).isEmpty = true from
      fun e => empty (StateProof.canonical_nil (List.isEmpty_iff.1 e))), hty, Option.bind_some] at hb
    exact .inr ⟨empty, hb⟩

/-- A part of a run is the place its path selects from the run, and the name given to the part
refers to it. -/
theorem refPart_of_run (laws : StateLaws σ) (wf : S.WellFormed = true) {name ref : String} {path : SPath}
    {t tr : σ.Ty} (formed : (Act.refPart name ref path t : Act σ).formedIn S = true)
    (run : RootTypes.HasRun S ref tr) (starts : State.startsAtOffset path = true)
    (taken : ActTaken σ S v a c (.refPart name ref path t)) (output : ActOutput S (.refPart name ref path t) v w) :
    let N := S.perform (.refPart name ref path t)
    ∃ g target ub p, contentIn (evalAll σ v S) (S.canon ref) = some g ∧ σ.referent tr = some target ∧
      σ.referent t = some ub ∧
      selectedPlace σ a.store (contentIndex (evalAll σ v S)) target g (path.canonical S.canon) = some p ∧
      pathTy σ target (path.canonical S.canon) = some ub ∧ N.has name = true ∧ N.canon name = name ∧
      N.tyOf name = some t ∧ ∀ h, contentIn (evalAll σ w N) name = some h → ∃ ks, h = .ref p ks := by
  have ok := formed
  simp only [Act.formedIn, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨fresh, isRef⟩, sub⟩, _⟩, _⟩, each⟩ := ok
  obtain ⟨_, _, _, tg, p, one, place, _, _, _⟩ := id taken
  have canon : S.canon (S.canon ref) = S.canon ref := canon_of_has wf (has_of_isVal isRef)
  obtain ⟨typed, ts, ty', found, _, runs⟩ := run
  have mem := (node?_mem found).1
  have targets : S.targetsOf S.nodes.length ref = ts := ReadKey.targetsOf_node wf mem
  have among : tg ∈ S.targetsOf S.nodes.length ref :=
    (List.mem_filter.1 (show tg ∈ (S.targetsOf S.nodes.length ref).filter (RefTarget.selected v (evalAll σ v S)) by
      rw [one]; exact List.mem_cons_self)).1
  have isRun : tg.capture.isRun = true := runs tg (targets ▸ among)
  obtain ⟨i, rest, rfl⟩ : ∃ i rest, path = .index i :: rest := by
    cases path with
    | nil => cases starts
    | cons s rest =>
      cases s with
      | index i => exact ⟨i, rest, rfl⟩
      | field | payload => cases starts
  have part_ : (((S.tyOf (S.canon ref)).bind σ.referent).any fun ty =>
      σ.entriesLength ty (SPath.canonical (.index i :: rest) S.canon)) = false := by
    refine Bool.eq_false_iff.2 fun yes => ?_
    obtain ⟨_, _, yes⟩ := (Option.any_eq_true _ _).1 yes
    have e : (SStep.index (S.canon i) :: SPath.canonical rest S.canon : SPath) = [.field "len"] := (entries_path yes).1
    cases e
  have through := readPlace_run canon isRun part_ (List.cons_ne_nil _ _) place
  obtain ⟨g, tr', target, content, typed', refers, sel⟩ := HeldReferences.through_parts through
  obtain rfl : tr' = tr := Option.some.inj (typed'.symm.trans typed)
  have formedOne := (Bool.and_eq_true_iff.1 (List.all_eq_true.1 each tg among)).2
  obtain ⟨raw, isRaw, placed⟩ := (Option.any_eq_true _ _).1 formedOne
  unfold State.partTarget at isRaw
  obtain ⟨ver, hr, eqRaw⟩ := Option.map_eq_some_iff.1 isRaw
  obtain ⟨part, isPart⟩ : ∃ part, S.partTarget (S.canon ref) (SPath.canonical (.index i :: rest) S.canon) tg = some part := by
    unfold State.partTarget
    rw [hr]
    exact ⟨_, rfl⟩
  have changed : ∀ x ∈ S.targetsOf S.nodes.length ref, ∀ y,
      S.partTarget (S.canon ref) (SPath.canonical (.index i :: rest) S.canon) x = some y →
      y.selected v (evalAll σ v S) = x.selected v (evalAll σ v S) := by
    intro x _ y e
    unfold State.partTarget at e
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 e
    split <;> rfl
  have node : (⟨name, .val (.ref ((S.targetsOf S.nodes.length ref).filterMap
      (S.partTarget (S.canon ref) (SPath.canonical (.index i :: rest) S.canon)))), t⟩ : SNode σ) ∈
        (S.perform (.refPart name ref (.index i :: rest) t)).nodes := by
    show _ ∈ (S.addValue name (.ref ((S.targetsOf S.nodes.length ref).filterMap
      (S.partTarget (S.canon ref) (SPath.canonical (.index i :: rest) S.canon)))) t).nodes
    rw [addValue_new_nodes _ _ _ _ (fresh_name fresh).new]
    exact List.mem_cons_self
  obtain ⟨q, well⟩ := perform_quiet laws (wellFormed_iff.1 wf) _ formed rfl
  have has_ := has_of_mem node
  have isVal : (S.perform (.refPart name ref (.index i :: rest) t)).isVal name = true :=
    isVal_iff.2 ⟨_, _, node?_of_mem (wf_parts well.wellFormed).1 node, rfl⟩
  have at_ := Writes.throughPlace_at through
  have source : (S.tyOf (S.canon ref)).bind σ.referent = some target := by rw [typed', Option.bind_some, refers]
  have asPart := isPart
  unfold State.partTarget at isPart
  obtain ⟨ver', hr', eq⟩ := Option.map_eq_some_iff.1 isPart
  obtain rfl := Option.some.inj (hr.symm.trans hr')
  obtain ⟨ub, refersB, typedMore, holds⟩ : ∃ ub, σ.referent t = some ub ∧
      pathTy σ target (SPath.canonical (.index i :: rest) S.canon) = some ub ∧
      ∀ h, part.given σ v (evalAll σ v S) S.tyOf name = some h → ∃ ks, h = .ref p ks := by
    cases cap : tg.capture with
    | plain =>
      rw [cap] at isRun
      cases isRun
    | element =>
      rw [cap] at isRun
      cases isRun
    | _ =>
      rw [cap] at eq eqRaw
      dsimp only at eq eqRaw
      subst eqRaw
      obtain ⟨r, at_⟩ : ∃ r, rangeAddress σ S v (S.rangeSource tg.root (S.canon ref))
          (SPath.canonical (.index i :: rest) S.canon) = some (p, r) := by
        rcases at_ with ⟨plain, _⟩ | ⟨_, _, r, at_⟩
        · rw [cap] at plain
          simp at plain
        · rw [cap] at at_
          exact ⟨r, at_⟩
      unfold State.placeFormed at placed
      dsimp only at placed
      rw [Bool.and_eq_true] at placed
      have full := HeldReferences.element_typed placed.2 rfl source (selected_written laws sel)
      obtain ⟨_, _, same⟩ := (Option.any_eq_true _ _).1 full
      obtain ⟨ub, refersB, _⟩ := (Option.any_eq_true _ _).1 same
      refine ⟨ub, refersB, ?_, fun h given => ?_⟩
      · rw [pathTy_canonical]
        exact any_typed laws full refersB
      · subst eq
        exact given_part (par := S.canon ref) (below := SPath.canonical (.index i :: rest) S.canon) (t := { tg with
            ver := ver, capture := .element (S.canon ref) (SPath.canonical (.index i :: rest) S.canon),
            projection := S.projectionOf tg.root, entriesLength := _ }) rfl rfl hr canon at_ given
  refine ⟨g, target, ub, p, content, refers, refersB, sel, typedMore, has_, canon_of_has well.wellFormed has_,
    tyOf_of_mem (wf_parts well.wellFormed).1 node, fun h content => holds h ?_⟩
  refine given_of_node wf well.wellFormed q.adds.nodes node (output.2 name isVal).symm
    (partTarget_ok (wellFormed_iff.1 wf) isRef sub) ?_ content
  rw [filter_changed changed, one, List.filterMap_cons_some asPart]
  rfl

/-- A run taken of a reference to one place has slots of that place for its elements. -/
theorem slice_of_place (laws : StateLaws σ) (wf : S.WellFormed = true) {name len ref lo hi : String} {mode : RangeMode}
    {t t0 ub : σ.Ty} {e : Term} (formed : (Act.slice name len ref mode lo hi t e : Act σ).formedIn S = true)
    (typed : S.tyOf (S.canon ref) = some t0) (refers : σ.referent t0 = some ub) {p : Place}
    (content : ∀ h, contentIn (evalAll σ v S) (S.canon ref) = some h → ∃ ks, h = .ref p ks)
    (taken : ActTaken σ S v a c (.slice name len ref mode lo hi t e))
    (output : ActOutput S (.slice name len ref mode lo hi t e) v w) :
    let N := S.perform (.slice name len ref mode lo hi t e)
    ∃ el b es js, σ.element ub = some el ∧ (σ.referent t).bind σ.element = some el ∧
      (∀ x ∈ es, ∃ k, x = p.below (σ.toRelSetting.slotPath ub k)) ∧ N.has name = true ∧ N.canon name = name ∧
      ∀ h, contentIn (evalAll σ w N) name = some h → h = .range b es js := by
  have ok := formed
  simp only [Act.formedIn, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨fresh, _⟩, ne⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := ok
  have node : (S.perform (.slice name len ref mode lo hi t e)).node? name = some ⟨name, .val (.ref
      ((S.targetsOf S.nodes.length ref).filterMap (S.sliceTarget (S.canon ref) mode (S.canon lo) (S.canon hi)))), t⟩ :=
    RootTypes.node_formed (fresh_name fresh) (bne_iff_ne.1 ne) _ _ _ _ _ _ _ _
  obtain ⟨_, _, sliced, slots⟩ := id taken
  obtain ⟨tc, b, es, js, cells, run, own⟩ : ∃ tc b es js, σ.rangeCells = some tc ∧
      runPartOf tc a.store ((S.tyOf (S.canon ref)).bind σ.referent) mode (contentIn (evalAll σ v S)) (S.canon ref)
        (S.canon lo) (S.canon hi) = some (.range b es js) ∧ v.own name = some (.range b es js) := by
    unfold sliceAt at sliced
    dsimp only at sliced
    split at sliced
    · next target b es js _ run =>
      obtain ⟨tc, cells, run⟩ := Option.bind_eq_some_iff.1 run
      simp only [Bool.and_eq_true] at sliced
      exact ⟨tc, b, es, js, cells, run, sameHeld_eq sliced.1.2⟩
    · cases sliced
  obtain ⟨b1, es1, js1, l, h1, eqRun, _, _, _, _, from_⟩ := runPartOf_parts laws cells run
  obtain ⟨rfl, rfl, rfl⟩ := Held.range.inj eqRun
  have place : b.toPlace = p := by
    rcases from_ with ⟨_, _, other, _⟩ | ⟨here, _⟩
    · obtain ⟨_, eq⟩ := content _ other
      cases eq
    · obtain ⟨_, eq⟩ := content _ here
      exact (Held.ref.inj eq).1
  obtain ⟨⟨ty1, el, b2, es2, js2, eq1, elem0, elem, own', below⟩, _⟩ := slots fun _ _ _ eq => by
    obtain ⟨_, eq⟩ := content _ eq
    cases eq
  obtain ⟨rfl, rfl, rfl⟩ := Held.range.inj (Option.some.inj (own.symm.trans own'))
  rw [typed, Option.bind_some, refers] at eq1
  obtain rfl := Option.some.inj eq1
  refine ⟨el, b, es, js, elem0, elem, fun x mem => ?_, run_captured laws wf formed rfl output node (fun tg mem => ?_) own⟩
  · rw [← place]
    exact below x mem
  · obtain ⟨_, _, eq⟩ := List.mem_filterMap.1 mem
    unfold State.sliceTarget at eq
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 eq
    rfl

/-- A run formed of a part of another: the part is the place its path selects from the other
run, and the new run's elements are slots of that place. Both names hold the same at the end. -/
theorem run_below_run (laws : StateLaws σ) (wf : S.WellFormed = true) {inner base name len lo hi : String}
    {path : SPath} {mode : RangeMode} {baseTy t tr : σ.Ty} {e : Term}
    (good : S.actsFormed [.refPart base inner path baseTy, .slice name len base mode lo hi t e] = true)
    (run : RootTypes.HasRun S inner tr) (starts : State.startsAtOffset path = true) {prior out : SValuation → Prop}
    (taken : ActsTaken σ S [.refPart base inner path baseTy, .slice name len base mode lo hi t e] a c prior out)
    (holds : out w) :
    let N := S.applyAll [.refPart base inner path baseTy, .slice name len base mode lo hi t e]
    ∃ idx r0 rs rks target ub el p b es js,
      contentIn (evalAll σ w N) (S.canon inner) = some (.range r0 rs rks) ∧ S.has inner = true ∧
      N.has (S.canon inner) = true ∧ σ.referent tr = some target ∧
      selectedPlace σ a.store idx target (.range r0 rs rks) (path.canonical S.canon) = some p ∧
      pathTy σ target (path.canonical S.canon) = some ub ∧ σ.element ub = some el ∧
      (σ.referent t).bind σ.element = some el ∧ (∀ x ∈ es, ∃ k, x = p.below (σ.toRelSetting.slotPath ub k)) ∧
      N.has name = true ∧ N.canon name = name ∧
      ∀ h, contentIn (evalAll σ w N) name = some h → h = .range b es js := by
  obtain ⟨formedA, rest⟩ := Bool.and_eq_true_iff.1 good
  have formedB := (Bool.and_eq_true_iff.1 rest).1
  obtain ⟨c1, mid, one, two⟩ := FormsProof.taken_split [.refPart base inner path baseTy] taken
  change ActsTaken σ (S.perform (.refPart base inner path baseTy)) [.slice name len base mode lo hi t e] c1 c mid out at two
  obtain ⟨u, batchB, before, _, freshB, stepB, outB⟩ := FormsProof.from_one two w holds
  obtain ⟨v0, batchA, _, _, _, stepA, outA⟩ := FormsProof.from_one one u before
  have addsA := perform_addsWF laws (wellFormed_iff.1 wf) _ formedA
  have wfA : (S.perform (.refPart base inner path baseTy)).WellFormed = true := wellFormed_iff.2 addsA.2
  have addsB := perform_addsWF laws addsA.2 _ formedB
  have hasInner : S.has inner = true := by
    obtain ⟨_, _, _, node, _⟩ := run
    exact has_of_mem (node?_mem node).1
  have hasC : S.has (S.canon inner) = true := by
    rw [canon_of_has wf hasInner]
    exact hasInner
  have hasN := has_of_sub addsA.1.nodes hasC
  obtain ⟨g, target, ub, p, content, refers, refersB, sel, leads, _, canonB, typedB, only⟩ :=
    refPart_of_run laws wf formedA run starts stepA outA
  obtain ⟨r0, rs, rks, rfl⟩ := run_content wf run content
  obtain ⟨el, b, es, js, elem, elemT, slots, has_, canon_, last⟩ :=
    slice_of_place laws wfA formedB (t0 := baseTy) (by rw [canonB]; exact typedB) refersB (p := p) (fun h here => by
      have here : contentIn (evalAll σ (u.supply batchB) (S.perform (.refPart base inner path baseTy)))
        ((S.perform (.refPart base inner path baseTy)).canon base) = some h := here
      rw [canonB, evalAll_supply u _ batchB freshB] at here
      exact only h here) stepB outB
  refine ⟨_, r0, rs, rks, target, ub, el, p, b, es, js, ?_, hasInner, has_of_sub addsB.1.nodes hasN, refers, sel, leads,
    elem, elemT, slots, has_, canon_, last⟩
  refine (content_kept wfA (wellFormed_iff.2 addsB.2) addsB.1.nodes outB.1 hasN).trans ?_
  refine (congrArg (fun memo => contentIn memo (S.canon inner)) (evalAll_supply u _ batchB freshB)).trans ?_
  exact (content_kept wf wfA addsA.1.nodes outA.1 hasC).trans content

end Formed

end DescribeProof
end Kernel
