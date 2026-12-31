module

public import Whitefoot.DescribeProof.Expressions.ExchangeThrough
public import Whitefoot.DescribeProof.Expressions.ReachedBase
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
    {idx' : String → Option Int} {w w' e : Store} {top t u el : σ.Ty} {h source : Held} {front path tail : SPath}
    {i : String} {b x pl : Place} {k : Nat} {js : List Place}
    (here : ∀ x ∈ h.typedPlaces t, x.1.covers pl = true → TypedHere σ tc ownType placeTy T e x.1 x.2)
    (row : RowReach.Reached h (path ++ .index i :: tail) pl) (some_ : path ≠ [])
    (sel : selectedPlace σ w idx top source (front ++ path) = some b) (fields : KnownReferents.Unindexed front)
    (type : pathTy σ top front = some t) (last : pathTy σ t path = some u) (elem : σ.element u = some el)
    (slot : x = b.below (σ.toRelSetting.slotPath u k))
    (goes : selectedPlace σ w' idx' el (.ref x js) tail = some pl) (tags : TagsAbove w e b) :
    TypedHere σ tc ownType placeTy T e b u := by
  subst slot
  refine base_typed types within law here row some_ sel fields type last
    (covers_through (below_covers _ _) (selected_over goes)) (fun v same => ?_) tags
  obtain ⟨v', one⟩ := element_has types within same elem
  have deep := selected_size types within one goes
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
        S.projectionOf root, none, false, false⟩]), t⟩ := by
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

end Formed

end DescribeProof
end Kernel
