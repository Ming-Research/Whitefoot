import Whitefoot.StatePlaces
import Whitefoot.StateTypesProof

/-!
# The rows and the settings of the two whole programs select the same places

`PlacesRead.of_facts` proves the condition of a program that selects no field,
reads no measure, forms no run, constructs, matches and destructures no value
and propagates nothing, from what the kernel decides of its statements
(`PlaceFacts`) and the slots of the types its subscripts are taken from.
-/

namespace Kernel

section Facts

variable {σ : StateSetting}

/-- Whether each step of a place is a subscript of a type that `subscripted`
holds of, and none selects a page. -/
def stepsRead (σ : StateSetting) (subscripted : σ.Ty → Bool) : σ.Ty → List Tree → Bool
  | _, [] => true
  | t, s :: rest => !pageStep σ t s && (!hasNode s.kids "range_tail" && (subscripted t && (rest.isEmpty ||
      match wildStep s with
      | some step =>
        match pathTy σ t [step] with
        | some u => stepsRead σ subscripted u rest
        | none => false
      | none => true)))

/-- What `PlaceSelects` asks of a place in such a program, decided. -/
def placeRead (subscripted : σ.Ty → Bool) (f : SourceFn) (rootTy : String → Option σ.Ty) (pos : SPos) (p : Tree) : Bool :=
  match placeBase? f pos p with
  | some (b, held, steps) =>
    match baseTy σ rootTy b held with
    | some t => stepsRead σ subscripted t steps
    | none => false
  | none => true

/-- The same of an expression, where it is a place's read. -/
def exprPlaceRead (subscripted : σ.Ty → Bool) (f : SourceFn) (rootTy : String → Option σ.Ty) (x : SPos × Tree) : Bool :=
  match x.2.kids with
  | [a] =>
    match a.kids with
    | [p] => placeRead subscripted f rootTy x.1 p
    | _ => true
  | _ => true

/-- Whether an expression is a construction. -/
def constructs (prm : RowParams) (src : Source) (e : Tree) : Bool :=
  match e.kids with
  | [c] =>
    match resolveCall prm src c with
    | .construction .. => true
    | _ => false
  | _ => false

/-- What the kernel decides of such a program. -/
structure PlaceFacts (src : Source) (prm : RowParams) (rootTy : SourceFn → String → Option σ.Ty)
    (subscripted : σ.Ty → Bool) : Prop where
  places : (src.fns.all fun f => (typedExprs f).all (exprPlaceRead subscripted f (rootTy f))) = true
  noConstruction : (src.fns.all fun f => (typedExprs f).all fun x => !constructs prm src x.2) = true
  noParts : (src.fns.all fun f => (statementsOf f).all fun x =>
    (armsOf x.2).isEmpty && !hasNode x.2.stmt.kids "fieldbind_list" && (propagated? x.2.stmt).isNone) = true
  single : (src.fns.all fun f => decide (f.results.length = 1)) = true

/-- Each step the kernel decides selects one place in both. -/
theorem stepsSelect_of_read {src : Source} {prm : RowParams} {subscripted : σ.Ty → Bool}
    (fields : ∀ s, prm.step src s = none) (measures : ∀ s, prm.measure src s = none)
    (slots : ∀ t s sub, subscripted t = true → prm.subscript src s = some sub → SlotSelects σ t sub) :
    ∀ (steps : List Tree) (t : σ.Ty), stepsRead σ subscripted t steps = true → StepsSelect prm src σ t steps
  | [], _, _ => trivial
  | s :: rest, t, h => by
    unfold stepsRead at h
    obtain ⟨plain, h⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨range, h⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨known, h⟩ := Bool.and_eq_true_iff.mp h
    have range : hasNode s.kids "range_tail" = false := by
      cases e : hasNode s.kids "range_tail" with
      | false => rfl
      | true => rw [e] at range; exact absurd range (by decide)
    rw [stepsSelect_cons (by simpa using plain)]
    refine ⟨?_, fun e => absurd (range.symm.trans e) (by decide), fun _ more step hs => ?_⟩
    · unfold StepSelects
      split
      · have none_ : (if rest.isEmpty = true then prm.measure src s else none) = none := by
          rw [measures, ite_self]
        rw [none_]
        intro i hi
        rw [fields] at hi
        exact absurd hi (by simp)
      · intro i hi
        rw [fields] at hi
        exact absurd hi (by simp)
      · intro sub hsub
        rw [ite_eq_right (by rw [range]; decide)]
        exact slots t s sub known hsub
      · trivial
    · rcases Bool.or_eq_true_iff.mp h with e | h
      · exact absurd (List.isEmpty_iff.mp e) more
      · rw [hs] at h
        cases hu : pathTy σ t [step] with
        | none =>
          have h' : (match pathTy σ t [step] with
            | some u => stepsRead σ subscripted u rest
            | none => false) = true := h
          rw [hu] at h'
          exact Bool.noConfusion h'
        | some u =>
          have h' : (match pathTy σ t [step] with
            | some u => stepsRead σ subscripted u rest
            | none => false) = true := h
          rw [hu] at h'
          exact ⟨u, rfl, stepsSelect_of_read fields measures slots rest u h'⟩

/-- A place the kernel decides selects one place in both. -/
theorem placeSelects_of_read {src : Source} {prm : RowParams} {subscripted : σ.Ty → Bool}
    (fields : ∀ s, prm.step src s = none) (measures : ∀ s, prm.measure src s = none)
    (slots : ∀ t s sub, subscripted t = true → prm.subscript src s = some sub → SlotSelects σ t sub)
    {f : SourceFn} {rootTy : String → Option σ.Ty} {pos : SPos} {p : Tree}
    (h : placeRead subscripted f rootTy pos p = true) : PlaceSelects prm src f rootTy pos p := by
  intro b held steps base
  unfold placeRead at h
  rw [base] at h
  have h' : (match baseTy σ rootTy b held with
    | some t => stepsRead σ subscripted t steps
    | none => false) = true := h
  cases ht : baseTy σ rootTy b held with
  | none => rw [ht] at h'; exact Bool.noConfusion h'
  | some t => rw [ht] at h'; exact ⟨t, rfl, stepsSelect_of_read fields measures slots steps t h'⟩

/-- An edge's releases are whole bindings where the rows give each as one,
with a walk of its own. -/
theorem releases_whole {prm : RowParams} {pt : SourcePt} {gone : List String}
    {l : List (String × (Owned → List ObjId))}
    (h : ∀ act, prm.release pt act gone = l.map fun e => (Place.binding act e.1, e.2)) (act : ActId) :
    (prm.release pt act gone).map (·.1) = (releasedRoots prm pt gone).map (Place.binding act) := by
  have e : releasedRoots prm pt gone = l.map (·.1) := by
    unfold releasedRoots
    rw [h]
    clear h
    induction l with
    | nil => rfl
    | cons b l ih => exact congrArg (List.cons b.1) ih
  rw [e, h, List.map_map, List.map_map]
  rfl

/-- A program that constructs, matches and destructures no value and propagates
nothing asks of its places alone. -/
theorem PlacesRead.of_places {src : Source} {prm : RowParams} {sp : SourceStateParams σ}
    {rootTy : SourceFn → String → Option σ.Ty} {pageTy : σ.Ty → Option σ.Ty} (pages : PageTypes pageTy)
    (types : ∀ f ∈ src.fns, AllGiven (typeEquations prm sp src f (rootTy f) pageTy))
    (places : ∀ f ∈ src.fns, ∀ x ∈ typedExprs f, ∀ p, x.2 = placeExpr p → PlaceSelects prm src f (rootTy f) x.1 p)
    (noConstruction : (src.fns.all fun f => (typedExprs f).all fun x => !constructs prm src x.2) = true)
    (noParts : (src.fns.all fun f => (statementsOf f).all fun x =>
      (armsOf x.2).isEmpty && !hasNode x.2.stmt.kids "fieldbind_list" && (propagated? x.2.stmt).isNone) = true)
    (single : (src.fns.all fun f => decide (f.results.length = 1)) = true)
    (releases : ∀ (pt : SourcePt) (act : ActId) (gone : List String),
      (prm.release pt act gone).map (·.1) = (releasedRoots prm pt gone).map (Place.binding act))
    (leaving : ∀ (pt : SourcePt) (act : ActId) (gone : List String), ∀ e ∈ prm.release pt act gone,
      ∃ r ∈ gone, e.1 = Place.binding act r)
    (remains : ∀ (pt : SourcePt) (act : ActId) (ended : List String), prm.remaining pt act ended = none) :
    PlacesRead src prm sp where
  places f hf := ⟨rootTy f, pageTy, pages, types f hf, places f hf⟩
  constructions := by
    intro f hf x hx ck tag names t hk hr
    have h := List.all_eq_true.mp (List.all_eq_true.mp noConstruction f hf) x hx
    have made : constructs prm src x.2 = true := by
      unfold constructs
      rw [hk]
      show (match resolveCall prm src (.node "call" ck) with
        | .construction .. => true
        | _ => false) = true
      rw [hr]
    rw [made] at h
    exact absurd h (by decide)
  arms := by
    intro f hf x hx arm ha
    have h := List.all_eq_true.mp (List.all_eq_true.mp noParts f hf) x hx
    have none_ := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1
    rw [List.isEmpty_iff.mp none_] at ha
    exact absurd ha List.not_mem_nil
  destructured := by
    intro f hf x hx hn
    have h := List.all_eq_true.mp (List.all_eq_true.mp noParts f hf) x hx
    have none_ := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2
    rw [hn] at none_
    exact absurd none_ (by decide)
  lists := fun f hf several => absurd (of_decide_eq_true (List.all_eq_true.mp single f hf)) several
  outcomes := by
    intro f hf x hx e t he
    have h := List.all_eq_true.mp (List.all_eq_true.mp noParts f hf) x hx
    have none_ := (Bool.and_eq_true_iff.mp h).2
    rw [he] at none_
    exact absurd none_ (by simp)
  releases := releases
  leaving := leaving
  remains := by
    intro pt act ended left h
    rw [remains] at h
    exact absurd h (by simp)

/-- What the kernel decides, and what holds of the rows and the setting at
every step and type, make them select the same places. -/
theorem PlacesRead.of_facts {src : Source} {prm : RowParams} {sp : SourceStateParams σ}
    {rootTy : SourceFn → String → Option σ.Ty} {subscripted : σ.Ty → Bool} (facts : PlaceFacts src prm rootTy subscripted)
    (types : ∀ f ∈ src.fns, AllGiven (typeEquations prm sp src f (rootTy f) fun _ => none))
    (fields : ∀ s, prm.step src s = none) (measures : ∀ s, prm.measure src s = none)
    (slots : ∀ t s sub, subscripted t = true → prm.subscript src s = some sub → SlotSelects σ t sub)
    (releases : ∀ (pt : SourcePt) (act : ActId) (gone : List String),
      (prm.release pt act gone).map (·.1) = (releasedRoots prm pt gone).map (Place.binding act))
    (leaving : ∀ (pt : SourcePt) (act : ActId) (gone : List String), ∀ e ∈ prm.release pt act gone,
      ∃ r ∈ gone, e.1 = Place.binding act r)
    (remains : ∀ (pt : SourcePt) (act : ActId) (ended : List String), prm.remaining pt act ended = none) :
    PlacesRead src prm sp := by
  refine PlacesRead.of_places PageTypes.none types (fun f hf x hx p hp => ?_) facts.noConstruction facts.noParts
    facts.single releases leaving remains
  have h := List.all_eq_true.mp (List.all_eq_true.mp facts.places f hf) x hx
  unfold exprPlaceRead at h
  rw [hp] at h
  exact placeSelects_of_read fields measures slots h

end Facts

/-! ## The first case -/

theorem firstCasePlaceFacts :
    PlaceFacts (σ := firstCaseStateSetting) firstCaseSource firstCaseParams
      (fun f b => List.lookup b (firstCaseBindings firstCaseParams firstCaseSource f)) (fun _ => true) where
  places := by decide +kernel
  noConstruction := by decide +kernel
  noParts := by decide +kernel
  single := by decide +kernel

/-- The first case's rows and its setting select the same places. -/
theorem firstCasePlaces_read :
    PlacesRead firstCaseSource firstCaseParams (stateParamsOf firstCaseParams firstCaseSource) := by
  refine PlacesRead.of_facts firstCasePlaceFacts
    (fun f hf => gives_of_givesB (List.all_eq_true.mp firstCaseTypingFacts.expressions f hf))
    (fun _ => rfl) (fun _ => rfl) (fun _ _ _ _ h => ?_) (fun pt act gone => ?_)
    (fun pt act gone e mem => ?_) (fun _ _ _ => rfl)
  · have h' : (none : Option Subscript) = some _ := h
    exact absurd h' (by simp)
  · refine releases_whole (l := gone.filterMap fun b => (firstCaseLive.find? (·.1 == (pt.fn, b))).map fun e =>
      (b, releaseWalk firstCaseCells e.2)) (fun act => ?_) act
    show releasesOf firstCaseLive pt act gone = _
    unfold releasesOf
    rw [List.map_filterMap]
    congr 1
    funext b
    rw [Option.map_map]
    rfl
  · obtain ⟨b, inside, eq⟩ := List.mem_filterMap.mp (show e ∈ releasesOf firstCaseLive pt act gone from mem)
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp eq
    exact ⟨b, inside, rfl⟩

/-! ## The second case -/

theorem secondCasePlaceFacts :
    PlaceFacts (σ := secondCaseStateSetting) secondCaseSource secondCaseParams
      (fun f b => List.lookup b (secondCaseBindings secondCaseSource f)) (fun t => (arrayOf? t).isSome) where
  places := by decide +kernel
  noConstruction := by decide +kernel
  noParts := by decide +kernel
  single := by decide +kernel

theorem runOf?_array {t : MT} {x : Ty × Nat} (h : arrayOf? t = some x) : runOf? t = none := by
  unfold arrayOf? at h
  split at h
  · rfl
  · cases h

/-- The slot the second case's setting gives an offset of an array is the one
its rows select. -/
theorem secondCase_slots {t : MT} (array : (arrayOf? t).isSome = true) :
    SlotSelects secondCaseStateSetting t directSubscript := by
  intro w _
  obtain ⟨⟨e, n⟩, ha⟩ := Option.isSome_iff_exists.mp array
  refine ⟨n, 0, 0, ?_, fun h => absurd h (by simp [directSubscript]), fun _ => ⟨rfl, rfl⟩, fun z hz => ⟨z, ?_, ?_⟩⟩
  · show secondCaseRelSetting.measure t "len" w = some (n : Int)
    simp [secondCaseRelSetting, lengthOf?, runOf?_array ha, ha]
  · show secondCaseRelSetting.slot t w (z : Int) = some z
    simp [secondCaseRelSetting, lengthOf?, runOf?_array ha, ha, hz]
  · show (if (runOf? t).isSome then [] else [Layout.slots]) ++ [z] = [Layout.slots] ++ [z]
    rw [runOf?_array ha]
    rfl

/-- The second case's rows and its setting select the same places. -/
theorem secondCasePlaces_read :
    PlacesRead secondCaseSource secondCaseParams (secondCaseStateParams secondCaseSource) := by
  refine PlacesRead.of_facts secondCasePlaceFacts
    (fun f hf => gives_of_givesB (List.all_eq_true.mp secondCaseTypingFacts.expressions f hf))
    (fun _ => rfl) (fun _ => rfl) (fun t _ sub array h => ?_) (fun pt act gone => ?_)
    (fun pt act gone e mem => ?_) (fun _ _ _ => rfl)
  · have h' : some directSubscript = some sub := h
    cases h'
    exact secondCase_slots array
  · refine releases_whole (l := (gone.filter fun b => secondCaseLive.contains (pt.fn, b)).map fun b =>
      (b, secondCaseWalk)) (fun act => ?_) act
    rw [List.map_map]
    rfl
  · obtain ⟨b, inside, rfl⟩ := List.mem_map.mp
      (show e ∈ (gone.filter fun b => secondCaseLive.contains (pt.fn, b)).map _ from mem)
    exact ⟨b, (List.mem_filter.mp inside).1, rfl⟩

end Kernel
