module

import all Whitefoot.ArrayRows
import all Init.Data.Repr
import all Init.Data.ToString.Extra
import all Init.Data.String.Defs
public import Whitefoot.StatePlaces
public import Whitefoot.StateTypesProof

/-!
# The rows and the settings of the two whole programs select the same places

`PlacesRead.of_facts` proves the condition of a program that selects no field,
reads no measure, forms no run, constructs, matches and destructures no value
and propagates nothing, from what the kernel decides of its statements
(`PlaceFacts`) and the slots of the types its subscripts are taken from.
-/

@[expose] public section


namespace Kernel

section Facts

variable {σ : StateSetting}

/-- The selector and element subscript both come from the same cell. -/
theorem descriptor_cells {storage : Tree → Option SelectorCells} {p : Tree} {d : DescriptorBorrow}
    (found : descriptorBorrow? storage p = some d) :
    ∃ c, storage d.base = some c ∧ d.sub = c.sub ∧
      (match d.selector with
      | .segment | .all => c.segmented = true
      | .page size => c.pageSize = size ∧ 0 < size) := by
  unfold descriptorBorrow? at found
  obtain ⟨s,_,found⟩ := Option.bind_eq_some_iff.mp found
  dsimp only at found
  split at found
  · obtain ⟨_,_,found⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨t,cell,found⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨_,seg,eq⟩ := Option.bind_eq_some_iff.mp found
    cases eq
    exact ⟨t,cell,rfl,by unfold guard at seg; split at seg <;> first | assumption | cases seg⟩
  · obtain ⟨_,_,found⟩ := Option.bind_eq_some_iff.mp found
    split at found
    · rename_i t filtered
      obtain ⟨cell,seg⟩ := Option.filter_eq_some_iff.mp filtered
      cases found
      exact ⟨t,cell,rfl,seg⟩
    · obtain ⟨pages,_,found⟩ := Option.bind_eq_some_iff.mp found
      try dsimp only at found
      split at found <;> try contradiction
      obtain ⟨_,_,found⟩ := Option.bind_eq_some_iff.mp found
      obtain ⟨t,cell,found⟩ := Option.bind_eq_some_iff.mp found
      obtain ⟨_,pos,eq⟩ := Option.bind_eq_some_iff.mp found
      cases eq
      exact ⟨t,cell,rfl,rfl,by unfold guard at pos; split at pos <;> first | assumption | cases pos⟩
  · contradiction

/-- The mapping used for every slot of a captured range is the one
the setting uses. A page also has exactly the setting's page size. -/
theorem DescriptorCellsRead.agree {src : Source} {prm : RowParams} {sp : SourceStateParams σ}
    (reads : DescriptorCellsRead src prm sp) {f : SourceFn} (hf : f ∈ src.fns)
    {x : SPos × Tree} (mem : x ∈ typedExprs f) {p : Tree} {d : DescriptorBorrow}
    (borrow : borrowedOutright x.2 = some p) (desc : descriptorBorrow? (prm.storage src) p = some d) :
    ∃ t tc, sp.exprTy f x.1 (placeExpr d.base) = some t ∧ σ.rangeCells = some tc ∧
      d.sub = tc.subscript t ∧
      (match d.selector with
      | .segment | .all => tc.segmented t = true
      | .page size => tc.pageSize t = size ∧ 0 < size) := by
  obtain ⟨t,tc,base,cells,storage,_⟩ := reads f hf x mem p d borrow desc
  obtain ⟨c,hit,sub,kind⟩ := descriptor_cells desc
  cases hit.symm.trans storage
  exact ⟨t,tc,base,cells,sub,kind⟩

/-- The final segment step satisfies the ordinary path requirements
without postulating a physical slot at the segment number. -/
theorem DescriptorCellsRead.segment_step {src : Source} {prm : RowParams} {sp : SourceStateParams σ}
    (reads : DescriptorCellsRead src prm sp) {f : SourceFn} (hf : f ∈ src.fns)
    {x : SPos × Tree} (mem : x ∈ typedExprs f) {p s : Tree} {d : DescriptorBorrow}
    (borrow : borrowedOutright x.2 = some p) (desc : descriptorBorrow? (prm.storage src) p = some d)
    (segment : d.selector = .segment) (last : p.kids.getLast? = some s)
    {o c : Tok} {ak : List Tree} (kids : s.kids = [.leaf o, .node "atom" ak, .leaf c])
    (key : prm.key src s = none) {t : σ.Ty} (plain : pageStep σ t s = false) :
    StepsSelect prm src σ t [s] := by
  obtain ⟨_,_,_,_,_,noSlot,_⟩ := reads f hf x mem p d borrow desc
  have none_ := noSlot segment
  rw [last,Option.bind_some] at none_
  rw [stepsSelect_cons plain]
  refine ⟨?_,fun _ => by rw [StepsSelect]; trivial,fun _ neq => absurd rfl neq⟩
  simp [StepSelects,kids,SubscriptSelects,KeySelects,none_,key]

theorem noDescriptors {src : Source} {prm : RowParams} {sp : SourceStateParams σ}
    (empty : ∀ p, prm.storage src p = none) : DescriptorCellsRead src prm sp := by
  intro _ _ _ _ _ _ _ found
  obtain ⟨_,hit,_⟩ := descriptor_cells found
  rw [empty] at hit
  contradiction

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
    (keys : ∀ s, prm.key src s = none)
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
      · refine ⟨fun sub hsub => ?_, fun k hk => by rw [keys] at hk; cases hk⟩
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
          exact ⟨u, reachTy_of_path hu, stepsSelect_of_read keys fields measures slots rest u h'⟩

/-- A place the kernel decides selects one place in both. -/
theorem placeSelects_of_read {src : Source} {prm : RowParams} {subscripted : σ.Ty → Bool}
    (keys : ∀ s, prm.key src s = none)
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
  | some t => rw [ht] at h'; exact ⟨t, rfl, stepsSelect_of_read keys fields measures slots steps t h'⟩

/-- A program that constructs, matches and destructures no value and propagates
nothing asks of its places alone. -/
theorem PlacesRead.of_places {src : Source} {prm : RowParams} {sp : SourceStateParams σ}
    {rootTy : SourceFn → String → Option σ.Ty} {pageTy : σ.Ty → Option σ.Ty} (keys : ∀ s, prm.key src s = none)
    (pages : PageTypes pageTy)
    (types : ∀ f ∈ src.fns, AllGiven (typeEquations prm sp src f (rootTy f) pageTy))
    (places : ∀ f ∈ src.fns, ∀ x ∈ typedExprs f, ∀ p, x.2 = placeExpr p → PlaceSelects prm src f (rootTy f) x.1 p)
    (measures : ∀ s how, prm.measure src s = some how → prm.step src s = none)
    (noConstruction : (src.fns.all fun f => (typedExprs f).all fun x => !constructs prm src x.2) = true)
    (noParts : (src.fns.all fun f => (statementsOf f).all fun x =>
      (armsOf x.2).isEmpty && !hasNode x.2.stmt.kids "fieldbind_list" && (propagated? x.2.stmt).isNone) = true)
    (single : (src.fns.all fun f => decide (f.results.length = 1)) = true)
    (releases : ReleasesEach prm)
    (remains : ∀ (pt : SourcePt) (act : ActId) (ended : List String), prm.remaining pt act ended = none)
    (cells : ∀ s t : Tree, prm.subscript src s = prm.subscript src t)
    (descriptors : DescriptorCellsRead src prm sp) :
    PlacesRead src prm sp where
  places f hf := ⟨rootTy f, pageTy, pages, types f hf, places f hf⟩
  descriptors := descriptors
  heldCells _ _ _ _ _ _ _ _ := cells _ _
  keys := by
    intro f hf x hx p hp s hs o a more k hk key
    rw [keys] at key
    cases key
  sets := by
    intro f hf x hx p hp above s next rest hk
    rw [keys]
    exact fun h => by cases h
  measures := measures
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
  matched := by
    intro f hf x hx some_
    have h := List.all_eq_true.mp (List.all_eq_true.mp noParts f hf) x hx
    exact absurd (List.isEmpty_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1) some_
  integers := by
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
  remains := by
    intro pt act ended left h
    rw [remains] at h
    exact absurd h (by simp)

/-- What the kernel decides, and what holds of the rows and the setting at
every step and type, make them select the same places. -/
theorem PlacesRead.of_facts {src : Source} {prm : RowParams} {sp : SourceStateParams σ}
    {rootTy : SourceFn → String → Option σ.Ty} {subscripted : σ.Ty → Bool} (facts : PlaceFacts src prm rootTy subscripted)
    (keys : ∀ s, prm.key src s = none)
    (types : ∀ f ∈ src.fns, AllGiven (typeEquations prm sp src f (rootTy f) fun _ => none))
    (fields : ∀ s, prm.step src s = none) (measures : ∀ s, prm.measure src s = none)
    (slots : ∀ t s sub, subscripted t = true → prm.subscript src s = some sub → SlotSelects σ t sub)
    (releases : ReleasesEach prm)
    (remains : ∀ (pt : SourcePt) (act : ActId) (ended : List String), prm.remaining pt act ended = none)
    (cells : ∀ s t : Tree, prm.subscript src s = prm.subscript src t)
    (descriptors : DescriptorCellsRead src prm sp) :
    PlacesRead src prm sp := by
  refine PlacesRead.of_places keys PageTypes.none types (fun f hf x hx p hp => ?_)
    (fun s _ _ => fields s) facts.noConstruction facts.noParts facts.single releases remains cells descriptors
  have h := List.all_eq_true.mp (List.all_eq_true.mp facts.places f hf) x hx
  unfold exprPlaceRead at h
  rw [hp] at h
  exact placeSelects_of_read keys fields measures slots h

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
  refine PlacesRead.of_facts firstCasePlaceFacts (fun _ => rfl)
    (fun f hf => gives_of_givesB (List.all_eq_true.mp firstCaseTypingFacts.expressions f hf))
    (fun _ => rfl) (fun _ => rfl) (fun _ _ _ _ h => ?_) (fun pt => ?_) (fun _ _ _ => rfl) (fun _ _ => rfl)
    (noDescriptors (fun _ => rfl))
  · have h' : (none : Option Subscript) = some _ := h
    exact absurd h' (by simp)
  · refine ⟨fun b => (firstCaseLive.find? (·.1 == (pt.fn, b))).map fun e => releaseWalk firstCaseCells e.2,
      fun act gone => ?_⟩
    show releasesOf firstCaseLive pt act gone = _
    unfold releasesOf
    congr 1
    funext b
    show _ = ((firstCaseLive.find? (·.1 == (pt.fn, b))).map fun e => releaseWalk firstCaseCells e.2).map fun w =>
      (Place.binding act b, w)
    rw [Option.map_map]
    rfl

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
  refine PlacesRead.of_facts secondCasePlaceFacts (fun _ => rfl)
    (fun f hf => gives_of_givesB (List.all_eq_true.mp secondCaseTypingFacts.expressions f hf))
    (fun _ => rfl) (fun _ => rfl) (fun t _ sub array h => ?_) (fun pt => ?_) (fun _ _ _ => rfl) (fun _ _ => rfl)
    (noDescriptors (fun _ => rfl))
  · have h' : some directSubscript = some sub := h
    cases h'
    exact secondCase_slots array
  · refine ⟨fun b => if secondCaseLive.contains (pt.fn, b) then some secondCaseWalk else none, fun act gone => ?_⟩
    show (gone.filter fun b => secondCaseLive.contains (pt.fn, b)).map (fun b => (Place.binding act b, secondCaseWalk)) =
      gone.filterMap fun b => (if secondCaseLive.contains (pt.fn, b) then some secondCaseWalk else none).map fun w =>
        (Place.binding act b, w)
    induction gone with
    | nil => rfl
    | cons b gone ih =>
      cases e : secondCaseLive.contains (pt.fn, b) with
      | true => simp only [List.filter_cons, List.filterMap_cons, e, ↓reduceIte, List.map_cons, Option.map_some, ih]
      | false =>
        simp only [List.filter_cons, List.filterMap_cons, e, Bool.false_eq_true, ↓reduceIte, Option.map_none, ih]

end Kernel
