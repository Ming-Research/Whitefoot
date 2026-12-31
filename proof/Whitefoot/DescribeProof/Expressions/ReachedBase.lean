module

public import Whitefoot.DescribeProof.Expressions.ReachedTypes
public import Whitefoot.DescribeProof.Expressions.RowReach
public import Whitefoot.DescribeProof.KnownReferents.PartTypes

/-!
# The base of a run, from the reference the row reads

The acts form a run below the root a reference refers into, where the source knows one, and
the row forms it below the place the reference holds. The two walks end at one place
by steps of the same kinds. So they pass the same places on the way (`place_same`), and the
place the acts find for the base has the type its path has from what the reference
refers to (`base_typed`). Nothing is asked of what chapter 7 has at the root.
-/

@[expose] public section


namespace Kernel
namespace DescribeProof
namespace SelectedTypes

open StateProof StateProof.Writes ReferencesSelect HeldReferences RowReach
open KnownReferents (Unindexed)

variable {σ : StateSetting} {Ty : Type} {sp : SourceStateParams σ} {tc : TypeCells Ty} {ownType placeTy : σ.Ty → Option Ty}
  {T : Root → Option σ.Ty} {idx : String → Option Int}

/-- Two places above one, as many parts deep, are one place. -/
theorem place_same {x y a : Place} (first : x.covers a = true) (second : y.covers a = true)
    (long : x.path.length = y.path.length) : x = y := by
  obtain ⟨r1, p1⟩ := StateProof.covers_iff.1 first
  obtain ⟨r2, p2⟩ := StateProof.covers_iff.1 second
  have paths : x.path = y.path := (List.prefix_of_prefix_length_le p1 p2 (Nat.le_of_eq long)).eq_of_length long
  obtain ⟨xr, xp⟩ := x
  obtain ⟨yr, yp⟩ := y
  dsimp only at r1 r2 paths
  rw [← r1, ← r2, paths]

theorem below_covers (g : Place) (rel : Path) : g.covers (g.below rel) = true :=
  StateProof.covers_iff.2 ⟨rfl, List.prefix_append _ _⟩

/-- The part a step of a path selects in a value of a place's type: one below a field,
and two to a slot. -/
theorem part_size (types : TypesMatch sp tc ownType) (within : StepsWithin σ tc placeTy) {t el : σ.Ty} {s : Ty}
    {a : Owned} {step : SStep} {o : ObservationStep} {p : Path} (here : Same ownType placeTy t s)
    (at_ : Writes.stepAt idx step = some o) (part : ObservationStep.part σ a t o = some (p, el)) :
    p.length = size [step] := by
  cases step with
  | field f =>
    cases at_
    obtain ⟨_, _, eq⟩ := Option.map_eq_some_iff.1 (show (σ.field t f).map _ = _ from part)
    cases eq
    rfl
  | payload vn f =>
    cases at_
    simp only [ObservationStep.part] at part
    split at part
    · split at part
      · cases part
        rfl
      · cases part
    · cases part
  | index x =>
    obtain ⟨z, _, eq⟩ := Option.map_eq_some_iff.1 (show (idx x).map _ = some o from at_)
    cases eq
    simp only [ObservationStep.part] at part
    split at part
    · next el' k he _ =>
      cases part
      obtain ⟨_, _, elem⟩ := types.elements t _ s here.1 he
      obtain ⟨_, _, _, at_⟩ := within t s none _ _ here.2 (.slot k _ he)
      rcases at_ with ⟨_, _, none_, _⟩ | ⟨_, long, _⟩
      · rw [none_] at elem
        cases elem
      · rw [long]
        rfl
    · cases part

theorem size_cons (step : SStep) (path : SPath) : size (step :: path) = size [step] + size path := by
  exact size_append [step] path

/-- So the place a path selects is as deep as the path has parts. -/
theorem walk_size (types : TypesMatch sp tc ownType) (within : StepsWithin σ tc placeTy) :
    ∀ (path : SPath) (a : Owned) (t u : σ.Ty) (s : Ty) (q : Path), Same ownType placeTy t s →
      walkPath σ idx a t path = some (q, u) → q.length = size path
  | [], _, _, _, _, _, _, walk => by
    simp only [walkPath, Option.some.injEq, Prod.mk.injEq] at walk
    rw [← walk.1]
    rfl
  | step :: path, a, t, u, s, q, here, walk => by
    obtain ⟨o, p, el, at_, part, rest⟩ := walk_uncons walk
    have one := part_size types within here at_ part
    obtain ⟨v, mid⟩ := step_same types within here part
    rw [size_cons]
    rcases rest with ⟨c, r, _, more, rfl⟩ | ⟨rfl, rfl, _⟩
    · rw [List.length_append, one, walk_size types within path c el u v r mid more]
    · rw [one]
      rfl

theorem selected_size (types : TypesMatch sp tc ownType) (within : StepsWithin σ tc placeTy) {w : Store} {t : σ.Ty}
    {s : Ty} {g a : Place} {ks : List Place} {path : SPath} (here : Same ownType placeTy t s)
    (sel : selectedPlace σ w idx t (.ref g ks) path = some a) : a.path.length = g.path.length + size path := by
  rcases selected_from sel with ⟨rfl, rfl⟩ | ⟨_, W, q, u, _, walk, rfl⟩
  · rfl
  · show (g.path ++ q).length = _
    rw [List.length_append, walk_size types within path W t u s q here walk]

/-- What a path selects from a value of a place's type has one too. -/
theorem selected_has (types : TypesMatch sp tc ownType) (within : StepsWithin σ tc placeTy) {w : Store} {t u : σ.Ty}
    {s : Ty} {g a : Place} {ks : List Place} {path : SPath} (here : Same ownType placeTy t s)
    (sel : selectedPlace σ w idx t (.ref g ks) path = some a) (last : pathTy σ t path = some u) :
    ∃ v, Same ownType placeTy u v := by
  rcases selected_from sel with ⟨rfl, _⟩ | ⟨_, W, q, u', _, walk, _⟩
  · have eq : t = u := Option.some.inj last
    exact ⟨s, eq ▸ here⟩
  · have eq : u' = u := Option.some.inj ((walk_type walk).symm.trans last)
    rw [← eq]
    exact walk_same types within path W t u' s q here walk

/-! ## A path in two parts -/

/-- A walk of two paths is a walk of the second from what the first leads to. -/
theorem walk_split : ∀ (p r : SPath) (w : Owned) (ty t' : σ.Ty) (q : Path), r ≠ [] →
    walkPath σ idx w ty (p ++ r) = some (q, t') → ∃ q1 t c q2, walkPath σ idx w ty p = some (q1, t) ∧ w.at? q1 = some c ∧
      walkPath σ idx c t r = some (q2, t') ∧ q = q1 ++ q2
  | [], r, w, ty, t', q, _, walk => ⟨[], ty, w, q, by simp only [walkPath], at_nil w, walk, rfl⟩
  | s :: p, r, w, ty, t', q, some_, walk => by
    obtain ⟨o, tp, el, step, part, rest⟩ := walk_uncons walk
    rcases rest with ⟨c, more, here, walk, rfl⟩ | ⟨none_, _, _⟩
    · obtain ⟨q1, t, c', q2, first, there, second, rfl⟩ := walk_split p r c el t' more some_ walk
      refine ⟨tp ++ q1, t, c', q2, ?_, by rw [rel_at?_append, here, Option.bind_some]; exact there, second,
        (List.append_assoc _ _ _).symm⟩
      rw [walk_cons, step, Option.bind_some, part, Option.bind_some]
      simp only [here, first, Option.map_some]
    · exact absurd (List.append_eq_nil_iff.1 none_).2 some_

/-- What two paths select from one place, the second selects from what the first does. -/
theorem selected_split {w : Store} {t t' : σ.Ty} {g a : Place} {ks : List Place} {p r : SPath}
    (sel : selectedPlace σ w idx t (.ref g ks) (p ++ r) = some a) (type : pathTy σ t p = some t') :
    ∃ m, selectedPlace σ w idx t (.ref g ks) p = some m ∧ selectedPlace σ w idx t' (.ref m ks) r = some a := by
  by_cases last : r = []
  · subst last
    rw [List.append_nil] at sel
    exact ⟨a, sel, selected_one.2 (.inl ⟨rfl, rfl⟩)⟩
  by_cases first : p = []
  · subst first
    obtain rfl : t = t' := Option.some.inj type
    exact ⟨g, selected_one.2 (.inl ⟨rfl, rfl⟩), sel⟩
  rcases selected_from sel with ⟨none_, _⟩ | ⟨_, W, q, u, there, walk, rfl⟩
  · exact absurd (List.append_eq_nil_iff.1 none_).2 last
  obtain ⟨q1, t1, c, q2, one, at_, two, rfl⟩ := walk_split p r W t u q last walk
  obtain rfl : t1 = t' := Option.some.inj ((walk_type one).symm.trans type)
  refine ⟨⟨g.root, g.path ++ q1⟩, selected_one.2 (.inr ⟨first, W, q1, t1, there, one, rfl⟩),
    selected_one.2 (.inr ⟨last, c, q2, u, ?_, two, ?_⟩)⟩
  · have here := ownedAt_suffix w g q1
    rw [there, Option.bind_some, at_] at here
    exact here
  · show (⟨g.root, (g.path ++ q1) ++ q2⟩ : Place) = _
    rw [List.append_assoc]

/-! ## The base -/

/-- The element of a run that the row goes on below has its type. -/
theorem element_typed (types : TypesMatch sp tc ownType) (within : StepsWithin σ tc placeTy) (law : LawfulCells tc)
    {e : Store} {t el : σ.Ty} {h : Held} {i : String} {tail : SPath} {pl : Place}
    (here : ∀ x ∈ h.typedPlaces t, x.1.covers pl = true → TypedHere σ tc ownType placeTy T e x.1 x.2)
    (row : Reached h (.index i :: tail) pl) (elem : σ.element t = some el) :
    ∃ x, x.covers pl = true ∧ pl.path.length = x.path.length + size tail ∧ TypedHere σ tc ownType placeTy T e x el := by
  rcases row with ⟨g, ks, rel, rfl, rfl, long, slot⟩ | ⟨b, es, ks, i', tail', x, rel, rfl, same, mem, rfl, long⟩
  · obtain ⟨k, more, rfl⟩ := slot i tail rfl
    have one := here (g, t) (List.mem_singleton_self _) (below_covers _ _)
    have at_ := one.slot types within law elem k
    obtain ⟨v, own, placed⟩ := one.2
    obtain ⟨_, _, names⟩ := types.elements t _ v own elem
    obtain ⟨_, _, _, slots⟩ := within t v none _ _ placed (.slot k _ elem)
    rcases slots with ⟨_, _, none_, _⟩ | ⟨k', is, _⟩
    · rw [none_] at names
      cases names
    have same : k' = k := by
      have last := congrArg List.getLast? is
      simp only [RelSetting.slotPath, List.getLast?_concat] at last
      exact (Option.some.inj last).symm
    subst same
    rw [is] at at_
    refine ⟨_, ?_, ?_, at_⟩
    · exact StateProof.covers_iff.2 ⟨rfl, more, by simp [Place.below]⟩
    · have long : more.length + 1 + 1 = 2 + size tail := long
      simp only [Place.below, List.length_append, List.length_cons, List.length_nil]
      omega
  · cases same
    refine ⟨x, below_covers _ _, by simp only [Place.below, List.length_append, long], ?_⟩
    exact here (x, el) (List.mem_flatMap.2 ⟨el, by simp [elem], List.mem_map.2 ⟨x, mem, rfl⟩⟩) (below_covers _ _)

/-- The place the acts find below a root, by the path of what a reference refers to there
and then the steps after the reference, has the type of those steps from the reference's
referent, where the row comes from the reference to a place below. -/
theorem base_typed (types : TypesMatch sp tc ownType) (within : StepsWithin σ tc placeTy) (law : LawfulCells tc)
    {w e : Store} {top t u : σ.Ty} {h source : Held} {front path rest : SPath} {b pl : Place}
    (here : ∀ x ∈ h.typedPlaces t, x.1.covers pl = true → TypedHere σ tc ownType placeTy T e x.1 x.2)
    (row : Reached h (path ++ rest) pl) (some_ : path ≠ []) (sel : selectedPlace σ w idx top source (front ++ path) = some b)
    (fields : Unindexed front) (type : pathTy σ top front = some t) (last : pathTy σ t path = some u)
    (over : b.covers pl = true)
    (long : ∀ v, Same ownType placeTy u v → pl.path.length = b.path.length + size rest) (tags : TagsAbove w e b) :
    TypedHere σ tc ownType placeTy T e b u := by
  obtain ⟨from_, js, sel⟩ : ∃ from_ js, selectedPlace σ w idx t from_ path = some b ∧
      ((∃ m, from_ = .ref m js) ∨ ∃ base es, from_ = .range base es js) := by
    cases source with
    | owned _ => simp [selectedPlace] at sel
    | ref g ks =>
      obtain ⟨m, _, sel⟩ := selected_split sel type
      exact ⟨_, ks, sel, .inl ⟨m, rfl⟩⟩
    | range base es ks =>
      cases front with
      | nil =>
        obtain rfl : top = t := Option.some.inj type
        exact ⟨_, ks, sel, .inr ⟨base, es, rfl⟩⟩
      | cons s front =>
        obtain ⟨i, _, _, _, _, eq, _⟩ := selected_run.1 sel
        obtain ⟨rfl, _⟩ := List.cons.inj eq
        exact absurd List.mem_cons_self (fields i)
  obtain ⟨sel, kind⟩ := sel
  cases path with
  | nil => exact absurd rfl some_
  | cons step tail =>
  by_cases index : ∃ i, step = .index i
  · obtain ⟨i, rfl⟩ := index
    cases elem : σ.element t with
    | none => simp [pathTy, elem] at last
    | some el =>
    have last : pathTy σ el tail = some u := by simpa only [pathTy, elem, Option.bind_some] using last
    obtain ⟨x, above, deep, typed⟩ := element_typed types within law here (tail := tail ++ rest) row elem
    obtain ⟨x', js', sel⟩ : ∃ x' js', selectedPlace σ w idx el (.ref x' js') tail = some b := by
      rcases kind with ⟨m, rfl⟩ | ⟨base, es, rfl⟩
      · obtain ⟨m', _, sel⟩ := selected_split (p := [.index i]) (r := tail) (t' := el) sel
          (by simp only [pathTy, elem, Option.bind_some])
        exact ⟨m', js, sel⟩
      · obtain ⟨_, _, _, el', x', eq, _, _, elem', _, sel⟩ := selected_run.1 sel
        cases eq
        obtain rfl : el = el' := Option.some.inj (elem.symm.trans elem')
        exact ⟨x', [], sel⟩
    obtain ⟨v, same⟩ := typed.2
    have deep' := selected_size types within same sel
    obtain ⟨v', ends⟩ := selected_has types within same sel last
    have long := long v' ends
    rw [size_append] at deep
    obtain rfl : x' = x := place_same (covers_through (selected_over sel) over) above (by omega)
    exact TypedHere.selected types within law (h := .ref x' js') (fun y mem _ => by
      obtain rfl := List.mem_singleton.1 mem
      exact typed) sel last tags
  · rcases row with ⟨g, ks, rel, rfl, rfl, long', _⟩ | ⟨_, _, _, i, _, _, _, _, eq, _⟩
    case inr => exact absurd ⟨i, (List.cons.inj eq).1⟩ index
    rcases kind with ⟨m, rfl⟩ | ⟨base, es, rfl⟩
    case inr =>
      obtain ⟨i, _, _, _, _, eq, _⟩ := selected_run.1 sel
      exact absurd ⟨i, (List.cons.inj eq).1⟩ index
    have typed := here (g, t) (List.mem_singleton_self _) (below_covers _ _)
    obtain ⟨v, same⟩ := typed.2
    have deep := selected_size types within same sel
    obtain ⟨v', ends⟩ := selected_has types within same sel last
    have long := long v' ends
    have whole : (g.below rel).path.length = g.path.length + size ((step :: tail) ++ rest) := by
      simp only [Place.below, List.length_append, long']
    rw [size_append] at whole
    obtain rfl : m = g := place_same (covers_through (selected_over sel) over) (below_covers _ _) (by omega)
    exact TypedHere.selected types within law (h := .ref m js) (fun y mem _ => by
      obtain rfl := List.mem_singleton.1 mem
      exact typed) sel last tags

/-- The same of an element of a run formed of what the reference refers to itself, or of
a run it refers to. -/
theorem element_same (types : TypesMatch sp tc ownType) (within : StepsWithin σ tc placeTy) (law : LawfulCells tc)
    {w e : Store} {t el : σ.Ty} {h : Held} {i : String} {tail : SPath} {pl x : Place} {js : List Place}
    (here : ∀ y ∈ h.typedPlaces t, y.1.covers pl = true → TypedHere σ tc ownType placeTy T e y.1 y.2)
    (row : Reached h (.index i :: tail) pl) (elem : σ.element t = some el)
    (sel : selectedPlace σ w idx el (.ref x js) tail = some pl) : TypedHere σ tc ownType placeTy T e x el := by
  obtain ⟨y, above, deep, typed⟩ := element_typed types within law here row elem
  obtain ⟨v, same⟩ := typed.2
  have deep' := selected_size types within same sel
  obtain rfl : x = y := place_same (selected_over sel) above (by omega)
  exact typed

end SelectedTypes
end DescribeProof
end Kernel
