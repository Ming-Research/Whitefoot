module

public import Whitefoot.DescribeProof.HeldReferences.Entry
public import Whitefoot.DescribeProof.WaysKept.Arguments
public import Whitefoot.OwnTypes

/-!
# The one type of a place a source path selects

Chapter 7 types a place of a store by its cells, and the source types a path from
the type of a binding. `Reader.ownType` relates the two for the types the source
writes, and `PlaceTypes` for the types of values in places. Steps of the setting's
types lead to a place at one type only (`led_one`), and never to a descriptor word
(`no_word`). So where a source path leads from what a binding holds to a place that
chapter 7 types, the path's type is the one of that place (`selected_type`,
`rooted_type`).

A row reads the binding at one store, and the state's walk and the access of the
place are at others. The theorems ask of these stores only that the tags above the
place selected agree.
-/

@[expose] public section


namespace Kernel
namespace DescribeProof
namespace SelectedTypes

open StateProof StateProof.Writes ReferencesSelect HeldReferences

variable {σ : StateSetting} {Ty : Type} {sp : SourceStateParams σ} {tc : TypeCells Ty} {ownType placeTy : σ.Ty → Option Ty}
  {T : Root → Option σ.Ty} {idx : String → Option Int}

/-! ## The two maps along a source path -/

/-- Both maps give the setting's type `t` the type `s` of chapter 7. -/
def Same (ownType placeTy : σ.Ty → Option Ty) (t : σ.Ty) (s : Ty) : Prop :=
  ownType t = some s ∧ placeTy t = some s

/-- The part a tag past every variant selects is a field: a type with variants has none
there. -/
theorem partTy_past {s v : Ty} {i : Nat} (h : partTy tc s (.agg false (tc.variants s).length .nil) i = some v) :
    (tc.fields s)[i]? = some v := by
  cases variants : tc.variants s with
  | nil =>
    unfold partTy at h
    rw [variants] at h
    exact h
  | cons c cs =>
    have none_ : (c :: cs)[(c :: cs).length]? = none := List.getElem?_eq_none (Nat.le_refl _)
    have h : (((c :: cs)[(c :: cs).length]?).getD [])[i]? = some v := by
      unfold partTy at h
      rw [variants] at h
      exact h
    rw [none_] at h
    simp at h

/-- The part of a value of the variant `n` has the type a payload step gives it. -/
theorem partTy_variant {s v v' : Ty} {a : Owned} {n i : Nat} (tag : a.tag? = some n)
    (got : partTy tc s a i = some v') (part : stepTy tc s (.payload n i) = some v) : v' = v := by
  cases a with
  | agg b m ps =>
    obtain rfl : m = n := Option.some.inj tag
    obtain ⟨fs, at_, part⟩ := Option.bind_eq_some_iff.1 (show ((tc.variants s)[m]?).bind (·[i]?) = some v from part)
    cases variants : tc.variants s with
    | nil =>
      rw [variants] at at_
      simp at at_
    | cons c cs =>
      have got : (((c :: cs)[m]?).getD [])[i]? = some v' := by
        unfold partTy at got
        rw [variants] at got
        exact got
      rw [variants] at at_
      rw [at_] at got
      exact Option.some.inj (got.symm.trans part)
  | _ => cases tag

/-- A step of an observation keeps the two maps together. -/
theorem step_same (types : TypesMatch sp tc ownType) (within : StepsWithin σ tc placeTy) {t el : σ.Ty} {s : Ty}
    {a : Owned} {o : ObservationStep} {p : Path} (here : Same ownType placeTy t s)
    (step : ObservationStep.part σ a t o = some (p, el)) : ∃ v, Same ownType placeTy el v := by
  obtain ⟨own, placed⟩ := here
  cases o with
  | field f =>
    obtain ⟨⟨i, el'⟩, hf, eq⟩ := Option.map_eq_some_iff.1 (show (σ.field t f).map _ = _ from step)
    cases eq
    obtain ⟨v, known, part⟩ := types.fields t _ s f i own hf
    obtain ⟨v', is, _, at_⟩ := within t s (some (tc.variants s).length) [i] _ placed (.field f i _ hf)
    rcases at_ with ⟨j, eq, _, parts⟩ | ⟨k, eq, _⟩
    · cases eq
      have got := partTy_past (parts (.agg false (tc.variants s).length .nil) rfl rfl)
      exact ⟨v, known, is.trans (got.symm.trans part)⟩
    · cases eq
  | payload vn f =>
    simp only [ObservationStep.part] at step
    split at step
    · next vs i el' hv hf =>
      split at step
      · next c =>
        cases step
        obtain ⟨c1, c2⟩ := Bool.and_eq_true_iff.1 c
        have c2 := beq_iff_eq.1 c2
        obtain ⟨n, tag⟩ := Option.isSome_iff_exists.1 c1
        obtain ⟨v, known, part⟩ := types.payloads t _ s vs vn f n i own hv (c2.trans tag) hf
        obtain ⟨v', is, _, at_⟩ := within t s a.tag? [i] _ placed (.payload vn f vs i _ hv hf c1 c2)
        rcases at_ with ⟨j, eq, _, parts⟩ | ⟨k, eq, _⟩
        · cases eq
          rw [partTy_variant tag (parts a c1 rfl) part] at is
          exact ⟨v, known, is⟩
        · cases eq
      · cases step
    · cases step
  | index z =>
    simp only [ObservationStep.part] at step
    split at step
    · next el' k he _ =>
      cases step
      obtain ⟨v, known, elem⟩ := types.elements t _ s own he
      obtain ⟨v', is, _, at_⟩ := within t s none _ _ placed (.slot k _ he)
      rcases at_ with ⟨_, _, none_, _⟩ | ⟨_, _, elem'⟩
      · rw [none_] at elem
        cases elem
      · exact ⟨v, known, is.trans (elem'.symm.trans elem)⟩
    · cases step
  | _ => simp [ObservationStep.part] at step

/-- So does a path. -/
theorem walk_same (types : TypesMatch sp tc ownType) (within : StepsWithin σ tc placeTy) :
    ∀ (path : SPath) (a : Owned) (t u : σ.Ty) (s : Ty) (q : Path), Same ownType placeTy t s →
      walkPath σ idx a t path = some (q, u) → ∃ v, Same ownType placeTy u v
  | [], _, _, _, s, _, here, walk => by
    simp only [walkPath, Option.some.injEq, Prod.mk.injEq] at walk
    obtain ⟨_, rfl⟩ := walk
    exact ⟨s, here⟩
  | _ :: path, _, _, _, _, _, here, walk => by
    obtain ⟨_, _, el, _, part, rest⟩ := walk_uncons walk
    obtain ⟨v, mid⟩ := step_same types within here part
    rcases rest with ⟨c, r, _, more, _⟩ | ⟨_, _, rfl⟩
    · exact walk_same types within path c el _ v r mid more
    · exact ⟨v, mid⟩

/-- No step leads into a descriptor word, so a path from one selects it. -/
theorem word_path (within : StepsWithin σ tc placeTy) (law : LawfulCells tc) {t u : σ.Ty} (placed : placeTy t = some tc.word)
    {path : SPath} {a : Owned} {q : Path} (walk : walkPath σ idx a t path = some (q, u)) : path = [] := by
  cases path with
  | nil => rfl
  | cons x path =>
    obtain ⟨_, _, _, _, part, _⟩ := walk_uncons walk
    obtain ⟨_, _, open_, _⟩ := within _ _ _ _ _ placed (typeStep_of_part part)
    simp [law.word_primitive] at open_

/-! ## The places steps lead to -/

/-- A step is one of a value of another tag, where the first has none or the same. -/
theorem step_more {tag tag' : Option Nat} {ty el : σ.Ty} {p : Path} (h : TypeStep σ tag ty p el)
    (more : ∀ n, tag = some n → tag' = some n) : TypeStep σ tag' ty p el := by
  cases h with
  | field f i _ hf => exact .field f i _ hf
  | payload vn f vs i _ hv hf c1 c2 =>
    obtain ⟨n, is⟩ := Option.isSome_iff_exists.1 c1
    have now := more n is
    exact .payload vn f vs i _ hv hf (by rw [now]; rfl) (c2.trans (is.trans now.symm))
  | slot k _ he => exact .slot k _ he
  | entry k _ he => exact .entry k _ he

/-- Steps to a path lead there where each tag above it is still there. -/
theorem leads_more {tags tags' : Path → Option Nat} {ty el : σ.Ty} {q : Path} (h : TypeLeads σ tags ty q el)
    (more : ∀ d n, d <+: q → tags d = some n → tags' d = some n) : TypeLeads σ tags' ty q el := by
  induction h generalizing tags' with
  | nil tags ty => exact .nil tags' ty
  | cons t q mid _ step _ ih =>
    exact .cons t q mid _ (step_more step fun n is => more [] n List.nil_prefix is)
      (ih fun d n pre is => more (t ++ d) n ((List.prefix_append_right_inj t).2 pre) is)

/-- The tags the store `s` has above `p` are those of `u`. -/
def TagsAbove (s u : Store) (p : Place) : Prop :=
  ∀ d n, d.covers p = true → tagAt s d = some n → tagAt u d = some n

theorem TagsAbove.above {s u : Store} {p q : Place} (h : TagsAbove s u q) (over : p.covers q = true) :
    TagsAbove s u p :=
  fun d n above is => h d n (covers_through above over) is

theorem led_more {s u : Store} {p : Place} {el : σ.Ty} (led : PlaceLed σ T s p el) (more : TagsAbove s u p) :
    PlaceLed σ T u p el := by
  obtain ⟨ty, top, way⟩ := led
  exact ⟨ty, top, leads_more way fun d n pre is => more ⟨p.root, d⟩ n (covers_iff.2 ⟨rfl, pre⟩) is⟩

/-- Steps lead to a place at one type. -/
theorem led_one (laws : StateLaws σ) {s : Store} {p : Place} {t u : σ.Ty} (h : PlaceLed σ T s p t)
    (h' : PlaceLed σ T s p u) : t = u :=
  ledFrom_type (aligned_led laws T s p t p u h h' (covers_self p))

/-- Steps lead to no place at or below a word. -/
theorem no_word (laws : StateLaws σ) {s : Store} {d : Place} {ty el : σ.Ty} {i : Nat} {rest : Path}
    (base : PlaceLed σ T s d ty) (apart : ∀ tag p el, TypeStep σ tag ty p el → pathsApart p [i] = true)
    (led : PlaceLed σ T s (d.below (i :: rest)) el) : False := by
  have no := component_wordlike (A := PlaceLed σ T s) laws (fun _ _ h => h) base apart _ el
    ⟨_, _, led, ledFrom_self _ _ _⟩
  have over : (d.below [i]).covers (d.below (i :: rest)) = true :=
    covers_iff.2 ⟨rfl, (List.prefix_append_right_inj d.path).2 ⟨rest, rfl⟩⟩
  rw [over] at no
  cases no

/-- A path from one place selects that place, or a part its walk reaches. -/
theorem selected_from {w : Store} {t : σ.Ty} {g a : Place} {ks : List Place} {path : SPath}
    (sel : selectedPlace σ w idx t (.ref g ks) path = some a) :
    (path = [] ∧ a = g) ∨ path ≠ [] ∧ ∃ W q u, ownedAt w g = some W ∧ walkPath σ idx W t path = some (q, u) ∧
      a = ⟨g.root, g.path ++ q⟩ := by
  unfold selectedPlace at sel
  dsimp only at sel
  split at sel
  · next empty =>
    cases sel
    exact .inl ⟨List.isEmpty_iff.1 empty, rfl⟩
  · next some_ =>
    obtain ⟨W, there, sel⟩ := Option.bind_eq_some_iff.1 sel
    obtain ⟨⟨q, u⟩, walk, sel⟩ := Option.bind_eq_some_iff.1 sel
    cases sel
    exact .inr ⟨fun eq => some_ (List.isEmpty_iff.2 eq), W, q, u, there, walk, rfl⟩

theorem selected_over {w : Store} {t : σ.Ty} {g a : Place} {ks : List Place} {path : SPath}
    (sel : selectedPlace σ w idx t (.ref g ks) path = some a) : g.covers a = true := by
  rcases selected_from sel with ⟨_, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩
  · exact covers_self _
  · exact covers_iff.2 ⟨rfl, List.prefix_append _ _⟩

/-- Steps lead to what a path selects from a place they lead to, at the path's
type. -/
theorem selected_led (types : TypesMatch sp tc ownType) (within : StepsWithin σ tc placeTy) {w e : Store} {t u : σ.Ty}
    {s : Ty} {g a : Place} {ks : List Place} {path : SPath} (here : PlaceLed σ T e g t) (same : Same ownType placeTy t s)
    (sel : selectedPlace σ w idx t (.ref g ks) path = some a) (last : pathTy σ t path = some u) (tags : TagsAbove w e a) :
    PlaceLed σ T e a u ∧ ∃ v, Same ownType placeTy u v := by
  rcases selected_from sel with ⟨rfl, rfl⟩ | ⟨_, W, q, u', there, walk, rfl⟩
  · cases (show some t = some u from last)
    exact ⟨here, s, same⟩
  · obtain rfl : u' = u := Option.some.inj ((walk_type walk).symm.trans last)
    refine ⟨?_, walk_same types within path W t _ s q same walk⟩
    have way := leads_of_walk path W t _ q walk
    rw [← tagsAt_owned there] at way
    obtain ⟨ty, top, lead⟩ := here
    exact ⟨ty, top, leads_append lead (leads_more way fun d n pre is =>
      tags ⟨g.root, g.path ++ d⟩ n (covers_iff.2 ⟨rfl, (List.prefix_append_right_inj g.path).2 pre⟩) is)⟩

/-! ## With chapter 7's types of the store -/

variable [DecidableEq Ty] {rt rt' : Root → Option Ty}

omit [DecidableEq Ty] in
/-- Chapter 7's descriptor word lies below a place steps lead to, past a part that no
step reaches. -/
theorem wordPos_apart (cover : StepsCover σ tc placeTy) (beside : WordsApart σ) (roots : WaysKept.RootsMatch placeTy rt T)
    {s : Store} {q : Place} (h : RowEdit.wordPos tc s rt q = true) :
    ∃ d ty i rest, PlaceLed σ T s d ty ∧ q = d.below (i :: rest) ∧
      ∀ tag p el, TypeStep σ tag ty p el → pathsApart p [i] = true := by
  obtain ⟨n, _, h⟩ := List.any_eq_true.1 h
  cases typed : RowEdit.addressTy tc s rt ⟨q.root, q.path.take n⟩ with
  | none =>
    rw [typed] at h
    cases h
  | some v =>
    rw [typed] at h
    have word : wordPath tc v (q.path.drop n) = true := h
    obtain ⟨el, known, led⟩ := WaysKept.addressTy_led cover roots typed
    obtain ⟨i, rest, eq, _, _, apart⟩ := beside el .unit _ (.inr (cover.words _ _ _ known word))
    refine ⟨_, el, i, rest, led, ?_, apart⟩
    rw [← eq]
    show q = ⟨q.root, q.path.take n ++ q.path.drop n⟩
    rw [List.take_append_drop]

/-- A place steps lead to has, where chapter 7 types it, the type it is led to at. -/
theorem placed_type (laws : StateLaws σ) (cover : StepsCover σ tc placeTy) (beside : WordsApart σ)
    (roots : WaysKept.RootsMatch placeTy rt T) {e : Store} {a : Place} {u : σ.Ty} {v want : Ty}
    (led : PlaceLed σ T e a u) (same : Same ownType placeTy u v)
    (placed : RowEdit.selectionPlaced tc e rt want (.one a) = true) : Same ownType placeTy u want := by
  rcases selectionPlaced_one.1 placed with typed | ⟨_, word⟩
  · obtain ⟨el, is, led'⟩ := WaysKept.addressTy_led cover roots typed
    obtain rfl := led_one laws led led'
    obtain rfl : v = want := Option.some.inj (same.2.symm.trans is)
    exact same
  · obtain ⟨d, ty, i, rest, base, rfl, apart⟩ := wordPos_apart cover beside roots word
    exact (no_word laws base apart led).elim

/-- What a path selects from what a reference holds has the path's type in chapter 7,
where chapter 7 types what the reference holds as the source does: at the store `s` where
it is read, while the state's walk is at `w` and the place is typed at `e`. -/
theorem selected_type (laws : StateLaws σ) (law : LawfulCells tc) (types : TypesMatch sp tc ownType)
    (cover : StepsCover σ tc placeTy) (within : StepsWithin σ tc placeTy) (beside : WordsApart σ)
    (word_ : ∃ u, placeTy u = some tc.word) (one : ∀ t u s, ownType t = some s → placeTy u = some s → t = u)
    (roots : WaysKept.RootsMatch placeTy rt T) (roots' : WaysKept.RootsMatch placeTy rt' T) {s w e : Store} {h : Held}
    {z : Sel} {declared want : Ty} {t u : σ.Ty} {path : SPath} {a : Place} (holds : h.sel? = some z)
    (known : ownType t = some declared) (read : RowEdit.selectionPlaced tc s rt declared z = true)
    (sel : selectedPlace σ w idx t h path = some a) (last : pathTy σ t path = some u) (first : TagsAbove s e a)
    (second : TagsAbove w e a) (placed : RowEdit.selectionPlaced tc e rt' want (.one a) = true) :
    Same ownType placeTy u want := by
  cases h with
  | owned _ => cases holds
  | ref g ks =>
    obtain rfl : Sel.one g = z := Option.some.inj holds
    rcases selectionPlaced_one.1 read with typed | ⟨is, word⟩
    · obtain ⟨t', placedT, led⟩ := WaysKept.addressTy_led cover roots typed
      obtain rfl := one t t' declared known placedT
      obtain ⟨led, v, same⟩ := selected_led types within (led_more led (first.above (selected_over sel)))
        ⟨known, placedT⟩ sel last second
      exact placed_type laws cover beside roots' led same placed
    · subst is
      obtain ⟨t', placedT⟩ := word_
      obtain rfl := one t t' _ known placedT
      rcases selected_from sel with ⟨rfl, rfl⟩ | ⟨some_, _, _, _, _, walk, _⟩
      · cases (show some t = some u from last)
        obtain ⟨d, ty, i, rest, base, rfl, apart⟩ := wordPos_apart cover beside roots word
        rcases selectionPlaced_one.1 placed with typed | ⟨rfl, _⟩
        · obtain ⟨_, _, led⟩ := WaysKept.addressTy_led cover roots' typed
          exact (no_word laws (led_more base (first.above (covers_iff.2 ⟨rfl, List.prefix_append _ _⟩))) apart led).elim
        · exact ⟨known, placedT⟩
      · exact absurd (word_path within law placedT walk) some_
  | range b es ks =>
    obtain rfl : Sel.elems b es = z := Option.some.inj holds
    obtain ⟨i, rest, n, el, g, rfl, _, _, elem, at_, sel⟩ := selected_run.1 sel
    have last : pathTy σ el rest = some u := by simpa only [pathTy, elem, Option.bind_some] using last
    obtain ⟨v, knownE, names⟩ := types.elements t el declared known elem
    rw [selectionPlaced_elems] at read
    obtain ⟨led, placedE⟩ := WaysKept.elements_led cover one roots knownE names read g (List.mem_of_getElem? at_)
    obtain ⟨led, v, same⟩ := selected_led types within (led_more led (first.above (selected_over sel)))
      ⟨knownE, placedE⟩ sel last second
    exact placed_type laws cover beside roots' led same placed

/-- The same of a path from a root that holds a value of the type its binding is
declared with. -/
theorem rooted_type (laws : StateLaws σ) (types : TypesMatch sp tc ownType)
    (cover : StepsCover σ tc placeTy) (within : StepsWithin σ tc placeTy) (beside : WordsApart σ)
    (one : ∀ t u s, ownType t = some s → placeTy u = some s → t = u) (roots : WaysKept.RootsMatch placeTy rt T)
    {w e : Store} {r : Root} {ks : List Place} {declared want : Ty} {t u : σ.Ty} {path : SPath} {a : Place}
    (top : rt r = some declared) (known : ownType t = some declared)
    (sel : selectedPlace σ w idx t (.ref ⟨r, []⟩ ks) path = some a) (last : pathTy σ t path = some u)
    (tags : TagsAbove w e a) (placed : RowEdit.selectionPlaced tc e rt want (.one a) = true) :
    Same ownType placeTy u want := by
  obtain ⟨t', typed, placedT⟩ := roots r declared top
  obtain rfl := one t t' declared known placedT
  obtain ⟨led, v, same⟩ := selected_led types within (e := e) ⟨t, typed, .nil _ _⟩ ⟨known, placedT⟩ sel last tags
  exact placed_type laws cover beside roots led same placed

omit [DecidableEq Ty] in
/-- Two source types that chapter 7 gives one place's type are one. -/
theorem same_type (one : ∀ t u s, ownType t = some s → placeTy u = some s → t = u) {t u : σ.Ty} {s : Ty}
    (left : Same ownType placeTy t s) (right : Same ownType placeTy u s) : t = u :=
  one t u s left.1 right.2

end SelectedTypes
end DescribeProof
end Kernel
