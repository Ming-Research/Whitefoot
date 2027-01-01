module

public import Whitefoot.OwnProofs.FitEdit
public import Whitefoot.OwnProofs.RowHeldFit
public import Whitefoot.StateProof.MidRow

/-!
# A typed path in a store some of a row's writes have changed

Chapter 7 types each place a reference selects and each place a row writes, by
its address (`RowEdit.addressTy`), and the values of the machine's store fit
those types. This file follows a typed path of an observation through the store
part of the way along the row (`cut_along`). As long as no written place covers
where the path has come to, its windows have the words they had, and their
shape. Where one does, all the path goes on to lies below that place. So each
part a state observes there lies on the path in the machine's own store, below
a place written since, or at a word of a window the path leads to (`seen_before`).
-/

@[expose] public section


namespace Kernel
namespace StateProof
namespace TypedPath

open Writes PlacesAgree RegionReads PlacesSeen MidRow

variable {T : Type} {tc : TypeCells T} {rt : Root → Option T} {s : Store}

/-! ## The shape of a window, whatever its slots hold -/

theorem shaped_of_fit {m : Nat} {b e : T} {w : Owned} (elem : tc.elem b = some e)
    (plain : (tc.primitive b || tc.handle b) = false) (keyed : tc.keyed b = false)
    (fit : fitsF tc m b w [] = true) : Shaped tc b w := by
  obtain ⟨p, q⟩ := Bool.or_eq_false_iff.1 plain
  cases m with
  | zero => simp [fitsF] at fit
  | succ m =>
    cases w
    case agg hp tag ps =>
      simp only [fitsF, show ([] : List Path).contains [] = false from rfl, Bool.false_eq_true, ↓reduceIte,
        Bool.and_eq_true, elem, keyed] at fit
      exact window_mono (fun _ _ => rfl) fit.2.1
    all_goals simp [fitsF, p, q] at fit

/-- A value that fits a type with parts is an aggregate. -/
theorem tagged_of_fit {m : Nat} {b : T} {w : Owned} (plain : (tc.primitive b || tc.handle b) = false)
    (fit : fitsF tc m b w [] = true) : w.tag?.isSome = true := by
  obtain ⟨p, q⟩ := Bool.or_eq_false_iff.1 plain
  cases m with
  | zero => simp [fitsF] at fit
  | succ m =>
    cases w
    case agg => rfl
    all_goals simp [fitsF, p, q] at fit

theorem shaped_edit {b : T} {v v' : Owned} {j : Nat} {rest : Path} {x : Option Owned} (h : Shaped tc b v)
    (edit : v.setAt (Layout.slots :: j :: rest) x = some v') : Shaped tc b v' := by
  obtain ⟨hp, tag, b1, s1, len, b2, s2, cap, b3, s3, head, sh, st, xs, tail, rfl⟩ := window_form h
  have step : ∀ c : Owned, (Owned.agg hp tag (.full (.int b1 s1 len) (.full (.int b2 s2 cap)
      (.full (.int b3 s3 head) (.full c tail))))).setAt (Layout.slots :: j :: rest) x =
      (c.setAt (j :: rest) x).map fun c' => Owned.agg hp tag (.full (.int b1 s1 len) (.full (.int b2 s2 cap)
        (.full (.int b3 s3 head) (.full c' tail)))) := by
    intro c
    cases inner : c.setAt (j :: rest) x <;> simp [Owned.setAt, Parts.get?, Parts.set?, Layout.slots, inner]
  rw [step] at edit
  obtain ⟨c', hc, rfl⟩ := Option.map_eq_some_iff.1 edit
  obtain ⟨tags, count⟩ := setAt_shape hc
  cases c'
  case agg sh' st' ys =>
    have h := window_iff.1 h
    exact window_iff.2 ⟨⟨(show xs.length = ys.length from count).symm.trans h.1.1, h.1.2⟩, fun _ _ => rfl⟩
  all_goals cases tags

/-! ## The writes of a row -/

/-- The store after writes at the places `D`, the last first, each a place with
a type when it was written. -/
inductive Wrote (tc : TypeCells T) (rt : Root → Option T) (s : Store) : List Place → Store → Prop
  | none : Wrote tc rt s [] s
  | put {D : List Place} {t u : Store} {d : Place} {h : Option Held} : Wrote tc rt s D t → t.put d h = some u →
      (RowEdit.addressTy tc t rt d).isSome = true → Wrote tc rt s (d :: D) u

/-- No place of `D` covers `c`. -/
def Clear (D : List Place) (c : Place) : Prop := ∀ d ∈ D, d.covers c = false

theorem Clear.rest {D : List Place} {c d : Place} (h : Clear (d :: D) c) : Clear D c :=
  fun d' hd => h d' (List.mem_cons_of_mem _ hd)

theorem address_put {t u : Store} {c d : Place} {h : Option Held} (put : t.put d h = some u)
    (free : d.covers c = false) : RowEdit.addressTy tc u rt c = RowEdit.addressTy tc t rt c :=
  RowEdit.addressTy_put put fun hc => by rw [free] at hc; cases hc

theorem address_wrote {D : List Place} {t : Store} (w : Wrote tc rt s D t) {c : Place} (free : Clear D c) :
    RowEdit.addressTy tc t rt c = RowEdit.addressTy tc s rt c := by
  induction w with
  | none => rfl
  | put _ put _ ih => exact (address_put put (free _ List.mem_cons_self)).trans (ih free.rest)

/-- A typed place that is not above a window lies apart from it or in one of its
slots. -/
theorem under_window {A d : Place} {b U e : T} (ta : RowEdit.addressTy tc s rt A = some b)
    (td : RowEdit.addressTy tc s rt d = some U) (elem : tc.elem b = some e) (free : d.covers A = false) :
    d.overlaps A = false ∨ ∃ j rest, d = A.below (Layout.slots :: j :: rest) := by
  cases ho : d.overlaps A with
  | false => exact Or.inl rfl
  | true =>
    refine Or.inr ?_
    have cov : A.covers d = true := by
      rcases Bool.or_eq_true_iff.1 ho with h | h
      · rw [free] at h
        cases h
      · exact h
    obtain ⟨l, rfl, route⟩ := FitEdit.route_between ta td cov
    cases l with
    | nil =>
      rw [below_nil, ov_covers_refl] at free
      cases free
    | cons i l =>
      cases l with
      | nil =>
        simp only [RowEdit.route, elem] at route
        split at route <;> cases route
      | cons j rest =>
        simp only [RowEdit.route, elem] at route
        split at route
        · cases route
        · split at route
          · rename_i hi
            rw [beq_iff_eq.1 hi]
            exact ⟨j, rest, rfl⟩
          · cases route

/-- A write below a value leaves its tag, and one apart from it all of it. -/
theorem tag_put {t u : Store} {c d : Place} {h : Option Held} (put : t.put d h = some u)
    (free : d.covers c = false) : (ownedAt t c).map Owned.tag? = (ownedAt u c).map Owned.tag? := by
  cases ho : d.overlaps c with
  | false =>
    unfold ownedAt
    rw [get?_put_apart put ho]
  | true =>
    have cov : c.covers d = true := by
      rcases Bool.or_eq_true_iff.1 ho with h | h
      · rw [free] at h
        cases h
      · exact h
    obtain ⟨hr, l, hl⟩ := ov_covers_iff.1 cov
    have hd : d = c.below l := by
      cases d
      cases c
      simp only at hr hl
      simp only [Place.below, hr, hl]
    subst hd
    cases l with
    | nil =>
      rw [below_nil, ov_covers_refl] at free
      cases free
    | cons i l =>
      obtain ⟨v, v', x, one, two, edit⟩ := FitEdit.put_below (List.cons_ne_nil _ _) put
      unfold ownedAt
      rw [one, two]
      exact congrArg some (setAt_shape edit).1

theorem tag_wrote {D : List Place} {t : Store} (w : Wrote tc rt s D t) {c : Place} (free : Clear D c) :
    (ownedAt s c).map Owned.tag? = (ownedAt t c).map Owned.tag? := by
  induction w with
  | none => rfl
  | put _ put _ ih => exact (ih free.rest).trans (tag_put put (free _ List.mem_cons_self))

/-- A window that no written place covers has the words it had, and its shape. -/
theorem window_wrote (lawful : LawfulCells tc) {D : List Place} {t : Store} (w : Wrote tc rt s D t) {c : Place}
    {b e : T} (elem : tc.elem b = some e) (addr : RowEdit.addressTy tc s rt c = some b) (free : Clear D c) :
    SameHead tc s t c ∧ ((∀ a, ownedAt s c = some a → Shaped tc b a) → ∀ a, ownedAt t c = some a → Shaped tc b a) := by
  induction w with
  | none => exact ⟨⟨fun _ _ => rfl, fun _ _ _ => rfl⟩, id⟩
  | @put D t u d h w put typed ih =>
    obtain ⟨head, shape⟩ := ih free.rest
    obtain ⟨U, td⟩ := Option.isSome_iff_exists.1 typed
    have at_ := under_window ((address_wrote w free.rest).trans addr) td elem (free _ List.mem_cons_self)
    refine ⟨head.trans (put_head lawful put at_), fun first a ha => ?_⟩
    rcases at_ with apart | ⟨j, rest, rfl⟩
    · refine shape first a ?_
      rw [← ha]
      unfold ownedAt
      rw [get?_put_apart put apart]
    · obtain ⟨v, v', x, one, two, edit⟩ := FitEdit.put_below (List.cons_ne_nil _ _) put
      have here : ownedAt t c = some v := by
        unfold ownedAt
        rw [one]
      have there : ownedAt u c = some v' := by
        unfold ownedAt
        rw [two]
      rw [there] at ha
      cases ha
      exact shaped_edit (shape first v here) edit

/-! ## Along a typed path -/

/-- The path has come to a place of its type, or to one with no value in either
store, or its type has no parts, as that of a word of a window's layout, which is
no part of the window's type. -/
def Comes (tc : TypeCells T) (rt : Root → Option T) (s t : Store) (c : Place) (b : T) : Prop :=
  RowEdit.addressTy tc s rt c = some b ∨ (ownedAt s c = none ∧ ownedAt t c = none) ∨
    (tc.primitive b || tc.handle b) = true

theorem none_below {st : Store} {c : Place} (h : ownedAt st c = none) (l : Path) : ownedAt st (c.below l) = none := by
  have e := ownedAt_suffix st c l
  rw [h] at e
  exact e

theorem word_none {st : Store} {c : Place} (h : ownedAt st c = none) (k : Nat) : wordAt st c k = none := by
  have below := none_below h [k]
  unfold ownedAt at below
  unfold wordAt
  split at below
  · cases below
  · rename_i no
    split
    · rename_i n at_
      exact absurd at_ (no _)
    · rfl

theorem extent_none {st : Store} {c : Place} (h : ownedAt st c = none) (b : T) (i : Nat) :
    MidRow.extentAt tc st c b i = none := by
  unfold ownedAt at h
  unfold MidRow.extentAt
  split at h
  · cases h
  · rename_i no
    split
    · rename_i v at_
      exact absurd at_ (no _)
    · rfl

variable {val : Valuation} {t : Store} {D : List Place} {q : Place}

theorem comes_field (w : Wrote tc rt s D t) {c : Place} {b u : T} {i : Nat}
    (fit : ∀ v, RowEdit.addressTy tc s rt c = some b → ownedAt s c = some v → ∃ m, fitsF tc m b v [] = true)
    (plain : (tc.primitive b || tc.handle b) = false) (elem : tc.elem b = none) (struct_ : tc.variants b = [])
    (field : (tc.fields b)[i]? = some u) (free : Clear D c) (comes : Comes tc rt s t c b) :
    Comes tc rt s t (c.below [i]) u := by
  rcases comes with addr | ⟨one, two⟩ | leaf
  · cases ha : ownedAt s c with
    | none =>
      have tags := tag_wrote w free
      rw [ha] at tags
      have gone : ownedAt t c = none := Option.map_eq_none_iff.1 tags.symm
      exact Or.inr (Or.inl ⟨none_below ha _, none_below gone _⟩)
    | some v =>
      obtain ⟨m, hm⟩ := fit v addr ha
      have tagged := tagged_of_fit plain hm
      cases v
      case agg hp tag ps =>
        have part : partTy tc b (.agg hp tag ps) i = some u := by
          simp only [partTy, struct_]
          exact field
        exact Or.inl (RowHeldFit.addressTy_below addr
          (RowHeldFit.route_field (held_of_owned ha) plain elem part))
      all_goals cases tagged
  · exact Or.inr (Or.inl ⟨none_below one _, none_below two _⟩)
  · rw [plain] at leaf
    cases leaf

theorem comes_payload (w : Wrote tc rt s D t) {c : Place} {b u : T} {v i : Nat} {fs : List T}
    (plain : (tc.primitive b || tc.handle b) = false) (elem : tc.elem b = none) (variant : (tc.variants b)[v]? = some fs)
    (field : fs[i]? = some u) (free : Clear D c) (tagged : ∃ a, ownedAt t c = some a ∧ a.tag? = some v)
    (comes : Comes tc rt s t c b) : Comes tc rt s t (c.below [i]) u := by
  obtain ⟨a, ha, tag⟩ := tagged
  rcases comes with addr | ⟨one, two⟩ | leaf
  · have tags := tag_wrote w free
    rw [ha] at tags
    obtain ⟨a', ha', same⟩ := Option.map_eq_some_iff.1 tags
    rw [tag] at same
    cases a'
    case agg hp tag' ps =>
      cases same
      have part : partTy tc b (.agg hp v ps) i = some u := by
        cases hs : tc.variants b with
        | nil =>
          rw [hs] at variant
          cases variant
        | cons x xs =>
          rw [hs] at variant
          simp only [partTy, hs, variant, Option.getD_some]
          exact field
      exact Or.inl (RowHeldFit.addressTy_below addr
        (RowHeldFit.route_field (held_of_owned ha') plain elem part))
    all_goals cases same
  · rw [two] at ha
    cases ha
  · rw [plain] at leaf
    cases leaf

theorem comes_slot {c : Place} {b u : T} (j : Nat) (plain : (tc.primitive b || tc.handle b) = false)
    (elem : tc.elem b = some u) (comes : Comes tc rt s t c b) : Comes tc rt s t (c.below (Layout.slotPath j)) u := by
  rcases comes with addr | ⟨one, two⟩ | leaf
  · exact Or.inl (RowHeldFit.addressTy_below addr (RowHeldFit.route_slot plain elem))
  · exact Or.inr (Or.inl ⟨none_below one _, none_below two _⟩)
  · rw [plain] at leaf
    cases leaf

/-- What holds of a window the path passes, where no written place covers it. -/
theorem head_of (lawful : LawfulCells tc) (w : Wrote tc rt s D t)
    (fit : ∀ c b v, q.covers c = true → RowEdit.addressTy tc s rt c = some b → ownedAt s c = some v →
      ∃ m, fitsF tc m b v [] = true)
    {c : Place} {b e : T} (under : q.covers c = true) (comes : Comes tc rt s t c b) (elem : tc.elem b = some e)
    (plain : (tc.primitive b || tc.handle b) = false) (keyed : tc.keyed b = false) (free : Clear D c) :
    SameHead tc s t c ∧ ∀ a, ownedAt t c = some a → Shaped tc b a := by
  rcases comes with addr | ⟨one, two⟩ | leaf
  · obtain ⟨head, shape⟩ := window_wrote lawful w elem addr free
    refine ⟨head, shape fun a ha => ?_⟩
    obtain ⟨m, hm⟩ := fit c b a under addr ha
    exact shaped_of_fit elem plain keyed hm
  · refine ⟨⟨fun k _ => ?_, fun b _ i => ?_⟩, fun a ha => ?_⟩
    · rw [word_none one, word_none two]
    · rw [extent_none one, extent_none two]
    · rw [two] at ha
      cases ha
  · rw [plain] at leaf
    cases leaf

/-- What `cut_along` finds of a path: the windows it passes keep their words and
their shape up to its end, or up to a place below a written one. -/
def CutAt (tc : TypeCells T) (val : Valuation) (s t : Store) (D : List Place) (x : Sel) (ts : List (StepR T)) : Prop :=
  ∃ k, FitsAlong tc val t (Shaped tc) x (ts.take k) ∧ KeepsAlong tc val t (SameHead tc s t) x (ts.take k) ∧
    (ts.take k = ts ∨ ∀ y, VariantsHeld tc val t x (ts.take k) → walkFrom tc val t (some x) (ts.take k) = some y →
      ∃ c, y = .one c ∧ ∃ d ∈ D, d.covers c = true)

/-- One step before a path that `CutAt` holds of. -/
theorem CutAt.cons {x : Sel} {r : StepR T} {ts : List (StepR T)}
    (fits : ∀ q b a, x = .one q → r.baseTy? = some b → ownedAt t q = some a → Shaped tc b a)
    (heads : ∀ c, x = .one c → r.baseTy?.isSome = true → SameHead tc s t c)
    (next : tagHeld t x r → ∀ y, selStep tc val t x r = some y → CutAt tc val s t D y ts) :
    CutAt tc val s t D x (r :: ts) := by
  by_cases go : tagHeld t x r ∧ ∃ y, selStep tc val t x r = some y
  · obtain ⟨vh, y, hy⟩ := go
    obtain ⟨k, f, h, ends⟩ := next vh y hy
    refine ⟨k + 1, ⟨fits, fun _ y' hy' => ?_⟩, ⟨heads, fun _ y' hy' => ?_⟩, ?_⟩
    · rw [hy] at hy'
      cases hy'
      exact f
    · rw [hy] at hy'
      cases hy'
      exact h
    · rcases ends with whole | cut
      · exact Or.inl (congrArg (r :: ·) whole)
      · refine Or.inr fun z vs hz => cut z (vs.2 y hy) ?_
        have hz : walkFrom tc val t (selStep tc val t x r) (ts.take k) = some z := hz
        rw [hy] at hz
        exact hz
  · refine ⟨ts.length + 1, ⟨fits, fun vh y hy => absurd ⟨vh, y, hy⟩ go⟩, ⟨heads, fun vh y hy => absurd ⟨vh, y, hy⟩ go⟩,
      Or.inl (congrArg (r :: ·) List.take_length)⟩

/-- A typed path from a place keeps the words and the shape of each window it
passes, as far as no written place covers where it has come to. -/
theorem cut_along (lawful : LawfulCells tc) (w : Wrote tc rt s D t)
    (fit : ∀ c b v, q.covers c = true → RowEdit.addressTy tc s rt c = some b → ownedAt s c = some v →
      ∃ m, fitsF tc m b v [] = true)
    {b : T} {ts : List (StepR T)} (typed : PathTyped tc b ts) :
    ∀ {c : Place}, q.covers c = true → Comes tc rt s t c b → CutAt tc val s t D (.one c) ts := by
  have cut : ∀ {c : Place} {ts : List (StepR T)}, ¬ Clear D c → CutAt tc val s t D (.one c) ts := by
    intro c ts hc
    refine ⟨0, trivial, trivial, Or.inr fun y _ hy => ?_⟩
    cases hy
    refine ⟨c, rfl, Classical.byContradiction fun none_ => hc fun d hd => ?_⟩
    exact Bool.eq_false_iff.2 fun h => none_ ⟨d, hd, h⟩
  have down : ∀ {c : Place} (l : Path), q.covers c = true → q.covers (c.below l) = true :=
    fun l h => ov_covers_trans h (ov_covers_below _ l)
  induction typed with
  | nil b => exact fun _ _ => ⟨0, trivial, trivial, Or.inl rfl⟩
  | measure m plain elem =>
    exact fun _ _ => ⟨1, ⟨fun _ _ _ _ h _ => (by cases h), fun _ _ _ => trivial⟩,
      ⟨fun _ _ h => (by cases h), fun _ _ _ => trivial⟩, Or.inl rfl⟩
  | @field b u i ts plain elem struct_ hf _ ih =>
    intro c under comes
    by_cases free : Clear D c
    · refine CutAt.cons (fun _ _ _ _ h _ => by cases h) (fun _ _ h => by cases h) fun _ y hy => ?_
      cases hy
      exact ih (down [i] under) (comes_field w (fun v => fit c b v under) plain elem struct_ hf free comes)
    · exact cut free
  | @payload b u v i fs ts plain elem hv hf _ ih =>
    intro c under comes
    by_cases free : Clear D c
    · refine CutAt.cons (fun _ _ _ _ h _ => by cases h) (fun _ _ h => by cases h) fun vh y hy => ?_
      cases hy
      exact ih (down [i] under) (comes_payload w plain elem hv hf free vh comes)
    · exact cut free
  | @index b u k ts plain elem keyed _ ih =>
    intro c under comes
    by_cases free : Clear D c
    · obtain ⟨head, shape⟩ := head_of lawful w fit under comes elem plain keyed free
      refine CutAt.cons (fun p b' a hp hb ha => ?_) (fun p hp _ => ?_) fun _ y hy => ?_
      · cases hp
        cases hb
        exact shape a ha
      · cases hp
        exact head
      · obtain ⟨⟨n, h, m⟩, hd, hy⟩ := Option.bind_eq_some_iff.1
          (show (descriptor t c).bind (fun (_, h, m) =>
            (slotPlaces (tc.subscript b) c h m [val k]).head?.map Sel.one) = some y from hy)
        cases hy
        exact ih (down _ under) (comes_slot _ plain elem comes)
    · exact cut free
  | @many b u r plain elem keyed hb =>
    intro c under comes
    by_cases free : Clear D c
    · obtain ⟨head, shape⟩ := head_of lawful w fit under comes elem plain keyed free
      refine CutAt.cons (fun p b' a hp hb' ha => ?_) (fun p hp _ => ?_) fun _ y hy =>
        ⟨0, trivial, trivial, Or.inl rfl⟩
      · cases hp
        rw [hb] at hb'
        cases hb'
        exact shape a ha
      · cases hp
        exact head
    · exact cut free

/-! ## What a state observes there -/

section Seen

variable [DecidableEq T] {σ : StateSetting} {Fit : T → Owned → Prop} {idx : String → Option Int}

omit [DecidableEq T] in
/-- An observation goes the way of the path cut short. -/
theorem seen_take {ty : σ.Ty} {o : ObservationPath} {ts : List (StepR T)} (h : Seen σ tc Fit idx val ty o ts) :
    ∀ k, Seen σ tc Fit idx val ty o (ts.take k) := by
  induction h with
  | cut ty o =>
    intro k
    rw [List.take_nil]
    exact .cut ty o
  | field hf _ ih => intro k; cases k with
    | zero => exact .cut _ _
    | succ k => exact .field hf (ih k)
  | payload hv hi hf _ ih => intro k; cases k with
    | zero => exact .cut _ _
    | succ k => exact .payload hv hi hf (ih k)
  | index plain named alike _ ih => intro k; cases k with
    | zero => exact .cut _ _
    | succ k => exact .index plain named alike (ih k)
  | measure hm words => intro k; cases k with
    | zero => exact .cut _ _
    | succ k => rw [List.take_succ_cons, List.take_nil]; exact .measure hm words
  | interval plain hl hh alike => intro k; cases k with
    | zero => exact .cut _ _
    | succ k => rw [List.take_succ_cons, List.take_nil]; exact .interval plain hl hh alike
  | page plain hi alike => intro k; cases k with
    | zero => exact .cut _ _
    | succ k => rw [List.take_succ_cons, List.take_nil]; exact .page plain hi alike
  | segment plain hi alike => intro k; cases k with
    | zero => exact .cut _ _
    | succ k => rw [List.take_succ_cons, List.take_nil]; exact .segment plain hi alike
  | window plain alike => intro k; cases k with
    | zero => exact .cut _ _
    | succ k => rw [List.take_succ_cons, List.take_nil]; exact .window plain alike

omit [DecidableEq T] in
/-- Where a range has elements below the length, the step to it selects some. -/
theorem range_selects {st : Store} {z y : Sel} {b : T} {lo hi : Sym}
    (h : z.rangeBelow tc st b (val lo) (val hi) = some y) :
    ∃ base es, selStep tc val st z (.range b lo hi) = some (.elems base es) := by
  cases z with
  | one c =>
    obtain ⟨⟨n, h', c'⟩, hd, _⟩ := Option.bind_eq_some_iff.1 h
    have e : selStep tc val st (.one c) (.range b lo hi) =
        some (.elems (c.run.advance (val lo)) (slotPlaces (tc.subscript b) c h' c' (offsets (val lo) (val hi)))) := by
      simp only [selStep, hd, Option.map_some]
    exact ⟨_, _, e⟩
  | elems base es =>
    simp only [Sel.rangeBelow] at h
    split at h
    · cases h
    · rename_i keyed
      have e : selStep tc val st (.elems base es) (.range b lo hi) =
          some (.elems (base.advance (val lo)) ((es.drop (val lo)).take (val hi - val lo))) := by
        simp only [selStep]
        exact ite_eq_right keyed
      exact ⟨_, _, e⟩

/-- A part that lies on a path in the later store lies on it in the machine's, or
below a place written since. -/
theorem cut_before {x : Sel} {ts : List (StepR T)} (plain : ∀ r ∈ ts, plainStep r = true) {support : Bool} {z : Place}
    {k : Nat} (keeps : KeepsAlong tc val t (SameHead tc s t) x (ts.take k))
    (ends : ts.take k = ts ∨ ∀ y, VariantsHeld tc val t x (ts.take k) →
      walkFrom tc val t (some x) (ts.take k) = some y → ∃ c, y = .one c ∧ ∃ d ∈ D, d.covers c = true)
    (lies : Lies tc val t x (ts.take k) support z) :
    LiesOn tc val s x ts support z ∨ ∃ d, Met tc val s D x ts d ∧ d.covers z = true := by
  have plain' : ∀ r ∈ ts.take k, plainStep r = true := fun r hr => plain r (List.mem_of_mem_take hr)
  rcases ends with whole | cut
  · rw [whole] at keeps lies
    exact lies_before plain keeps.kept lies
  · rcases lies with ⟨hs, j, h, vs⟩ | ⟨y, h, vs, e, he, hc⟩
    · rcases stands_before (D := D) (fun r hr => plain' r (List.mem_of_mem_take hr)) (keeps.kept.take j) vs h with
        h | ⟨d, hd, cov⟩
      · rw [List.take_take] at h
        exact Or.inl (Or.inl ⟨hs, _, h⟩)
      · exact Or.inr ⟨d, hd.front.front, cov z List.mem_cons_self⟩
    · rcases h with h | ⟨front, b, lo, hi, w, eq, h, hy⟩
      · obtain ⟨c, rfl, d, hd, cov⟩ := cut y vs h.2
        rw [List.mem_singleton.1 he] at hc
        rcases stands_before (D := D) plain' keeps.kept vs h with h | ⟨d', hd', cov'⟩
        · exact Or.inr ⟨d, ⟨hd, k, c, h, cov⟩, ov_covers_trans cov hc⟩
        · exact Or.inr ⟨d', hd'.front, ov_covers_trans (cov' c List.mem_cons_self) hc⟩
      · obtain ⟨base, es, sel⟩ := range_selects hy
        have walk : walkFrom tc val t (some x) (ts.take k) = some (.elems base es) := by
          have first : walkFrom tc val t (some x) front = some w := h.2
          rw [eq]
          unfold walkFrom at first ⊢
          rw [List.foldl_append, first]
          exact sel
        obtain ⟨c, bad, _⟩ := cut _ vs walk
        cases bad

/-! ## From what a reference holds -/

omit [DecidableEq T] in
/-- `cut_along` from what a reference holds. -/
theorem cut_from (lawful : LawfulCells tc) (w : Wrote tc rt s D t) {x : Sel}
    (fit : ∀ q ∈ x.places, ∀ c b v, q.covers c = true → RowEdit.addressTy tc s rt c = some b →
      ownedAt s c = some v → ∃ m, fitsF tc m b v [] = true)
    {u : T} {ts : List (StepR T)} (typed : FromTyped tc u x ts) (comes : ∀ q ∈ x.places, Comes tc rt s t q u) :
    CutAt tc val s t D x ts := by
  cases x with
  | one c =>
    exact cut_along lawful w (fit c List.mem_cons_self) typed (ov_covers_refl c) (comes c List.mem_cons_self)
  | elems b es =>
    have typed : RunTyped tc u ts := typed
    cases typed with
    | nil => exact ⟨0, trivial, trivial, Or.inl rfl⟩
    | @index b' k ts rest =>
      refine CutAt.cons (fun _ _ _ h _ _ => by cases h) (fun _ h _ => by cases h) fun _ y hy => ?_
      obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 (show es[val k]?.map Sel.one = some y from hy)
      have mem : e ∈ es := List.mem_of_getElem? he
      exact cut_along lawful w (fit e mem) rest (ov_covers_refl e) (comes e mem)
    | range | measure =>
      exact CutAt.cons (fun _ _ _ h _ _ => by cases h) (fun _ h _ => by cases h) fun _ _ _ =>
        ⟨0, trivial, trivial, Or.inl rfl⟩

omit [DecidableEq T] in
theorem run_take {ty : σ.Ty} {o : ObservationPath} {ts : List (StepR T)} (h : RunSeen σ tc Fit idx val ty o ts)
    (k : Nat) : RunSeen σ tc Fit idx val ty o (ts.take k) := by
  cases h with
  | cut =>
    rw [List.take_nil]
    exact .cut _
  | measure m o => exact .measure m o _
  | index he named h =>
    cases k with
    | zero => exact .cut _
    | succ k => exact .index he named (seen_take h k)
  | interval he hl hh =>
    cases k with
    | zero => exact .cut _
    | succ k =>
      rw [List.take_succ_cons, List.take_nil]
      exact .interval he hl hh

theorem stands_step {st : Store} {x z : Sel} {r : StepR T} {ts : List (StepR T)}
    (h : StandsFrom tc val st x (r :: ts) z) : ∃ y, selStep tc val st x r = some y ∧ StandsFrom tc val st y ts z := by
  obtain ⟨held, walk⟩ := h
  simp only [stepsHeld, Bool.and_eq_true] at held
  rw [walk_cons] at walk
  cases hx : selStep tc val st x r with
  | none =>
    rw [hx, walk_none] at walk
    cases walk
  | some y =>
    rw [hx] at walk held
    exact ⟨y, rfl, held.2, walk⟩

/-- Where a beginning of a typed path comes to, before the path's end: a place of
the type the next step is taken from, or one below a written place. -/
theorem comes_along (w : Wrote tc rt s D t)
    (fit : ∀ c b v, q.covers c = true → RowEdit.addressTy tc s rt c = some b → ownedAt s c = some v →
      ∃ m, fitsF tc m b v [] = true)
    {b : T} {ts : List (StepR T)} (typed : PathTyped tc b ts) :
    ∀ (k : Nat) {c c' : Place}, q.covers c = true → Comes tc rt s t c b → VariantsHeld tc val t (.one c) (ts.take k) →
      StandsFrom tc val t (.one c) (ts.take k) (.one c') →
      ts.drop k = [] ∨ (∃ d ∈ D, d.covers c' = true) ∨ ∃ b', Comes tc rt s t c' b' ∧ PathTyped tc b' (ts.drop k) := by
  have zero : ∀ {b : T} {ts : List (StepR T)} {c c' : Place}, PathTyped tc b ts → Comes tc rt s t c b →
      StandsFrom tc val t (.one c) (ts.take 0) (.one c') → ∃ b', Comes tc rt s t c' b' ∧ PathTyped tc b' (ts.drop 0) := by
    intro b ts c c' typed comes h
    have e : c = c' := Sel.one.inj (Option.some.inj h.2)
    subst e
    exact ⟨b, comes, typed⟩
  have down : ∀ {c : Place} (l : Path), q.covers c = true → q.covers (c.below l) = true :=
    fun l h => ov_covers_trans h (ov_covers_below _ l)
  have below : ∀ {c c' : Place} {ts : List (StepR T)}, ¬ Clear D c → .deref ∉ ts →
      StandsFrom tc val t (.one c) ts (.one c') → ∃ d ∈ D, d.covers c' = true := by
    intro c c' ts hc nd h
    refine Classical.byContradiction fun none_ => hc fun d hd => ?_
    exact Bool.eq_false_iff.2 fun cov =>
      none_ ⟨d, hd, ov_covers_trans cov (stands_under nd h c' List.mem_cons_self)⟩
  have noDeref : ∀ {b : T} {ts : List (StepR T)} (k : Nat), PathTyped tc b ts → .deref ∉ ts.take k := by
    intro b ts k typed hm
    have bad := typed.plain _ (List.mem_of_mem_take hm)
    cases bad
  induction typed with
  | nil b => exact fun k _ _ _ _ _ _ => Or.inl List.drop_nil
  | measure m plain elem =>
    intro k c c' _ comes _ h
    cases k with
    | zero => exact Or.inr (Or.inr (zero (.measure m plain elem) comes h))
    | succ k => exact Or.inl (by rw [List.drop_succ_cons, List.drop_nil])
  | many plain elem keyed hb =>
    intro k c c' _ comes _ h
    cases k with
    | zero => exact Or.inr (Or.inr (zero (.many plain elem keyed hb) comes h))
    | succ k => exact Or.inl (by rw [List.drop_succ_cons, List.drop_nil])
  | @field b u i ts plain elem struct_ hf rest ih =>
    intro k c c' under comes vs h
    have typed : PathTyped tc b (.field i :: ts) := .field plain elem struct_ hf rest
    cases k with
    | zero => exact Or.inr (Or.inr (zero typed comes h))
    | succ k =>
      by_cases free : Clear D c
      · obtain ⟨y, hy, h'⟩ := stands_step h
        have vs' := vs.2 y hy
        cases hy
        rw [List.drop_succ_cons]
        exact ih k (down [i] under) (comes_field w (fun v => fit c b v under) plain elem struct_ hf free comes) vs' h'
      · exact Or.inr (Or.inl (below free (noDeref (k + 1) typed) h))
  | @payload b u v i fs ts plain elem hv hf rest ih =>
    intro k c c' under comes vs h
    have typed : PathTyped tc b (.payload v i :: ts) := .payload plain elem hv hf rest
    cases k with
    | zero => exact Or.inr (Or.inr (zero typed comes h))
    | succ k =>
      by_cases free : Clear D c
      · obtain ⟨y, hy, h'⟩ := stands_step h
        have vs' := vs.2 y hy
        cases hy
        rw [List.drop_succ_cons]
        exact ih k (down [i] under) (comes_payload w plain elem hv hf free vs.1 comes) vs' h'
      · exact Or.inr (Or.inl (below free (noDeref (k + 1) typed) h))
  | @index b u j ts plain elem keyed rest ih =>
    intro k c c' under comes vs h
    have typed : PathTyped tc b (.index b j :: ts) := .index plain elem keyed rest
    cases k with
    | zero => exact Or.inr (Or.inr (zero typed comes h))
    | succ k =>
      obtain ⟨y, hy, h'⟩ := stands_step h
      have vs' := vs.2 y hy
      obtain ⟨⟨n, h, m⟩, _, hy⟩ := Option.bind_eq_some_iff.1
        (show (descriptor t c).bind (fun (_, h, m) =>
          (slotPlaces (tc.subscript b) c h m [val j]).head?.map Sel.one) = some y from hy)
      cases hy
      rw [List.drop_succ_cons]
      exact ih k (by exact down _ under) (by exact comes_slot _ plain elem comes) vs' h'

/-- `comes_along` from what a reference holds. -/
theorem comes_from (w : Wrote tc rt s D t) {x : Sel}
    (fit : ∀ q ∈ x.places, ∀ c b v, q.covers c = true → RowEdit.addressTy tc s rt c = some b →
      ownedAt s c = some v → ∃ m, fitsF tc m b v [] = true)
    {u : T} {ts : List (StepR T)} (typed : FromTyped tc u x ts) (comes : ∀ q ∈ x.places, Comes tc rt s t q u) (k : Nat)
    {c : Place} (vs : VariantsHeld tc val t x (ts.take k)) (h : StandsFrom tc val t x (ts.take k) (.one c)) :
    ts.drop k = [] ∨ (∃ d ∈ D, d.covers c = true) ∨ ∃ b', Comes tc rt s t c b' ∧ PathTyped tc b' (ts.drop k) := by
  cases x with
  | one p => exact comes_along w (fit p List.mem_cons_self) typed k (ov_covers_refl p) (comes p List.mem_cons_self) vs h
  | elems b es =>
    have typed : RunTyped tc u ts := typed
    cases k with
    | zero =>
      have bad : some (Sel.elems b es) = some (.one c) := h.2
      cases bad
    | succ k =>
      cases typed with
      | nil => exact Or.inl List.drop_nil
      | @index b' j ts rest =>
        obtain ⟨y, hy, h'⟩ := stands_step h
        have vs' := vs.2 y hy
        obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 (show es[val j]?.map Sel.one = some y from hy)
        have mem : e ∈ es := List.mem_of_getElem? he
        rw [List.drop_succ_cons]
        exact comes_along w (fit e mem) rest k (ov_covers_refl e) (comes e mem) vs' h'
      | range | measure => exact Or.inl (by rw [List.drop_succ_cons, List.drop_nil])

/-- The place is a word of a window that a beginning of the path leads to in the
store `s`, and the window has its type in the store `t`. `LengthRead` says how the part
`y` reads it. -/
def WordIn (tc : TypeCells T) (rt : Root → Option T) (val : Valuation) (s t : Store) (x : Sel) (ts : List (StepR T))
    (y : ObservedPart) (z : Place) : Prop :=
  ∃ k c b e r i rest, StandsFrom tc val s x (ts.take k) (.one c) ∧ RowEdit.addressTy tc t rt c = some b ∧
    tc.elem b = some e ∧ ts[k]? = some r ∧ i ≠ Layout.slots ∧ LengthRead tc val y r (i :: rest) ∧ z = c.below (i :: rest)

/-- A word of a window the path passes in the later store is one of a window it
leads to in the machine's, or lies below a place written since. -/
theorem word_before (w : Wrote tc rt s D t) {x : Sel}
    (fit : ∀ q ∈ x.places, ∀ c b v, q.covers c = true → RowEdit.addressTy tc s rt c = some b →
      ownedAt s c = some v → ∃ m, fitsF tc m b v [] = true)
    {u : T} {ts : List (StepR T)} (typed : FromTyped tc u x ts) (comes : ∀ q ∈ x.places, Comes tc rt s t q u) {n : Nat}
    (keeps : KeepsAlong tc val t (SameHead tc s t) x (ts.take n)) {y : ObservedPart} {z : Place}
    (h : WordOn tc val t x (ts.take n) y z) :
    WordIn tc rt val s t x ts y z ∨ ∃ d, Met tc val s D x ts d ∧ d.covers z = true := by
  obtain ⟨k, c, r, a, i, rest, hc, vs, hr, hw, ha, hi, read, rfl⟩ := h
  have low := stands_before (D := D) (fun r hr => typed.plain r (List.mem_of_mem_take (List.mem_of_mem_take hr)))
    (keeps.kept.take k) vs hc
  rw [List.getElem?_take] at hr
  split at hr
  · rename_i less
    rw [List.take_take, Nat.min_eq_left (Nat.le_of_lt less)] at low hc vs
    rcases low with hs | ⟨d, hd, cov⟩
    · obtain ⟨inside, at_⟩ := List.getElem?_eq_some_iff.1 hr
      have below : (∃ d ∈ D, d.covers c = true) →
          ∃ d, Met tc val s D x ts d ∧ d.covers (c.below (i :: rest)) = true :=
        fun ⟨d, hd, cov⟩ => ⟨d, ⟨hd, k, c, hs, cov⟩, ov_covers_trans cov (ov_covers_below _ _)⟩
      rcases comes_from w fit typed comes k vs hc with nil_ | cov | ⟨b, come, ty⟩
      · rw [List.drop_eq_getElem_cons inside] at nil_
        cases nil_
      · exact Or.inr (below cov)
      · rw [List.drop_eq_getElem_cons inside, at_] at ty
        generalize ts.drop (k + 1) = more at ty
        have elem : ∃ e, tc.elem b = some e ∧ (tc.primitive b || tc.handle b) = false := by
          cases ty with
          | field => rcases hw with hw | ⟨_, hw⟩ <;> cases hw
          | payload => rcases hw with hw | ⟨_, hw⟩ <;> cases hw
          | index plain elem | many plain elem | measure _ plain elem => exact ⟨_, elem, plain⟩
        obtain ⟨e, elem, plain⟩ := elem
        by_cases free : Clear D c
        · rcases come with addr | ⟨_, two⟩ | leaf
          · exact Or.inl ⟨k, c, b, e, r, i, rest, hs, (address_wrote w free).trans addr, elem, hr, hi, read, rfl⟩
          · rw [two] at ha
            cases ha
          · rw [plain] at leaf
            cases leaf
        · refine Or.inr (below (Classical.byContradiction fun none_ => free fun d hd => ?_))
          exact Bool.eq_false_iff.2 fun cov => none_ ⟨d, hd, cov⟩
    · exact Or.inr ⟨d, hd.front, ov_covers_trans (cov c List.mem_cons_self) (ov_covers_below _ _)⟩
  · cases hr

/-- Where a part a state observes in the later store lies: on chapter 9's path in the
store of the row's machine, or below a place written since that the path meets
there, or at a word of a window the path leads to there. -/
def FoundBefore (tc : TypeCells T) (rt : Root → Option T) (val : Valuation) (s t : Store) (D : List Place) (x : Sel)
    (ts : List (StepR T)) (y : ObservedPart) (z : Place) : Prop :=
  (LiesOn tc val s x ts y.prefixOnly z ∨ ∃ d, Met tc val s D x ts d ∧ d.covers z = true) ∨
    y.descriptor = true ∧ WordIn tc rt val s t x ts y z

/-- A part found on the path in the later store, taken back to the earlier one. -/
theorem found_before (w : Wrote tc rt s D t) {x : Sel}
    (fit : ∀ q ∈ x.places, ∀ c b v, q.covers c = true → RowEdit.addressTy tc s rt c = some b →
      ownedAt s c = some v → ∃ m, fitsF tc m b v [] = true)
    {u : T} {ts : List (StepR T)} (typed : FromTyped tc u x ts) (comes : ∀ q ∈ x.places, Comes tc rt s t q u) {n : Nat}
    (keeps : KeepsAlong tc val t (SameHead tc s t) x (ts.take n))
    (ends : ts.take n = ts ∨ ∀ y, VariantsHeld tc val t x (ts.take n) →
      walkFrom tc val t (some x) (ts.take n) = some y → ∃ c, y = .one c ∧ ∃ d ∈ D, d.covers c = true)
    {y : ObservedPart} {z : Place} (h : FoundOn tc val t x (ts.take n) y z) : FoundBefore tc rt val s t D x ts y z := by
  rcases h with lies | ⟨hd, word⟩
  · exact Or.inl (cut_before typed.plain keeps ends lies)
  · rcases word_before w fit typed comes keeps word with word | met
    · exact Or.inr ⟨hd, word⟩
    · exact Or.inl (Or.inr met)

/-- Each part a state observes of the value at `c` is found from the store of the
row's machine. -/
theorem seen_before (lawful : LawfulCells tc) (w : Wrote tc rt s D t) {c : Place}
    (fit : ∀ q ∈ (Sel.one c).places, ∀ c b v, q.covers c = true → RowEdit.addressTy tc s rt c = some b →
      ownedAt s c = some v → ∃ m, fitsF tc m b v [] = true)
    {b : T} {ts : List (StepR T)} (typed : FromTyped tc b (.one c) ts)
    (comes : ∀ q ∈ (Sel.one c).places, Comes tc rt s t q b) {ty : σ.Ty} {o : ObservationPath}
    (seen : Seen σ tc (Shaped tc) idx val ty o ts) (base : Path) :
    ∀ x ∈ observePath σ idx o base ty (ownedAt t c) false, x.typed = true →
      ∃ r, x.path = base ++ r ∧ FoundBefore tc rt val s t D (.one c) ts x (c.below r) := by
  intro x hx ht
  obtain ⟨k, fits, keeps, ends⟩ := cut_from (val := val) lawful w fit typed comes
  obtain ⟨r, hr, found⟩ := seen_found (seen_take seen k) fits x hx ht
  exact ⟨r, hr, found_before w fit typed comes keeps ends found⟩

/-- `seen_before` through a reference to a range. -/
theorem run_before (lawful : LawfulCells tc) (w : Wrote tc rt s D t) {b : RunBase} {es ks : List Place}
    (fit : ∀ q ∈ (Sel.elems b es).places, ∀ c b v, q.covers c = true → RowEdit.addressTy tc s rt c = some b →
      ownedAt s c = some v → ∃ m, fitsF tc m b v [] = true)
    {u : T} {ts : List (StepR T)} (typed : FromTyped tc u (.elems b es) ts)
    (comes : ∀ q ∈ (Sel.elems b es).places, Comes tc rt s t q u) {ty : σ.Ty} {o : ObservationPath}
    (seen : RunSeen σ tc (Shaped tc) idx val ty o ts) (ranged : ∀ c l h, ts = [.range c l h] → b.keyed = false) :
    ∀ x ∈ observePath σ idx o [] ty (some (projectRange t es)) true, x.typed = true →
      ∀ z, physicalObservation (.range b es ks) x = some z → FoundBefore tc rt val s t D (.elems b es) ts x z := by
  intro x hx ht z hz
  obtain ⟨k, fits, keeps, ends⟩ := cut_from (val := val) lawful w fit typed comes
  have ranged' : ∀ c l h, ts.take k = [.range c l h] → b.keyed = false := by
    intro c l h e
    have typed : RunTyped tc u ts := typed
    cases k with
    | zero => cases e
    | succ k =>
      cases typed with
      | nil => cases e
      | index => cases e
      | range => exact ranged _ _ _ rfl
      | measure => rw [List.take_succ_cons, List.take_nil] at e; cases e
  exact found_before w fit typed comes keeps ends (run_found (run_take seen k) ranged' fits x hx ht z hz)

end Seen

end TypedPath
end StateProof
end Kernel
