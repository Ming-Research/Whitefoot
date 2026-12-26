import Whitefoot.OwnProofs.FitEdit
import Whitefoot.OwnProofs.RowHeldFit
import Whitefoot.StateProof.MidRow

/-!
# A typed path in a store some of a row's writes have changed

Chapter 7 types each place a reference selects and each place a row writes, by
its address (`RowEdit.addressTy`), and the values of the machine's store fit
those types. This file follows a typed path of an observation through the store
part of the way along the row (`cut_along`). As long as no written place covers
where the path has come to, its windows have the words they had, and their
shape. Where one does, all the path goes on to lies below that place. So each
part a state observes there lies on the path in the machine's own store, or
below a place written since (`seen_before`).
-/

namespace Kernel
namespace StateProof
namespace TypedPath

open Writes PlacesAgree PlacesSeen MidRow

variable {T : Type} {tc : TypeCells T} {rt : Root → Option T} {s : Store}

/-! ## The shape of a window, whatever its slots hold -/

/-- A value has the shape of a window of type `b`, but at its slots. -/
def Shaped (tc : TypeCells T) (b : T) (a : Owned) : Prop := windowShapedExcept tc b a (fun _ => true) = true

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

/-- The steps are of the types they are taken from: a field of a struct, a
payload field of an enum's variant, and a subscript, a range, a page, a segment
or a part of a window of the step's own type. Those that select many elements,
and a measure, end the path. -/
inductive PathTyped (tc : TypeCells T) : T → List (StepR T) → Prop
  | nil (b : T) : PathTyped tc b []
  | field {b u : T} {i : Nat} {ts : List (StepR T)} : (tc.primitive b || tc.handle b) = false → tc.elem b = none →
      tc.variants b = [] → (tc.fields b)[i]? = some u → PathTyped tc u ts → PathTyped tc b (.field i :: ts)
  | payload {b u : T} {v i : Nat} {fs : List T} {ts : List (StepR T)} : (tc.primitive b || tc.handle b) = false →
      tc.elem b = none → (tc.variants b)[v]? = some fs → fs[i]? = some u → PathTyped tc u ts →
      PathTyped tc b (.payload v i :: ts)
  | index {b u : T} {k : Sym} {ts : List (StepR T)} : (tc.primitive b || tc.handle b) = false →
      tc.elem b = some u → tc.keyed b = false → PathTyped tc u ts → PathTyped tc b (.index b k :: ts)
  | many {b u : T} {r : StepR T} : (tc.primitive b || tc.handle b) = false → tc.elem b = some u →
      tc.keyed b = false → r.baseTy? = some b → PathTyped tc b [r]
  | measure (b : T) (m : Nat) : PathTyped tc b [.measure m]

theorem PathTyped.plain {b : T} {ts : List (StepR T)} (h : PathTyped tc b ts) : ∀ r ∈ ts, plainStep r = true := by
  induction h with
  | nil => intro r hr; cases hr
  | field _ _ _ _ _ ih | payload _ _ _ _ _ ih | index _ _ _ _ ih =>
    intro r hr
    rcases List.mem_cons.1 hr with rfl | hr
    · rfl
    · exact ih r hr
  | @many b u r' _ _ _ hb =>
    intro r hr
    rw [List.mem_singleton.1 hr]
    cases r' <;> first | rfl | cases hb
  | measure =>
    intro r hr
    rw [List.mem_singleton.1 hr]
    rfl

/-- The path has come to a place of its type, or to one with no value in either
store. -/
def Comes (tc : TypeCells T) (rt : Root → Option T) (s t : Store) (c : Place) (b : T) : Prop :=
  RowEdit.addressTy tc s rt c = some b ∨ ownedAt s c = none ∧ ownedAt t c = none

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

/-- What holds of a window the path passes, where no written place covers it. -/
theorem head_of (lawful : LawfulCells tc) (w : Wrote tc rt s D t)
    (fit : ∀ c b v, q.covers c = true → RowEdit.addressTy tc s rt c = some b → ownedAt s c = some v →
      ∃ m, fitsF tc m b v [] = true)
    {c : Place} {b e : T} (under : q.covers c = true) (comes : Comes tc rt s t c b) (elem : tc.elem b = some e)
    (plain : (tc.primitive b || tc.handle b) = false) (keyed : tc.keyed b = false) (free : Clear D c) :
    SameHead tc s t c ∧ ∀ a, ownedAt t c = some a → Shaped tc b a := by
  rcases comes with addr | ⟨one, two⟩
  · obtain ⟨head, shape⟩ := window_wrote lawful w elem addr free
    refine ⟨head, shape fun a ha => ?_⟩
    obtain ⟨m, hm⟩ := fit c b a under addr ha
    exact shaped_of_fit elem plain keyed hm
  · refine ⟨⟨fun k _ => ?_, fun b _ i => ?_⟩, fun a ha => ?_⟩
    · rw [word_none one, word_none two]
    · rw [extent_none one, extent_none two]
    · rw [two] at ha
      cases ha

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
  | measure b m =>
    exact fun _ _ => ⟨1, ⟨fun _ _ _ _ h _ => (by cases h), fun _ _ _ => trivial⟩,
      ⟨fun _ _ h => (by cases h), fun _ _ _ => trivial⟩, Or.inl rfl⟩
  | @field b u i ts plain elem struct_ hf _ ih =>
    intro c under comes
    by_cases free : Clear D c
    · refine CutAt.cons (fun _ _ _ _ h _ => by cases h) (fun _ _ h => by cases h) fun _ y hy => ?_
      cases hy
      refine ih (down [i] under) ?_
      rcases comes with addr | ⟨one, two⟩
      · cases ha : ownedAt s c with
        | none =>
          have tags := tag_wrote w free
          rw [ha] at tags
          have gone : ownedAt t c = none := Option.map_eq_none_iff.1 tags.symm
          exact Or.inr ⟨none_below ha _, none_below gone _⟩
        | some v =>
          obtain ⟨m, hm⟩ := fit c b v under addr ha
          have tagged := tagged_of_fit plain hm
          cases v
          case agg hp tag ps =>
            have part : partTy tc b (.agg hp tag ps) i = some u := by
              simp only [partTy, struct_]
              exact hf
            exact Or.inl (RowHeldFit.addressTy_below addr
              (RowHeldFit.route_field (held_of_owned ha) plain elem part))
          all_goals cases tagged
      · exact Or.inr ⟨none_below one _, none_below two _⟩
    · exact cut free
  | @payload b u v i fs ts plain elem hv hf _ ih =>
    intro c under comes
    by_cases free : Clear D c
    · refine CutAt.cons (fun _ _ _ _ h _ => by cases h) (fun _ _ h => by cases h) fun vh y hy => ?_
      cases hy
      refine ih (down [i] under) ?_
      obtain ⟨a, ha, tag⟩ : ∃ a, ownedAt t c = some a ∧ a.tag? = some v := vh
      rcases comes with addr | ⟨one, two⟩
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
              rw [hs] at hv
              cases hv
            | cons x xs =>
              rw [hs] at hv
              simp only [partTy, hs, hv, Option.getD_some]
              exact hf
          exact Or.inl (RowHeldFit.addressTy_below addr
            (RowHeldFit.route_field (held_of_owned ha') plain elem part))
        all_goals cases same
      · rw [two] at ha
        cases ha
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
        refine ih (down _ under) ?_
        rcases comes with addr | ⟨one, two⟩
        · exact Or.inl (RowHeldFit.addressTy_below addr (RowHeldFit.route_slot plain elem))
        · exact Or.inr ⟨none_below one _, none_below two _⟩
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
  | index plain alike _ ih => intro k; cases k with
    | zero => exact .cut _ _
    | succ k => exact .index plain alike (ih k)
  | measure hm => intro k; cases k with
    | zero => exact .cut _ _
    | succ k => rw [List.take_succ_cons, List.take_nil]; exact .measure hm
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
        some (.elems c.run (slotPlaces (tc.subscript b) c h' c' (offsets (val lo) (val hi)))) := by
      simp only [selStep, hd, Option.map_some]
    exact ⟨_, _, e⟩
  | elems base es =>
    simp only [Sel.rangeBelow] at h
    split at h
    · cases h
    · rename_i keyed
      have e : selStep tc val st (.elems base es) (.range b lo hi) =
          some (.elems base ((es.drop (val lo)).take (val hi - val lo))) := by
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
  have kept : ∀ {ts : List (StepR T)} {x : Sel}, KeepsAlong tc val t (SameHead tc s t) x ts →
      KeepsAlong tc val t (Kept tc s t D) x ts := by
    intro ts
    induction ts with
    | nil => exact fun _ => trivial
    | cons r ts ih => exact fun h => ⟨fun c hc hb => Or.inl (h.1 c hc hb), fun vh y hy => ih (h.2 vh y hy)⟩
  have plain' : ∀ r ∈ ts.take k, plainStep r = true := fun r hr => plain r (List.mem_of_mem_take hr)
  rcases ends with whole | cut
  · rw [whole] at keeps lies
    exact lies_before plain (kept keeps) lies
  · rcases lies with ⟨hs, j, h, vs⟩ | ⟨y, h, vs, e, he, hc⟩
    · rcases stands_before (D := D) (fun r hr => plain' r (List.mem_of_mem_take hr)) ((kept keeps).take j) vs h with
        h | ⟨d, hd, cov⟩
      · rw [List.take_take] at h
        exact Or.inl (Or.inl ⟨hs, _, h⟩)
      · exact Or.inr ⟨d, hd.front.front, cov z List.mem_cons_self⟩
    · rcases h with h | ⟨front, b, lo, hi, w, eq, h, hy⟩
      · obtain ⟨c, rfl, d, hd, cov⟩ := cut y vs h.2
        rw [List.mem_singleton.1 he] at hc
        rcases stands_before (D := D) plain' (kept keeps) vs h with h | ⟨d', hd', cov'⟩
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

/-- The steps from a range of values of type `u`: a subscript or a part by its
ends counts the range's own elements. -/
inductive RunTyped (tc : TypeCells T) (u : T) : List (StepR T) → Prop
  | nil : RunTyped tc u []
  | index {b : T} {k : Sym} {ts : List (StepR T)} : PathTyped tc u ts → RunTyped tc u (.index b k :: ts)
  | range (b : T) (lo hi : Sym) : RunTyped tc u [.range b lo hi]
  | measure (m : Nat) : RunTyped tc u [.measure m]

/-- The steps are typed from what a reference holds, whose places have the type
`u`. -/
def FromTyped (tc : TypeCells T) (u : T) : Sel → List (StepR T) → Prop
  | .one _, ts => PathTyped tc u ts
  | .elems _ _, ts => RunTyped tc u ts

omit [DecidableEq T] in
theorem FromTyped.plain {u : T} {x : Sel} {ts : List (StepR T)} (h : FromTyped tc u x ts) :
    ∀ r ∈ ts, plainStep r = true := by
  cases x with
  | one c => exact PathTyped.plain h
  | elems b es =>
    have run : RunTyped tc u ts := h
    clear h
    intro r hr
    cases run with
    | nil => cases hr
    | index rest =>
      rcases List.mem_cons.1 hr with rfl | hr
      · rfl
      · exact PathTyped.plain rest r hr
    | range | measure =>
      rw [List.mem_singleton.1 hr]
      rfl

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
  | index he h =>
    cases k with
    | zero => exact .cut _
    | succ k => exact .index he (seen_take h k)
  | interval he hl hh =>
    cases k with
    | zero => exact .cut _
    | succ k =>
      rw [List.take_succ_cons, List.take_nil]
      exact .interval he hl hh

/-- Each part a state observes of the value at `c`, words of a layout apart, lies
on chapter 9's path in the store of the row's machine, or below a place written
since that the path meets there. -/
theorem seen_before (lawful : LawfulCells tc) (w : Wrote tc rt s D t) {c : Place}
    (fit : ∀ q ∈ (Sel.one c).places, ∀ c b v, q.covers c = true → RowEdit.addressTy tc s rt c = some b →
      ownedAt s c = some v → ∃ m, fitsF tc m b v [] = true)
    {b : T} {ts : List (StepR T)} (typed : FromTyped tc b (.one c) ts)
    (comes : ∀ q ∈ (Sel.one c).places, Comes tc rt s t q b) {ty : σ.Ty} {o : ObservationPath}
    (seen : Seen σ tc (Shaped tc) idx val ty o ts) (base : Path) :
    ∀ x ∈ observePath σ idx o base ty (ownedAt t c) false, x.descriptor = false → x.typed = true →
      ∃ r, x.path = base ++ r ∧ (LiesOn tc val s (.one c) ts x.support (c.below r) ∨
        ∃ d, Met tc val s D (.one c) ts d ∧ d.covers (c.below r) = true) := by
  intro x hx hd ht
  obtain ⟨k, fits, keeps, ends⟩ := cut_from (val := val) lawful w fit typed comes
  obtain ⟨r, hr, lies⟩ := seen_held (seen_take seen k) fits x hx hd ht
  exact ⟨r, hr, cut_before typed.plain keeps ends lies⟩

/-- `seen_before` through a reference to a range. -/
theorem run_before (lawful : LawfulCells tc) (w : Wrote tc rt s D t) {b : RunBase} {es ks : List Place}
    (fit : ∀ q ∈ (Sel.elems b es).places, ∀ c b v, q.covers c = true → RowEdit.addressTy tc s rt c = some b →
      ownedAt s c = some v → ∃ m, fitsF tc m b v [] = true)
    {u : T} {ts : List (StepR T)} (typed : FromTyped tc u (.elems b es) ts)
    (comes : ∀ q ∈ (Sel.elems b es).places, Comes tc rt s t q u) {ty : σ.Ty} {o : ObservationPath}
    (seen : RunSeen σ tc (Shaped tc) idx val ty o ts) (ranged : ∀ c l h, ts = [.range c l h] → b.keyed = false) :
    ∀ x ∈ observePath σ idx o [] ty (some (projectRange t es)) true, x.descriptor = false → x.typed = true →
      ∀ z, physicalObservation (.range b es ks) x = some z → LiesOn tc val s (.elems b es) ts x.support z ∨
        ∃ d, Met tc val s D (.elems b es) ts d ∧ d.covers z = true := by
  intro x hx hd ht z hz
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
  exact cut_before typed.plain keeps ends (PlacesSeen.run_held (run_take seen k) ranged' fits x hx hd ht z hz)

end Seen

end TypedPath
end StateProof
end Kernel
