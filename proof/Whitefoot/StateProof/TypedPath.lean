module

public import Whitefoot.OwnProofs.FitEdit
public import Whitefoot.OwnProofs.RowHeldFit
public import Whitefoot.StateProof.MidRow

/-!
# A typed path in a store some of a row's writes have changed

Chapter 7 types each place a reference selects and each place a row writes, by
its address (`RowEdit.addressTy`), and the values of the machine's store fit
those types. This file follows a typed path of an observation through the store
part of the way along the row (`along_typed`). As long as no written place covers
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
    (plain : (tc.primitive b || tc.handle b) = false) (elem : tc.elem b = none)
    (variant : (tc.variants b)[v]? = some fs)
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

/-- What a path that `Wrote` leaves standing has at a place where the next step is `r`,
if that step reads words of the layout there: the place has come to a type with slots, and
no written place covers it. A step that counts slots there is taken from that type, and
the window has the words it had, and its shape. -/
def WindowKept (tc : TypeCells T) (rt : Root → Option T) (s t : Store) (D : List Place) (c : Place) (r : StepR T) :
    Prop :=
  (r.baseTy?.isSome = true ∨ ∃ m, r = .measure m) → ∃ b e, tc.elem b = some e ∧
    (tc.primitive b || tc.handle b) = false ∧ Comes tc rt s t c b ∧ Clear D c ∧
    ∀ b', r.baseTy? = some b' → b' = b ∧ SameHead tc s t c ∧ ∀ a, ownedAt t c = some a → Shaped tc b a

theorem WindowKept.shaped {c : Place} {r : StepR T} {b : T} {a : Owned} (h : WindowKept tc rt s t D c r)
    (hb : r.baseTy? = some b) (ha : ownedAt t c = some a) : Shaped tc b a := by
  obtain ⟨_, _, _, _, _, _, window⟩ := h (Or.inl (by rw [hb]; rfl))
  obtain ⟨rfl, _, shape⟩ := window b hb
  exact shape a ha

theorem WindowKept.head {c : Place} {r : StepR T} (h : WindowKept tc rt s t D c r)
    (base : r.baseTy?.isSome = true) : SameHead tc s t c := by
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 base
  obtain ⟨_, _, _, _, _, _, window⟩ := h (Or.inl base)
  exact (window b hb).2.1

theorem formed_sel {st : Store} {x y : Sel} {r : StepR T} (h : formationStep tc val st x r = some y) :
    selStep tc val st x r = some y := by
  unfold formationStep at h
  split at h
  · exact h
  · cases h

/-- What a part of a window selects are slots of it. -/
theorem part_slots {st : Store} {c : Place} {b : T} {w : WinPart} {z : Sel}
    (h : formationStep tc val st (.one c) (.part b w) = some z) :
    ∃ es, z = .elems c.run es ∧ ∀ e ∈ es, ∃ j, e = c.below (Layout.slotPath j) := by
  obtain ⟨⟨n, h, m⟩, _, rfl⟩ := Option.map_eq_some_iff.1 (show (descriptor st c).map (fun (n, h, m) =>
    Sel.elems c.run (slotPlaces (tc.subscript b) c h m (partOffsets w n m))) = some z from formed_sel h)
  refine ⟨_, rfl, fun e he => ?_⟩
  obtain ⟨j, _, rfl⟩ := List.mem_map.1 he
  exact ⟨_, rfl⟩

/-- A step that gives an ordered run from one place selects slots of it. -/
theorem run_of_step {st : Store} {c : Place} {b : T} {r : StepR T} {more : Bool} {y : Sel} (base : r.baseTy? = some b)
    (ordered : r.ordered = true) (h : StepNow tc val st more (.one c) r y) :
    ∃ es, y = .elems c.run es ∧ ∀ e ∈ es, ∃ j, e = c.below (Layout.slotPath j) := by
  have slots : ∀ {sub : Subscript} {h m : Nat} {offs : List Nat}, ∀ e ∈ slotPlaces sub c h m offs,
      ∃ j, e = c.below (Layout.slotPath j) := by
    intro sub h m offs e he
    obtain ⟨j, _, rfl⟩ := List.mem_map.1 he
    exact ⟨_, rfl⟩
  cases r with
  | range t lo hi =>
    obtain ⟨⟨n, h', m⟩, _, h⟩ := Option.bind_eq_some_iff.1 (show (descriptor st c).bind (fun (n, h, m) =>
      if !tc.segmented t && decide (n ≤ m) then
        some (Sel.elems c.run (slotPlaces (tc.subscript t) c h m (offsets (val lo) (min (val hi) n))))
      else none) = some y from h)
    have h : (if (!tc.segmented t && decide (n ≤ m)) = true then
        some (Sel.elems c.run (slotPlaces (tc.subscript t) c h' m (offsets (val lo) (min (val hi) n))))
      else none) = some y := h
    split at h
    · cases h
      exact ⟨_, rfl, slots⟩
    · cases h
  | part t w =>
    have one : w.oneSlot = false := by simpa [StepR.ordered] using ordered
    have h : if (more && w.oneSlot) = true then
        ∃ z, formationStep tc val st (.one c) (.part t w.duringCall) = some z ∧ ∃ e ∈ z.places, y = .one e
      else formationStep tc val st (.one c) (.part t w) = some y := h
    rw [one, Bool.and_false, ite_eq_right Bool.false_ne_true] at h
    exact part_slots h
  | page t i =>
    obtain ⟨⟨n, h, m⟩, _, rfl⟩ := Option.map_eq_some_iff.1 (show (descriptor st c).map (fun (n, h, m) =>
      Sel.elems c.run (slotPlaces (tc.subscript t) c h m (offsets (val i * tc.pageSize t)
        (min ((val i + 1) * tc.pageSize t) n)))) = some y from formed_sel h)
    exact ⟨_, rfl, slots⟩
  | segAll t =>
    obtain ⟨⟨n, h, m⟩, _, rfl⟩ := Option.map_eq_some_iff.1 (show (descriptor st c).map (fun (_, h, m) =>
      Sel.elems c.run (slotPlaces (tc.subscript t) c h m (offsets 0 m))) = some y from formed_sel h)
    exact ⟨_, rfl, slots⟩
  | segment t i =>
    have sel := formed_sel (show formationStep tc val st (.one c) (.segment t i) = some y from h)
    rw [segment_step] at sel
    obtain ⟨⟨n, h, m⟩, _, sel⟩ := Option.bind_eq_some_iff.1 sel
    obtain ⟨⟨lo, hi⟩, _, rfl⟩ := Option.map_eq_some_iff.1 sel
    exact ⟨_, rfl, slots⟩
  | index => cases ordered
  | _ => cases base

section Runs

variable {stop : Place → Prop} {P : Place → StepR T → Prop} {st : Store} {b : RunBase}

/-- A path that takes ranges of a run of elements goes on from some of them. -/
theorem along_ranges {more : List (StepR T)} : ∀ {rs : List (StepR T)}, RangesOnly rs → ∀ {es : List Place},
    (∀ es' : List Place, (∀ e ∈ es', e ∈ es) → AlongTo tc val st stop P (.elems b es') more) →
      AlongTo tc val st stop P (.elems b es) (rs ++ more)
  | [], _, es, h => h es fun _ he => he
  | r :: rs, ranges, es, h => by
    obtain ⟨t, lo, hi, rfl⟩ := ranges r List.mem_cons_self
    show AlongTo tc val st stop P (.elems b es) (.range t lo hi :: (rs ++ more))
    refine Or.inr ⟨fun _ e => (by cases e), fun _ y hy => ?_⟩
    have hy : (if b.keyed = true then none else
        some (Sel.elems b ((es.drop (val lo)).take (val hi - val lo)))) = some y := hy
    split at hy
    · cases hy
    · cases hy
      exact along_ranges (fun r hr => ranges r (List.mem_cons_of_mem _ hr)) fun es' sub => h es' fun e he =>
        List.mem_of_mem_drop (List.mem_of_mem_take (sub e he))

theorem along_end {rs : List (StepR T)} (ranges : RangesOnly rs) (es : List Place) :
    AlongTo tc val st stop P (.elems b es) rs := by
  have key := along_ranges (tc := tc) (val := val) (st := st) (stop := stop) (P := P) (b := b) (more := []) ranges
    (es := es) fun _ _ => trivial
  rw [List.append_nil] at key
  exact key

theorem along_index {t : T} {k : Sym} {ts : List (StepR T)} {es : List Place}
    (each : ∀ e ∈ es, AlongTo tc val st stop P (.one e) ts) :
    AlongTo tc val st stop P (.elems b es) (.index t k :: ts) := by
  refine Or.inr ⟨fun _ e => (by cases e), fun _ y hy => ?_⟩
  obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 (show es[val k]?.map Sel.one = some y from
    formed_sel (show formationStep tc val st (.elems b es) (.index t k) = some y from hy))
  exact each e (List.mem_of_getElem? he)

theorem along_length (es : List Place) (m : Nat) : AlongTo tc val st stop P (.elems b es) [.measure m] :=
  Or.inr ⟨fun _ e => (by cases e), fun _ _ _ => trivial⟩

end Runs

/-- A typed path from a place keeps the words and the shape of each window it
passes, as far as no written place covers where it has come to. -/
theorem along_typed (lawful : LawfulCells tc) (w : Wrote tc rt s D t)
    (fit : ∀ c b v, q.covers c = true → RowEdit.addressTy tc s rt c = some b → ownedAt s c = some v →
      ∃ m, fitsF tc m b v [] = true)
    {b : T} {ts : List (StepR T)} (typed : PathTyped tc b ts) :
    ∀ {c : Place}, q.covers c = true → Comes tc rt s t c b →
      AlongTo tc val t (Past D) (WindowKept tc rt s t D) (.one c) ts := by
  have down : ∀ {c : Place} (l : Path), q.covers c = true → q.covers (c.below l) = true :=
    fun l h => ov_covers_trans h (ov_covers_below _ l)
  have cut : ∀ {c : Place} {r : StepR T} {ts : List (StepR T)}, ¬ Clear D c →
      AlongTo tc val t (Past D) (WindowKept tc rt s t D) (.one c) (r :: ts) := by
    intro c r ts hc
    refine Or.inl ⟨c, rfl, Classical.byContradiction fun none_ => hc fun d hd => ?_⟩
    exact Bool.eq_false_iff.2 fun h => none_ ⟨d, hd, h⟩
  have window : ∀ {c : Place} {b e : T} {r : StepR T}, q.covers c = true → Comes tc rt s t c b →
      tc.elem b = some e → (tc.primitive b || tc.handle b) = false → tc.keyed b = false → Clear D c →
      r.baseTy? = some b → ∀ p, Sel.one c = .one p → WindowKept tc rt s t D p r := by
    intro c b e r under comes elem plain keyed free hb p hp
    cases hp
    obtain ⟨head, shape⟩ := head_of lawful w fit under comes elem plain keyed free
    refine fun _ => ⟨b, e, elem, plain, comes, free, fun b' hb' => ?_⟩
    rw [hb] at hb'
    cases hb'
    exact ⟨rfl, head, shape⟩
  have none_ : ∀ {c : Place} {r : StepR T}, r.baseTy? = none → (∀ m, r ≠ .measure m) →
      ∀ p, Sel.one c = .one p → WindowKept tc rt s t D p r := by
    intro c r base measure p _ h
    rcases h with h | ⟨m, h⟩
    · rw [base] at h
      cases h
    · exact absurd h (measure m)
  induction typed with
  | nil b => exact fun _ _ => trivial
  | @measure b u m plain elem =>
    intro c under comes
    by_cases free : Clear D c
    · refine Or.inr ⟨fun p hp => ?_, fun _ _ _ => trivial⟩
      cases hp
      exact fun _ => ⟨b, u, elem, plain, comes, free, fun _ h => by cases h⟩
    · exact cut free
  | @field b u i ts plain elem struct_ hf _ ih =>
    intro c under comes
    by_cases free : Clear D c
    · refine Or.inr ⟨none_ rfl (fun _ e => by cases e), fun _ y hy => ?_⟩
      have hy : some (Sel.one (c.below [i])) = some y :=
        formed_sel (show formationStep tc val t (.one c) (.field i) = some y from hy)
      cases hy
      exact ih (down [i] under) (comes_field w (fun v => fit c b v under) plain elem struct_ hf free comes)
    · exact cut free
  | @payload b u v i fs ts plain elem hv hf _ ih =>
    intro c under comes
    by_cases free : Clear D c
    · refine Or.inr ⟨none_ rfl (fun _ e => by cases e), fun vh y hy => ?_⟩
      have hy : some (Sel.one (c.below [i])) = some y :=
        formed_sel (show formationStep tc val t (.one c) (.payload v i) = some y from hy)
      cases hy
      exact ih (down [i] under) (comes_payload w plain elem hv hf free vh comes)
    · exact cut free
  | @index b u k ts plain elem keyed _ ih =>
    intro c under comes
    by_cases free : Clear D c
    · refine Or.inr ⟨window under comes elem plain keyed free rfl, fun _ y hy => ?_⟩
      obtain ⟨⟨n, h, m⟩, _, hy⟩ := Option.bind_eq_some_iff.1
        (show (descriptor t c).bind (fun (_, h, m) =>
          (slotPlaces (tc.subscript b) c h m [val k]).head?.map Sel.one) = some y from
            formed_sel (show formationStep tc val t (.one c) (.index b k) = some y from hy))
      cases hy
      exact ih (down _ under) (comes_slot _ plain elem comes)
    · exact cut free
  | @many b u r rs plain elem keyed hb front ranges =>
    intro c under comes
    by_cases free : Clear D c
    · refine Or.inr ⟨window under comes elem plain keyed free hb, fun _ y hy => ?_⟩
      rcases front with ordered | none_
      · obtain ⟨es, rfl, _⟩ := run_of_step hb ordered hy
        exact along_end ranges es
      · rw [none_]
        trivial
    · exact cut free
  | @picked b u t' k r rs ts plain elem keyed hb ordered ranges _ ih =>
    intro c under comes
    by_cases free : Clear D c
    · refine Or.inr ⟨window under comes elem plain keyed free hb, fun _ y hy => ?_⟩
      obtain ⟨es, rfl, slots⟩ := run_of_step hb ordered hy
      refine along_ranges ranges fun es' sub => along_index fun e he => ?_
      obtain ⟨j, rfl⟩ := slots e (sub e he)
      exact ih (down _ under) (comes_slot j plain elem comes)
    · exact cut free
  | @counted b u r rs m plain elem keyed hb ordered ranges =>
    intro c under comes
    by_cases free : Clear D c
    · refine Or.inr ⟨window under comes elem plain keyed free hb, fun _ y hy => ?_⟩
      obtain ⟨es, rfl, _⟩ := run_of_step hb ordered hy
      exact along_ranges ranges fun es' _ => along_length es' m
    · exact cut free
  | @slot b u w ts plain elem keyed one more _ ih =>
    intro c under comes
    by_cases free : Clear D c
    · refine Or.inr ⟨window under comes elem plain keyed free rfl, fun _ y hy => ?_⟩
      have flag : (!ts.isEmpty) = true := by
        cases ts with
        | nil => exact absurd rfl more
        | cons => rfl
      have hy : if (!ts.isEmpty && w.oneSlot) = true then
          ∃ z, formationStep tc val t (.one c) (.part b w.duringCall) = some z ∧ ∃ e ∈ z.places, y = .one e
        else formationStep tc val t (.one c) (.part b w) = some y := hy
      rw [ite_eq_left (Bool.and_eq_true_iff.2 ⟨flag, one⟩)] at hy
      obtain ⟨z, hz, e, he, rfl⟩ := hy
      obtain ⟨es, rfl, slots⟩ := part_slots hz
      obtain ⟨j, rfl⟩ := slots e he
      exact ih (down _ under) (comes_slot j plain elem comes)
    · exact cut free

/-- `along_typed` from what a reference holds. -/
theorem along_from (lawful : LawfulCells tc) (w : Wrote tc rt s D t) {x : Sel}
    (fit : ∀ q ∈ x.places, ∀ c b v, q.covers c = true → RowEdit.addressTy tc s rt c = some b →
      ownedAt s c = some v → ∃ m, fitsF tc m b v [] = true)
    {u : T} {ts : List (StepR T)} (typed : FromTyped tc u x ts) (comes : ∀ q ∈ x.places, Comes tc rt s t q u) :
    AlongTo tc val t (Past D) (WindowKept tc rt s t D) x ts := by
  cases x with
  | one c =>
    exact along_typed lawful w (fit c List.mem_cons_self) typed (ov_covers_refl c) (comes c List.mem_cons_self)
  | elems b es =>
    have typed : RunTyped tc u ts := typed
    cases typed with
    | many ranges => exact along_end ranges es
    | picked ranges rest =>
      exact along_ranges ranges fun es' sub => along_index fun e he =>
        along_typed lawful w (fit e (sub e he)) rest (ov_covers_refl e) (comes e (sub e he))
    | counted m ranges => exact along_ranges ranges fun es' _ => along_length es' m

/-- Each window of a path that stops nowhere fits. -/
theorem fits_along {st : Store} {stop : Place → Prop} {P : Place → StepR T → Prop} {Fit : T → Owned → Prop}
    (none_ : ∀ c, ¬ stop c) (has : ∀ c r b a, P c r → r.baseTy? = some b → ownedAt st c = some a → Fit b a) :
    ∀ {ts : List (StepR T)} {x : Sel}, AlongTo tc val st stop P x ts → FitsAlong tc val st Fit x ts
  | [], _, _ => trivial
  | r :: ts, x, h => by
    rcases h with ⟨c, _, at_⟩ | ⟨here, next⟩
    · exact absurd at_ (none_ c)
    · exact ⟨fun q b a hq hb ha => has q r b a (here q hq) hb ha, fun variant y hy =>
        fits_along none_ has (next variant y hy)⟩

/-! ## What a state observes there -/

section Seen

variable {σ : StateSetting} {Fit : T → Owned → Prop} {idx : String → Option Int}

/-- An observation goes the way of the path cut short before its first selection. -/
theorem seen_take {ty : σ.Ty} {o : ObservationPath} {ts : List (StepR T)} (h : Seen σ tc Fit idx val ty o ts) :
    ∀ k, (∀ r ∈ ts.take k, r.baseTy? = none) → Seen σ tc Fit idx val ty o (ts.take k) := by
  have past : ∀ {ty : σ.Ty} {o : ObservationPath} {r : StepR T} {ts : List (StepR T)} (k : Nat),
      r.baseTy?.isSome = true → (∀ r' ∈ (r :: ts).take k, r'.baseTy? = none) →
      Seen σ tc Fit idx val ty o ((r :: ts).take k) := by
    intro ty o r ts k base static
    cases k with
    | zero => exact .cut _ _
    | succ k =>
      rw [static r List.mem_cons_self] at base
      cases base
  have rest : ∀ {r : StepR T} {ts : List (StepR T)} {k : Nat}, (∀ r' ∈ (r :: ts).take (k + 1), r'.baseTy? = none) →
      ∀ r' ∈ ts.take k, r'.baseTy? = none := fun h r' hr => h r' (List.mem_cons_of_mem _ hr)
  induction h with
  | cut ty o =>
    intro k _
    rw [List.take_nil]
    exact .cut ty o
  | field hf _ ih => intro k static; cases k with
    | zero => exact .cut _ _
    | succ k => exact .field hf (ih k (rest static))
  | payload hv hi hf _ ih => intro k static; cases k with
    | zero => exact .cut _ _
    | succ k => exact .payload hv hi hf (ih k (rest static))
  | measure hm words => intro k _; cases k with
    | zero => exact .cut _ _
    | succ k => rw [List.take_succ_cons, List.take_nil]; exact .measure hm words
  | index => exact fun k static => past k rfl static
  | each => exact fun k static => past k rfl static
  | group seen | picked seen | counted _ seen =>
    exact fun k static => past k (by cases seen <;> rfl) static

theorem run_take {ty : σ.Ty} {o : ObservationPath} {ts : List (StepR T)} (h : RunSeen σ tc Fit idx val ty o ts)
    (k : Nat) (static : ∀ r ∈ ts.take k, r.baseTy? = none) : RunSeen σ tc Fit idx val ty o (ts.take k) := by
  cases h with
  | cut =>
    rw [List.take_nil]
    exact .cut _
  | measure m o => exact .measure m o _
  | index | group | picked | counted =>
    cases k with
    | zero => exact .cut _
    | succ k =>
      have bad := static _ List.mem_cons_self
      cases bad

/-- The place is a word of a window that a beginning of the path leads to in the
store `s`, and the window has its type in the store `t`. `LengthRead` says how the part
`y` reads it. -/
def WordIn (tc : TypeCells T) (rt : Root → Option T) (val : Valuation) (s t : Store) (x : Sel) (ts : List (StepR T))
    (y : ObservedPart) (z : Place) : Prop :=
  ∃ k c b e r i rest, WalkNow tc val s true x (ts.take k) (.one c) ∧ RowEdit.addressTy tc t rt c = some b ∧
    tc.elem b = some e ∧ ts[k]? = some r ∧ i ≠ Layout.slots ∧ LengthRead tc val y r (i :: rest) ∧
      z = c.below (i :: rest)

theorem rest_cons {ts : List (StepR T)} {k : Nat} {r : StepR T} (h : ts[k]? = some r) :
    ts.drop k = r :: ts.drop (k + 1) := by
  obtain ⟨inside, at_⟩ := List.getElem?_eq_some_iff.1 h
  rw [List.drop_eq_getElem_cons inside, at_]

/-- A word of a window the path passes in the later store is one of a window it
leads to in the machine's, or lies below a place written since. -/
theorem word_before [DecidableEq T] (w : Wrote tc rt s D t) {x : Sel} {ts : List (StepR T)}
    (plain : ∀ r ∈ ts, plainStep r = true)
    (along : AlongTo tc val t (Past D) (WindowKept tc rt s t D) x ts) {y : ObservedPart} {z : Place}
    (h : WordOn tc val t x ts y z) :
    WordIn tc rt val s t x ts y z ∨ ∃ d, Met tc val s D x ts d ∧ d.covers z = true := by
  obtain ⟨k, c, r, a, i, rest, hc, hr, hw, ha, hi, read, rfl⟩ := h
  have drop := rest_cons hr
  have flag : (!(ts.drop k).isEmpty) = true := by
    rw [drop]
    rfl
  have key := cut_before (D := D) (val := val) (fun _ _ h base => h.head base) plain along k (y := .one c)
  rw [flag] at key
  rcases key hc with ⟨hs, along⟩ | ⟨d, hd, cov⟩
  · rw [drop] at along
    rcases along with ⟨c', e, d, hd, cov⟩ | ⟨here, _⟩
    · cases e
      exact Or.inr ⟨d, ⟨hd, k, c, by rw [flag]; exact hs, cov⟩, ov_covers_trans cov (ov_covers_below _ _)⟩
    · obtain ⟨b, e, elem, parts, come, free, _⟩ := here c rfl hw
      rcases come with addr | ⟨_, two⟩ | leaf
      · exact Or.inl ⟨k, c, b, e, r, i, rest, hs, (address_wrote w free).trans addr, elem, hr, hi, read, rfl⟩
      · rw [two] at ha
        cases ha
      · rw [parts] at leaf
        cases leaf
  · exact Or.inr ⟨d, hd, ov_covers_trans (cov c List.mem_cons_self) (ov_covers_below _ _)⟩

/-- Where a part a state observes in the later store lies: on chapter 9's path in the
store of the row's machine, or below a place written since that the path meets
there, or at a word of a window the path leads to there. -/
def FoundBefore (tc : TypeCells T) (rt : Root → Option T) (val : Valuation) (s t : Store) (D : List Place) (x : Sel)
    (ts : List (StepR T)) (y : ObservedPart) (z : Place) : Prop :=
  (LiesOn tc val s x ts y.prefixOnly z ∨ ∃ d, Met tc val s D x ts d ∧ d.covers z = true) ∨
    y.descriptor = true ∧ WordIn tc rt val s t x ts y z

/-- A part found on the path in the later store, taken back to the earlier one. -/
theorem found_before [DecidableEq T] (w : Wrote tc rt s D t) {x : Sel} {ts : List (StepR T)}
    (plain : ∀ r ∈ ts, plainStep r = true)
    (along : AlongTo tc val t (Past D) (WindowKept tc rt s t D) x ts) {y : ObservedPart} {z : Place}
    (h : FoundTo tc val t (Past D) x ts y z) : FoundBefore tc rt val s t D x ts y z := by
  rcases h with (lies | ⟨hd, word⟩) | stopped
  · exact Or.inl (lies_before (fun _ _ h base => h.head base) plain along lies)
  · rcases word_before w plain along word with word | met
    · exact Or.inr ⟨hd, word⟩
    · exact Or.inl (Or.inr met)
  · exact Or.inl (Or.inr (stopped_before (fun _ _ h base => h.head base) plain along stopped))

/-- Each part a state observes of the value at `c` is found from the store of the
row's machine. -/
theorem seen_before [DecidableEq T] (lawful : LawfulCells tc) (w : Wrote tc rt s D t) {c : Place}
    (fit : ∀ q ∈ (Sel.one c).places, ∀ c b v, q.covers c = true → RowEdit.addressTy tc s rt c = some b →
      ownedAt s c = some v → ∃ m, fitsF tc m b v [] = true)
    {b : T} {ts : List (StepR T)} (typed : FromTyped tc b (.one c) ts)
    (comes : ∀ q ∈ (Sel.one c).places, Comes tc rt s t q b) {ty : σ.Ty} {o : ObservationPath}
    (seen : Seen σ tc (Shaped tc) idx val ty o ts) (base : Path) :
    ∀ x ∈ observePath σ idx o base ty (ownedAt t c) false, x.typed = true →
      ∃ r, x.path = base ++ r ∧ FoundBefore tc rt val s t D (.one c) ts x (c.below r) := by
  intro x hx ht
  have along := along_from (val := val) lawful w fit typed comes
  obtain ⟨r, hr, found⟩ := seen_found (fun _ _ _ _ h hb ha => h.shaped hb ha) seen along x hx ht
  exact ⟨r, hr, found_before w typed.plain along found⟩

/-- `seen_before` through a reference to a range. -/
theorem run_before [DecidableEq T] (lawful : LawfulCells tc) (w : Wrote tc rt s D t) {b : RunBase} {es ks : List Place}
    (fit : ∀ q ∈ (Sel.elems b es).places, ∀ c b v, q.covers c = true → RowEdit.addressTy tc s rt c = some b →
      ownedAt s c = some v → ∃ m, fitsF tc m b v [] = true)
    {u : T} {ts : List (StepR T)} (typed : FromTyped tc u (.elems b es) ts)
    (comes : ∀ q ∈ (Sel.elems b es).places, Comes tc rt s t q u) {ty : σ.Ty} {o : ObservationPath}
    (seen : RunSeen σ tc (Shaped tc) idx val ty o ts)
    (ranged : ∀ c l h rest, ts = .range c l h :: rest → b.keyed = false) :
    ∀ x ∈ observePath σ idx o [] ty (some (projectRange t es)) true, x.typed = true →
      ∀ z, physicalObservation (.range b es ks) x = some z → FoundBefore tc rt val s t D (.elems b es) ts x z := by
  intro x hx ht z hz
  have along := along_from (val := val) lawful w fit typed comes
  exact found_before w typed.plain along
    (run_found (fun _ _ _ _ h hb ha => h.shaped hb ha) seen ranged along x hx ht z hz)

end Seen

end TypedPath
end StateProof
end Kernel
