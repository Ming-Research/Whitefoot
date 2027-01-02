module

public import Whitefoot.DescribeProof.HeldReferences.Spots
public import Whitefoot.DescribeProof.ClauseReads.Selected

/-!
# What a write keeps of the way a reference's target takes

A valid reference selects a target whose path is walked in the store from the place of a
root, or from an element of the run a parameter was given. A write at a place that steps
of types lead to (`Reached`), and that ends no such reference, leaves each such walk its
place (`source_kept`).

`Wordlike` is of a place no steps lead to or below: the word of a measure, to which a
parameter that is only read may refer, or a place of a named constant, which no row writes
[CONST-2]. A write at a place steps lead to keeps it so.
-/

@[expose] public section


namespace Kernel
namespace DescribeProof
namespace HeldReferences

open StateProof StateProof.Writes ReferencesSelect

variable {σ : StateSetting}

/-- A place that no steps lead to or below from a set of places. -/
def Wordlike (σ : StateSetting) (s : Store) (A : Place → σ.Ty → Prop) (x : Place) : Prop :=
  ∀ y ty, Reached σ s A y ty → x.covers y = false

/-- The places of a set that a write at `p` lies above none of. -/
def Spared (p : Place) (A : Place → σ.Ty → Prop) (x : Place) (tx : σ.Ty) : Prop :=
  A x tx ∧ (p.covers x = true → p = x)

theorem spared_aligned {s t : Store} {A : Place → σ.Ty → Prop} (h : Aligned σ s A) {p : Place} {y : Option Held}
    (put : s.put p y = some t) : Aligned σ t (Spared p A) :=
  aligned_put (aligned_sub h fun _ _ one => one.1) put fun _ _ one => one.2

/-- Steps that lead after a write to a place it does not lie above led there before it. -/
theorem reached_put {s t : Store} {A : Place → σ.Ty → Prop} {p : Place} {h : Option Held} (put : s.put p h = some t)
    {x : Place} {tx : σ.Ty} (at_ : Reached σ t (Spared p A) x tx) (off : p.covers x = true → p = x) :
    Reached σ s A x tx := by
  obtain ⟨u, tu, one, q, rfl, way⟩ := at_
  refine ⟨u, tu, one.1, q, rfl, leads_congr way fun d pre ne => (tag_put put (Bool.eq_false_iff.2 fun over => ne ?_)).symm⟩
  have above : (u.below d).covers (u.below q) = true := covers_iff.2 ⟨rfl, (List.prefix_append_right_inj u.path).2 pre⟩
  have eq := off (covers_through over above)
  obtain ⟨_, p1⟩ := covers_iff.1 over
  obtain ⟨_, p2⟩ := covers_iff.1 above
  rw [eq] at p1
  have same : u.path ++ d = u.path ++ q := p2.eq_of_length (Nat.le_antisymm p2.length_le p1.length_le)
  exact List.append_cancel_left same

/-- The other way round. -/
theorem put_reached {s t : Store} {A : Place → σ.Ty → Prop} {p : Place} {h : Option Held} (put : s.put p h = some t)
    {x : Place} {tx : σ.Ty} (at_ : Reached σ s A x tx) (off : p.covers x = true → p = x) :
    Reached σ t (Spared p A) x tx := by
  obtain ⟨u, tu, one, q, rfl, way⟩ := at_
  refine ⟨u, tu, ⟨one, fun over => ?_⟩, q, rfl, leads_put put off way⟩
  have above : u.covers (u.below q) = true := covers_iff.2 ⟨rfl, List.prefix_append u.path q⟩
  have eq := off (covers_through over above)
  obtain ⟨_, p1⟩ := covers_iff.1 over
  obtain ⟨_, p2⟩ := covers_iff.1 above
  rw [eq] at p1 ⊢
  have same : u.path = (u.below q).path := p2.eq_of_length (Nat.le_antisymm p2.length_le p1.length_le)
  have nil : q = [] := by simpa [Place.below] using same
  subst nil
  simp [Place.below]

theorem wordlike_put {s t : Store} {A : Place → σ.Ty → Prop} {p : Place} {tp : σ.Ty} (led : Reached σ s A p tp)
    {h : Option Held} (put : s.put p h = some t) {x : Place} (word : Wordlike σ s A x)
    (off : p.covers x = true → p = x) : Wordlike σ t (Spared p A) x := by
  intro y ty at_
  refine Bool.eq_false_iff.2 fun over => ?_
  have apart : x.covers p = false := word p tp led
  have beside : ¬ p.covers y = true := by
    intro c
    rcases covers_comparable c over with c | c
    · have eq := off c
      rw [eq, covers_self] at apart
      cases apart
    · rw [c] at apart
      cases apart
  have before := word y ty (reached_put put at_ fun c => absurd c beside)
  rw [over] at before
  cases before

/-! ## The place a walk ends at -/

/-- A write strictly below a place changes the value there. -/
theorem owned_put {s t : Store} {b : Place} {i : Nat} {rest : Path} {h : Option Held}
    (put : s.put (b.below (i :: rest)) h = some t) : ∃ x w w', h = x.map Held.owned ∧ ownedAt s b = some w ∧
      w.setAt (i :: rest) x = some w' ∧ ownedAt t b = some w' := by
  obtain ⟨r, path⟩ := b
  cases path with
  | nil =>
    obtain ⟨x, v, v', e, hr, hx, ht⟩ := put_part (r := r) (i := i) (rest := rest) put
    exact ⟨x, v, v', e, by simp [ownedAt, Store.get?, hr], hx,
      by rw [ht]; simp [ownedAt, Store.get?, Store.root?_setRoot_self]⟩
  | cons j path =>
    obtain ⟨x, v, v', e, hr, hx, ht⟩ := put_part (r := r) (i := j) (rest := path ++ i :: rest) put
    obtain ⟨c, c', h1, h2, h3⟩ := setAt_above (j :: path) i rest v v' x hx
    exact ⟨x, c, c', e, by simp [ownedAt, Store.get?, hr, h1], h3,
      by rw [ht]; simp [ownedAt, Store.get?, Store.root?_setRoot_self, h2]⟩

theorem selected_covers {s : Store} {idx : String → Option Int} {y : Place} {ks : List Place} {ty : σ.Ty}
    {path : SPath} {q : Place} (sel : selectedPlace σ s idx ty (.ref y ks) path = some q) : y.covers q = true := by
  unfold selectedPlace at sel
  dsimp only at sel
  cases path with
  | nil =>
    simp only [List.isEmpty_nil, ↓reduceIte, Option.some.injEq] at sel
    subst sel
    exact covers_self y
  | cons step rest =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at sel
    obtain ⟨w, _, sel⟩ := Option.bind_eq_some_iff.1 sel
    obtain ⟨⟨r, te⟩, _, eq⟩ := Option.bind_eq_some_iff.1 sel
    have eq : (⟨y.root, y.path ++ r⟩ : Place) = q := Option.some.inj eq
    subst eq
    exact covers_iff.2 ⟨rfl, List.prefix_append y.path r⟩

/-- What a path selects from a place of an aligned set stays where it is after a write at
a place steps lead to, unless the write lies above it or takes the value there out. -/
theorem place_kept (laws : StateLaws σ) {s t : Store} {A : Place → σ.Ty → Prop} (al : Aligned σ s A) {y : Place}
    {ty : σ.Ty} (at_ : A y ty) {p : Place} {tp : σ.Ty} (led : Reached σ s A p tp) {h : Option Held}
    (put : s.put p h = some t) {idx : String → Option Int} {ks : List Place} {path : SPath} {q : Place}
    (sel : selectedPlace σ s idx ty (.ref y ks) path = some q) (off : p.covers q = true → p = q)
    (held : h = none → p.covers q = false) : selectedPlace σ t idx ty (.ref y ks) path = some q := by
  unfold selectedPlace at sel ⊢
  dsimp only at sel ⊢
  cases path with
  | nil => exact sel
  | cons step rest =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at sel ⊢
    obtain ⟨w, here, sel⟩ := Option.bind_eq_some_iff.1 sel
    obtain ⟨⟨r, te⟩, walk, eq⟩ := Option.bind_eq_some_iff.1 sel
    have eq : (⟨y.root, y.path ++ r⟩ : Place) = q := Option.some.inj eq
    subst eq
    have ne : r ≠ [] := walk_ne_nil (List.cons_ne_nil _ _) walk
    have below : y.covers ⟨y.root, y.path ++ r⟩ = true := covers_iff.2 ⟨rfl, List.prefix_append y.path r⟩
    by_cases over : y.covers p = true
    · obtain ⟨d, eqp, way⟩ := aligned_leads laws al at_ led over
      cases d with
      | nil =>
        have same : p = y := by rw [eqp]; simp [Place.below]
        rw [same] at off
        have paths : y.path = y.path ++ r := congrArg Place.path (off below)
        exact absurd (by simpa using paths) ne
      | cons i d =>
        rw [eqp] at put off held
        obtain ⟨x, v, v', content, before, set, after⟩ := owned_put put
        obtain rfl : w = v := Option.some.inj (here.symm.trans before)
        rw [tagsAt_owned here] at way
        have over_ : (i :: d) <+: r → (y.below (i :: d)).covers ⟨y.root, y.path ++ r⟩ = true := fun pre =>
          covers_iff.2 ⟨rfl, (List.prefix_append_right_inj y.path).2 pre⟩
        have walk' := walk_led laws way walk set
          (fun pre => List.append_cancel_left (as := y.path) (congrArg Place.path (off (over_ pre))))
          fun none_ pre => absurd (over_ pre) (Bool.eq_false_iff.1 (held (by rw [content, none_]; rfl)))
        exact Option.bind_eq_some_iff.2 ⟨v', after, Option.bind_eq_some_iff.2 ⟨(r, te), walk', rfl⟩⟩
    · by_cases above : p.covers y = true
      · have eq := off (covers_through above below)
        rw [eq] at over
        exact absurd below over
      · have same : ownedAt t y = ownedAt s y := ownedAt_put put (by
          rw [Place.overlaps, Bool.eq_false_iff.2 above, Bool.eq_false_iff.2 over]
          rfl)
        exact Option.bind_eq_some_iff.2 ⟨w, same.trans here, Option.bind_eq_some_iff.2 ⟨(r, te), walk, rfl⟩⟩

/-- A path from a run starts at an offset of it, and goes on from the element there. -/
theorem selected_run {s : Store} {idx : String → Option Int} {b : RunBase} {es ks : List Place} {ty : σ.Ty}
    {path : SPath} {q : Place} : selectedPlace σ s idx ty (.range b es ks) path = some q ↔
      ∃ i rest z el e, path = .index i :: rest ∧ idx i = some z ∧ 0 ≤ z ∧ σ.element ty = some el ∧
        es[z.toNat]? = some e ∧ selectedPlace σ s idx el (.ref e []) rest = some q := by
  constructor
  · intro h
    cases path with
    | nil => simp [selectedPlace] at h
    | cons step rest =>
      cases step with
      | field _ => simp [selectedPlace] at h
      | payload _ _ => simp [selectedPlace] at h
      | index x =>
        cases hz : idx x with
        | none => simp [selectedPlace, hz] at h
        | some z =>
          by_cases h0 : 0 ≤ z
          · cases hel : σ.element ty with
            | none => simp [selectedPlace, hz, hel, guard] at h
            | some el =>
              cases hq : es[z.toNat]? with
              | none => simp [selectedPlace, hz, h0, hel, guard, derefStep, hq] at h
              | some e =>
                refine ⟨x, rest, z, el, e, rfl, hz, h0, rfl, hq, ?_⟩
                simpa [selectedPlace, hz, h0, hel, guard, derefStep, hq] using h
          · simp [selectedPlace, hz, h0, guard, option_failure] at h
  · rintro ⟨i, rest, z, el, e, rfl, hz, h0, hel, hq, h⟩
    simpa [selectedPlace, hz, h0, hel, guard, derefStep, hq] using h

/-- A place no steps lead to from a set of places: a descriptor word, or a place of a
constant.

- `beside`: no steps lead to the place or below it.
- `table`: a word past a storage's first three is in a table of the storage, beside
  whatever steps lead to as well. A key set keeps its keys at such parts, but steps
  lead to the key set.
- `type`: a word is read at a word's type; a place of a constant may have any. -/
structure WordBeside (σ : StateSetting) (s : Store) (A : Place → σ.Ty → Prop) (x : Place × σ.Ty) : Prop where
  beside : Wordlike σ s A x.1
  table : ∀ u n, x.1 = u.below [n] → Layout.slots ≤ n → Wordlike σ s A u
  type : x.1.root.isConstant = true ∨ WordType σ x.2

/-- What keeps each place above a word beside a set keeps the word. -/
theorem WordBeside.map {s t : Store} {A B : Place → σ.Ty → Prop} {x : Place × σ.Ty}
    (keep : ∀ y : Place, y.covers x.1 = true → Wordlike σ s A y → Wordlike σ t B y) (word : WordBeside σ s A x) :
    WordBeside σ t B x :=
  ⟨keep _ (covers_self _) word.beside, fun u n eq le =>
    keep u (by rw [eq]; exact covers_iff.2 ⟨rfl, List.prefix_append _ _⟩) (word.table u n eq le), word.type⟩

/-- No place of the set is a constant's. -/
abbrev OffConstants (A : Place → σ.Ty → Prop) : Prop := ∀ x tx, A x tx → x.root.isConstant = false

theorem constant_wordlike {s : Store} {A : Place → σ.Ty → Prop} (off : OffConstants A) {x : Place}
    (constant : x.root.isConstant = true) : Wordlike σ s A x := by
  rintro y ty ⟨u, tu, one, q, rfl, _⟩
  refine Bool.eq_false_iff.2 fun over => ?_
  have same : u.root = x.root := (covers_iff.1 over).1
  rw [← same, off u tu one] at constant
  cases constant

/-- A place of a constant is beside a set that has none. -/
theorem constant_beside {s : Store} {A : Place → σ.Ty → Prop} (off : OffConstants A) {x : Place × σ.Ty}
    (constant : x.1.root.isConstant = true) : WordBeside σ s A x :=
  ⟨constant_wordlike off constant, fun u n eq _ => constant_wordlike off (by rw [eq] at constant; exact constant),
    .inl constant⟩

theorem reached_constants {s : Store} {A : Place → σ.Ty → Prop} (off : OffConstants A) :
    OffConstants (Reached σ s A) := by
  rintro x tx ⟨u, tu, one, q, rfl, _⟩
  exact off u tu one

/-- Whether a place, read at a type, is one of a set, or one beside it. -/
def Placed (σ : StateSetting) (s : Store) (A : Place → σ.Ty → Prop) (x : Place × σ.Ty) : Prop :=
  A x.1 x.2 ∨ WordBeside σ s A x

theorem placed_put {s t : Store} {A : Place → σ.Ty → Prop} {p : Place} {tp : σ.Ty} (led : Reached σ s A p tp)
    {h : Option Held} (put : s.put p h = some t) {x : Place × σ.Ty} (at_ : Placed σ s A x)
    (off : p.covers x.1 = true → p = x.1) : Placed σ t (Spared p A) x := by
  rcases at_ with one | word
  · exact .inl ⟨one, off⟩
  · refine .inr (word.map fun y over one => wordlike_put led put one fun up => ?_)
    have eq := off (covers_through up over)
    rw [← eq] at over
    obtain ⟨root, p1⟩ := covers_iff.1 up
    have p2 := (covers_iff.1 over).2
    have same := p1.eq_of_length (Nat.le_antisymm p1.length_le p2.length_le)
    cases p
    cases y
    simp only at root same
    rw [root, same]

/-- What a path selects from a word no steps lead to stays where it is. -/
theorem word_kept {s t : Store} {A : Place → σ.Ty → Prop} {y : Place} {ty : σ.Ty} (word : Wordlike σ s A y)
    {p : Place} {tp : σ.Ty} (led : Reached σ s A p tp) {h : Option Held} (put : s.put p h = some t)
    {idx : String → Option Int} {ks : List Place} {path : SPath} {q : Place}
    (sel : selectedPlace σ s idx ty (.ref y ks) path = some q) (off : p.covers q = true → p = q) :
    selectedPlace σ t idx ty (.ref y ks) path = some q := by
  have below := selected_covers sel
  have under : y.covers p = false := word p tp led
  have above : p.covers y = false := by
    refine Bool.eq_false_iff.2 fun over => ?_
    have eq := off (covers_through over below)
    rw [eq, below] at under
    cases under
  have same : ownedAt t y = ownedAt s y := ownedAt_put put (by rw [Place.overlaps, above, under]; rfl)
  unfold selectedPlace at sel ⊢
  dsimp only at sel ⊢
  rw [same]
  exact sel

theorem placed_kept (laws : StateLaws σ) {s t : Store} {A : Place → σ.Ty → Prop} (al : Aligned σ s A)
    {y : Place × σ.Ty} (at_ : Placed σ s A y) {p : Place} {tp : σ.Ty} (led : Reached σ s A p tp) {h : Option Held}
    (put : s.put p h = some t) {idx : String → Option Int} {ks : List Place} {path : SPath} {q : Place}
    (sel : selectedPlace σ s idx y.2 (.ref y.1 ks) path = some q) (off : p.covers q = true → p = q)
    (held : h = none → p.covers q = false) : selectedPlace σ t idx y.2 (.ref y.1 ks) path = some q := by
  rcases at_ with one | word
  · exact place_kept laws al one led put sel off held
  · exact word_kept word.beside led put sel off

/-- `place_kept` for a path from what a reference holds: where each place the reference
selects that lies above the path's end is one of the set or a word. -/
theorem source_kept (laws : StateLaws σ) {s t : Store} {A : Place → σ.Ty → Prop} (al : Aligned σ s A) {p : Place}
    {tp : σ.Ty} (led : Reached σ s A p tp) {h : Option Held} (put : s.put p h = some t) {idx : String → Option Int}
    {g : Held} {ty : σ.Ty} {path : SPath} {q : Place} (sel : selectedPlace σ s idx ty g path = some q)
    (spots : path ≠ [] → ∀ y ∈ g.typedPlaces ty, y.1.covers q = true → Placed σ s A y) (off : p.covers q = true → p = q)
    (held : h = none → p.covers q = false) : selectedPlace σ t idx ty g path = some q := by
  cases g with
  | owned w => simp [selectedPlace] at sel
  | ref y ks =>
    cases path with
    | nil => exact sel
    | cons step rest =>
      exact placed_kept laws al (spots (List.cons_ne_nil _ _) (y, ty) List.mem_cons_self (selected_covers sel)) led put sel
        off held
  | range b es ks =>
    obtain ⟨i, rest, z, el, e, rfl, hz, h0, hel, hq, sel⟩ := selected_run.1 sel
    refine selected_run.2 ⟨i, rest, z, el, e, rfl, hz, h0, hel, hq, ?_⟩
    have mem : (e, el) ∈ (Held.range b es ks).typedPlaces ty :=
      List.mem_flatMap.2 ⟨el, by rw [hel]; exact List.mem_singleton.2 rfl, List.mem_map.2 ⟨e, List.mem_of_getElem? hq, rfl⟩⟩
    exact placed_kept laws al (spots (List.cons_ne_nil _ _) _ mem (selected_covers sel)) led put sel off held

/-- What a path selects from what a reference holds lies below a place it selects. -/
theorem source_covers {s : Store} {idx : String → Option Int} {g : Held} {ty : σ.Ty} {path : SPath} {q : Place}
    (sel : selectedPlace σ s idx ty g path = some q) : ∃ y ∈ g.typedPlaces ty, y.1.covers q = true := by
  cases g with
  | owned w => simp [selectedPlace] at sel
  | ref y ks => exact ⟨(y, ty), List.mem_cons_self, selected_covers sel⟩
  | range b es ks =>
    obtain ⟨i, rest, z, el, e, rfl, hz, h0, hel, hq, sel⟩ := selected_run.1 sel
    exact ⟨(e, el), List.mem_flatMap.2 ⟨el, by rw [hel]; exact List.mem_singleton.2 rfl,
      List.mem_map.2 ⟨e, List.mem_of_getElem? hq, rfl⟩⟩, selected_covers sel⟩

end HeldReferences
end DescribeProof
end Kernel
