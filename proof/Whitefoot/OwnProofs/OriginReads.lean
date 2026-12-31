module

public import Whitefoot.OwnProofs.PlaceReads

/-!
# The place that supplies each read of a resolution

Resolving a written place reads its own steps, the operands of its direct
keys and the computed offsets of either, at any depth. Each such read
belongs to one place, reached from the written one through the captures it
uses (`Supplier`). The accesses of a supplier's own resolution are among
those of the whole (`Supplier.reads`), and each read of the whole is of one
supplier (`supplied`).
-/

@[expose] public section

namespace Kernel
open PlaceReads

section
variable {T : Type} {c : Ctx T} {a : AState T} {p q : RPlace T} {kw : ReadWidths}

/-- A step after the referent of a variable is written below it. -/
theorem written_step {s : StepR T} (mem : s ∈ p.steps) (used : s ≠ .deref) : s ∈ (writtenSteps c p).2 := by
  cases through : holderOf c p with
  | none =>
    rw [written_none through]
    exact mem
  | some r =>
    obtain ⟨_, _, rest, steps⟩ := RowOperands.holder_some through
    simp only [writtenSteps, through, steps]
    rw [steps] at mem
    exact (List.mem_cons.mp mem).resolve_left used

/-- Longer lists for the captures give a longer resolution. -/
theorem resolveWithKeys_mono {k l f g : Sym → List (SAccess T)} (keys : ∀ i, k i ⊆ l i)
    (offsets : ∀ i, f i ⊆ g i) (p : RPlace T) :
    resolveWithKeys k c a p f ⊆ resolveWithKeys l c a p g := by
  intro s mem
  unfold resolveWithKeys at mem ⊢
  generalize writtenSteps c p = w at mem ⊢
  obtain ⟨d, ss⟩ := w
  dsimp only at mem ⊢
  rcases List.mem_append.mp mem with h | h
  · exact List.mem_append_left _ h
  obtain ⟨n, hn, h⟩ := List.mem_flatMap.mp h
  refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨n, hn, ?_⟩)
  cases e : ss[n]? with
  | none => simp [e] at h
  | some step =>
    rw [e] at h
    cases step with
    | key i => exact keys i h
    | range _ lo hi =>
      rcases List.mem_append.mp h with h | h
      · refine List.mem_append_left _ ?_
        rcases List.mem_append.mp h with h | h
        · exact List.mem_append_left _ (offsets lo h)
        · exact List.mem_append_right _ (offsets hi h)
      · exact List.mem_append_right _ h
    | index _ i | segment _ i =>
      rcases List.mem_append.mp h with h | h
      · exact List.mem_append_left _ (offsets i h)
      · exact List.mem_append_right _ h
    | page _ i =>
      rcases List.mem_append.mp h with h | h
      · refine List.mem_append_left _ ?_
        rcases List.mem_append.mp h with h | h
        · exact List.mem_append_left _ (offsets i h)
        · exact List.mem_append_right _ h
      · exact List.mem_append_right _ h
    | _ => exact h

/-- The reads of a key are among those of a place that uses it. -/
theorem key_reads {k f : Sym → List (SAccess T)} {i : Sym} (step : .key i ∈ p.steps) :
    k i ⊆ resolveWithKeys k c a p f := by
  intro s hs
  have mem := written_step (c := c) step (by simp)
  unfold resolveWithKeys
  generalize writtenSteps c p = w at mem ⊢
  obtain ⟨d, below⟩ := w
  obtain ⟨n, lt, at_⟩ := List.mem_iff_getElem.mp mem
  have here : below[n]? = some (.key i) := by rw [List.getElem?_eq_getElem lt, at_]
  refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨n, List.mem_range.mpr lt, ?_⟩)
  dsimp only at here ⊢
  rw [here]
  exact hs

/-- So are those of an offset or an endpoint. -/
theorem offset_reads {k f : Sym → List (SAccess T)} {i : Sym} {step : StepR T} (here : step ∈ p.steps)
    (key : ∀ j, step ≠ .key j) (keys : ∀ j, step ≠ .keys j) (sym : i ∈ step.syms) :
    f i ⊆ resolveWithKeys k c a p f := by
  intro s hs
  have mem := written_step (c := c) here (by rintro rfl; cases sym)
  unfold resolveWithKeys
  generalize writtenSteps c p = w at mem ⊢
  obtain ⟨d, below⟩ := w
  obtain ⟨n, lt, at_⟩ := List.mem_iff_getElem.mp mem
  have here : below[n]? = some step := by rw [List.getElem?_eq_getElem lt, at_]
  refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨n, List.mem_range.mpr lt, ?_⟩)
  dsimp only at here ⊢
  rw [here]
  cases step with
  | key j => exact absurd rfl (key j)
  | keys j => exact absurd rfl (keys j)
  | index _ j | segment _ j =>
    obtain rfl := List.mem_singleton.mp sym
    exact List.mem_append_left _ hs
  | page _ j =>
    obtain rfl := List.mem_singleton.mp sym
    exact List.mem_append_left _ (List.mem_append_left _ hs)
  | range _ lo hi =>
    refine List.mem_append_left _ ?_
    rcases List.mem_cons.mp sym with rfl | sym
    · exact List.mem_append_left _ hs
    · obtain rfl := List.mem_singleton.mp sym
      exact List.mem_append_right _ hs
  | _ => cases sym

/-- The accesses of a computed offset where it is used: its place resolved,
then its value. -/
private abbrev offsetReads (kw : ReadWidths) (c : Ctx T) (a : AState T) (q : RPlace T) : List (SAccess T) :=
  resolveWithKeys (originAccesses kw c a) c a q ++ valueRead kw c a q

private def carries (kw : ReadWidths) (c : Ctx T) (a : AState T) (deps : List (RPlace T)) (full : List (SAccess T)) :
    Prop :=
  ∀ q ∈ deps, offsetReads kw c a q ⊆ full

private theorem carries_step {k f : Sym → List (SAccess T)} {ks fs : Sym → List (RPlace T)}
    (keys : ∀ i, carries kw c a (ks i) (k i)) (offsets : ∀ i, carries kw c a (fs i) (f i)) (p : RPlace T) :
    carries kw c a (offsetSources ks fs p) (resolveWithKeys k c a p f) := by
  intro q mem
  obtain ⟨s, hs, mem⟩ := List.mem_flatMap.mp mem
  have offset : (∀ j, s ≠ .key j) → (∀ j, s ≠ .keys j) → q ∈ s.syms.flatMap fs →
      offsetReads kw c a q ⊆ resolveWithKeys k c a p f := by
    intro key keys mem
    obtain ⟨i, hi, mem⟩ := List.mem_flatMap.mp mem
    exact List.Subset.trans (offsets i q mem) (offset_reads hs key keys hi)
  cases s with
  | key i => exact List.Subset.trans (keys i q mem) (key_reads hs)
  | keys i => cases mem
  | _ => exact offset (by simp) (by simp) mem

/-- A resolution holds the reads of the place with its keys' operands, and
those of each computed offset it uses. -/
theorem resolveInputs_covers (fresh : ∀ x ∈ c.body.inlineOffsets, c.body.keyVar? x.1 = none) (kw : ReadWidths)
    (a : AState T) (p : RPlace T) :
    resolveWithKeys (originAccesses kw c a) c a p ⊆ resolveInputs kw c a p ∧
      ∀ q ∈ computedInputs c.body c.body.inlineOffsets p,
        resolveWithKeys (originAccesses kw c a) c a q ++ valueRead kw c a q ⊆ resolveInputs kw c a p := by
  let expand := fun f => foldKeyOrigins (fun prior i q =>
    resolveWithKeys prior c a q f ++ (List.range (kw.key i)).map fun n =>
      ⟨.read, resolve a q, false, none, some (.key ⟨none,i,some n⟩)⟩)
    c.body.directKeys (keyAccesses kw c.body a)
  have plain : ∀ f : Sym → List (SAccess T), (∀ i, symRead c.body i ⊆ f i) → ∀ q,
      resolveWithKeys (originAccesses kw c a) c a q ⊆ resolveWithKeys (expand f) c a q f := by
    intro f more q
    refine resolveWithKeys_mono ?_ more q
    refine foldKeyOrigins_related (fun x y => x ⊆ y) (fun i => List.Subset.refl _) ?_
    intro u v ok i r s hs
    rcases List.mem_append.mp hs with hs | hs
    · exact List.mem_append_left _ (resolveWithKeys_mono ok more r hs)
    · exact List.mem_append_right _ hs
  have lift : ∀ (fs : Sym → List (RPlace T)) (f : Sym → List (SAccess T)), (∀ i, carries kw c a (fs i) (f i)) →
      ∀ q, carries kw c a (offsetInputs c.body fs q) (resolveWithKeys (expand f) c a q f) := by
    intro fs f ok q
    unfold offsetInputs
    dsimp only
    refine carries_step ?_ ok q
    refine foldKeyOrigins_three (fun x y (_ : Unit) => carries kw c a x y)
      (o := fun _ _ _ => ()) (h := fun _ => ()) (fun _ _ h => by cases h) ?_
    intro u v _ ih i r x hx s hs
    exact List.mem_append_left _ (carries_step (c := c) (a := a) ih ok r x hx hs)
  let reads := fun f (_ : Sym) q => resolveWithKeys (expand f) c a q f ++ valueRead kw c a q
  let deps := fun fs (_ : Sym) q => offsetInputs c.body fs q ++ [q]
  suffices ∀ defs : List (Sym × RPlace T), defs ⊆ c.body.inlineOffsets →
      ∀ (fs : Sym → List (RPlace T)) (f : Sym → List (SAccess T)),
        (∀ i, symRead c.body i ⊆ f i) → (∀ i, carries kw c a (fs i) (f i)) →
        (∀ i, symRead c.body i ⊆ foldKeyOrigins reads defs f i) ∧
          ∀ i, carries kw c a (foldKeyOrigins deps defs fs i) (foldKeyOrigins reads defs f i) by
    obtain ⟨more, all⟩ := this c.body.inlineOffsets (List.Subset.refl _) (fun _ => []) (symRead c.body)
      (fun _ => List.Subset.refl _) (fun _ _ h => by cases h)
    exact ⟨plain _ more p, lift _ _ all p⟩
  intro defs
  induction defs with
  | nil => exact fun _ _ _ more all => ⟨more, all⟩
  | cons pair rest ih =>
    obtain ⟨j, q⟩ := pair
    intro sub fs f more all
    rw [foldKeyOrigins, foldKeyOrigins]
    apply ih (fun _ h => sub (List.mem_cons_of_mem _ h))
    · intro i
      split
      · rename_i same
        subst i
        have none_ := fresh _ (sub List.mem_cons_self)
        have empty : symRead c.body j = [] := by
          unfold Body.keyVar? at none_
          simp only [Option.map_eq_none_iff] at none_
          simp [symRead, none_]
        rw [empty]
        exact List.nil_subset _
      · exact more i
    · intro i
      split
      · intro x hx s hs
        rcases List.mem_append.mp hx with hx | hx
        · exact List.mem_append_left _ (lift fs f all q x hx hs)
        · obtain rfl := List.mem_singleton.mp hx
          rcases List.mem_append.mp hs with hs | hs
          · exact List.mem_append_left _ (plain f more _ hs)
          · exact List.mem_append_right _ hs
      · exact all i

/-! ## Suppliers -/

/-- A place whose own resolution, bytes or value the resolution of `p` can
read: `p`, a computed offset it uses, or the operand of a direct key used by
such a place. -/
inductive Supplier (b : Body T) (p : RPlace T) : RPlace T → Prop
  | self : Supplier b p p
  | offset {r : RPlace T} (used : r ∈ computedInputs b b.inlineOffsets p) : Supplier b p r
  | key {r q : RPlace T} {i : Sym} (outer : Supplier b p r) (step : .key i ∈ r.steps)
      (defn : (i, q) ∈ b.directKeys) : Supplier b p q

/-- A read made at the place `r` while an operand is resolved: a step of its
own resolution, or a byte of the direct key whose operand it is. -/
inductive InputRead (kw : ReadWidths) (c : Ctx T) (a : AState T) (r : RPlace T) (s : SAccess T) : Prop
  | step (mem : s ∈ resolveWithKeys (keyAccesses kw c.body a) c a r)
  | byte (i : Sym) (n : Nat) (defn : (i, r) ∈ c.body.directKeys)
      (eq : s = ⟨.read, resolve a r, false, none, some (.key ⟨none, i, some n⟩)⟩)

/-- Each read of a resolution is made at one supplier, or reads the value of
a computed offset. -/
theorem supplied {s : SAccess T} (mem : s ∈ resolveInputs kw c a p) :
    ∃ r, Supplier c.body p r ∧ (InputRead kw c a r s ∨
      (r ∈ computedInputs c.body c.body.inlineOffsets p ∧ s ∈ valueRead kw c a r)) := by
  have inner : ∀ r, Supplier c.body p r → s ∈ resolveWithKeys (originAccesses kw c a) c a r →
      ∃ q, Supplier c.body p q ∧ InputRead kw c a q s := by
    intro r reached mem
    rcases origin_resolution_induction (Supplier c.body p) reached
      (fun _ _ _ above key defn => .key above (written_sub key) defn) mem with h | ⟨i, q, defn, reached, h | ⟨n, _, eq⟩⟩
    · exact ⟨r, reached, .step h⟩
    · exact ⟨q, reached, .step h⟩
    · exact ⟨q, reached, .byte i n defn eq⟩
  rcases resolveInputs_cases mem with h | ⟨r, used, h | h⟩
  · obtain ⟨q, reached, at_⟩ := inner p .self h
    exact ⟨q, reached, .inl at_⟩
  · obtain ⟨q, reached, at_⟩ := inner r (.offset used) h
    exact ⟨q, reached, .inl at_⟩
  · exact ⟨r, .offset used, .inr ⟨used, h⟩⟩

theorem InputRead.read {r : RPlace T} {s : SAccess T} (h : InputRead kw c a r s) : s.kind = .read := by
  cases h with
  | step mem => exact resolveWithKeys_read (savedAccesses_read kw c a) mem
  | byte _ _ _ eq => rw [eq]

end

section
variable {T : Type} [DecidableEq T] {c : Ctx T} {a : AState T} {p r : RPlace T} {kw : ReadWidths}

theorem originsFormed_fresh {tc : TypeCells T} {b : Body T} (formed : originsFormed tc b = true) :
    ∀ x ∈ b.inlineOffsets, b.keyVar? x.1 = none := fun x hx =>
  Option.isNone_iff_eq_none.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp (Bool.and_eq_true_iff.mp formed).2 x hx)).1).1

private abbrev Inline (b : Body T) (q : RPlace T) : Prop := ∃ i, (i, q) ∈ b.inlineOffsets

/-- Every computed offset's place has the form of an event's place. -/
theorem originsFormed_offset {tc : TypeCells T} {b : Body T} (formed : originsFormed tc b = true)
    (used : r ∈ computedInputs b b.inlineOffsets p) :
    stepsTyped tc b r = true ∧ layoutTyped tc b r = true ∧ keysTyped tc b r = true := by
  suffices Inline b r by
    obtain ⟨i, mem⟩ := this
    have h := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp formed).2 _ mem)).2
    obtain ⟨h, keys⟩ := Bool.and_eq_true_iff.mp h
    exact ⟨(Bool.and_eq_true_iff.mp h).1, (Bool.and_eq_true_iff.mp h).2, keys⟩
  have sources : ∀ (ks fs : Sym → List (RPlace T)), (∀ i, ∀ q ∈ ks i, Inline b q) → (∀ i, ∀ q ∈ fs i, Inline b q) →
      ∀ p, ∀ q ∈ offsetSources ks fs p, Inline b q := by
    intro ks fs keys offsets p q mem
    obtain ⟨s, _, mem⟩ := List.mem_flatMap.mp mem
    cases s with
    | key i => exact keys i q mem
    | keys i => cases mem
    | _ =>
      obtain ⟨i, _, mem⟩ := List.mem_flatMap.mp mem
      exact offsets i q mem
  have fold : ∀ (make : (Sym → List (RPlace T)) → Sym → RPlace T → List (RPlace T)) (defs : List (Sym × RPlace T)),
      (∀ u, (∀ i, ∀ q ∈ u i, Inline b q) → ∀ j p, (j, p) ∈ defs → ∀ q ∈ make u j p, Inline b q) →
      ∀ u, (∀ i, ∀ q ∈ u i, Inline b q) → ∀ i, ∀ q ∈ foldKeyOrigins make defs u i, Inline b q := by
    intro make defs
    induction defs with
    | nil => exact fun _ _ h => h
    | cons pair rest ih =>
      obtain ⟨j, p⟩ := pair
      intro step u ok
      rw [foldKeyOrigins]
      apply ih (fun u ok j p mem => step u ok j p (List.mem_cons_of_mem _ mem))
      intro i
      dsimp only
      split
      · exact step u ok j p List.mem_cons_self
      · exact ok i
  have inputs : ∀ (fs : Sym → List (RPlace T)), (∀ i, ∀ q ∈ fs i, Inline b q) → ∀ p, ∀ q ∈ offsetInputs b fs p, Inline b q := by
    intro fs offsets p
    unfold offsetInputs
    exact sources _ fs (fold _ _ (fun u ok _ p _ => sources u fs ok offsets p) _ (fun _ _ h => by cases h)) offsets p
  unfold computedInputs at used
  refine inputs _ (fold _ _ ?_ _ (fun _ _ h => by cases h)) p r used
  intro u ok j q mem x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact inputs u ok q x hx
  · exact List.mem_singleton.mp hx ▸ ⟨j, mem⟩

/-- The whole resolution holds that of each supplier. -/
theorem Supplier.reads (reached : Supplier c.body p r) (formed : originsFormed c.tc c.body = true) (kw : ReadWidths)
    (a : AState T) : resolveWithKeys (originAccesses kw c a) c a r ⊆ resolveInputs kw c a p := by
  have order := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp formed).1).1
  have covers := resolveInputs_covers (originsFormed_fresh formed) kw a p
  induction reached with
  | self => exact covers.1
  | offset used => exact fun _ h => covers.2 _ used (List.mem_append_left _ h)
  | key _ step defn ih =>
    refine List.Subset.trans ?_ (List.Subset.trans (key_reads step) ih)
    rw [originAccesses_direct kw c a order defn]
    exact List.subset_append_left _ _

/-- Each supplier but the place itself is read in the static list, where one
read stands for all bytes of a key and an empty key has one too. -/
theorem Supplier.located (reached : Supplier c.body p r) (formed : originsFormed c.tc c.body = true) (a : AState T) :
    r = p ∨ ∃ s ∈ resolveInputs oneRead c a p, s.locs = resolve a r := by
  have order := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp formed).1).1
  cases reached with
  | self => exact .inl rfl
  | offset used =>
    refine .inr ⟨⟨.read, resolve a r, false, some r, none⟩,
      (resolveInputs_covers (originsFormed_fresh formed) oneRead a p).2 r used (List.mem_append_right _ ?_), rfl⟩
    simp [valueRead, lengthOmitted, oneRead]
  | @key _ _ i outer step defn =>
    refine .inr ⟨⟨.read, resolve a r, false, none, some (.key ⟨none, i, some 0⟩)⟩,
      outer.reads formed oneRead a (key_reads step ?_), rfl⟩
    rw [originAccesses_direct oneRead c a order defn]
    exact List.mem_append_right _ (List.mem_map.mpr ⟨0, by simp [oneRead], rfl⟩)

end

end Kernel
