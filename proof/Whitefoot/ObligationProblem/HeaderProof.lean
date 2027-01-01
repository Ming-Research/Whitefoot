module

public import Whitefoot.ObligationProblem.LeafProof
public import Whitefoot.ObligationProblem.Translate
public import Whitefoot.StateProof.Header.Names

/-!
# What a change of some places of a value keeps of its integers

`leaf_beside`: two contents of one type that agree but at some changed parts
(`Beside`) hold the same integer along each path no changed place touches
(`Touches`). A changed part is one a place leads to in the old content
(`Hit`): two variants of an enum may keep their fields at one part, and which
of them a part is a field of only the content says. The parts a loop header's
overlay takes are such parts (`parts_hit`, `rooms_hit`), so a header version holds the
entering content's integers along every path the problem's definition of it
does not list as changed (`overlay_leaf`).
-/

@[expose] public section


namespace Kernel.ObligationProblem

open Der (PathVal ChangedShape startsWithin)
open StateProof

variable {σ : StateSetting} {L : Labels}

/-! ## What a value is above its parts -/

/-- A value with its parts left out. -/
def topOf : Owned → Owned
  | .agg _ t _ => .agg false t .nil
  | .keyed _ => .keyed (.nil false)
  | w => w

theorem topOf_int (a : Owned) : intLeaf (topOf a) = intLeaf a := by cases a <;> rfl

theorem topOf_tag (a : Owned) : (topOf a).tag? = a.tag? := by cases a <;> rfl

theorem topOf_floatAt (a : Owned) (k : Nat) : floatAt k (topOf a) = floatAt k a := by cases a <;> rfl

theorem topOf_range (a : Owned) (ty : σ.Ty) :
    inTypeRange σ (.owned (topOf a)) ty = inTypeRange σ (.owned a) ty := by
  unfold inTypeRange
  cases σ.range ty with
  | some p =>
    obtain ⟨lo, hi⟩ := p
    cases a <;> rfl
  | none =>
    cases σ.variants ty with
    | none => rfl
    | some vs => cases vs <;> cases a <;> rfl

theorem topOf_variant {a b : Owned} (h : SameVariant a b) : topOf a = topOf b := by
  rcases h with ⟨t, h1, h2⟩ | ⟨m, n, rfl, rfl⟩
  · cases a <;> simp only [Owned.tag?, reduceCtorEq, Option.some.injEq] at h1
    cases b <;> simp only [Owned.tag?, reduceCtorEq, Option.some.injEq] at h2
    subst h1 h2
    rfl
  · rfl

theorem set_top {w z : Owned} {i : Nat} {rest q : Path} {y : Option Owned} (hz : w.setAt (i :: rest) y = some z)
    (h1 : ¬ i :: rest <+: q) : (z.at? q).map topOf = (w.at? q).map topOf := by
  by_cases h2 : q <+: i :: rest
  · obtain ⟨r, hr⟩ := h2
    cases r with
    | nil =>
      rw [List.append_nil] at hr
      rw [hr] at h1
      exact absurd (List.prefix_refl _) h1
    | cons j r =>
      rw [← hr] at hz
      obtain ⟨a, b, ha, hb, hs⟩ := setAt_above q j r w z y hz
      rw [ha, hb]
      exact congrArg some (topOf_variant (setAt_tag hs)).symm
  · rw [(setAt_reads rest i w z y hz).2 q h1 h2]

theorem take_top {h w : Owned} {q x : Path} (h1 : ¬ q <+: x) :
    ((takeFrom h w q).at? x).map topOf = (w.at? x).map topOf := by
  rcases HeaderPlaces.takeFrom_cases h w q with e | ⟨rfl, _⟩ | ⟨i, rest, z, rfl, hz, e⟩
  · rw [e]
  · exact absurd List.nil_prefix h1
  · rw [e]
    exact set_top hz h1

theorem room_top (h w : Owned) (q x : Path) :
    ((roomFrom h w q).at? x).map topOf = (w.at? x).map topOf := by
  by_cases h1 : x <+: q
  · rcases HeaderPlaces.roomFrom_cases h w q with e | ⟨hp, t, ps, n, i, rest, z, rfl, hw, _, hz, e⟩
    · rw [e]
    · rw [e]
      by_cases h2 : i :: rest <+: x
      · obtain ⟨r, hr⟩ := h1
        obtain ⟨r', hr'⟩ := h2
        have hl := congrArg List.length hr
        have hl' := congrArg List.length hr'
        rw [List.length_append] at hl hl'
        have hn : r' = [] := List.eq_nil_of_length_eq_zero (by omega)
        rw [hn, List.append_nil] at hr'
        rw [← hr', (setAt_reads rest i w z _ hz).1, hw]
        rfl
      · exact set_top hz h2
  · rw [HeaderPlaces.room_beside h1]

theorem takes_top {h : Owned} {x : Path} : ∀ (l : List Path) (w : Owned), (∀ p ∈ l, ¬ p <+: x) →
    ((l.foldl (takeFrom h) w).at? x).map topOf = (w.at? x).map topOf
  | [], _, _ => rfl
  | q :: l, w, hl =>
    (takes_top l (takeFrom h w q) fun p hp => hl p (List.mem_cons_of_mem _ hp)).trans
      (take_top (hl q List.mem_cons_self))

theorem rooms_top {h : Owned} {x : Path} : ∀ (l : List Path) (w : Owned),
    ((l.foldl (roomFrom h) w).at? x).map topOf = (w.at? x).map topOf
  | [], _ => rfl
  | q :: l, w => (rooms_top l (roomFrom h w q)).trans (room_top h w q x)

/-! ## Two contents that agree beside some parts -/

/-- `z` is `o` but at and below the parts `P`, and but for the number of parts
of those at `R`. -/
structure Beside (o z : Owned) (P R : Path → Prop) : Prop where
  beside : ∀ q, (∀ p, P p → ¬ p <+: q ∧ ¬ q <+: p) → (∀ r, R r → ¬ q <+: r) → z.at? q = o.at? q
  top : ∀ q, (∀ p, P p → ¬ p <+: q) → (z.at? q).map topOf = (o.at? q).map topOf
  shape : ∀ q, (∀ p, P p → ¬ p <+: q) → ¬ R q → shapeAt (some z) q = shapeAt (some o) q

theorem beside_overlay (h o : Owned) (ty : σ.Ty) (c : ChangedPlace) :
    Beside o (overlayPlace σ false o h ty c)
      (· ∈ c.partsIn σ false o ty (h.storedKeys (h.size + 1))) (· ∈ c.roomsIn σ false o ty (h.storedKeys (h.size + 1))) := by
  have T := HeaderPlaces.Laid.takes (c.partsIn σ false o ty (h.storedKeys (h.size + 1))) [] _
    (HeaderPlaces.Laid.rooms (c.roomsIn σ false o ty (h.storedKeys (h.size + 1))) [] o (HeaderPlaces.Laid.start h o))
  rw [List.nil_append, List.nil_append] at T
  exact ⟨T.beside, fun q hq => (takes_top _ _ hq).trans (rooms_top _ _), T.shape⟩

theorem under_prefix {p t q : Path} (h1 : ¬ p <+: t) (h2 : p <+: t ++ q) : ∃ p', p = t ++ p' ∧ p' <+: q := by
  rcases List.prefix_or_prefix_of_prefix h2 (List.prefix_append t q) with h | h
  · exact absurd h h1
  · obtain ⟨p', rfl⟩ := h
    exact ⟨p', rfl, (List.prefix_append_right_inj t).1 h2⟩

/-- Below a part that is not changed whole, the two contents' values there
agree beside the changed parts below it. -/
theorem Beside.below {o z o' z' : Owned} {P R : Path → Prop} {t : Path} (H : Beside o z P R)
    (ho : o.at? t = some o') (hz : z.at? t = some z') (hP : ∀ p, P p → ¬ p <+: t) :
    Beside o' z' (fun p => P (t ++ p)) fun r => R (t ++ r) := by
  have eo : ∀ q, o.at? (t ++ q) = o'.at? q := fun q => by rw [rel_at?_append, ho, Option.bind_some]
  have ez : ∀ q, z.at? (t ++ q) = z'.at? q := fun q => by rw [rel_at?_append, hz, Option.bind_some]
  have up : ∀ q, (∀ p, P (t ++ p) → ¬ p <+: q) → ∀ p, P p → ¬ p <+: t ++ q := by
    intro q hq p hp h
    obtain ⟨p', rfl, h'⟩ := under_prefix (hP p hp) h
    exact hq p' hp h'
  refine ⟨fun q h1 h2 => ?_, fun q h1 => ?_, fun q h1 h2 => ?_⟩
  · rw [← eo, ← ez]
    refine H.beside _ (fun p hp => ⟨up q (fun p' hp' => (h1 p' hp').1) p hp, ?_⟩) ?_
    · rintro ⟨u, rfl⟩
      rw [List.append_assoc] at hp
      exact (h1 _ hp).2 (List.prefix_append q u)
    · rintro r hr ⟨u, rfl⟩
      rw [List.append_assoc] at hr
      exact h2 _ hr (List.prefix_append q u)
  · rw [← eo, ← ez]
    exact H.top _ (up q h1)
  · have h := H.shape (t ++ q) (up q h1) h2
    rw [CallWrites.shapeAt_some, CallWrites.shapeAt_some, eo, ez] at h
    exact h

/-! ## The parts a place leads to -/

/-- A step of a changed place: a field, a payload field, or the elements at the
offsets `I` holds of. -/
inductive ZStep where
  | field (f : String)
  | payload (v f : String)
  | elems (I : Int → Prop)

/-- The step of a place whose subscripts stand for any offset [STATE-5]. -/
def _root_.Kernel.SStep.wide : SStep → ZStep
  | .field f => .field f
  | .payload v f => .payload v f
  | .index _ => .elems fun _ => True

/-- The word of a measure, with the offsets whose element a change of the word
may put in another slot. -/
abbrev ZWord := String × (Int → Prop)

/-- A measure's word whose change may move every element. -/
def wideWord (m : String) : ZWord := (m, fun _ => True)

/-- The part a step of a place leads to in a value: a field's, a payload
field's where the value holds its variant, and a subscript's in some slot,
which no other offset selects. -/
def StepPart (σ : StateSetting) (o : Owned) (ty : σ.Ty) : ZStep → Path → σ.Ty → Prop
  | .field f, t, el => (ObservationStep.field f).part σ o ty = some (t, el)
  | .payload v f, t, el => (ObservationStep.payload v f).part σ o ty = some (t, el)
  | .elems I, t, el => σ.wildElement ty = some el ∧ ∃ k, t = σ.slotsPath ty ++ [k] ∧ ∀ x, σ.slot ty o x = some k → I x

/-- What of the length bears on an offset is alike in two values: the word at `p`
admits it in both or in neither, or it is below both lengths. -/
def LenKept (σ : StateSetting) (ty : σ.Ty) (p : Path) (o z : Owned) (x : Int) : Prop :=
  lengthAdmits (o.at? p) x = lengthAdmits (z.at? p) x ∨
    ∃ n n', σ.measure ty "len" o = some n ∧ σ.measure ty "len" z = some n' ∧ x < n ∧ x < n'

/-- The parts of a value `o` a place leads to, `z` being the value after the
change: each at or below the value, a measure's word (or, for `true`, the slot
sequence beside it), and the whole slot sequence for a last subscript. The
word of the length bears on the lookup of an offset only by whether the offset
is below the length, so a change of it is one of the offsets that are not
(`LenKept`). -/
inductive Hit (σ : StateSetting) : Owned → Owned → σ.Ty → List ZStep → Option ZWord → Bool → Path → Prop where
  | here (o z : Owned) (ty : σ.Ty) (p : Path) : Hit σ o z ty [] none false p
  | word {o z : Owned} {ty : σ.Ty} {m : String} {I : Int → Prop} {p : Path} : σ.measurePath ty o m = some p →
      (∀ x, I x) → Hit σ o z ty [] (some (m, I)) false p
  | len {o z : Owned} {ty : σ.Ty} {I : Int → Prop} {p : Path} : σ.measurePath ty o "len" = some p →
      (∀ x, ¬ I x → LenKept σ ty p o z x) → Hit σ o z ty [] (some ("len", I)) false p
  | room {o z : Owned} {ty el : σ.Ty} {m : String} {I : Int → Prop} : σ.element ty = some el → (∀ x, I x) →
      Hit σ o z ty [] (some (m, I)) true (σ.slotsPath ty)
  | slots {o z : Owned} {ty el : σ.Ty} {I : Int → Prop} : σ.wildElement ty = some el → (∀ x, I x) →
      Hit σ o z ty [.elems I] none false (σ.slotsPath ty)
  | step {o z : Owned} {ty el : σ.Ty} {st : ZStep} {S : List ZStep} {w : Option ZWord} {r : Bool} {t p : Path} :
      StepPart σ o ty st t el →
      (∀ o' z', o.at? t = some o' → z.at? t = some z' → Hit σ o' z' el S w r p) →
      (p = [] → S = [] ∧ w = none ∧ r = false) → Hit σ o z ty (st :: S) w r (t ++ p)

/-- A type whose values hold their slots beside a descriptor. -/
def SlotsBeside (σ : StateSetting) (ty : σ.Ty) : Prop := (σ.element ty).isSome = true → σ.slotsPath ty ≠ []

theorem SlotsBeside.wild (laws : StateLaws σ) {ty : σ.Ty} (hs : SlotsBeside σ ty)
    (he : (σ.wildElement ty).isSome = true) : σ.slotsPath ty ≠ [] := by
  obtain ⟨el, found⟩ := Option.isSome_iff_exists.mp he
  rcases StateSetting.wild_cases found with elem | entry
  · exact hs (by rw [elem]; rfl)
  · rw [laws.entry_slots _ _ entry]
    exact List.cons_ne_nil _ _

/-- A map has no ordinary integer, field or payload step. An observation
that took such a step can meet only the ordinary wildcard case. -/
private theorem observed_element (laws : StateLaws σ) {ty el t : σ.Ty} {o : Owned}
    {os : ObservationStep} {p : Path} (part : os.part σ o ty = some (p, t))
    (he : σ.wildElement ty = some el) : σ.element ty = some el := by
  rcases StateSetting.wild_cases he with elem | entry
  · exact elem
  obtain ⟨no, fields, payloads⟩ := laws.entry_alone _ _ entry
  cases os with
  | field f => simp [ObservationStep.part, fields] at part
  | payload v f =>
    rw [ObservationStep.part, payloads] at part
    cases hv : σ.variants ty <;> simp only [hv] at part <;> cases part
  | index x =>
    rw [ObservationStep.part, no] at part
    cases part
  | _ => cases part

theorem stepPart_ne {o : Owned} {ty el : σ.Ty} {st : ZStep} {t : Path} (h : StepPart σ o ty st t el) : t ≠ [] := by
  cases st with
  | field f => exact Writes.part_ne_nil h
  | payload v f => exact Writes.part_ne_nil h
  | elems I =>
    obtain ⟨_, k, rfl, _⟩ := h
    simp

theorem hit_nil (laws : StateLaws σ) {o z : Owned} {ty : σ.Ty} {S : List ZStep} {w : Option ZWord} {r : Bool} {p : Path}
    (h : Hit σ o z ty S w r p) (hs : SlotsBeside σ ty) (hp : p = []) : S = [] ∧ w = none ∧ r = false := by
  cases h with
  | here => exact ⟨rfl, rfl, rfl⟩
  | word hm _ =>
    rw [hp] at hm
    exact absurd hm (laws.measure_inside _ _ _)
  | len hm _ =>
    rw [hp] at hm
    exact absurd hm (laws.measure_inside _ _ _)
  | room he _ => exact absurd hp (hs (by rw [he]; rfl))
  | slots he _ => exact absurd hp (hs.wild laws (by rw [he]; rfl))
  | step h1 _ _ => exact absurd (List.append_eq_nil_iff.1 hp).1 (stepPart_ne h1)

theorem apart_extend {p d : Path} (r : Path) (h : pathsApart p d = true) : pathsApart (p ++ r) d = true := by
  obtain ⟨h1, h2⟩ := Writes.pathsApart_iff.1 h
  refine Writes.pathsApart_iff.2 ⟨fun h => h1 ((List.prefix_append p r).trans h), fun h => ?_⟩
  rcases List.prefix_or_prefix_of_prefix h (List.prefix_append p r) with h' | h'
  · exact h2 h'
  · exact h1 h'

/-- A changed part lies apart from the words that find a slot or a measure,
unless it is the whole value or a word the lookup may read. -/
theorem hit_apart (laws : StateLaws σ) {o z : Owned} {ty : σ.Ty} {S : List ZStep} {w : Option ZWord} {r : Bool}
    {p d : Path} {k : Option String} {x : Int} (h : Hit σ o z ty S w r p) (hn : ¬ (S = [] ∧ w = none))
    (hr : ∀ m, S = [] → w = some m → σ.lookupReads ty k m.1 = false) (hd : d ∈ layoutPaths σ ty o (.lookup x k)) :
    pathsApart p d = true := by
  cases h with
  | here => exact absurd ⟨rfl, rfl⟩ hn
  | word hm _ => exact laws.lookup_reads _ _ _ _ _ _ (hr _ rfl rfl) hm d hd
  | len hm _ => exact laws.lookup_reads _ _ _ _ _ _ (hr _ rfl rfl) hm d hd
  | room he _ => exact laws.slots_beside _ _ _ _ _ he d hd
  | slots he _ => exact laws.wild_slots_beside _ _ _ _ _ he d hd
  | @step _ _ _ el st _ _ _ t p h1 _ _ =>
    cases st with
    | field f => exact apart_extend p ((Writes.step_apart laws h1).2.1 _ d hd)
    | payload v f => exact apart_extend p ((Writes.step_apart laws h1).2.1 _ d hd)
    | elems I =>
      obtain ⟨he, k', rfl, _⟩ := h1
      exact apart_extend p (apart_extend [k'] (laws.wild_slots_beside _ _ _ _ _ he d hd))

/-! ## The paths a place touches -/

/-- The type a step of a place leads to. -/
def stepTy (σ : StateSetting) (ty : σ.Ty) : ZStep → Option σ.Ty
  | .field f => (σ.field ty f).map (·.2)
  | .payload v f => (σ.payloadField ty v f).map (·.2)
  | .elems _ => σ.element ty

/-- Whether a step of a path may select what a step of a place does. -/
def StepMatches (L : Labels) : ZStep → PathVal → Prop
  | .field f, s => partStep L s = some (.field f)
  | .payload v f, s => partStep L s = some (.payload v f)
  | .elems I, s => ∃ x, s = .sub x ∧ I x

/-- Whether what a step of a path finds may read the word of the measure `m`. -/
def readsWord (σ : StateSetting) (L : Labels) (ty : σ.Ty) (m : String) : PathVal → Bool
  | .sub _ => σ.lookupReads ty none m
  | .sel n =>
    match L[n]? with
    | some (.measure m') => σ.lookupReads ty (some m') m
    | some (.measured m') => σ.lookupReads ty (some m') m
    | _ => false

/-- Whether a path leads to or below a place, or reads the word a place is. -/
def Touches (σ : StateSetting) (L : Labels) : σ.Ty → List ZStep → Option ZWord → List PathVal → Prop
  | _, [], none, _ => True
  | _, [], some _, [] => False
  | ty, [], some m, s :: _ => readsWord σ L ty m.1 s = true ∧ ∀ x, s = .sub x → m.2 x
  | _, _ :: _, _, [] => False
  | ty, st :: S, w, s :: q => StepMatches L st s ∧ ∃ el, stepTy σ ty st = some el ∧ Touches σ L el S w q

theorem touches_here (ty : σ.Ty) (q : List PathVal) : Touches σ L ty [] none q := by
  cases q <;> simp [Touches]

theorem partStep_index {s : PathVal} {x : Int} (h : partStep L s = some (.index x)) : s = .sub x := by
  cases s with
  | sub z =>
    simp only [partStep, Option.some.injEq, ObservationStep.index.injEq] at h
    rw [h]
  | sel n =>
    simp only [partStep] at h
    split at h <;> simp at h

theorem stepTy_part (laws : StateLaws σ) {os : ObservationStep} {q : Path} {u : σ.Ty} {o : Owned} {ty el : σ.Ty} {st : ZStep} {t : Path} (h : StepPart σ o ty st t el)
    (part : os.part σ o ty = some (q, u)) :
    stepTy σ ty st = some el := by
  cases st with
  | field f =>
    obtain ⟨e, h1, h2⟩ := Option.map_eq_some_iff.1 (show (σ.field ty f).map _ = _ from h)
    cases h2
    simp only [stepTy, h1, Option.map_some]
  | payload v f =>
    simp only [StepPart, ObservationStep.part] at h
    split at h
    · next vs i el' h1 h2 =>
      split at h
      · cases h
        simp only [stepTy, h2, Option.map_some]
      · cases h
    · cases h
  | elems I => exact observed_element laws part h.1

/-- Where a subscript touches no place, a changed part lies apart from the words
its slot is found by, or is the length, which bears on the offset as before. -/
theorem hit_sub (laws : StateLaws σ) {o z : Owned} {ty : σ.Ty} {S : List ZStep} {w : Option ZWord} {r : Bool} {p : Path}
    {x : Int} {q : List PathVal} (h : Hit σ o z ty S w r p) (hn : ¬ Touches σ L ty S w (.sub x :: q)) :
    (∀ d ∈ layoutPaths σ ty o (.lookup x none), pathsApart p d = true) ∨
      (σ.measurePath ty o "len" = some p ∧ LenKept σ ty p o z x) := by
  have reads : ∀ {m : String} {I : Int → Prop}, ¬ Touches σ L ty [] (some (m, I)) (.sub x :: q) → I x →
      σ.lookupReads ty none m = false := by
    intro m I h1 h2
    refine Bool.eq_false_iff.2 fun h3 => h1 ⟨h3, fun y hy => ?_⟩
    cases hy
    exact h2
  cases h with
  | here => exact absurd (touches_here ty _) hn
  | word hm hI => exact Or.inl (laws.lookup_reads _ _ _ _ _ _ (reads hn (hI x)) hm)
  | @len _ _ _ I _ hm hI =>
    by_cases hx : I x
    · exact Or.inl (laws.lookup_reads _ _ _ _ _ _ (reads hn hx) hm)
    · exact Or.inr ⟨hm, hI x hx⟩
  | room he _ => exact Or.inl (laws.slots_beside _ _ _ _ _ he)
  | slots he _ => exact Or.inl (laws.wild_slots_beside _ _ _ _ _ he)
  | step h1 h2 h3 =>
    exact Or.inl fun d hd => hit_apart laws (.step h1 h2 h3) (fun h => by cases h.1) (fun _ h => by cases h) hd

/-- A part a read takes a step into is not at or below a changed part of a
place the read does not touch, and the changed parts below it are those the
rest of such a place leads to in it. -/
theorem hit_step (laws : StateLaws σ) {o z : Owned} {ty el : σ.Ty} {S : List ZStep} {w : Option ZWord} {r : Bool}
    {p t : Path} {s : PathVal} {q : List PathVal} {os : ObservationStep} (h : Hit σ o z ty S w r p)
    (hs : partStep L s = some os) (ht : os.part σ o ty = some (t, el)) (hn : ¬ Touches σ L ty S w (s :: q)) :
    (r = false → ¬ p <+: t) ∧ ∀ o' z' p', o.at? t = some o' → z.at? t = some z' → p = t ++ p' →
      ∃ S' w', Hit σ o' z' el S' w' r p' ∧ ¬ Touches σ L el S' w' q := by
  have apart : ∀ {p : Path}, pathsApart t p = true → (r = false → ¬ p <+: t) ∧ ∀ o' z' p', o.at? t = some o' →
      z.at? t = some z' → p = t ++ p' → ∃ S' w', Hit σ o' z' el S' w' r p' ∧ ¬ Touches σ L el S' w' q := by
    intro p ha
    obtain ⟨h1, h2⟩ := Writes.pathsApart_iff.1 ha
    exact ⟨fun _ => h2, fun o' z' p' _ _ he => absurd (he ▸ List.prefix_append t p') h1⟩
  have slot : ∀ x, os = .index x → ∃ k, t = σ.slotsPath ty ++ [k] ∧ σ.element ty = some el ∧ σ.slot ty o x = some k := by
    rintro x rfl
    simp only [ObservationStep.part] at ht
    split at ht
    · next el' k h1 h2 =>
      cases ht
      exact ⟨k, rfl, h1, h2⟩
    · cases ht
  have word : ∀ {m : String} {p : Path}, σ.measurePath ty o m = some p → pathsApart t p = true := by
    intro m p hm
    refine (Writes.step_apart laws ht).2.1 (.measure m) p ?_
    unfold layoutPaths
    exact List.mem_append_left _ (by simp only [hm, Option.toList_some, List.mem_singleton])
  cases h with
  | here => exact absurd (touches_here ty _) hn
  | word hm _ => exact apart (word hm)
  | len hm _ => exact apart (word hm)
  | room he _ =>
    obtain ⟨x, hx⟩ := (Writes.step_apart laws ht).2.2 (by rw [he]; rfl)
    obtain ⟨k, rfl, _⟩ := slot x hx
    refine ⟨fun h => (by cases h), fun o' z' p' _ _ he => ?_⟩
    have hl := congrArg List.length he
    simp only [List.length_append, List.length_cons, List.length_nil] at hl
    omega
  | @slots _ _ _ _ I wild hI =>
    have he := observed_element laws ht wild
    obtain ⟨x, hx⟩ := (Writes.step_apart laws ht).2.2 (by rw [he]; rfl)
    rw [hx] at hs
    exact absurd (show StepMatches L (.elems I) s ∧ _ from ⟨⟨x, partStep_index hs, hI x⟩, _, he, touches_here _ _⟩) hn
  | @step _ _ _ el1 st S _ _ t1 p h1 h2 h3 =>
    have hty := stepTy_part laws h1 ht
    -- the step of the place is the read's
    have same : StepMatches L st s → t1 = t → el1 = el → (r = false → ¬ t1 ++ p <+: t) ∧ ∀ o' z' p', o.at? t = some o' →
        z.at? t = some z' → t1 ++ p = t ++ p' → ∃ S' w', Hit σ o' z' el S' w' r p' ∧ ¬ Touches σ L el S' w' q := by
      rintro hm rfl rfl
      have hnt : ¬ Touches σ L el1 S w q := fun h => hn ⟨hm, el1, hty, h⟩
      refine ⟨fun _ hpre => ?_, fun o' z' p' ho hz he => ?_⟩
      · obtain ⟨u, hu⟩ := hpre
        have hl := congrArg List.length hu
        simp only [List.length_append] at hl
        obtain ⟨rfl, rfl, _⟩ := h3 (List.eq_nil_of_length_eq_zero (by omega))
        exact hnt (touches_here _ _)
      · have hp : p = p' := List.append_cancel_left he
        rw [← hp]
        exact ⟨S, w, h2 o' z' ho hz, hnt⟩
    have fixed : ∀ os', os'.part σ o ty = some (t1, el1) → (os = os' → StepMatches L st s) →
        (r = false → ¬ t1 ++ p <+: t) ∧ ∀ o' z' p', o.at? t = some o' → z.at? t = some z' →
          t1 ++ p = t ++ p' → ∃ S' w', Hit σ o' z' el S' w' r p' ∧ ¬ Touches σ L el S' w' q := by
      intro os' h4 h5
      rcases (Writes.step_apart laws ht).1 os' t1 el1 h4 with ⟨rfl, rfl⟩ | hap
      · exact same (h5 (laws.parts_distinct ty o _ _ _ _ _ ht h4)) rfl rfl
      · obtain ⟨h6, h7⟩ := Writes.pathsApart_iff.1 hap
        obtain ⟨h8, h9⟩ := Writes.pathsApart_iff.1
          (apart_extend p (Writes.pathsApart_iff.2 ⟨h7, h6⟩))
        exact apart (Writes.pathsApart_iff.2 ⟨h9, h8⟩)
    cases st with
    | field f => exact fixed (.field f) h1 fun he => by rw [he] at hs; exact hs
    | payload v f => exact fixed (.payload v f) h1 fun he => by rw [he] at hs; exact hs
    | elems I =>
      obtain ⟨wild, k1, rfl, hI⟩ := h1
      have he := observed_element laws ht wild
      obtain ⟨x, hz⟩ := (Writes.step_apart laws ht).2.2 (by rw [he]; rfl)
      obtain ⟨k, rfl, he', hx⟩ := slot x hz
      rw [hz] at hs
      have hel : el1 = el := by
        rw [he] at he'
        exact Option.some.inj he'
      by_cases hk : k1 = k
      · exact same ⟨x, partStep_index hs, hI x (by rw [hk]; exact hx)⟩ (by rw [hk]) hel
      · have h6 := apart_extend p (Writes.slotPath_apart ty hk)
        obtain ⟨h7, h8⟩ := Writes.pathsApart_iff.1 h6
        exact apart (Writes.pathsApart_iff.2 ⟨h8, h7⟩)

/-- Two contents that agree beside the parts some places lead to hold the same
integer along a path that touches none of the places. -/
theorem leaf_beside (laws : StateLaws σ) : ∀ (q : List PathVal) (o z : Owned) (ty : σ.Ty) (P R : Path → Prop),
    Beside o z P R → SlotsBeside σ ty →
    (∀ p, P p → ∃ S w, Hit σ o z ty S w false p ∧ ¬ Touches σ L ty S w q) →
    (∀ r, R r → ∃ S w, Hit σ o z ty S w true r ∧ ¬ Touches σ L ty S w q) →
    leaf σ L q z ty = leaf σ L q o ty
  | q, o, z, ty, P, R, H, hs, hP, hR => by
    have hroot : ∀ p, P p → ¬ p <+: [] := by
      intro p hp h
      obtain ⟨S, w, h1, h2⟩ := hP p hp
      obtain ⟨rfl, rfl, _⟩ := hit_nil laws h1 hs (List.prefix_nil.1 h)
      exact h2 (touches_here _ _)
    have htop : topOf z = topOf o := by
      have h := H.top [] hroot
      rw [Writes.at_nil, Writes.at_nil] at h
      exact Option.some.inj h
    have htag : z.tag? = o.tag? := by rw [← topOf_tag z, ← topOf_tag o, htop]
    cases q with
    | nil =>
      show intLeaf z = intLeaf o
      rw [← topOf_int z, ← topOf_int o, htop]
    | cons s q =>
      have hcount : o.partCount = z.partCount := by
        have h := H.shape [] hroot fun hr => by
          obtain ⟨S, w, h1, _⟩ := hR [] hr
          cases (hit_nil laws h1 hs rfl).2.2
        rw [CallWrites.shapeAt_nil, CallWrites.shapeAt_nil] at h
        exact (CallWrites.shape_parts (Option.some.inj h)).2.symm
      -- a word apart from each changed part holds what it did
      have hword : ∀ d, (∀ {S : List ZStep} {w : Option ZWord} {r : Bool} {p : Path}, Hit σ o z ty S w r p →
          ¬ Touches σ L ty S w (s :: q) → pathsApart p d = true) → o.at? d = z.at? d := by
        intro d key
        refine (H.beside d ?_ ?_).symm
        · intro p hp
          obtain ⟨S, w, h1, h2⟩ := hP p hp
          exact Writes.pathsApart_iff.1 (key h1 h2)
        · intro r hr
          obtain ⟨S, w, h1, h2⟩ := hR r hr
          exact (Writes.pathsApart_iff.1 (key h1 h2)).2
      -- a measure that reads no changed word is what it was
      have hlay : ∀ (k : Option String) (n : Nat), s = .sel n →
          (∀ m, readsWord σ L ty m s = σ.lookupReads ty k m) → SameLayout σ ty o z (.lookup 0 k) := by
        intro k n hsel hk
        refine laws.layout_stable ty o z _ htag.symm hcount fun d hd => hword d fun h1 h2 => ?_
        refine hit_apart laws h1 ?_ ?_ hd
        · rintro ⟨rfl, rfl⟩
          exact h2 (touches_here _ _)
        · rintro m rfl rfl
          rw [← hk m.1]
          refine Bool.eq_false_iff.2 fun h3 => h2 ⟨h3, fun x hx => ?_⟩
          rw [hsel] at hx
          cases hx
      -- an offset that no change touches selects the slot it did
      have hslot : ∀ x, s = .sub x → σ.slot ty z x = σ.slot ty o x := by
        rintro x rfl
        -- the words the slot is found from beside the length
        have hsup : ∀ d ∈ σ.layoutSupport ty o (.slot x), o.at? d = z.at? d := fun d hd => hword d fun h1 h2 => by
          rcases hit_sub laws h1 h2 with h3 | ⟨h3, _⟩
          · exact h3 d (show d ∈ (σ.measurePath ty o "len").toList ++ σ.layoutSupport ty o (.slot x) from
              List.mem_append_right _ hd)
          · exact laws.support_beside_len ty o x _ h3 d hd
        by_cases below : ∃ n n', σ.measure ty "len" o = some n ∧ σ.measure ty "len" z = some n' ∧ x < n ∧ x < n'
        · obtain ⟨n, n', h1, h2, h3, h4⟩ := below
          exact (laws.slot_within_both ty o z x n n' htag.symm hcount hsup h1 h2 h3 h4).symm
        have h1 : SameLayout σ ty o z (.slot x) := by
          refine laws.slot_admitted ty o z x htag.symm hcount (fun p hp => ?_) fun d hd hne => ?_
          · by_cases hex : lengthAdmits (o.at? p) x = lengthAdmits (z.at? p) x
            · exact hex
            · have hd : p ∈ layoutPaths σ ty o (.slot x) := by
                show p ∈ (σ.measurePath ty o "len").toList ++ _
                exact List.mem_append_left _ (by rw [hp]; exact List.mem_singleton.2 rfl)
              refine congrArg (lengthAdmits · x) (hword p fun h1 h2 => ?_)
              rcases hit_sub laws h1 h2 with h3 | ⟨h3, h4⟩
              · exact h3 p hd
              · rw [hp] at h3
                cases h3
                exact absurd (h4.resolve_right below) hex
          · have hd' : d ∈ (σ.measurePath ty o "len").toList ++ σ.layoutSupport ty o (.slot x) := hd
            rcases List.mem_append.1 hd' with h4 | h4
            · exact absurd (Option.mem_toList.1 h4) hne
            · exact hsup d h4
        exact h1.2.symm
      cases hst : partStep L s with
      | none =>
        have hend : endLeaf σ L z ty s = endLeaf σ L o ty s := by
          cases s with
          | sub x => rfl
          | sel n =>
            have hm : ∀ m, (∀ m', readsWord σ L ty m' (.sel n) = σ.lookupReads ty (some m) m') →
                σ.measure ty m z = σ.measure ty m o := fun m h => by
              have h1 : SameLayout σ ty o z (.measure m) := hlay (some m) n rfl h
              exact h1.2.2.symm
            simp only [endLeaf]
            split
            · next m h => rw [hm m fun m' => by simp only [readsWord, h]]
            · rw [htag]
            · rw [← topOf_range z, ← topOf_range o, htop]
            · rw [← topOf_floatAt z, ← topOf_floatAt o, htop]
            · next m h => rw [hm m fun m' => by simp only [readsWord, h]]
            · rfl
        simp only [leaf, hst, hend]
      | some os =>
        have hpart : os.part σ z ty = os.part σ o ty := by
          cases os with
          | field f => rfl
          | payload v f => simp only [ObservationStep.part, htag]
          | index x =>
            simp only [ObservationStep.part, hslot x (partStep_index hst)]
          | _ => rfl
        simp only [leaf, hst, hpart]
        cases ht : os.part σ o ty with
        | none => rfl
        | some e =>
          obtain ⟨t, el⟩ := e
          dsimp only
          have hP' : ∀ p, P p → ¬ p <+: t := fun p hp => by
            obtain ⟨S, w, h1, h2⟩ := hP p hp
            exact (hit_step laws h1 hst ht h2).1 rfl
          have h := H.top t hP'
          cases ho : o.at? t with
          | none =>
            cases hz : z.at? t with
            | none => rfl
            | some _ =>
              rw [ho, hz] at h
              cases h
          | some o' =>
            cases hz : z.at? t with
            | none =>
              rw [ho, hz] at h
              cases h
            | some z' =>
              dsimp only
              refine leaf_beside laws q o' z' el _ _ (H.below ho hz hP') ?_ ?_ ?_
              · refine laws.part_slots ty el ?_
                cases os with
                | field f =>
                  obtain ⟨e, h1, h2⟩ := Option.map_eq_some_iff.1 (show (σ.field ty f).map _ = _ from ht)
                  cases h2
                  exact .inl ⟨f, e.1, h1⟩
                | payload v f =>
                  simp only [ObservationStep.part] at ht
                  split at ht
                  · next vs i el' h1 h2 =>
                    split at ht
                    · cases ht
                      exact .inr (.inl ⟨v, f, i, h2⟩)
                    · cases ht
                  · cases ht
                | index x =>
                  simp only [ObservationStep.part] at ht
                  split at ht
                  · next el' k h1 _ =>
                    cases ht
                    exact .inr (.inr h1)
                  · cases ht
                | _ => cases ht
              · intro p hp
                obtain ⟨S, w, h1, h2⟩ := hP _ hp
                exact (hit_step laws h1 hst ht h2).2 o' z' p ho hz rfl
              · intro r hr
                obtain ⟨S, w, h1, h2⟩ := hR _ hr
                exact (hit_step laws h1 hst ht h2).2 o' z' r ho hz rfl
  termination_by q => q.length

/-! ## The parts a loop header's version takes -/

theorem steps_slots (laws : StateLaws σ) {pj : Bool} {ty t : σ.Ty} {S : SPath} {q : Path}
    (h : StepsTo σ pj ty S q t) : SlotsBeside σ ty → SlotsBeside σ t := by
  induction h with
  | here => exact id
  | field hf _ ih => exact fun _ => ih (laws.part_slots _ _ (.inl ⟨_, _, hf⟩))
  | payload hf _ ih => exact fun _ => ih (laws.part_slots _ _ (.inr (.inl ⟨_, _, _, hf⟩)))
  | index k he _ ih => exact fun _ => ih fun h => laws.wild_part_slots _ _ (.inr (.inr he)) (StateSetting.wild_some h)

theorem steps_nil {pj : Bool} {ty t : σ.Ty} {S : SPath} {q : Path} (h : StepsTo σ pj ty S q t) (hq : q = []) :
    S = [] := by
  have h1 := HeaderPlaces.stepsTo_isEmpty h
  rw [hq] at h1
  exact List.isEmpty_iff.1 h1.symm

/-- A place whose path starts with one that leads to a part leads to what the
rest does from the part. -/
theorem wild_hit {extra : List Nat} {S2 : List ZStep} {w : Option ZWord} {r : Bool} {p : Path}
    (hf : p = [] → S2 = [] ∧ w = none ∧ r = false) : ∀ (S : SPath) (o z : Owned) (ty : σ.Ty) (x : Path × σ.Ty),
    x ∈ wildParts σ false (some o) ty S extra →
    (∀ o' z', o.at? x.1 = some o' → z.at? x.1 = some z' → Hit σ o' z' x.2 S2 w r p) →
    Hit σ o z ty (S.map SStep.wide ++ S2) w r (x.1 ++ p)
  | [], o, z, ty, x, hx, h => by
    rw [wildParts, List.mem_singleton] at hx
    subst hx
    exact h o z (Writes.at_nil o) (Writes.at_nil z)
  | s :: rest, o, z, ty, x, hx, h => by
    -- one step into the part `t`, and `y` from there
    have go : ∀ (t : Path) (el : σ.Ty) (y : Path × σ.Ty), StepPart σ o ty s.wide t el →
        y ∈ wildParts σ false (o.at? t) el rest extra → x = (t ++ y.1, y.2) →
        Hit σ o z ty ((s :: rest).map SStep.wide ++ S2) w r (x.1 ++ p) := by
      rintro t el y h1 hy rfl
      show Hit σ o z ty (s.wide :: (rest.map SStep.wide ++ S2)) w r (t ++ y.1 ++ p)
      rw [List.append_assoc]
      refine .step h1 (fun o' z' ho hz => ?_) fun he => ?_
      · rw [ho] at hy
        refine wild_hit hf rest o' z' el y hy fun o'' z'' ho' hz' => h o'' z'' ?_ ?_
        · rw [rel_at?_append, ho]
          exact ho'
        · rw [rel_at?_append, hz]
          exact hz'
      · obtain ⟨h2, h3⟩ := List.append_eq_nil_iff.1 he
        obtain ⟨h4, h5⟩ := hf h3
        have h6 := steps_nil (HeaderPlaces.wildParts_steps rest false _ el y hy) h2
        exact ⟨by rw [h6, h4]; rfl, h5⟩
    cases s with
    | field f =>
      rw [wildParts] at hx
      cases hf' : σ.field ty f with
      | none =>
        rw [hf'] at hx
        cases hx
      | some e =>
        obtain ⟨i, el⟩ := e
        rw [hf'] at hx
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
        exact go [i] el y (by simp only [SStep.wide, StepPart, ObservationStep.part, hf', Option.map_some]) hy rfl
    | payload vn f =>
      obtain ⟨vs, i, el, hv, hf', hc, y, hy, rfl⟩ := HeaderPlaces.payload_mem hx
      refine go [i] el y ?_ hy rfl
      have hc' : (o.tag?.isSome && indexIn vn vs == o.tag?) = true := hc
      simp only [SStep.wide, StepPart, ObservationStep.part, hv, hf', hc', ↓reduceIte]
    | index i =>
      rw [wildParts] at hx
      cases he : σ.wildElement ty with
      | none =>
        rw [he] at hx
        cases hx
      | some el =>
        rw [he] at hx
        cases hs : (some o).bind (·.at? (slotsBelow σ false ty)) with
        | none =>
          rw [hs] at hx
          cases hx
        | some slots =>
          rw [hs] at hx
          obtain ⟨k, _, hk⟩ := List.mem_flatMap.1 hx
          obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hk
          have hs' : o.at? (σ.slotsPath ty) = some slots := hs
          refine go (σ.slotsPath ty ++ [k]) el y ⟨he, k, rfl, fun _ _ => trivial⟩ ?_ ?_
          · rw [rel_at?_append, hs']
            exact hy
          · show (σ.slotsPath ty ++ k :: y.1, y.2) = _
            rw [List.append_assoc]
            rfl

theorem parts_hit {extra : List Nat} (laws : StateLaws σ) {o : Owned} (z : Owned) {ty : σ.Ty} {c : ChangedPlace} {p : Path}
    (hs : SlotsBeside σ ty) (h : p ∈ c.partsFrom σ false o ty extra) :
    Hit σ o z ty (c.path.map SStep.wide) (c.word.map wideWord) false p := by
  cases hw : c.word with
  | some m =>
    rw [HeaderPlaces.partsFrom_word (projected := false) hw rfl] at h
    obtain ⟨x, hx, hp⟩ := List.mem_flatMap.1 h
    obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 (Option.mem_toList.1 hp)
    obtain ⟨u, hu, hm⟩ := Option.bind_eq_some_iff.1 hq
    have h1 := wild_hit (S2 := []) (w := some (wideWord m)) (r := false) (p := q)
      (fun e => by rw [e] at hm; exact absurd hm (laws.measure_inside _ _ _)) c.path o z ty x hx fun o' _ ho _ => by
        rw [hu] at ho
        cases ho
        exact .word hm fun _ => trivial
    rwa [List.append_nil] at h1
  | none =>
    by_cases hl : ∃ x, c.path.getLast? = some (.index x)
    · obtain ⟨x, hl⟩ := hl
      rw [HeaderPlaces.partsFrom_slots hw hl] at h
      obtain ⟨y, hy, hp⟩ := List.mem_filterMap.1 h
      obtain ⟨el, he, hp⟩ := Option.map_eq_some_iff.1 hp
      have hp' : y.1 ++ σ.slotsPath y.2 = p := hp
      have hne := (steps_slots laws (HeaderPlaces.wildParts_steps _ _ _ _ y hy) hs).wild laws (by rw [he]; rfl)
      have h1 := wild_hit (S2 := [(SStep.index x).wide]) (w := none) (r := false) (p := σ.slotsPath y.2)
        (fun e => absurd e hne) c.path.dropLast o z ty y hy fun _ _ _ _ => .slots he fun _ => trivial
      obtain ⟨ys, hys⟩ := List.getLast?_eq_some_iff.1 hl
      rw [hp', hys, List.dropLast_concat] at h1
      rw [hys, List.map_append]
      exact h1
    · have hl : ∀ x, c.path.getLast? ≠ some (.index x) := fun x hx => hl ⟨x, hx⟩
      rw [HeaderPlaces.partsFrom_path hw hl] at h
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 h
      have h1 := wild_hit (S2 := []) (w := none) (r := false) (p := []) (fun _ => ⟨rfl, rfl, rfl⟩) c.path o z ty y hy
        fun _ _ _ _ => .here _ _ _ _
      rwa [List.append_nil, List.append_nil] at h1

theorem rooms_hit {extra : List Nat} (laws : StateLaws σ) {o : Owned} (z : Owned) {ty : σ.Ty} {c : ChangedPlace} {p : Path}
    (hs : SlotsBeside σ ty) (h : p ∈ c.roomsFrom σ false o ty extra) :
    Hit σ o z ty (c.path.map SStep.wide) (c.word.map wideWord) true p := by
  unfold ChangedPlace.roomsFrom at h
  cases hw : c.word with
  | none =>
    rw [hw] at h
    cases h
  | some m =>
    rw [hw] at h
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨x, hx, hp⟩ := List.mem_filterMap.1 h
    by_cases hel : (σ.element x.2).isSome = true
    · rw [ite_eq_left hel] at hp
      obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 hp
      obtain ⟨el, he⟩ := Option.isSome_iff_exists.1 hel
      have hne := steps_slots laws (HeaderPlaces.wildParts_steps _ _ _ _ x hx) hs hel
      have h1 := wild_hit (S2 := []) (w := some (wideWord m)) (r := true) (p := σ.slotsPath x.2)
        (fun e => absurd e hne) c.path o z ty x hx fun _ _ _ _ => .room he fun _ => trivial
      rwa [List.append_nil] at h1
    · rw [ite_eq_right hel] at hp
      cases hp

/-- Each value at or below another is one some path leads to. -/
theorem tail_hit {extra : List Nat} (laws : StateLaws σ) : ∀ (n : Nat) (o : Owned) (ty : σ.Ty) (y : Path × Owned × σ.Ty),
    y ∈ tailValues σ n false o ty extra → SlotsBeside σ ty →
    ∃ T : SPath, (y.1 = [] → T = []) ∧ SlotsBeside σ y.2.2 ∧
      ∀ (S : List ZStep) (w : Option ZWord) (r : Bool) (p : Path), (∀ z', Hit σ y.2.1 z' y.2.2 S w r p) →
        ∀ z, Hit σ o z ty (T.map SStep.wide ++ S) w r (y.1 ++ p)
  | 0, o, ty, y, h, hs => by
    rw [tailValues, List.mem_singleton] at h
    subst h
    exact ⟨[], fun _ => rfl, hs, fun _ _ _ _ h => h⟩
  | n + 1, o, ty, y, h, hs => by
    rw [tailValues] at h
    rcases List.mem_cons.1 h with h | h
    · subst h
      exact ⟨[], fun _ => rfl, hs, fun _ _ _ _ h => h⟩
    · obtain ⟨s, _, h⟩ := List.mem_flatMap.1 h
      obtain ⟨x, hx, u, hu, y', hy', rfl⟩ := HeaderPlaces.mem_underParts.1 h
      have hst := HeaderPlaces.wildParts_steps _ _ _ _ x hx
      obtain ⟨T, h1, h2, h3⟩ := tail_hit laws n u x.2 y' hy' (steps_slots laws hst hs)
      refine ⟨[s] ++ T, fun he => ?_, h2, fun S w r p hh z => ?_⟩
      · cases steps_nil hst (List.append_eq_nil_iff.1 he).1
      · show Hit σ o z ty (([s] ++ T).map SStep.wide ++ S) w r (x.1 ++ y'.1 ++ p)
        rw [List.map_append, List.append_assoc, List.append_assoc]
        refine wild_hit (fun he => ?_) [s] o z ty x hx fun o' z' ho _ => ?_
        · obtain ⟨h4, h5⟩ := List.append_eq_nil_iff.1 he
          obtain ⟨h6, h7⟩ := hit_nil laws (hh y'.2.1) h2 h5
          rw [h1 h4, h6]
          exact ⟨rfl, h7⟩
        · rw [hu] at ho
          cases ho
          exact h3 S w r p hh z'

/-- The path of a place from the root, `T` the unknown tail's. -/
def placePath (c : ChangedPlace) (T : SPath) : SPath :=
  match c.above with
  | none => c.path
  | some R => R ++ (T ++ c.path)

theorem each_hit {extra : List Nat} (laws : StateLaws σ) {o : Owned} {ty : σ.Ty} {c : ChangedPlace} {r : Bool} {p : Path}
    {f : Bool → Owned → σ.Ty → List Path}
    (hf : ∀ o z ty p, SlotsBeside σ ty → p ∈ f false o ty →
      Hit σ o z ty (c.path.map SStep.wide) (c.word.map wideWord) r p)
    (hs : SlotsBeside σ ty) (h : p ∈ c.fromEach σ f false o ty extra) (z : Owned) :
    ∃ T, Hit σ o z ty ((placePath c T).map SStep.wide) (c.word.map wideWord) r p := by
  unfold ChangedPlace.fromEach at h
  unfold placePath
  cases ha : c.above with
  | none =>
    rw [ha] at h
    exact ⟨[], hf o z ty p hs h⟩
  | some R =>
    rw [ha] at h
    obtain ⟨y, hy, h⟩ := List.mem_flatMap.1 h
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 h
    unfold valuesBelow at hy
    obtain ⟨x, hx, u, hu, y', hy', rfl⟩ := HeaderPlaces.mem_underParts.1 hy
    have hst := HeaderPlaces.wildParts_steps _ _ _ _ x hx
    obtain ⟨T, h1, h2, h3⟩ := tail_hit laws _ u x.2 y' hy' (steps_slots laws hst hs)
    have hh := fun z' => hf y'.2.1 z' y'.2.2 q h2 hq
    refine ⟨T, ?_⟩
    show Hit σ o z ty ((R ++ (T ++ c.path)).map SStep.wide) (c.word.map wideWord) r (x.1 ++ y'.1 ++ q)
    rw [List.append_assoc, List.map_append, List.map_append]
    refine wild_hit (fun he => ?_) R o z ty x hx fun o' z' ho _ => ?_
    · obtain ⟨h4, h5⟩ := List.append_eq_nil_iff.1 he
      obtain ⟨h6, h7⟩ := hit_nil laws (hh o) h2 h5
      rw [h1 h4, h6]
      exact ⟨rfl, h7⟩
    · rw [hu] at ho
      cases ho
      exact h3 _ _ _ _ hh z'

/-! ## A write at one captured path

The old content need not enumerate a newly written key. Follow the tags
of this path directly. As in wild_hit, a suffix matters only when the
child exists on both sides of the write. -/

open StateProof.HeaderPlaces in
theorem tagged_hit {S : List ZStep} {w : Option ZWord} {p : Path}
    (last : p = [] → S = [] ∧ w = none) :
    ∀ (P : SPath) (o z : Owned) (ty t : σ.Ty) (q : Path),
    TagSteps σ false ty P (tagsTo (some o) q) t →
    (∀ u v, o.at? q = some u → z.at? q = some v → Hit σ u v t S w false p) →
    Hit σ o z ty (P.map SStep.wide ++ S) w false (q ++ p) := by
  intro P
  induction P with
  | nil =>
    intro o z ty t q steps finish
    have empty := steps.empty
    rw [tags_isEmpty] at empty
    obtain rfl := List.isEmpty_iff.mp empty
    cases steps
    exact finish o z (Writes.at_nil o) (Writes.at_nil z)
  | cons st rest ih =>
    intro o z ty t q steps finish
    have go : ∀ (a b : Tagged) (el : σ.Ty), tagsTo (some o) q = a ++ b →
        StepPart σ o ty st.wide (a.map Prod.snd) el → TagSteps σ false el rest b t →
        Hit σ o z ty ((st :: rest).map SStep.wide ++ S) w false (q ++ p) := by
      intro a b el eq part tail
      obtain ⟨x, y, rfl, rfl, rfl⟩ := tags_split eq
      rw [tagsTo_numbers] at part
      rw [List.append_assoc]
      refine .step part (fun u v hu hv => ?_) fun e => ?_
      · change TagSteps σ false el rest (tagsTo (o.at? x) y) t at tail
        rw [hu] at tail
        apply ih u v el t y tail
        intro u' v' hu' hv'
        apply finish u' v'
        · rw [rel_at?_append, hu]
          exact hu'
        · rw [rel_at?_append, hv]
          exact hv'
      · obtain ⟨ey, ep⟩ := List.append_eq_nil_iff.mp e
        have empty := tail.empty
        rw [tags_isEmpty, ey] at empty
        obtain rfl := List.isEmpty_iff.mp empty.symm
        exact ⟨(last ep).1, (last ep).2, rfl⟩
    generalize eq : tagsTo (some o) q = a at steps
    cases steps with
    | @field _ _ el _ _ g i _ _ hf tail =>
      exact go [(g, i)] _ el eq (by simp [SStep.wide, StepPart, ObservationStep.part, hf]) tail
    | @payload _ _ el _ _ _ _ n i _ _ hv hf hn tail =>
      have tag : o.tag? = some n := by
        cases q with
        | nil => cases eq
        | cons => exact (Prod.mk.inj (List.cons.inj eq).1).1
      exact go [(some n, i)] _ el eq (by simp [SStep.wide, StepPart, ObservationStep.part, hv, hf, tag, hn]) tail
    | @index _ _ _ _ _ b e _ _ he hb tail =>
      refine go (b ++ [e]) _ _ (by rw [List.append_assoc]; exact eq) ⟨he, e.2, ?_, fun _ _ => trivial⟩ tail
      rw [List.map_append, hb]
      rfl

open StateProof.HeaderPlaces in
theorem tagged_place_hit (laws : StateLaws σ) {c : ChangedPlace} {o z : Owned} {ty t : σ.Ty}
    {P : SPath} {a b : Tagged} {q : Path} (hs : SlotsBeside σ ty)
    (pre : TagSteps σ false ty P a t) (name : TagNames σ c false t b)
    (eq : tagsTo (some o) q = a ++ b) :
    Hit σ o z ty ((P ++ c.path).map SStep.wide) (c.word.map wideWord) false q := by
  cases name with
  | part hw _ steps =>
    have path := pre.append steps
    rw [← eq] at path
    have hit := tagged_hit (S := []) (w := none) (p := []) (fun _ => ⟨rfl, rfl⟩)
      _ o z _ _ _ path fun _ _ _ _ => .here _ _ _ _
    rw [hw, Option.map_none]
    rwa [List.append_nil, List.append_nil] at hit
  | @slots s b u x hw hl steps he hb =>
    rw [← List.append_assoc] at eq
    have path := pre.append steps
    obtain ⟨i, j, rfl, h, rfl⟩ := tags_split eq
    rw [h] at path
    rw [tagsTo_numbers] at hb
    have ej : j = σ.slotsPath u := hb
    have ne : σ.slotsPath u ≠ [] := by
      rcases path.slots_apart laws he with empty | ne
      · have nil := path.empty
        rw [empty] at nil
        have same := (path.whole (List.isEmpty_iff.mp nil.symm)).2
        subst u
        exact hs.wild laws he
      · exact ne
    obtain ⟨el, hel⟩ := Option.isSome_iff_exists.mp he
    have hit := tagged_hit (S := [(SStep.index x).wide]) (w := none) (p := σ.slotsPath u)
      (fun e => absurd e ne) _ o z _ _ _ path fun _ _ _ _ => .slots hel fun _ => trivial
    obtain ⟨ys, hys⟩ := List.getLast?_eq_some_iff.mp hl
    rw [hys, List.dropLast_concat] at hit
    rw [hw, hys, ← List.append_assoc, List.map_append, ej]
    exact hit
  | @word s b u m y hw _ steps hm =>
    rw [← List.append_assoc] at eq
    have path := pre.append steps
    obtain ⟨i, j, rfl, h, rfl⟩ := tags_split eq
    rw [h] at path
    rw [tagsTo_numbers] at hm
    have hit := tagged_hit (S := []) (w := some (wideWord m)) (p := j)
      (fun e => by rw [e] at hm; exact absurd hm (laws.measure_inside _ _ _)) _ o z _ _ _ path
      fun v _ _ _ => .word ((laws.measure_path u m v y).trans hm) fun _ => trivial
    rw [hw]
    rwa [List.append_nil] at hit

open StateProof.HeaderPlaces in
theorem named_hit (laws : StateLaws σ) {c : ChangedPlace} {o z : Owned} {ty : σ.Ty} {p : Path}
    (hs : SlotsBeside σ ty) (name : FromEach σ (TagNames σ c) c false ty (tagsTo (some o) p)) :
    ∃ T, Hit σ o z ty ((placePath c T).map SStep.wide) (c.word.map wideWord) false p := by
  unfold FromEach at name
  unfold placePath
  cases ha : c.above with
  | none =>
    rw [ha] at name
    exact ⟨[], tagged_place_hit laws hs (.here false ty) name rfl⟩
  | some R =>
    rw [ha] at name
    obtain ⟨T, _, _, _, pre, own, eq⟩ := name
    refine ⟨T, ?_⟩
    change Hit σ o z ty ((R ++ (T ++ c.path)).map SStep.wide) (c.word.map wideWord) false p
    rw [← List.append_assoc]
    exact tagged_place_hit laws hs pre own eq

/-! ## The places a problem lists -/

theorem labelAt_at : ∀ {L : Labels} {n : Nat} {l : Label}, L.Nodup → L[n]? = some l → labelAt L l = some n
  | [], _, _, _, h => by simp at h
  | x :: xs, 0, l, _, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    simp only [labelAt, h, ↓reduceIte]
  | x :: xs, n + 1, l, hn, h => by
    rw [List.getElem?_cons_succ] at h
    obtain ⟨h1, h2⟩ := List.nodup_cons.1 hn
    have hne : x ≠ l := fun e => h1 (e ▸ List.mem_of_getElem? h)
    simp only [labelAt, hne, ↓reduceIte, labelAt_at h2 h, Option.map_some]

theorem matches_shape (hL : L.Nodup) {st : SStep} {s : PathVal} (h : StepMatches L st.wide s) :
    shapeOf L [st] = [s.shape] := by
  have lab : ∀ (l : Label) (n : Nat), L[n]? = some l → (labelAt L l).getD L.length = n := fun l n hl => by
    rw [labelAt_at hL hl]
    rfl
  cases st with
  | index x =>
    obtain ⟨z, rfl, _⟩ := h
    rfl
  | field f =>
    cases s with
    | sub z =>
      simp only [SStep.wide, StepMatches, partStep, Option.some.injEq, reduceCtorEq] at h
    | sel n =>
      simp only [SStep.wide, StepMatches, partStep] at h
      split at h
      · next g hg =>
        cases h
        simp only [shapeOf, List.map_cons, List.map_nil, Label.ofStep, Option.bind_some, lab _ n hg, PathVal.shape]
      · cases h
      · cases h
  | payload v f =>
    cases s with
    | sub z =>
      simp only [SStep.wide, StepMatches, partStep, Option.some.injEq, reduceCtorEq] at h
    | sel n =>
      simp only [SStep.wide, StepMatches, partStep] at h
      split at h
      · cases h
      · next u g hg =>
        cases h
        simp only [shapeOf, List.map_cons, List.map_nil, Label.ofStep, Option.bind_some, lab _ n hg, PathVal.shape]
      · cases h

theorem readsWord_reader {ty : σ.Ty} {T : Option σ.Ty} {m : String} {s : PathVal} (hT : T = none ∨ T = some ty)
    (h : readsWord σ L ty m s = true) : s.shape ∈ wordReaders σ L T m := by
  have all : ∀ k, σ.lookupReads ty k m = true → (T.all fun t => σ.lookupReads t k m) = true := by
    intro k hk
    rcases hT with rfl | rfl
    · rfl
    · exact hk
  unfold wordReaders
  cases s with
  | sub z =>
    refine List.mem_append_left _ ?_
    rw [ite_eq_left (all none h)]
    exact List.mem_singleton_self _
  | sel n =>
    refine List.mem_append_right _ (List.mem_filterMap.2 ?_)
    simp only [readsWord] at h
    split at h
    · next m' hl =>
      exact ⟨(.measure m', n), List.mk_mem_zipIdx_iff_getElem?.2 hl, by simp only [all _ h, ↓reduceIte, PathVal.shape]⟩
    · next m' hl =>
      exact ⟨(.measured m', n), List.mk_mem_zipIdx_iff_getElem?.2 hl, by simp only [all _ h, ↓reduceIte, PathVal.shape]⟩
    · cases h

/-- A path that touches a place has the place's shape at its start, and behind
it one of the word's readers for a word. -/
theorem touches_shape (hL : L.Nodup) : ∀ (S : SPath) (ty : σ.Ty) (w : Option String) (q : List PathVal),
    Touches σ L ty (S.map SStep.wide) (w.map wideWord) q → ∀ T, (T = none ∨ T = pathTy σ ty S) →
    ∃ e, (match w with
        | none => e = []
        | some m => ∃ s ∈ wordReaders σ L T m, e = [s]) ∧ shapeOf L S ++ e <+: q.map PathVal.shape
  | [], ty, none, q, _, _, _ => ⟨[], rfl, List.nil_prefix⟩
  | [], ty, some m, [], h, _, _ => by simp [Touches] at h
  | [], ty, some m, s :: q, h, T, hT => by
    refine ⟨[s.shape], ⟨_, readsWord_reader hT h.1, rfl⟩, ?_⟩
    exact ⟨q.map PathVal.shape, rfl⟩
  | st :: S, ty, w, [], h, _, _ => by simp [Touches] at h
  | st :: S, ty, w, s :: q, h, T, hT => by
    simp only [List.map_cons, Touches] at h
    obtain ⟨hm, el, hel, h⟩ := h
    have hp : pathTy σ ty (st :: S) = pathTy σ el S := by
      cases st with
      | field f =>
        obtain ⟨e, h1, rfl⟩ := Option.map_eq_some_iff.1 (show (σ.field ty f).map _ = _ from hel)
        simp only [pathTy, h1, Option.bind_some]
      | payload v f =>
        obtain ⟨e, h1, rfl⟩ := Option.map_eq_some_iff.1 (show (σ.payloadField ty v f).map _ = _ from hel)
        simp only [pathTy, h1, Option.bind_some]
      | index x =>
        have h1 : σ.element ty = some el := hel
        simp only [pathTy, h1, Option.bind_some]
    rw [hp] at hT
    obtain ⟨e, h1, h2⟩ := touches_shape hL S el w q h T hT
    refine ⟨e, h1, ?_⟩
    have h3 : shapeOf L (st :: S) = s.shape :: shapeOf L S := by
      show shapeOf L ([st] ++ S) = _
      unfold shapeOf at *
      rw [List.map_append]
      exact congrArg (· ++ _) (matches_shape hL hm)
    rw [h3, List.map_cons, List.cons_append, List.cons_prefix_cons]
    exact ⟨rfl, h2⟩

theorem startsWithin_at (p b : Der.Shape) : ∀ a : Der.Shape, startsWithin p (a ++ (p ++ b)) = true
  | [] => by
    have h : p.isPrefixOf (p ++ b) = true := List.isPrefixOf_iff_prefix.2 (List.prefix_append p b)
    rw [List.nil_append]
    generalize p ++ b = q at h
    cases q with
    | nil => exact h
    | cons s q => simp only [startsWithin, h, Bool.true_or]
  | s :: a => by
    simp only [List.cons_append, startsWithin, startsWithin_at p b a, Bool.or_true]

/-- A path that touches a place is one the problem lists as changed. -/
theorem place_covered (hL : L.Nodup) {ty : σ.Ty} {c : ChangedPlace} {T : SPath} {q : List PathVal}
    (h : Touches σ L ty ((placePath c T).map SStep.wide) (c.word.map wideWord) q) :
    (changedShapes σ L ty c).any (·.covers (q.map PathVal.shape)) = true := by
  obtain ⟨e, h1, h2⟩ := touches_shape hL _ ty c.word q h
    (if c.above.isNone then pathTy σ ty c.path else none) (by
      cases ha : c.above with
      | none =>
        refine .inr ?_
        simp only [placePath, ha]
        rfl
      | some R => exact .inl rfl)
  have hmem : ({ above := c.above.map (shapeOf L), path := shapeOf L c.path ++ e } : ChangedShape) ∈
      changedShapes σ L ty c := by
    unfold changedShapes
    refine List.mem_map.2 ⟨e, ?_, rfl⟩
    cases hw : c.word with
    | none =>
      rw [hw] at h1
      rw [show e = [] from h1]
      exact List.mem_singleton_self _
    | some m =>
      rw [hw] at h1
      obtain ⟨s, h3, h4⟩ := h1
      rw [h4]
      exact List.mem_map.2 ⟨s, h3, rfl⟩
  refine List.any_eq_true.2 ⟨_, hmem, ?_⟩
  unfold ChangedShape.covers
  unfold placePath at h2
  cases ha : c.above with
  | none =>
    rw [ha] at h2
    exact List.isPrefixOf_iff_prefix.2 h2
  | some R =>
    rw [ha] at h2
    obtain ⟨u, hu⟩ := h2
    have hq : q.map PathVal.shape = shapeOf L R ++ (shapeOf L T ++ (shapeOf L c.path ++ e ++ u)) := by
      rw [← hu]
      unfold shapeOf
      simp only [List.map_append, List.append_assoc]
    rw [hq]
    show ((shapeOf L R).isPrefixOf _ && startsWithin _ (List.drop (shapeOf L R).length _)) = true
    rw [List.drop_left, startsWithin_at, Bool.and_true]
    exact List.isPrefixOf_iff_prefix.2 (List.prefix_append _ _)

/-- Without ranges a path leads to a changed place where the place covers its
shape. -/
theorem any_touches {cs : List ChangedShape} (h : ∀ c ∈ cs, c.ranges = []) (v : Nat → Int) (q : List PathVal) :
    cs.any (·.touches v q) = cs.any (·.covers (q.map PathVal.shape)) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [List.any_cons, List.any_cons, ih fun d hd => h d (List.mem_cons_of_mem _ hd)]
    unfold ChangedShape.touches
    rw [h c List.mem_cons_self, List.all_nil, Bool.and_true]

/-- The shapes of a changed place have no ranges. -/
theorem changedShapes_ranges {ty : σ.Ty} {p : ChangedPlace} : ∀ c ∈ changedShapes σ L ty p, c.ranges = [] := by
  intro c hc
  obtain ⟨e, _, rfl⟩ := List.mem_map.1 hc
  rfl

/-- An overlay holds the older content's integers along each path that touches
no changed place. -/
theorem overlay_apart (laws : StateLaws σ) {ty : σ.Ty} (hs : SlotsBeside σ ty) {h : Owned} {q : List PathVal} :
    ∀ (pats : List ChangedPlace) (o : Owned),
    (∀ c ∈ pats, ∀ T, ¬ Touches σ L ty ((placePath c T).map SStep.wide) (c.word.map wideWord) q) →
    leaf σ L q (headerOverlay σ false o h ty pats) ty = leaf σ L q o ty
  | [], _, _ => rfl
  | c :: pats, o, hq => by
    have hn := hq c List.mem_cons_self
    show leaf σ L q (headerOverlay σ false (overlayPlace σ false o h ty c) h ty pats) ty = _
    rw [overlay_apart laws hs pats _ fun d hd => hq d (List.mem_cons_of_mem _ hd)]
    refine leaf_beside laws q o _ ty _ _ (beside_overlay h o ty c) hs (fun p hp => ?_) fun r hr => ?_
    · obtain ⟨T, hT⟩ := each_hit laws (fun _ z _ _ h1 h2 => parts_hit laws z h1 h2) hs hp _
      exact ⟨_, _, hT, hn T⟩
    · obtain ⟨T, hT⟩ := each_hit laws (fun _ z _ _ h1 h2 => rooms_hit laws z h1 h2) hs hr _
      exact ⟨_, _, hT, hn T⟩

/-- A header's overlay holds the entering content's integers along each path
that no changed place covers. -/
theorem overlay_leaf (laws : StateLaws σ) (hL : L.Nodup) {ty : σ.Ty} (hs : SlotsBeside σ ty) {h : Owned}
    {q : List PathVal} (pats : List ChangedPlace) (o : Owned)
    (hq : (pats.flatMap (changedShapes σ L ty)).any (·.covers (q.map PathVal.shape)) = false) :
    leaf σ L q (headerOverlay σ false o h ty pats) ty = leaf σ L q o ty := by
  refine overlay_apart laws hs pats o fun c hc T ht => ?_
  obtain ⟨s, h1, h2⟩ := List.any_eq_true.1 (place_covered hL ht)
  exact Bool.noConfusion (hq.symm.trans (List.any_eq_true.2 ⟨s, List.mem_flatMap.2 ⟨c, hc, h1⟩, h2⟩))

end Kernel.ObligationProblem
