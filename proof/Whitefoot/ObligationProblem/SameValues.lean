module

public import Whitefoot.ObligationProblem.TermProof
public import Whitefoot.TypeProof.Values

/-!
# Values that are the same

Two values that compare equal are one tree but for the widths of their
integers, so they hold the same integers along fields, payload fields and tags
(`leaf_same`).
-/

@[expose] public section


namespace Kernel.ObligationProblem

open Der (PathVal)
open StateProof

variable {σ : StateSetting} {L : Labels}

mutual
theorem same_refl : ∀ a : Owned, a.same a = true
  | .int _ _ _ | .float _ _ | .unit | .handle _ => by simp [Owned.same]
  | .agg h t ps => by simp [Owned.same, sameParts_refl ps]
  | .keyed s => by simp [Owned.same, sameSparse_refl s]

theorem sameParts_refl : ∀ a : Parts, Parts.same a a = true
  | .nil => rfl
  | .full v r => by simp [Parts.same, same_refl v, sameParts_refl r]
  | .vacant r => by simp [Parts.same, sameParts_refl r]

theorem sameSparse_refl : ∀ a : Sparse, Sparse.same a a = true
  | .nil _ => by simp [Sparse.same]
  | .cell g p r => by
    have entry : r.numbers.sameEntry p p = true := by cases r.numbers <;> simp [EntryDefault.sameEntry]
    simp [Sparse.same, sameParts_refl p, sameSparse_refl r, entry]
end

/-- Two parts that are both absent, or present and the same. -/
def OptSame : Option Owned → Option Owned → Prop
  | some a, some b => a.same b = true
  | none, none => True
  | _, _ => False

theorem same_parts : ∀ (p q : Parts) (i : Nat), Parts.same p q = true →
    OptSame (p.get? i).join (q.get? i).join
  | .nil, .nil, _, _ => trivial
  | .full v r, .full v' r', 0, h => by
    simp only [Parts.same, Bool.and_eq_true] at h
    exact h.1
  | .full v r, .full v' r', i + 1, h => by
    simp only [Parts.same, Bool.and_eq_true] at h
    exact same_parts r r' i h.2
  | .vacant r, .vacant r', 0, _ => trivial
  | .vacant r, .vacant r', i + 1, h => by
    simp only [Parts.same] at h
    exact same_parts r r' i h
  | .nil, .full .., _, h => by simp [Parts.same] at h
  | .nil, .vacant _, _, h => by simp [Parts.same] at h
  | .full .., .nil, _, h => by simp [Parts.same] at h
  | .full .., .vacant _, _, h => by simp [Parts.same] at h
  | .vacant _, .nil, _, h => by simp [Parts.same] at h
  | .vacant _, .full .., _, h => by simp [Parts.same] at h

theorem same_numbers : ∀ a b : Sparse, Sparse.same a b = true → a.numbers = b.numbers
  | .nil _, .nil _, h => by simpa [Sparse.same, Sparse.numbers] using h
  | .cell _ _ r, .cell _ _ r', h => by
    simp only [Sparse.same, Bool.and_eq_true] at h
    exact same_numbers r r' h.2
  | .nil _, .cell .., h => by simp [Sparse.same] at h
  | .cell .., .nil _, h => by simp [Sparse.same] at h

/-- Two stored entries that are both absent, or present and the same, under one
default. -/
def PartsSame (k : EntryDefault) : Option Parts → Option Parts → Prop
  | some p, some q => Parts.same p q = true ∧ k.sameEntry p q = true
  | none, none => True
  | _, _ => False

theorem same_find : ∀ (a b : Sparse) (i : Nat), Sparse.same a b = true →
    PartsSame a.numbers (a.find? i) (b.find? i)
  | .nil _, .nil _, _, _ => trivial
  | .cell g p r, .cell g' p' r', i, h => by
    simp only [Sparse.same, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl, hp⟩, hr⟩ := h
    simp only [Sparse.find?]
    by_cases h1 : i < g
    · simp only [h1, ↓reduceIte]
      trivial
    · simp only [h1, ↓reduceIte]
      by_cases h2 : i = g
      · simp only [h2, ↓reduceIte]
        exact hp
      · simp only [h2, ↓reduceIte]
        exact same_find r r' _ hr
  | .nil _, .cell .., _, h => by simp [Sparse.same] at h
  | .cell .., .nil _, _, h => by simp [Sparse.same] at h

theorem same_entry (a b : Sparse) (i : Nat) (h : Sparse.same a b = true) : OptSame (a.get i) (b.get i) := by
  have found := same_find a b i h
  rw [same_numbers a b h] at found
  simp only [Sparse.get, same_numbers a b h]
  cases ha : a.find? i with
  | none =>
    cases hb : b.find? i with
    | none => exact same_refl (Sparse.absent b.numbers i)
    | some q =>
      rw [ha, hb] at found
      exact found.elim
  | some p =>
    cases hb : b.find? i with
    | none =>
      rw [ha, hb] at found
      exact found.elim
    | some q =>
      rw [ha, hb] at found
      obtain ⟨found, entry⟩ : Parts.same p q = true ∧ b.numbers.sameEntry p q = true := found
      cases kind : b.numbers with
      | filled w =>
        rw [kind] at entry
        obtain rfl := of_decide_eq_true entry
        cases Sparse.unpack (.filled w) i (some p) with
        | none => trivial
        | some v => exact same_refl v
      | map k =>
        cases p with
        | nil =>
          cases q with
          | nil => trivial
          | _ => simp [Parts.same] at found
        | vacant p =>
          cases q with
          | vacant q => simpa [Sparse.unpack, Sparse.present, OptSame, Owned.same] using found
          | _ => simp [Parts.same] at found
        | full v p =>
          cases q with
          | full v' q => simpa [Sparse.unpack, Sparse.present, OptSame, Owned.same] using found
          | _ => simp [Parts.same] at found

theorem at_part (h : Bool) (t : Nat) (ps : Parts) (i : Nat) : (Owned.agg h t ps).at? [i] = (ps.get? i).join := by
  simp only [Owned.at?]
  cases ps.get? i with
  | none => rfl
  | some o => cases o <;> rfl

theorem at_entry (s : Sparse) (i : Nat) : (Owned.keyed s).at? [i] = s.get i := by
  simp only [Owned.at?]
  cases s.get i <;> rfl

theorem same_at {a b : Owned} (h : a.same b = true) (i : Nat) : OptSame (a.at? [i]) (b.at? [i]) := by
  cases a with
  | agg x t ps =>
    cases b with
    | agg x' t' ps' =>
      simp only [Owned.same, Bool.and_eq_true] at h
      rw [at_part, at_part]
      exact same_parts ps ps' i h.2
    | _ => simp [Owned.same] at h
  | keyed s =>
    cases b with
    | keyed s' =>
      simp only [Owned.same] at h
      rw [at_entry, at_entry]
      exact same_entry s s' i h
    | _ => simp [Owned.same] at h
  | _ => cases b <;> first | trivial | (simp [Owned.same] at h; done)

theorem same_tag {a b : Owned} (h : a.same b = true) : a.tag? = b.tag? := by
  cases a <;> cases b <;> first | rfl | (simp [Owned.same] at h; done) | skip
  simp only [Owned.same, Bool.and_eq_true, beq_iff_eq] at h
  exact congrArg some h.1.2

theorem same_int {a b : Owned} (h : a.same b = true) : intLeaf a = intLeaf b := by
  cases a <;> cases b <;> first | rfl | (simp [Owned.same] at h; done) | skip
  · simp only [Owned.same, beq_iff_eq] at h
    exact h
  · simp only [Owned.same, Bool.and_eq_true, beq_iff_eq] at h
    exact congrArg (fun b : Nat => (b : Int)) h.2

theorem same_range {a b : Owned} (h : a.same b = true) (ty : σ.Ty) :
    inTypeRange σ (.owned a) ty = inTypeRange σ (.owned b) ty := by
  have h1 := same_int h
  have h2 := same_tag h
  unfold inTypeRange
  cases σ.range ty with
  | some e =>
    obtain ⟨lo, hi⟩ := e
    cases a <;> cases b <;> first | rfl | (simp [Owned.same] at h; done) | skip
    simp only [intLeaf] at h1
    subst h1
    rfl
  | none =>
    cases σ.variants ty with
    | none => rfl
    | some vs =>
      cases vs with
      | nil => rfl
      | cons v vs =>
        cases a <;> cases b <;> first | rfl | (simp [Owned.same] at h; done) | skip
        simp only [Owned.tag?, Option.some.injEq] at h2
        subst h2
        rfl

/-- Values that are the same hold the same integers along fields, payload
fields and tags. -/
theorem leaf_same (val : Der.Atom → Int) : ∀ (q : List Der.Step) (w w' : Owned) (ty : σ.Ty), w.same w' = true →
    q.all (plainStep L) = true → leaf σ L (q.map (Der.Step.val val)) w ty = leaf σ L (q.map (Der.Step.val val)) w' ty
  | [], w, w', _, h, _ => same_int h
  | .sub _ :: _, _, _, _, _, hq => by simp [plainStep] at hq
  | .sel n :: q, w, w', ty, h, hq => by
    rw [List.all_cons, Bool.and_eq_true] at hq
    obtain ⟨hn, hq⟩ := hq
    -- a step into a part of one place in both
    have go : ∀ (i : Nat) (el : σ.Ty),
        (match w.at? [i] with | some u => leaf σ L (q.map (Der.Step.val val)) u el | none => 0) =
          (match w'.at? [i] with | some u => leaf σ L (q.map (Der.Step.val val)) u el | none => 0) := by
      intro i el
      have h1 := same_at h i
      cases h2 : w.at? [i] with
      | none =>
        cases h3 : w'.at? [i] with
        | none => rfl
        | some _ => rw [h2, h3] at h1; exact h1.elim
      | some u =>
        cases h3 : w'.at? [i] with
        | none => rw [h2, h3] at h1; exact h1.elim
        | some u' =>
          rw [h2, h3] at h1
          exact leaf_same val q u u' el h1 hq
    simp only [plainStep] at hn
    cases hl : L[n]? with
    | none => rw [hl] at hn; cases hn
    | some l =>
      rw [hl] at hn
      cases l with
      | field f =>
        simp only [List.map_cons, Der.Step.val, leaf, partStep, hl, ObservationStep.part]
        cases σ.field ty f with
        | none => rfl
        | some e => exact go e.1 e.2
      | payload vn f =>
        simp only [List.map_cons, Der.Step.val, leaf, partStep, hl, ObservationStep.part, same_tag h]
        cases σ.variants ty with
        | none => rfl
        | some vs =>
          cases σ.payloadField ty vn f with
          | none => rfl
          | some e =>
            obtain ⟨i, el⟩ := e
            dsimp only
            cases w'.tag?.isSome && indexIn vn vs == w'.tag? with
            | false => rfl
            | true => exact go i el
      | tag => simp only [List.map_cons, Der.Step.val, leaf, partStep, hl, endLeaf, same_tag h]
      | present => simp only [List.map_cons, Der.Step.val, leaf, partStep, hl, endLeaf, same_range h ty]
      | measure m => cases hn
      | measured m => cases hn
      | floatAt _ => cases hn

theorem ofOwned_other {w o : Owned} (h : Val.ofOwned w = .other o) : w = o := by
  cases w <;> first | (cases h; rfl) | cases h

theorem equal_of_ints {w w' : Owned} {m n : Int} (hw : Val.ofOwned w = .int m) (hw' : Val.ofOwned w' = .int n)
    (h : m = n) : w.same w' = true := by
  obtain ⟨b, s, rfl⟩ := rel_ofOwned_int hw
  obtain ⟨b', s', rfl⟩ := rel_ofOwned_int hw'
  simp [Owned.same, h]

end Kernel.ObligationProblem
