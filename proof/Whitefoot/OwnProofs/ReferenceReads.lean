module

public import Whitefoot.OwnProofs.PlaceReads

/-!
# A row's read of a reference variable names it (part L4)

`RowsAttemptTheirNode` compares each access of a row with its node's by kind
and place. Where a row reads the reference that a binding holds, the access it
matches is no read of a descriptor word (`word_not_binding`). So of the reads
that a written place's resolution makes it is one of the variable the place or
a map's key goes through, or of the binding a captured subscript is of
(`reference_named`). The analysis judges
each of these [REF-2], so a reference that a row reads is one it held valid.
A row that reads no reference shows nothing of it (#1998).
-/

@[expose] public section


namespace Kernel
namespace PlaceReads

section
variable {Ty : Type} [DecidableEq Ty] {c : Ctx Ty} {a : AState Ty} {p : RPlace Ty} {sa : SAccess Ty} {s : Store}
  {rt : Root → Option Ty} {act : ActId} {val : Valuation} {entry : Store} {acc : Access} {prior : List RowEvent}
  {r : String}

/-- `x` is the binding that a captured value of `p`, other than the reference a
map's key is read through, is read from. -/
def SubscriptOf {Ty : Type} (c : Ctx Ty) (p : RPlace Ty) (x : String) : Prop :=
  ∃ s ∈ p.steps, (∀ i, s ≠ .key i ∧ s ≠ .keys i) ∧ ∃ i ∈ s.syms, ∃ y, c.body.syms.find? (·.1 == i) = some (y, x)

/-- A read of a descriptor word is not at a whole binding, being below the
storage it is of. -/
theorem word_not_binding {b : RPlace Ty} {w : Nat} (at_ : acc.place = Place.binding act r)
    (held : accessHeld c val entry s rt act prior acc sa = true)
    (placed : sa.place = some (b.extend [.measure w])) : False := by
  simp only [accessHeld, placed] at held
  split at held
  · rename_i sel fresh
    have mem := List.contains_iff_mem.mp (heldAddressParts held).1
    rcases RowKept.fresh_measure (root := b.root) (ys := b.steps) fresh with ⟨q, _, rfl⟩ | ⟨q, len, rfl⟩
    · have here : acc.place = q.below [w] := List.mem_singleton.mp mem
      have path := congrArg Place.path (at_.symm.trans here)
      simp [Place.below, Place.binding] at path
    · have here : acc.place = q := List.mem_singleton.mp mem
      rw [← here, at_] at len
      simp [RowEdit.lengthPlace, Place.binding] at len
  · cases held

/-- A read at a binding that matches a read of the resolution of `p` is of a
variable the resolution goes through, or of the binding a subscript of `p` is
captured from. The binding holds a reference: a key's byte may be read at a
place that holds nothing (`keyHeld`), and at one that holds an owned value. -/
theorem reference_named {kw : ReadWidths} {dests : List Place} (at_ : acc.place = Place.binding act r)
    (there : s.get? (Place.binding act r) ≠ none) (value : ∀ v, s.get? (Place.binding act r) ≠ some (.owned v))
    (root : (∃ x, p.root = .binding x) ∨ ∃ x, p.root = .constant x)
    (keyed : ∀ i, .key i ∈ p.steps → ∀ x, c.body.keyVar? i = some x → KeyTyped c x)
    (mem : sa ∈ directAccesses kw c a p) (matched : accessMatches c.tc val entry s act dests acc sa = true)
    (held : accessHeld c val entry s rt act prior acc sa = true) {gone : List Place}
    (law : LawfulCells c.tc) (roots : RootsExist s) (parts : namesPart p = false)
    (direct : DirectSlots c p) (beside : ∀ g ∈ gone, g.covers acc.place = false)
    (ground : ¬ KeyByte sa → Ground c s rt act (boundSoFar act prior) gone acc.place p) : Through c p r ∨ SubscriptOf c p r := by
  have bound : ∀ {x : String}, sa.locs = [bindingLoc x] → x = r := by
    intro x locs
    have eq := (at_binding matched locs).symm.trans at_
    simpa [Place.binding] using eq
  unfold directAccesses resolveWith at mem
  rcases written : writtenSteps c p with ⟨d, below⟩
  simp only [written] at mem
  rcases List.mem_append.mp mem with head | later
  · cases through : holderOf c p with
    | some x =>
      simp only [through, List.mem_singleton] at head
      obtain rfl := bound (congrArg SAccess.locs head)
      exact .inl (.inl through)
    | none => rcases root with ⟨y, hy⟩ | ⟨y, hy⟩ <;> simp [through, hy] at head
  · obtain ⟨n, _, inside⟩ := List.mem_flatMap.mp later
    cases hs : below[n]? with
    | none => simp [hs] at inside
    | some e =>
      have mw : e ∈ (writtenSteps c p).2 := by rw [written]; exact List.mem_of_getElem? hs
      have ms : e ∈ p.steps := written_sub mw
      have sym : (∀ i, e ≠ .key i ∧ e ≠ .keys i) → ∀ i ∈ e.syms, sa ∈ symRead (Ty := Ty) c.body i →
          Through c p r ∨ SubscriptOf c p r := by
        intro plain i hi h
        unfold symRead at h
        split at h
        · rename_i y x found
          obtain rfl := bound (congrArg SAccess.locs (List.mem_singleton.mp h))
          exact .inr ⟨e, ms, plain, i, hi, y, found⟩
        · cases h
      have word : ∀ {ls : List (Loc Ty)} {q : RPlace Ty} {w : Nat}, sa = wordRead ls q w → False := by
        intro ls q w eq
        exact word_not_binding (b := q) (w := w) at_ held (by rw [eq]; rfl)
      have words : ∀ (q : Prop) [Decidable q] (ls : List (Loc Ty)) (b : RPlace Ty) (u v : Nat),
          sa ∈ (if q then [wordRead ls b u, wordRead ls b v] else []) → False := by
        intro q _ ls b u v h
        split at h
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with h | h <;> exact word h
        · cases h
      cases e with
      | index t i =>
        simp only [hs, List.mem_append] at inside
        rcases inside with h | h
        · exact sym (by simp) i (by simp [StepR.syms]) h
        · exact (words _ _ _ _ _ h).elim
      | range t lo hi =>
        simp only [hs, List.mem_append] at inside
        rcases inside with (h | h) | h
        · exact sym (by simp) lo (by simp [StepR.syms]) h
        · exact sym (by simp) hi (by simp [StepR.syms]) h
        · exact (words _ _ _ _ _ h).elim
      | page t i =>
        simp only [hs, List.mem_append, List.mem_singleton] at inside
        rcases inside with (h | h) | h
        · exact sym (by simp) i (by simp [StepR.syms]) h
        · exact (word h).elim
        · exact (words _ _ _ _ _ h).elim
      | segment t i =>
        simp only [hs, List.mem_append] at inside
        rcases inside with h | h
        · exact sym (by simp) i (by simp [StepR.syms]) h
        · split at h
          · exact (word (List.mem_singleton.mp h)).elim
          · cases h
      | segAll t =>
        simp only [hs] at inside
        split at inside
        · exact (word (List.mem_singleton.mp inside)).elim
        · cases inside
      | key i =>
        simp only [hs, keyAccesses] at inside
        cases var : c.body.keyVar? i with
        | none => simp [var] at inside
        | some x =>
          simp only [var, List.mem_cons] at inside
          rcases inside with h | h
          · obtain ⟨t, decl, _⟩ := keyed i ms x var
            obtain rfl := bound (congrArg SAccess.locs h)
            exact .inl (.inr ⟨i, mw, var, by simp [holderOf, keyPlace, Body.isRef, decl]⟩)
          · obtain ⟨_, _, eq⟩ := List.mem_map.mp h
            rw [← eq] at held
            simp only [accessHeld, Option.all_some] at held
            unfold keyHeld at held
            dsimp only at held
            rw [at_] at held
            cases fresh : RowEdit.fresh c val entry s (RowEdit.writtenTy c val entry s rt act (boundSoFar act prior)
                (boundSelectors act prior) (keyPlace x)) act (boundSoFar act prior) (keyPlace x) with
            | none => simp [fresh] at held
            | some z =>
              cases z with
              | one q => simp [fresh] at held
              | elems b es =>
                simp only [fresh] at held
                cases get : s.get? (Place.binding act r) with
                | none => exact (there get).elim
                | some h =>
                  cases h with
                  | owned v => exact (value v get).elim
                  | ref => simp [get] at held
                  | range => simp [get] at held
      | content =>
        simp only [hs, List.mem_singleton] at inside
        have G := ground (by
          rintro ⟨_, _, _, eq⟩
          rw [inside] at eq
          cases eq)
        rw [inside] at held
        simp only [accessHeld] at held
        split at held
        · rename_i sel fresh
          obtain ⟨within, edit⟩ := heldAddressParts held
          have found := place_there law rfl (K := OwnOrigin c s act (boundSoFar act prior) p)
            beside rfl (prefix_parts parts _) (fun z start _ => ?_)
            (fun frozen => .inr (.inr (.inr frozen)))
            (fun _ => content_good law G.contents ⟨_, rfl⟩) (fun _ _ get => RowFormedStep.value_exists roots get)
            fresh (List.contains_iff_mem.mp within) edit
          · obtain ⟨v, get⟩ := found.2.2.2.1
            rw [at_] at get
            exact (value v get).elim
          have cut : d = (writtenSteps c p).1 := by rw [written]
          rw [handle_start cut] at start
          exact start_good law G ⟨_, rfl⟩ (direct ⟨_, ms, .inr rfl⟩) root start
        · cases held
      | part t w =>
        simp only [hs, List.mem_cons, List.not_mem_nil, or_false] at inside
        rcases inside with h | h | h <;> exact (word h).elim
      | _ => simp [hs] at inside

/-- A reference a clean place goes through is valid in the analysis's state. -/
theorem named_valid (clean : accessRejection c a p = none) (through : Through c p r) :
    FirstEvent.Valid a.holders r := by
  rcases through with through | ⟨i, step, var, through⟩
  · exact (FirstEvent.access clean).1 r through
  · have key : (c.body.keyVar? i).bind (fun k => placeRejection c a (keyPlace k)) = none :=
      List.findSome?_eq_none_iff.mp (Option.or_eq_none_iff.mp clean).2 (.key i) step
    rw [var] at key
    have none_ : keyRejection c a (keyPlace r) = none := by
      unfold keyRejection
      rw [key_below through]
      rfl
    exact (FirstEvent.access (Option.or_eq_none_iff.mpr ⟨key, none_⟩)).1 r through

end

end PlaceReads
end Kernel
