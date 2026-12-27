import Whitefoot.OwnProofs.PlaceReads

/-!
# A row's read of a reference variable names it (part L4)

`RowsAttemptTheirNode` compares each access of a row with its node's by kind
and place. A read of the binding of a reference variable is at no place whose
type a body declares, so the access it matches is a read that a written place's
resolution makes: of the variable the place or a map's key goes through, or of
the binding a captured subscript is of (`reference_named`). The analysis judges
each of these [REF-2], so a reference that a row reads is one it held valid.
A row that reads no reference shows nothing of it (#1998).
-/

namespace Kernel
namespace PlaceReads

section
variable {Ty : Type} [DecidableEq Ty] {c : Ctx Ty} {a : AState Ty} {p : RPlace Ty} {sa : SAccess Ty} {s : Store}
  {rt : Root → Option Ty} {act : ActId} {val : Valuation} {entry : Store} {acc : Access} {prior : List RowEvent}
  {r : String}

/-- An access judged at a written place is not at the binding of a reference
variable, which has no declared type (`stackRootTy`). -/
theorem reference_not_placed (at_ : acc.place = Place.binding act r) (untyped : rt (.binding act r) = none)
    (read : acc.kind = .read) (placed : sa.place = some p)
    (held : accessHeld c val entry s rt act prior acc sa = true) : False := by
  simp only [accessHeld, placed] at held
  split at held
  · rename_i sel fresh
    obtain ⟨within, typed⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp held).1
    have mem := List.contains_iff_mem.mp within
    by_cases last : ∃ i, p.steps.getLast? = some (.measure i)
    · obtain ⟨i, last⟩ := last
      obtain ⟨q, _, _, eq, there, _⟩ := RowShape.fresh_measure last fresh mem
      rw [at_] at eq
      have root : q.root = .binding act r := (congrArg Place.root eq).symm
      rw [RowEdit.address_root (RowEdit.writtenTy_of (by rw [root]; rfl))] at there
      simp [RowEdit.addressTy, root, untyped] at there
    · unfold RowEdit.editTyped at typed
      rw [ite_eq_left (by rw [read]; rfl)] at typed
      split at typed
      · exact last ⟨_, ‹_›⟩
      · obtain ⟨t, _, there⟩ := any_witness typed
        rw [at_, RowEdit.selectionPlaced_root (z := .one (Place.binding act r)) (RowEdit.writtenTy_of rfl)] at there
        simp [RowEdit.selectionPlaced, RowEdit.selectionTyped, RowEdit.addressTy, RowEdit.wordPos, Place.binding,
          untyped] at there
  · cases held

/-- A read of a reference variable's binding that matches a read of the
resolution of `p` is of a variable the resolution goes through, or of the
binding a subscript of `p` is captured from. The binding holds something, as
where the read is defined: a key's byte may be read at a place that holds
nothing (`keyHeld`). -/
theorem reference_named {kw : ReadWidths} {dests : List Place}
    (at_ : acc.place = Place.binding act r) (untyped : rt (.binding act r) = none) (read : acc.kind = .read)
    (there : s.get? (Place.binding act r) ≠ none)
    (value : ∀ v, s.get? (Place.binding act r) ≠ some (.owned v))
    (root : (∃ x, p.root = .binding x) ∨ ∃ x, p.root = .constant x)
    (mem : sa ∈ resolveAccesses kw c a p) (matched : accessMatches c.tc val entry s act dests acc sa = true)
    (held : accessHeld c val entry s rt act prior acc sa = true) :
    Through c p r ∨ ∃ i ∈ p.steps.flatMap StepR.syms, ∃ y, c.body.syms.find? (·.1 == i) = some (y, r) := by
  have bound : ∀ {x : String}, sa.locs = [bindingLoc x] → x = r := by
    intro x locs
    have eq := (at_binding matched locs).symm.trans at_
    simpa [Place.binding] using eq
  unfold resolveAccesses at mem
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
      have ms : e ∈ p.steps := written_sub (c := c) (by rw [written]; exact List.mem_of_getElem? hs)
      have sym : ∀ i ∈ e.syms, sa ∈ symRead (Ty := Ty) c.body i →
          Through c p r ∨ ∃ i ∈ p.steps.flatMap StepR.syms, ∃ y, c.body.syms.find? (·.1 == i) = some (y, r) := by
        intro i hi h
        unfold symRead at h
        split at h
        · rename_i y x found
          obtain rfl := bound (congrArg SAccess.locs (List.mem_singleton.mp h))
          exact .inr ⟨i, List.mem_flatMap.mpr ⟨e, ms, hi⟩, y, found⟩
        · cases h
      have word : ∀ {ls : List (Loc Ty)} {q : RPlace Ty} {w : Nat}, sa = wordRead ls q w → False := by
        intro ls q w eq
        exact reference_not_placed at_ untyped read (by rw [eq]; rfl) held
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
        · exact sym i (by simp [StepR.syms]) h
        · exact (words _ _ _ _ _ h).elim
      | range t lo hi =>
        simp only [hs, List.mem_append] at inside
        rcases inside with (h | h) | h
        · exact sym lo (by simp [StepR.syms]) h
        · exact sym hi (by simp [StepR.syms]) h
        · exact (words _ _ _ _ _ h).elim
      | page t i =>
        simp only [hs, List.mem_append, List.mem_singleton] at inside
        rcases inside with (h | h) | h
        · exact sym i (by simp [StepR.syms]) h
        · exact (word h).elim
        · exact (words _ _ _ _ _ h).elim
      | segment t i =>
        simp only [hs, List.mem_append] at inside
        rcases inside with h | h
        · exact sym i (by simp [StepR.syms]) h
        · split at h
          · exact (word (List.mem_singleton.mp h)).elim
          · cases h
      | segAll t =>
        simp only [hs] at inside
        split at inside
        · exact (word (List.mem_singleton.mp inside)).elim
        · cases inside
      | key i =>
        simp only [hs, keyAccesses, Body.keyVar?] at inside
        cases found : c.body.syms.find? (·.1 == i) with
        | none => simp [found] at inside
        | some y =>
          obtain ⟨y, x⟩ := y
          simp only [found, Option.map_some, List.mem_cons] at inside
          rcases inside with h | h
          · obtain rfl := bound (congrArg SAccess.locs h)
            exact .inr ⟨i, List.mem_flatMap.mpr ⟨_, ms, by simp [StepR.syms]⟩, y, found⟩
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
