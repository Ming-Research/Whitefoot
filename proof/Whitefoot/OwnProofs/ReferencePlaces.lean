module

public import Whitefoot.OwnProofs.EventCut
public import Whitefoot.OwnProofs.OffsetReads

/-!
# What an access of an event names (part L4, #2124)

Every access of an event is a write, names a written place, or is of a whole
binding, a byte of a key or nothing (`all_event`).
-/

@[expose] public section

namespace Kernel.ReferencePlaces

/-! ## The accesses of an event -/

section Static

variable {Ty : Type} {kw : ReadWidths} {c : Ctx Ty} {st : AState Ty} {sa : SAccess Ty}

/-- An access of a whole binding, of a key's byte, or of nothing. -/
def Unplaced (sa : SAccess Ty) : Prop :=
  (∃ x, sa.locs = [bindingLoc x]) ∨ PlaceReads.KeyByte sa ∨ sa.locs = []

/-- A write, an access of a written place, or one of those above. -/
def Known (sa : SAccess Ty) : Prop := sa.kind = .write ∨ sa.place.isSome = true ∨ Unplaced sa

/-- Each access of a list is one of these. -/
def AllKnown (l : List (SAccess Ty)) : Prop := ∀ sa ∈ l, Known sa

theorem known_write {ls : List (Loc Ty)} {u : Bool} {p : Option (RPlace Ty)} {k : Option (Subject Ty)} :
    Known (⟨.write, ls, u, p, k⟩ : SAccess Ty) := .inl rfl

theorem known_placed {kind : AccessKind} {ls : List (Loc Ty)} {u : Bool} {p : RPlace Ty} {k : Option (Subject Ty)} :
    Known (⟨kind, ls, u, some p, k⟩ : SAccess Ty) := .inr (.inl rfl)

theorem known_nowhere {kind : AccessKind} {u : Bool} {p : Option (RPlace Ty)} {k : Option (Subject Ty)} :
    Known (⟨kind, [], u, p, k⟩ : SAccess Ty) := .inr (.inr (.inr (.inr rfl)))

theorem known_binding {kind : AccessKind} {x : String} {u : Bool} {p : Option (RPlace Ty)} {k : Option (Subject Ty)} :
    Known (⟨kind, [bindingLoc x], u, p, k⟩ : SAccess Ty) := .inr (.inr (.inl ⟨x, rfl⟩))

theorem all_nil : AllKnown ([] : List (SAccess Ty)) := fun _ mem => absurd mem List.not_mem_nil

theorem all_cons {l : List (SAccess Ty)} (first : Known sa) (rest : AllKnown l) : AllKnown (sa :: l) :=
  fun _ mem => (List.mem_cons.1 mem).elim (fun is => is ▸ first) (rest _)

theorem all_append {l l' : List (SAccess Ty)} (first : AllKnown l) (rest : AllKnown l') : AllKnown (l ++ l') :=
  fun _ mem => (List.mem_append.1 mem).elim (first _) (rest _)

theorem all_flatMap {α : Type} {f : α → List (SAccess Ty)} {l : List α} (each : ∀ x, AllKnown (f x)) :
    AllKnown (l.flatMap f) := fun _ mem => by
  obtain ⟨x, _, mem⟩ := List.mem_flatMap.1 mem
  exact each x _ mem

theorem all_map {α : Type} {f : α → SAccess Ty} {l : List α} (each : ∀ x, Known (f x)) : AllKnown (l.map f) :=
  fun _ mem => by
    obtain ⟨x, _, is⟩ := List.mem_map.1 mem
    exact is ▸ each x

theorem all_direct {p : RPlace Ty} : AllKnown (directAccesses kw c st p) := by
  intro sa mem
  rcases EventCut.resolve_kinds mem with ⟨x, locs, _⟩ | ⟨_, _, _, is, _⟩ | ⟨byte, _⟩
  · exact .inr (.inr (.inl ⟨x, locs⟩))
  · rw [is]
    exact known_placed
  · exact .inr (.inr (.inr (.inl byte)))

theorem all_value {p : RPlace Ty} : AllKnown (valueRead kw c st p) := by
  intro sa mem
  rw [valueRead_mem mem]
  exact known_placed

/-- The reads of a selector's operand are those of the places it is computed
from. -/
theorem all_resolve {p : RPlace Ty} : AllKnown (resolveAccesses kw c st p) := by
  intro sa mem
  rcases (OffsetReads.resolution kw c st p).mem mem with direct | ⟨q, _, read⟩
  · exact all_direct _ direct
  · exact all_append all_direct all_value _ read

theorem all_leaf {l : Leaf Ty} : AllKnown (leafAccesses kw c st l) := by
  cases l with
  | lit _ => exact all_nil
  | use p mode =>
    cases mode with
    | bare => exact all_append all_resolve all_value
    | move => exact all_append all_resolve (all_cons known_placed all_nil)

local macro "each_access" : tactic => `(tactic|
  repeat' first
    | exact all_resolve
    | exact all_value
    | exact all_leaf
    | exact all_nil
    | exact known_write
    | exact known_placed
    | exact known_nowhere
    | exact known_binding
    | apply all_append
    | apply all_cons
    | (apply all_map; intro z; first | exact known_write | (obtain ⟨_, _⟩ := z; exact known_write))
    | (apply all_flatMap; intro)
    | split)

/-- Every access of an event is a write, at a written place, or of a whole
binding, a key's byte or nothing. -/
theorem all_event [DecidableEq Ty] {k : Nat} {e : Ev Ty} : AllKnown (evAccesses kw c st k e) := by
  cases e with
  | pop b _ =>
    cases typed : c.body.placeTy c.tc b with
    | none =>
      simp only [evAccesses, typed, Option.map_none]
      each_access
    | some t =>
      simp only [evAccesses, typed, Option.map_some]
      each_access
  | _ =>
    simp only [evAccesses]
    each_access

end Static

end Kernel.ReferencePlaces
