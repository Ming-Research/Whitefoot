module

public import Whitefoot.OwnProofs.CutRow
public import Whitefoot.OwnProofs.EventCut
public import Whitefoot.OwnProofs.OffsetReads
public import Whitefoot.OwnProofs.RowEditFacts

/-!
# Where a row finds a reference (part L4, #2124)

An access of a node either names a written place, whose value is never a
reference (`CutRow.found_clean`), or a whole binding, or a byte of a key
(`unplaced_access`). So a read or a consumption of a completed row that finds
a reference is of a whole binding of its activation (`reference_place`).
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
  rcases (OffsetReads.resolution kw c st p).mem mem with direct | ⟨q, _, _, use, read⟩
  · exact all_direct _ direct
  · refine all_append all_direct ?_ _ read
    cases use with
    | value => exact all_value
    | bytes => exact all_map fun n => .inr (.inr (.inr (.inl ⟨_, _, n, rfl⟩)))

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

theorem unplaced_access [DecidableEq Ty] {k : Nat} {e : Ev Ty} (mem : sa ∈ evAccesses kw c st k e)
    (kind : sa.kind ≠ .write) (place : sa.place = none) : Unplaced sa := by
  rcases all_event _ mem with written | placed | rest
  · exact absurd written kind
  · rw [place] at placed
    cases placed
  · exact rest

end Static

/-! ## The references of a row -/

section Rows

variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

/-- A completed row binds references to reference variables of the body. -/
theorem recorded_variable (d : RowDone C P Ty) {r : Root} {ts : List Place} {base : RefSupport}
    (bind : RowEvent.refBind r ts base ∈ d.events) :
    ∃ x t, r = .binding d.f.act x ∧ d.b.decl? x = some (t, .ref) := by
  have recs := (stepLeaves_parts d.stepChecks.2).refBindsMatch
  simp only [refBindsMatch, Bool.and_eq_true] at recs
  rcases matchRefRecords_origin recs.2 bind with ⟨cap, there, is, _⟩ | atomic
  · have named : cap.name ∈ List.map RefCapture.name _ := List.mem_map.2 ⟨cap, there, rfl⟩
    rw [nodeCaptures_names] at named
    obtain ⟨e, mem, bound⟩ := List.mem_flatMap.1 named
    obtain ⟨pre, post, split⟩ := List.append_of_mem mem
    obtain ⟨t, decl⟩ := (RowEditEvents.ev_facts_run d.toRowRun split).refs _ bound
    exact ⟨_, t, is, decl⟩
  · obtain ⟨x, _, last, begun, is⟩ := atomicBindMatches_root atomic
    obtain ⟨pre, post, split⟩ := List.append_of_mem (Ev.mem_of_getLast? last)
    obtain ⟨t, decl⟩ := (RowEditEvents.ev_facts_run d.toRowRun split).begin x begun
    exact ⟨x, t, is, decl⟩

variable (d : RowPart C P Ty)

/-- Where a cut's records bind only reference variables, no typed root holds a
reference there. -/
theorem clean_cut (bound : ∀ r ts base, RowEvent.refBind r ts base ∈ d.events →
    ∃ x t, r = .binding d.f.act x ∧ d.b.decl? x = some (t, .ref)) : CutRow.Clean d d.store := by
  intro r own v root
  cases targets : v.targets with
  | none => rfl
  | some ts =>
    rcases d.path.reference_origin (CutRow.claims_owned (d := d)) root targets with old | new
    · exact targets.symm.trans (CutRow.start_clean (d := d) r own v old)
    · obtain ⟨x, t, is, decl⟩ := bound _ _ _ new
      rcases own with ⟨o, other⟩ | ⟨u, t', ty⟩
      · rcases other with other | other <;> rw [is] at other <;> cases other
      · rw [is] at ty
        have same := CutRow.own_of_type ty
        rw [decl] at same
        cases same

/-- **A reference that a row reads or takes is in a whole binding of its
activation.** -/
theorem reference_place (bound : ∀ r ts base, RowEvent.refBind r ts base ∈ d.events →
      ∃ x t, r = .binding d.f.act x ∧ d.b.decl? x = some (t, .ref))
    {a : Access} {value : Option Held} (starts : d.row.attempt d.st.reach = .access a value) (kind : a.kind ≠ .write)
    {v : Held} (get : d.store.get? a.place = some v) {ts : List Place} (targets : v.targets = some ts) :
    ∃ x, a.place = Place.binding d.f.act x := by
  obtain ⟨sa, _, index, matched, held, _⟩ := d.next starts
  have kinds : a.kind = sa.kind := (matched_kind matched).1
  have found : ¬ (sa.place.isSome = true ∨ sa.locs = []) := fun typed => by
    have none_ := CutRow.found_clean (clean_cut d bound) matched held typed get
    rw [targets] at none_
    cases none_
  cases place : sa.place with
  | some p => exact (found (.inl (by rw [place]; rfl))).elim
  | none =>
    obtain ⟨pre, e, post, left, right, _, inside, _⟩ := nodeAccesses_at d.widths d.context d.node.evs 0 d.input _ _ index
    have mem : sa ∈ evAccesses d.widths d.context (pre.foldl (fun s e => (evStep d.context s e).1) d.input)
        (0 + pre.length) e := by
      rw [inside]
      exact List.mem_append_right _ List.mem_cons_self
    rcases unplaced_access mem (fun written => kind (kinds.trans written)) place with ⟨x, locs⟩ | byte | empty
    · exact ⟨x, PlaceReads.at_binding matched locs⟩
    · exfalso
      obtain ⟨k, i, n, key⟩ := byte
      unfold accessHeld at held
      rw [place] at held
      dsimp only at held
      rw [key, Option.all_some] at held
      unfold keyHeld at held
      dsimp only at held
      rw [get] at held
      cases v with
      | owned w => cases targets
      | ref | range =>
        split at held
        all_goals first | contradiction | simp at held
    · exact (found (.inr empty)).elim

end Rows

end Kernel.ReferencePlaces
