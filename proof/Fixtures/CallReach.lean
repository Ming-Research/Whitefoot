import Fixtures.ArgumentRuns
import Fixtures.States
import Whitefoot.EntryReturnStatements
import Whitefoot.PathStands
import Whitefoot.RegionReads
import Whitefoot.StateProof.Edges
import Whitefoot.StateProof.PlacesSeen

/-!
# The places a call reaches along a written path [EFF-5, WIN-1]

`w` is a window of two elements in four slots, and a call removes elements at its end
(`w.last`). The path stands for each slot the removals reach, so the first element is a
place of it (`reached`), though `last` is the second while the arguments are evaluated.
A slot past the length holds nothing to remove and is no place of it (`free`), and the
window's length is none either (`length`): a row that removes names it by a path of its
own (`measured`).
-/

namespace CallReach

open Kernel
open OwnFixture (T cells)
open ArgumentRuns (window)

def w : Place := ⟨.constant "w", []⟩

def st : Store := { roots := [(w.root, .owned (window 2 4))] }

def types (_ : Root) : Option T := some "Slots<u64>"

def positions : Valuation := fun _ => 0

def slot (k : Nat) : Place := w.below [Layout.slots, k]

deriving instance DecidableEq for Sel

abbrev Reaches (steps : List (StepR T)) (p : Place) : Prop :=
  CallReaches cells types positions st (RegionReads.Shaped cells) (.one w) steps p

def last : List (StepR T) := [.part "Slots<u64>" .last]

theorem held : ownedAt st w = some (window 2 4) := by decide +kernel

theorem shaped {val : Valuation} (steps : List (StepR T)) (one : ∃ s, steps = [s] ∧ (s.baseTy? = some "Slots<u64>" ∨ s.baseTy? = none)) :
    FitsAlong cells val st (RegionReads.Shaped cells) (.one w) steps := by
  obtain ⟨s, rfl, base⟩ := one
  refine ⟨fun q b a same is at_ => ?_, fun _ _ _ => trivial⟩
  cases same
  rcases base with base | base
  · rw [base] at is
    cases is
    rw [held] at at_
    cases at_
    show windowShapedExcept cells "Slots<u64>" (window 2 4) (fun _ => true) = true
    decide +kernel
  · rw [base] at is
    cases is

/-- What lies around a place of the window. -/
theorem around {path : Path} (each : ∀ n < path.length, (ownedAt st (w.below (path.take n))).isSome = true) (c : Place)
    (l : Path) (some_ : l ≠ []) (covers : (c.below l).covers (w.below path) = true) : (ownedAt st c).isSome = true := by
  obtain ⟨root, more, eq⟩ := StateProof.covers_iff.1 covers
  have root : c.root = w.root := root.symm
  have eq : (c.path ++ l) ++ more = path := eq
  have shorter : c.path.length < path.length := by
    rw [← eq]
    have := List.length_pos_iff.2 some_
    simp only [List.length_append]
    omega
  have here : c = w.below (path.take c.path.length) := by
    rw [← eq, List.append_assoc, List.take_left]
    cases c
    simp only [Place.below, w] at root ⊢
    rw [root]
    rfl
  rw [here]
  exact each _ shorter

/-- The first element, which a second removal takes. -/
theorem reached : Reaches last (slot 0) where
  stands := ⟨.elems w.run [slot 0, slot 1], ⟨by decide +kernel, by decide +kernel⟩, slot 0, List.mem_cons_self,
    by decide +kernel⟩
  variants := ⟨trivial, fun _ _ => trivial⟩
  fits := shaped _ ⟨_, rfl, .inl rfl⟩
  measures := by
    intro i m at_
    cases i with
    | zero => cases at_
    | succ => cases at_
  writable := .inl (by decide +kernel)
  around := around (by decide +kernel)

/-- The length, by the path a row names it by. -/
theorem measured : Reaches [.measure Layout.len] (w.below [Layout.len]) where
  stands := ⟨.one (w.below [Layout.len]), ⟨by decide +kernel, by decide +kernel⟩, w.below [Layout.len],
    List.mem_cons_self, by decide +kernel⟩
  variants := ⟨trivial, fun _ _ => trivial⟩
  fits := shaped _ ⟨_, rfl, .inr rfl⟩
  measures := by
    intro i m at_
    cases i with
    | zero => exact ⟨w, rfl⟩
    | succ => cases at_
  writable := .inr ⟨w, "Slots<u64>", "u64", by decide +kernel, by decide +kernel, rfl⟩
  around := around (by decide +kernel)

/-- A place outside the slots the removals reach. -/
theorem outside {p : Place} (apart : (slot 0).covers p = false) (apart' : (slot 1).covers p = false) :
    ¬ Reaches last p := by
  intro h
  obtain ⟨X, stands, q, mem, under⟩ := h.stands
  have walk : walkFrom cells positions st (some (.one w)) (stepsDuringCall last) =
      some (.elems w.run [slot 0, slot 1]) := by decide +kernel
  have eq := Option.some.inj (stands.2.symm.trans walk)
  subst eq
  have mem : q = slot 0 ∨ q = slot 1 := by simpa [Sel.places] using mem
  rcases mem with rfl | rfl
  · rw [apart] at under
    cases under
  · rw [apart'] at under
    cases under

theorem free : ¬ Reaches last (slot 2) := outside (by decide +kernel) (by decide +kernel)

theorem length : ¬ Reaches last (w.below [Layout.len]) := outside (by decide +kernel) (by decide +kernel)

/-! ## A declared interval ending past the length -/

def bounds : Valuation := fun s => if s = 0 then 0 else 3

def interval : List (StepR T) := [.range "Slots<u64>" 0 1]

abbrev InInterval (p : Place) : Prop :=
  CallReaches cells types bounds st (RegionReads.Shaped cells) (.one w) interval p

/-- The state counts both filled slots and only support for the third index. -/
theorem interval_places :
    ({ path := [], selection := .interval "lo" "hi" } : RowRegion).places StateProbe.stSetting
      (fun x => if x == "lo" then some 0 else some 3) (.arr RelProbe.u64) (.ref w []) (ownedAt st w) =
      some [slot 0, slot 1] := by decide +kernel

theorem past_end : stepsHeld cells bounds st (.one w) (stepsDuringCall interval) = false := by decide +kernel

theorem clipped : StateProof.PlacesSeen.SelectsNow cells bounds st (.one w) (stepsDuringCall interval)
    (.elems w.run [slot 0, slot 1]) :=
  .inr ⟨[], "Slots<u64>", 0, 1, .one w, rfl, ⟨rfl, rfl⟩, by decide +kernel⟩

theorem inside_interval : InInterval (slot 1) where
  stands := ⟨_, clipped, slot 1, List.mem_cons_of_mem _ List.mem_cons_self, by decide +kernel⟩
  variants := ⟨trivial, fun _ _ => trivial⟩
  fits := shaped _ ⟨_, rfl, .inl rfl⟩
  measures := by
    intro i m at_
    cases i <;> cases at_
  writable := .inl (by decide +kernel)
  around := around (by decide +kernel)

/-- The third slot is allocated and named in the interval but outside the length. -/
theorem outside_interval : ¬ InInterval (slot 2) := by
  intro h
  obtain ⟨X, sel, q, mem, under⟩ := h.stands
  rcases sel with full | ⟨front, t, l, r, z, eq, pre, cut⟩
  · exact Bool.false_ne_true (past_end.symm.trans full.1)
  · have len := congrArg List.length eq
    change 1 = (front ++ [StepR.range t l r]).length at len
    rw [List.length_append, List.length_singleton] at len
    have nil : front = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst front
    change ([.range "Slots<u64>" 0 1] : List (StepR T)) = [StepR.range t l r] at eq
    cases eq
    have same : Sel.one w = z := Option.some.inj pre.2
    subst z
    have actual : (Sel.one w).rangeBelow cells st "Slots<u64>" (bounds 0) (bounds 1) =
        some (.elems w.run [slot 0, slot 1]) := by decide +kernel
    cases Option.some.inj (cut.symm.trans actual)
    have mem : q = slot 0 ∨ q = slot 1 := by simpa [Sel.places] using mem
    rcases mem with rfl | rfl <;> exact absurd under (by decide +kernel)

/-! ## The caller's written length entry -/

open RegionReads StateProbe

def lenRow : RowRegion := { path := [], selection := .measure "len" }

def formal : FormalReads :=
  { parameter := "p", capture := "&p", mode := none, params := ["p"], byValue := [], result := "r",
    reads := [], writes := [lenRow], requirements := [], postconditions := [] }

def lenPath : CodePath := ⟨.refParam "p", [.measure "len"]⟩

def resolve (_ : CodePath) : Option (Loc T) := some (.path ⟨.refParam "p", [.measure Layout.len]⟩)

/-- The only descriptor in this setting is the length. -/
abbrev layout (shown : Bool) : StateSetting :=
  { stSetting with measurePath := fun _ _ _ => if shown then some [Layout.len] else none }

def ty := RelProbe.T.arr RelProbe.u64

theorem words : WordsBesideSlots (layout true) ty := by
  intro a q wd mem
  change wd ∈ [[Layout.len]] at mem
  obtain rfl := List.mem_singleton.mp mem
  refine ⟨_, _, rfl, by decide, fun _ => ?_⟩
  cases q with
  | slot _ | segment _ => exact .inl rfl
  | rowSlots sel => exact .inr (.inl ⟨sel, rfl⟩)
  | measure m => exact .inr (.inr ⟨m, rfl, rfl⟩)

/-- The same word supplied only as extra support has no lookup attached. -/
theorem no_lookup : ¬ WordsBesideSlots
    { layout false with layoutSupport := fun _ _ _ => [[Layout.len]] } ty := by
  intro all
  obtain ⟨i, rest, eq, _, found⟩ := all (window 2 4) (.slot 0) [Layout.len] (List.mem_singleton_self _)
  cases eq
  rcases found rfl with h | ⟨_, h⟩ | ⟨_, h, _⟩ <;> cases h

def state (shown : Bool) : State (layout shown) :=
  { nodes := [⟨"v", .ver .base, ty⟩], roots := [("p^", "v")], known := [("p^", formal)] }

def arrival (shown : Bool) : ArrivalAt (layout shown) :=
  { store := st, entry := storeOf [("p", .ref w [])], history := [], place := fun r => some (pl r),
    took := fun _ => none }

def reachedLength (shown : Bool) : Prop :=
  CallWriteReached cells types positions (state shown) (arrival shown) "p^" formal
    { params := [("p", "Slots<u64>", .ref)] } [(true, lenPath)] resolve (.one w) [.measure Layout.len]
    (w.below [Layout.len])

theorem listed_length : reachedLength true := by
  refine ⟨measured, ?_⟩
  intro ver t b h k root typed _ captured row mem
  change some "v" = some ver at root
  cases root
  change some ty = some t at typed
  cases typed
  change some (Held.ref w []) = some h at captured
  cases captured
  obtain rfl := List.mem_singleton.mp mem
  exact fun _ => rfl

/-- Physical reach and the compared write still hold without the descriptor
path, but the state's entry cannot supply any places. -/
theorem absent_length : ¬ reachedLength false := by
  intro h
  have matched : ∀ eval, CallEntryMatches (layout false) cells [(true, lenPath)] resolve formal eval positions
      ty "Slots<u64>" lenRow [.measure Layout.len] := by
    intro eval
    refine ⟨⟨lenPath, List.mem_singleton_self _, rfl⟩, ?_, (fun no => by cases no),
      fun _ => ⟨Layout.len, List.mem_singleton_self _⟩⟩
    have beside : WordsBesideSlots (layout false) ty := by
      intro a q wd mem
      change wd ∈ ([] : List Path) at mem
      cases mem
    exact And.intro (.measure (fun _ _ no => by cases no) beside)
      (.measure (u := "u64") Layout.len rfl rfl)
  have found := h.found "v" ty "Slots<u64>" (.ref w []) 1 rfl rfl (List.mem_singleton_self _) rfl
    lenRow (List.mem_singleton_self _) (matched _)
  change false = true at found
  cases found

/-! ## The shared statement is applied through the coverage proof -/

example {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {m : Machine SourcePt}
    {prior : List (Machine SourcePt)} (h : CallWriteApart R src env start m prior) :
    CallWriteApartBefore R src env start m prior ∧ CallWriteApartAfter R src env start m prior := by
  constructor <;>
    intro s f ready arrived made earlier g strand store events c row q before info after st inputs a1 args atArgs v hv cover
  · exact (h s f ready arrived made earlier g strand store events c row q before info after st inputs a1 args
      atArgs v hv cover).1
  · exact (h s f ready arrived made earlier g strand store events c row q before info after st inputs a1 args
      atArgs v hv cover).2

end CallReach
