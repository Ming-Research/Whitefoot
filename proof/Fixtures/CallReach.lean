import Fixtures.ArgumentRuns
import Fixtures.States
import Whitefoot.DescribeProof.Returns.AfterReads
import Whitefoot.EntryReturnStatements
import Whitefoot.DescribeProof.WindowComparisons
import Whitefoot.PathStands
import Whitefoot.RegionReads
import Whitefoot.StateProof.Edges
import Whitefoot.StateProof.RowPlaces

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

theorem shaped {val : Valuation} (steps : List (StepR T))
    (one : ∃ s, steps = [s] ∧ (s.baseTy? = some "Slots<u64>" ∨ s.baseTy? = none)) :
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
  stands := ⟨.elems w.run [slot 0, slot 1], .inl ⟨by decide +kernel, by decide +kernel⟩, slot 0, List.mem_cons_self,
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
  stands := ⟨.one (w.below [Layout.len]), .inl ⟨by decide +kernel, by decide +kernel⟩, w.below [Layout.len],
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
  change StateProof.PlacesSeen.SelectsNow cells positions st (.one w) [.part "Slots<u64>" .filled] X at stands
  obtain ⟨_, y, step, tail⟩ := StateProof.RowPlaces.selects_step stands (fun _ _ _ eq => by cases eq)
  cases StateProof.RowPlaces.selects_end tail
  have actual : selStep cells positions st (.one w) (.part "Slots<u64>" .filled) =
      some (.elems w.run [slot 0, slot 1]) := by decide +kernel
  have eq := Option.some.inj (step.symm.trans actual)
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
      (fun x => if x == "lo" then some 0 else some 3) (RelProbe.T.arr RelProbe.u64) (.ref w []) (ownedAt st w) =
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
  change StateProof.PlacesSeen.SelectsNow cells bounds st (.one w) [.range "Slots<u64>" 0 1] X at sel
  have actual : (Sel.one w).rangeBelow cells st "Slots<u64>" (bounds 0) (bounds 1) =
      some (.elems w.run [slot 0, slot 1]) := by decide +kernel
  have eq := Option.some.inj ((StateProof.RowPlaces.selects_range sel).symm.trans actual)
  subst eq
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
  exact fun _ _ _ _ => rfl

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
    lenRow (List.mem_singleton_self _) [.measure Layout.len] rfl rfl (matched _)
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

/-! ## An append beside a position supplied by another parameter [WIN-2] -/

namespace Growth

open ViewsFixture (bnd refP valP par)
open Probe.Calls (ent)

def act : ActId := ([], 0)

def shared : Store := { roots := [(.binding act (entryName "x"), .ref w []),
  (.binding act (entryName "y"), .ref w []), (w.root, .owned (window 2 4))] }

def boundary (part : WinPart) :=
  bnd [refP "x" "Slots<u64>", refP "y" "Slots<u64>", valP "i" "u64"]
    [ent .reads "x" [.index "i"], ent .writes "y" [.measure "len"], ent .writes "y" [.part part]]

def point : OverlapAt T where
  tc := cells
  pr := fun _ => false
  opened := []
  resolve := fun p => (ArgumentRuns.readSteps "Slots<u64>" p.steps).map fun ss => .path ⟨p.root, ss⟩

def atIndex (i : Nat) : Valuation := fun _ => i

def index : StepR T := .index "Slots<u64>" (.at 100)

example : index.beforeGrowth (atIndex 1) 2 = true := by decide +kernel
example : index.beforeGrowth (atIndex 2) 2 = false := by decide +kernel
example : (.range "Slots<u64>" 0 1 : StepR T).beforeGrowth bounds 2 = false := by decide +kernel
example : (.range "Slots<u64>" 1 1 : StepR T).beforeGrowth bounds 2 = true := by decide +kernel
example : (.range "Slots<u64>" 0 1 : StepR T).beforeGrowth bounds 3 = true := by decide +kernel

/-- Each part is read of the window, a slot of it or its slots. -/
theorem part_read (part : WinPart) :
    point.resolve (par "y" [.part part]) = some (.path ⟨.refParam "y", [.part "Slots<u64>" part]⟩) := by
  cases part <;> rfl

/-- Both prefixes stand. Requiring the full index to stand would miss this pair. -/
theorem at_length (part : WinPart) (growth : part = .next ∨ part = .free) :
    ¬ RowWindowsApartOn (boundary part) point (atIndex 2) shared act := by
  intro h
  have bad := h false "x" "y" [] [] index [] "Slots<u64>" part w 2 0 4
    ⟨par "x" [.index "i"], List.mem_append_left _ (List.Mem.head _), rfl, rfl⟩
    ⟨par "y" [.part part], List.mem_append_left _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), rfl, part_read part⟩
    (by decide) growth ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ rfl
  cases bad

open DescribeProof.Returns

def grown : Store := { roots := [(w.root, .owned (window 3 4))] }

example : lengthAdmits (ownedAt shared (w.below [Layout.len])) 1 =
    lengthAdmits (ownedAt grown (w.below [Layout.len])) 1 :=
  growth_keeps (step := index) (val := atIndex 1) (n := 2) (m := 3) rfl rfl
    (by decide) (by decide +kernel) rfl

example : lengthAdmits (ownedAt shared (w.below [Layout.len])) 2 ≠
    lengthAdmits (ownedAt grown (w.below [Layout.len])) 2 := by decide +kernel

/-- A read continuing below a scalar length still has no value.
The changed integer at the prefix has the same shape. -/
example : LookupAgreement shared grown (w.below [Layout.len]) 1 :=
  length_agreement (n := 2) (m := 3) (w := w) rfl rfl (by decide +kernel)

example : ¬ LookupAgreement shared grown (w.below [Layout.len]) 2 := by
  intro same
  have admits := (same _ (ov_covers_refl _)).2
  exact (by decide +kernel : lengthAdmits (ownedAt shared (w.below [Layout.len])) 2 ≠
    lengthAdmits (ownedAt grown (w.below [Layout.len])) 2) admits

/-- The first filled slot already stands. A removal under another
parameter would have to leave that prefix outside the window. -/
example : ¬ CoversApart (fun _ => True) (boundary .last) point (atIndex 0) shared act := by
  intro h
  exact removed_prefix (xs := [index]) (ys := []) (x := "x") (y := "y")
    (v := false) (t := "Slots<u64>") (part := .last) (w := w) (k := 1) (p := slot 0) h
    ⟨par "x" [.index "i"], List.mem_append_left _ (List.Mem.head _), rfl, rfl⟩
    ⟨par "y" [.part .last], List.mem_append_left _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), rfl, rfl⟩
    (by decide) trivial trivial rfl ⟨rfl, rfl⟩
    (by intro a ha; obtain rfl := List.mem_singleton.mp ha; rfl)
    ⟨rfl, rfl⟩ rfl (by decide +kernel)

/-- No standing slot is assumed here. Derive it from the captured
position, the descriptor and the two standing window prefixes. -/
example (apart : CoversApart (fun _ => True) (boundary .filled) point (atIndex 0) shared act) :
    2 ≤ atIndex 0 (.at 100) := by
  exact removal_excludes_index (xs := []) (ys := []) (rest := []) (x := "x") (y := "y")
    (v := false) (t := "Slots<u64>") (baseTy := "Slots<u64>") (part := .filled) (w := w)
    (head := 0) (cap := 4) apart
    ⟨par "x" [.index "i"], List.mem_append_left _ (List.Mem.head _), rfl, rfl⟩
    ⟨par "y" [.part .filled], List.mem_append_left _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), rfl, rfl⟩
    (by decide) trivial trivial rfl ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
    (by simp [PlainSteps]) rfl rfl rfl (by decide)

/-- A change of length from two to three at the disputed index
contradicts the boundary comparison, without a bound on that index. -/
example (part : WinPart) (growth : part = .next ∨ part = .free)
    (windows : RowWindowsApartOn (boundary part) point (atIndex 2) shared act) : False := by
  have kept := index_kept (xs := []) (ys := []) (rest := []) (x := "x") (y := "y")
    (v := false) (t := "Slots<u64>") (baseTy := "Slots<u64>") (part := part) (w := w)
    (n := 2) (m := 3) (head := 0) (cap := 4) (i := .at 100) (a := shared) (b := grown)
    (self := boundary part) (o := point) (val := atIndex 2) (s := shared) (act := act)
    ⟨par "x" [.index "i"], List.mem_append_left _ (List.Mem.head _), rfl, rfl⟩
    ⟨par "y" [.part part], List.mem_append_left _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), rfl, part_read part⟩
    (by decide) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ (by simp [PlainSteps]) rfl rfl rfl (by decide)
    rfl rfl (fun _ => ⟨windows, growth⟩) (by omega)
  cases kept

/-- A range may finish an observation through a captured run. No
further field can be part of the same typed path after that range. -/
example (x : Sel) (u : T) (front : List (StepR T))
    (path : FromTyped cells u x (front ++ [.range "Slots<u64>" (.at 103) (.at 100), .field 0])) :
    False := by
  have last := (lookup_path (xs := front) (rest := [.field 0])
    (r := .range "Slots<u64>" (.at 103) (.at 100)) path).2 _ _ _ rfl
  cases last

example (x : Sel) (u : T) (tail : List (StepR T))
    (path : FromTyped cells u x (.measure Layout.len :: .index "Slots<u64>" (.at 100) :: tail)) :
    False := by
  have plain := (lookup_path (xs := [.measure Layout.len]) (rest := tail)
    (r := .index "Slots<u64>" (.at 100)) path).1
  have impossible : true = false := plain _ (List.Mem.head _)
  cases impossible

/-- The same comparison applies to the offset stored in a lookup,
including a negative offset that selects no element in either store. -/
example (part : WinPart) (growth : part = .next ∨ part = .free)
    (windows : RowWindowsApartOn (boundary part) point (atIndex 1) shared act)
    (i : Int) (offset : i = -1 ∨ i = 1) :
    lengthAdmits (ownedAt shared (w.below [Layout.len])) i =
      lengthAdmits (ownedAt grown (w.below [Layout.len])) i := by
  have path : FromTyped cells "Slots<u64>" (.one w) [index] :=
    PathTyped.index (tc := cells) (b := "Slots<u64>") (u := "u64") (k := .at 100)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (.nil _)
  have pos : StateProof.PlacesSeen.LookupPosition cells (atIndex 1) index i := by
    change ∀ j : Nat, i = j → 1 = j
    intro j hj
    omega
  exact lookup_kept (xs := []) (ys := []) (rest := []) (x := "x") (y := "y")
    (v := false) (t := "Slots<u64>") (part := part) (w := w) (r := index)
    (n := 2) (m := 3) (head := 0) (cap := 4) (a := shared) (b := grown)
    (self := boundary part) (o := point) (val := atIndex 1) (s := shared) (act := act)
    ⟨par "x" [.index "i"], List.mem_append_left _ (List.Mem.head _), rfl, rfl⟩
    ⟨par "y" [.part part], List.mem_append_left _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), rfl, part_read part⟩
    (by decide) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ path pos rfl rfl rfl rfl (by decide)
    rfl rfl (fun _ => ⟨windows, growth⟩) (by omega)

def rangeBoundary (part : WinPart) :=
  bnd [refP "x" "Slots<u64>", refP "y" "Slots<u64>", valP "zero" "u64", valP "i" "u64"]
    [ent .reads "x" [.range "zero" "i"], ent .writes "y" [.measure "len"], ent .writes "y" [.part part]]

/-- The upper end is three, past the length two. The visible first
element still conflicts with a last or filled write. -/
example (part : WinPart) (last : part.holdsLast = true) :
    ¬ CoversApart (fun _ => True) (rangeBoundary part) point ArgumentRuns.values shared act := by
  intro apart
  have out := removal_excludes_range (xs := []) (ys := []) (x := "x") (y := "y")
    (lo := .at 103) (hi := .at 100) (i := 0) (v := false) (t := "Slots<u64>")
    (part := part) (w := w) (n := 2) (head := 0) (cap := 4) apart
    ⟨par "x" [.range "zero" "i"], List.mem_append_left _ (List.Mem.head _), rfl, rfl⟩
    ⟨par "y" [.part part], List.mem_append_left _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))), rfl, part_read part⟩
    (by decide) trivial trivial last ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ rfl rfl (by decide)
    (by decide +kernel) (by decide +kernel)
  exact Nat.not_succ_le_zero 1 out

example (after : CallWritesApartAfter) (frames : FramesAgree) (reach : ParametersReachStorage)
    (windows : WindowComparisonsAtCalls) : OfEntries CallWriteApartAfter :=
  after frames reach windows

/-- Even the live index passes the row comparison but cannot satisfy the
ownership comparison of the two prefixes before the slots. -/
example (b : Body T) (pr : Query T → Bool) :
    rowApart (boundary .next) point ⟨.refParam "x", [index]⟩
      ⟨.refParam "y", [.part "Slots<u64>" .next]⟩ = true ∧
    apartGround cells pr b (atIndex 1) shared act ⟨.refParam "x", [index]⟩
      ⟨.refParam "y", [.part "Slots<u64>" .next]⟩ ≠ true := by
  exact ⟨by decide +kernel, windowSlotsNotGrounded (xs := []) (ys := []) (rest := [])
    (w := w) (a := index) (by rfl) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩⟩

end Growth
end CallReach
