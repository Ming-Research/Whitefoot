import Fixtures.Examples
import Whitefoot.ConcurrencyLemmas

/-!
# A window record depends on the order of steps that access nothing in common

A boundary record holds the lengths its operands have when the step makes it.
The step reads them for the record alone and shows no access for it, as the
record adds no memory access and no scheduling edge. In the script here a
started context writes the length beside the return that records it: the two
steps are taken in either order, no two of their accesses overlap, and the
record differs. The stores, the strands and every other event agree, and the
comparison of two orders leaves the records out (`EventsAlike`, `SameStrand`).

Function 2 is a bare return and takes no element. Only this file's
`windowEntry` labels it `take_back`. A linked `take_back` reads the window's
words and writes the length in the row that returns (`Prelude/Storage.lean`),
so it is not independent of a write of that length. The comparison must allow
for the script all the same, since the statements about two orders range over
every `Code`.
-/

namespace Probe.WindowOrder

open Kernel Probe

/-- A script whose function 2 is an application of `take_back` to the window
its parameter `p` refers to. -/
structure Classified where
  script : Script

instance : Code Classified Pt where
  entry c := Code.entry c.script
  rowAt c := Code.rowAt c.script
  windowEntry _ pt resume := if pt == (2, 0) && resume == (0, 2) then some (.takeBack, ["p"], true) else none

private def word (n : Nat) : Owned := .int 64 false n

private def window (len : Nat) : Owned :=
  .agg false 0 (Parts.ofList [some (word len), some (word 2), some (word 0),
    some (.agg false 0 (Parts.ofList [some (u8 1), some (u8 2)]))])

private def w : Place := v ([], 0) "w"
private def lengthWord : Place := { w with path := [Layout.len] }

/-- The root starts a context that writes the length, and calls function 2,
whose row accesses nothing. -/
def lengthBesideReturn : Classified := ⟨⟨[
  [ fun a => .write (v a "w") (.owned (window 2)) (.finish (.start (1, 0) [] none (0, 1))),
    fun a => .finish (.call (2, 0) [("p", .ref (v a "w"))] [] (0, 2)),
    fun _ => .finish (.join (0, 3)),
    fun _ => .finish (.ret [.int 8 false 0]) ],
  [ fun _ => .write lengthWord (.owned (word 1)) (.finish (.goto (1, 1))),
    fun _ => .finish (.ret []) ],
  [ fun _ => .finish (.ret []) ]
]⟩⟩

private def run (sched : List StrandId) : Option (Machine Pt) :=
  sched.foldl (fun m s => m.bind fun x => stepAt lengthBesideReturn ({} : Env).unordered x (.strand s))
    (some (Machine.start lengthBesideReturn))

private def accesses (es : List Event) : List Access :=
  es.filterMap fun e => match e.kind with
    | .access a => some a
    | _ => none

private def records (es : List Event) : List WindowBoundary :=
  es.filterMap fun e => match e.kind with
    | .window b => some b
    | _ => none

private def others (es : List Event) : List Event :=
  es.filter fun e => match e.kind with
    | .window _ => false
    | _ => true

/-- The machine before the two steps, after each and after both. -/
private def square : Option (Machine Pt × Machine Pt × Machine Pt × Machine Pt × Machine Pt) := do
  let before := [[], []]
  return (← run before, ← run (before ++ [[]]), ← run (before ++ [[0]]), ← run (before ++ [[], [0]]),
    ← run (before ++ [[0], []]))

-- The return accesses nothing, and the context writes the length alone.
#guard square.map (fun (m, ma, mb, _, _) => (accesses (stepEvents m ma), accesses (stepEvents m mb))) ==
  some ([], [({ kind := .write, place := lengthWord } : Access)])

-- The return records the length the context left where the context is first.
#guard square.map (fun (_, _, _, mab, mba) =>
    ((records mab.trace.toList).map (·.changes), (records mba.trace.toList).map (·.changes))) ==
  some ([[(⟨w, 2, 0, 2⟩ : WindowExtent)]], [[(⟨w, 1, 0, 2⟩ : WindowExtent)]])

-- Nothing else depends on the order.
#guard square.map (fun (_, _, _, mab, mba) =>
    others (strandEvents mab.trace []) == others (strandEvents mba.trace []) &&
      strandEvents mab.trace [0] == strandEvents mba.trace [0] &&
      mab.store.get? w == mba.store.get? w) == some true

/-! ## What the comparison accepts and rejects -/

private def countOf (l : List Event) (i : Nat) (r : Root) : Nat :=
  ((((unrecorded l).map Event.scopeRoots)[i]?).getD []).count r

private theorem count_none {l : List Event} {i : Nat} {r : Root}
    (h : ∀ rs ∈ (unrecorded l).map Event.scopeRoots, r ∉ rs) : countOf l i r = 0 := by
  unfold countOf
  cases found : ((unrecorded l).map Event.scopeRoots)[i]? with
  | none => rfl
  | some rs => exact List.count_eq_zero.mpr (h rs (List.mem_of_getElem? found))

private theorem count_past {l : List Event} {i : Nat} (r : Root) (h : (unrecorded l).length ≤ i) :
    countOf l i r = 0 := by
  unfold countOf
  rw [List.getElem?_eq_none (by rw [List.length_map]; exact h)]
  rfl

/-- `EventsAlike` bounds neither the position nor the root it counts. Those of
the two lists suffice. -/
instance (l l' : List Event) : Decidable (EventsAlike l l') :=
  decidable_of_iff ((unrecorded l).map Event.key = (unrecorded l').map Event.key ∧
      ∀ i ∈ List.range ((unrecorded l).length + (unrecorded l').length),
        ∀ r ∈ ((unrecorded l).map Event.scopeRoots ++ (unrecorded l').map Event.scopeRoots).flatten,
          countOf l i r = countOf l' i r) <| by
    refine ⟨fun h => ⟨h.1, fun i r => ?_⟩, fun h => ⟨h.1, fun i _ r _ => h.2 i r⟩⟩
    show countOf l i r = countOf l' i r
    by_cases near : i < (unrecorded l).length + (unrecorded l').length
    · by_cases named : r ∈ ((unrecorded l).map Event.scopeRoots ++ (unrecorded l').map Event.scopeRoots).flatten
      · exact h.2 i (List.mem_range.mpr near) r named
      · rw [count_none fun rs hrs hr => named (List.mem_flatten.mpr ⟨rs, List.mem_append_left _ hrs, hr⟩),
          count_none fun rs hrs hr => named (List.mem_flatten.mpr ⟨rs, List.mem_append_right _ hrs, hr⟩)]
    · rw [count_past r (by omega), count_past r (by omega)]

-- The two orders are alike, of each strand, and their events are not equal.
#guard square.map (fun (_, _, _, mab, mba) =>
    [[], [0]].map fun s => decide (EventsAlike (strandEvents mab.trace s) (strandEvents mba.trace s))) ==
  some [true, true]
#guard square.map (fun (_, _, _, mab, mba) => strandEvents mab.trace [] == strandEvents mba.trace []) == some false

private def by_ (k : EvKind) : Event := { strand := [], kind := k, origin := [] }

private def took : Access := { kind := .consume, place := { w with path := Layout.slotPath 1 } }

private def bound (start : Nat) : EvKind :=
  .refBind (.binding ([], 0) "r") [w] { base := some { toPlace := w, start := some start }, selectors := [] }

private def recordOf (len : Nat) : EvKind := .window {
  caller := ([], 0), holders := [], operation := some .takeBack, direct := true
  operands := [w], changes := [⟨w, len, 0, 2⟩] }

private def ends (names : List String) : EvKind := .scopeEnd (names.map (Root.binding ([], 0)))

private def sample : List EvKind := [bound 0, .access took, recordOf 2, ends ["a", "b"]]

private def alikeSample (ks : List EvKind) : Bool := decide (EventsAlike (sample.map by_) (ks.map by_))

-- Another record, none, and another list of holders that keep a taken slot.
#guard alikeSample sample
#guard alikeSample [bound 0, .access took, recordOf 1, ends ["a", "b"]]
#guard alikeSample [bound 0, .access took, ends ["a", "b"]]
#guard alikeSample [bound 0, .access { took with deferred := [w.root] }, recordOf 2, ends ["a", "b"]]
#guard alikeSample [bound 0, .access took, recordOf 2, ends ["b", "a"]]

-- Another kind of access, place, update mark or claim.
#guard !alikeSample [bound 0, .access { took with kind := .write }, recordOf 2, ends ["a", "b"]]
#guard !alikeSample [bound 0, .access { took with place := w }, recordOf 2, ends ["a", "b"]]
#guard !alikeSample [bound 0, .access { took with updateTarget := true }, recordOf 2, ends ["a", "b"]]
#guard !alikeSample [bound 0, .access { took with claim := true }, recordOf 2, ends ["a", "b"]]
-- Another order, a lost event, another start of a range, other roots at a scope's end.
#guard !alikeSample [.access took, bound 0, recordOf 2, ends ["a", "b"]]
#guard !alikeSample [bound 0, recordOf 2, ends ["a", "b"]]
#guard !alikeSample [bound 1, .access took, recordOf 2, ends ["a", "b"]]
#guard !alikeSample [bound 0, .access took, recordOf 2, ends ["a", "a"]]

/-- The changes a strand carries to a return are left out. -/
example (st : Strand Pt) (ws : List (ActId × List WindowExtent)) :
    SameStrand (some { st with windows := ws }) (some st) := rfl

/-- Every other field is compared. -/
theorem strand_fields {x y : Strand Pt} (h : SameStrand (some x) (some y)) :
    x.id = y.id ∧ x.frames = y.frames ∧ x.mode = y.mode ∧ x.pending = y.pending ∧ x.holding = y.holding ∧
      x.readOnly = y.readOnly ∧ x.completed = y.completed ∧ x.member = y.member ∧ x.starter = y.starter ∧
      x.redirect = y.redirect ∧ x.within = y.within ∧ x.withinReadOnly = y.withinReadOnly ∧
      x.resultTo = y.resultTo ∧ x.result = y.result ∧ x.resultRelease = y.resultRelease ∧ x.steps = y.steps := by
  rw [Strand.of_unrecorded (Option.some.inj h)]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

example (st : Strand Pt) : ¬ SameStrand (some { st with steps := st.steps + 1 }) (some st) := fun h =>
  absurd (strand_fields h).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (Nat.succ_ne_self _)

example (st : Strand Pt) (h : st.completed = false) :
    ¬ SameStrand (some { st with completed := true }) (some st) := fun same =>
  absurd ((strand_fields same).2.2.2.2.2.2.1.trans h) Bool.noConfusion

end Probe.WindowOrder
