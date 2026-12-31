import Whitefoot.SafetyProof.HostEntry
import Fixtures.ProgramStates
import Fixtures.SafetyControls
import Fixtures.EntryArguments
import Fixtures.ChapterSetting
import Whitefoot.StartTyped
import Whitefoot.OwnStatements

namespace Probe.HostEntry
open Kernel

private def base : Place := ⟨.constant "data", []⟩
private def slot := base.below (Layout.slotPath 0)
private def bad : Held := .range base.run [base.below [0]] []
private def entry : EntryStart := { args := [("bytes", bad), (entryName "bytes", bad)] }

/-- The bad selection has the right names and alias, but cannot pass
placement under any typing of the constants or caller. -/
theorem constantShape {T : Type} [DecidableEq T] (tc : TypeCells T)
    (body : Body T) (ty : T) (params : body.params = [("bytes", ty, .ref)])
    (constants : List (String × T × Owned)) (meets : (Nat → T) → Prop) :
    Receives [("bytes", ty, true)] entry.args ∧ entry.Formed ∧ FrozenKept body entry ∧
    ¬ StartFormed tc (some body) entry meets constants := by
  refine ⟨⟨rfl, rfl⟩, OwnFixture.EntryArguments.formed_of_check (by decide +kernel), ?_, ?_⟩
  · intro x _ h _ mem p hp _ frozen
    have same : h = bad := by
      simp only [entry, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at mem
      rcases mem with ⟨_, eq⟩ | ⟨_, eq⟩ <;> exact eq
    rw [same] at hp
    change p ∈ [base.below [0]] ∨ p ∈ [base] at hp
    rcases hp with h | h <;> obtain rfl := List.mem_singleton.mp h <;> cases frozen
  · intro formed
    have impossible := MemberEntry.receivedRanges formed
      (params := [("bytes", ty, true)]) ⟨rfl, rfl⟩ (by rw [params]; rfl)
      (x := entryName "bytes") (h := bad) (List.mem_cons_of_mem _ List.mem_cons_self)
      base.root
    change false = true at impossible
    cases impossible

/-- A singleton selection of the length word of an array of u64 has
the element type and is covered by its base. The physical slot test
still rejects it. This does not assert acceptance of an entry program. -/
private def constantStore : Store :=
  { roots := [(base.root, .owned (.fullArray [u64V 7]))] }

private def captured (h : Held) : Bool :=
  captureTyped SafetyControls.rangeSetting (MT.owned (.run false (.int 64 false)))
    (some .contiguous) constantStore base h

#guard captured (.range base.run [slot] [])
#guard captured bad
#guard !rangeHeldOk (base.root, bad)
#guard !captured (.range base.run [slot, slot] [])

open SafetyControls
local instance : DecidableEq Ty := Ty.decEq

private def input := ChapterSettingCases.input
private def body : Body Ty where
  params := [("bytes", Ty.run false Ty.u64, .ref)]

private def sig : EntrySig input.chapterSetting where
  fn := "main"
  params := [("bytes", MT.ref (.run false Ty.u64), true)]
  ranges := [("bytes", .contiguous)]
  ctx := { params := [("bytes", MT.ref (.run false Ty.u64))] }
  contract := { params := ["bytes"], result := "result", requires := [], ensures := [] }

private def machine := Machine.startAt () [("data", .fullArray [u64V 7])] entry
private def arrival : ArrivalAt input.chapterSetting :=
  { store := machine.store, entry := machine.store, history := ValidityDigest.ofTrace machine.trace
    place := placesAt machine.store [] entry.act referentBinding, took := fun _ => none }

private def constants : List (String × Ty × Owned) :=
  [("data", Ty.prelude "Array" [Ty.u64] [.lit 1], .fullArray [u64V 7])]

private def placed (es : List Place) : Bool :=
  startSelects input.cells constants entry (fun _ => .u64) (fun _ => .u64)
    body "bytes" (.run false .u64) (.range base.run es [])

#guard placed []
#guard placed [slot]
#guard !placed [slot, slot]
#guard !placed [base.below [0]]

/-- Capture sees a typed word and no write. The separate placement
check rejects this argument, including with the array installed. -/
theorem constantEntryStates (own : input.chapterSetting.Ty → Option Ty) :
    sig.formed = true ∧ Receives sig.params entry.args ∧
    EntryMeets input.chapterSetting sig arrival ∧ WritesNoFrozen input.chapterSetting sig arrival ∧
    passedRefsOutside machine.store entry.act = true ∧ rangesWellFormed machine.store = false ∧
    (¬ StartFormed input.cells (some body) entry
      (StatesMeet (σ := input.chapterSetting) own arrival.history machine.store entry) constants) ∧
    heldWellFormed machine.store entry.act = false := by
  have checked : meetsChecked sig entry.args arrival = true := by decide +kernel
  obtain ⟨names, meets⟩ := meets_of_checked checked
  exact ⟨by decide +kernel, names, meets, writesChecked_iff.mp (by decide +kernel),
    by decide +kernel, by decide +kernel,
    (constantShape input.cells body (Ty.run false Ty.u64) rfl constants _).2.2.2,
    by decide +kernel⟩

#print axioms constantEntryStates

private def other (es : List Place) : Store :=
  { roots := [(.binding ([1], 0) "range", .range base.run es [])] }

#guard heldWellFormed (other []) ([], 0)
#guard heldWellFormed (other [slot]) ([], 0)
#guard passedRefsOutside (other [slot, slot]) ([], 0)
#guard !heldWellFormed (other [slot, slot]) ([], 0)
#guard !heldWellFormed (other [base.below [0]]) ([], 0)

private def localPlace := Place.binding ([], 0) "local"
private def argument (h : Held) : Store := { roots := [(.binding ([], 0) "$inbytes", h)] }

#guard !passedRefsOutside (argument (.range localPlace.run [] [])) ([], 0)
#guard !passedRefsOutside (argument (.range base.run [] [localPlace])) ([], 0)
#guard !passedRefsOutside (argument (.ref localPlace [])) ([], 0)

end Probe.HostEntry

namespace Kernel.ReadProgram.Fixtures
open SafetyControls

/-- Read the constant and entry signature together. The bad selection
is supplied by the entry caller, so no source expression indexes a
descriptor word. -/
private def rangeEntry := bundle
  "const data: Array<u64, 1> = [7_u64];\nfn main(bytes: &[u64]) -> result: unit pure {\n  return unit;\n}\n"

private def checkConstantSlot (install : Bool) (path : List Nat) : Option (Bool × Bool × Bool) := do
  let b := builtOf given rangeEntry
  let o := outerOf b
  let .ok points := readPointsChecked b o [] | none
  let prm := points.code.base.params
  let input := chapterInput b o prm
  let f ← b.source.fn? "main"
  let sig ← (stateParams b o prm input).entry f
  let [c] := b.constants | none
  let name := constantName c.id
  let base : Place := ⟨.constant name, []⟩
  let h := Held.range base.run [base.below path] []
  let start : EntryStart := { args := [("bytes", h), (entryName "bytes", h)] }
  let m := if install then Machine.startAt (Code.entry points.code) [(name, c.value)] start
    else startWith points.code start
  let a : ArrivalAt input.chapterSetting :=
    { store := m.store, entry := m.store, history := ValidityDigest.ofTrace m.trace
      place := placesAt m.store [] start.act referentBinding, took := fun _ => none }
  return (sig.formed && OwnFixture.EntryArguments.formedCheck start,
    meetsChecked sig start.args a && writesChecked sig a, rangesWellFormed m.store)

#guard typingRefusals rangeEntry == []
#guard checkConstantSlot true (Layout.slotPath 0) == some (true, true, true)
#guard checkConstantSlot true [0] == some (true, true, false)

#guard checkConstantSlot false (Layout.slotPath 0) == some (true, false, true)
#guard checkConstantSlot false [0] == some (true, false, false)

end Kernel.ReadProgram.Fixtures
