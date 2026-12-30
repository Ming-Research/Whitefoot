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

/-- Neither entry binding can reach a frozen root. Both are admitted
by the constant branch of startSelects, irrespective of the type table. -/
theorem constantShape {T : Type} [DecidableEq T] (tc : TypeCells T)
    (body : Body T) (ty : T) (params : body.params = [("bytes", ty, .ref)]) :
    Receives [("bytes", ty, true)] entry.args ∧ StartFormed tc (some body) entry ∧
    rangesWellFormed { roots := entry.roots } = false := by
  have same : ∀ x h, (x, h) ∈ entry.args → h = bad := by
    intro x h mem
    simp only [entry, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at mem
    rcases mem with ⟨_, eq⟩ | ⟨_, eq⟩ <;> exact eq
  refine ⟨⟨rfl, rfl⟩, ⟨OwnFixture.EntryArguments.formed_of_check (by decide +kernel), ?_, ?_⟩, rfl⟩
  · intro _ _ x _ h _ mem p hp _ frozen
    rw [same x h mem] at hp
    change p ∈ [base.below [0]] ∨ p ∈ [base] at hp
    rcases hp with h | h <;> obtain rfl := List.mem_singleton.mp h <;> cases frozen
  · refine ⟨fun _ => ty, fun _ => ty, ⟨?_, ?_, ?_, ?_⟩, trivial⟩
    · intro i obj get
      simp [entry] at get
    · intro x v mem
      cases mem
    · intro b eq x t mem
      cases eq
      simp [params] at mem
    · intro _ _ x _ _ h mem
      rw [same x h mem]
      rfl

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

/-- The entry checks see a read-only argument and a typed u64. They
do not compare the selected path with the physical slot path. -/
theorem constantEntry :
    Receives sig.params entry.args ∧ EntryMeets input.chapterSetting sig arrival ∧
    WritesNoFrozen input.chapterSetting sig arrival ∧ StartFormed input.cells (some body) entry ∧
    passedRefsOutside machine.store entry.act = true ∧ rangesWellFormed machine.store = false := by
  have checked : meetsChecked sig entry.args arrival = true := by decide +kernel
  obtain ⟨names, meets⟩ := meets_of_checked checked
  exact ⟨names, meets, writesChecked_iff.mp (by decide +kernel),
    (constantShape input.cells body (Ty.run false Ty.u64) rfl).2.1,
    by decide +kernel, by decide +kernel⟩

#print axioms constantEntry

/-- Even checking the signature and the shared object condition of
the trusted entry leaves the slot shape unconstrained. -/
theorem constantEntryStates (own : input.chapterSetting.Ty → Option Ty) :
    sig.formed = true ∧ Receives sig.params entry.args ∧
    EntryMeets input.chapterSetting sig arrival ∧ WritesNoFrozen input.chapterSetting sig arrival ∧
    StartFormed input.cells (some body) entry
      (StatesMeet (σ := input.chapterSetting) own arrival.history machine.store entry) ∧
    heldWellFormed machine.store entry.act = false := by
  obtain ⟨names, meets, writes, formed, outside, ranges⟩ := constantEntry
  obtain ⟨caller, objects, typed, _⟩ := formed.typed
  refine ⟨by decide +kernel, names, meets, writes,
    ⟨formed.formed, formed.kept, caller, objects, typed, ?_⟩, ?_⟩
  · intro i x get
    simp [entry] at get
  · rw [heldWellFormed, outside, ranges]
    rfl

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
