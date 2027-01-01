import Fixtures.ChapterSetting
import Fixtures.SafetyControls
import Fixtures.EntryArguments

/-!
# The entry's comparison of a selection with a write (PROG-3, EFF-5)

The caller passes &table[keys] and a writable reference to keys or spare.
Both sets are empty. The selection has no slot, but still depends on keys.
This checks the entry conditions on matching signatures, rows and storage,
independently of the acceptance of a whole source program. A third input
records a dependency on a vacant slot. No ordinary formation produced it.
-/

namespace EntrySelectors
open Kernel Kernel.SafetyControls

local instance : DecidableEq Ty := Ty.decEq

def input : ChapterInput :=
  { ChapterSettingCases.input with rowWrites := fun _ => [("out", { path := [] })] }

def view := Ty.prelude "Entries" [Ty.u8]

def sig : EntrySig input.chapterSetting where
  fn := "main"
  params := [("es", MT.ref (.one view), true), ("out", MT.ref (.one keySetTy), true)]
  ranges := [("es", .run)]
  contract := { params := ["es", "out"], result := "result", requires := [], ensures := [] }
  ctx := {}

def body : Body Ty where
  params := [("es", view, .ref), ("out", keySetTy, .ref)]
  row := [⟨.writes, ⟨"out", []⟩⟩]

def here (x : String) := Place.binding ([], 0) x
def keys : Prelude.KeySet := {}
inductive Trial where
  | same | other | vacant

def vacantSlot := (here "sets").below [Layout.slots, 0]

def selection (trial : Trial) :=
  (Sel.entries (here "table") keys).capture [match trial with | .vacant => vacantSlot | _ => here "keys"]

def start (trial : Trial) : EntryStart :=
  let out := Held.ref (here (match trial with | .same => "keys" | _ => "spare"))
  let es := selection trial
  { caller := [("table", .emptyMap 0), ("keys", keys.owned), ("spare", keys.owned),
               ("sets", ChapterSettingCases.storage 0 1 0 [none])]
    args := [("es", es), ("out", out), (entryName "es", es), (entryName "out", out)] }

def machine (trial : Trial) := Machine.startAt () [] (start trial)

def arrival (trial : Trial) : ArrivalAt input.chapterSetting :=
  let m := machine trial
  { store := m.store, entry := m.store, history := ValidityDigest.ofTrace m.trace
    place := placesAt m.store [] (start trial).act referentBinding, took := fun _ => none }

def callerTy (x : String) :=
  if x == "table" then Ty.prelude "ConcurrentHashMap" [Ty.u8]
  else if x == "sets" then Ty.prelude "Slots" [keySetTy] [.lit 1]
  else keySetTy

theorem supplied (trial : Trial) :
    Receives sig.params (start trial).args ∧ EntryMeets input.chapterSetting sig (arrival trial) ∧
    WritesNoFrozen input.chapterSetting sig (arrival trial) ∧
    StartFormed input.cells (some body) (start trial) := by
  have checked : meetsChecked sig (start trial).args (arrival trial) = true := by
    cases trial <;> decide +kernel
  obtain ⟨names, meets⟩ := meets_of_checked checked
  refine ⟨names, meets, writesChecked_iff.mp ?_, ?_⟩
  · cases trial <;> decide +kernel
  have formed : (start trial).Formed := OwnFixture.EntryArguments.formed_of_check (by
    cases trial <;> decide +kernel)
  refine ⟨formed, ?_, callerTy, fun _ => Ty.u8, ⟨?_, ?_, ?_, ?_⟩, trivial⟩
  · intro b _ x _ h _ arg p mem o eq
    have ok := formed.refs (x, h) arg p mem
    rw [eq] at ok
    obtain ⟨i, z, _, get, _⟩ := ok
    simp [start] at get
  · intro i x get
    simp [start] at get
  · intro x v mem
    simp only [start, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at mem
    rcases mem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      cases trial <;> decide +kernel
  · intro b eq x t mem
    cases eq
    simp [body] at mem
  · intro b eq x t mem h arg
    cases eq
    have all : body.params.all (fun p => (start trial).args.all fun a =>
        a.1 != p.1 || startSelects input.cells [] (start trial) callerTy (fun _ => Ty.u8) body p.1 p.2.1 a.2) = true := by
      cases trial <;> decide +kernel
    simpa using List.all_eq_true.mp (List.all_eq_true.mp all (x, t, .ref) mem) (x, h) arg

example : ¬ entryKeysApart (machine .same).store body (start .same).act := by
  intro apart
  have miss := (apart (here "keys") ⟨("es", view, .ref), by simp [body], selection .same, rfl,
    List.mem_singleton_self _⟩).2 ⟨.writes, ⟨"out", []⟩⟩ (by simp [body]) rfl (here "keys") (by decide +kernel)
  exact Bool.false_ne_true miss.symm

example : entryKeysApart (machine .other).store body (start .other).act := by
  rintro q ⟨x, mem, e, get, key⟩
  rcases List.mem_cons.mp mem with rfl | tail
  · change some (selection .other) = some e at get
    cases get
    change q ∈ [here "keys"] at key
    obtain rfl := List.mem_singleton.mp key
    refine ⟨rfl, ?_⟩
    intro row member _ p hp
    obtain rfl := List.mem_singleton.mp member
    change p ∈ [here "spare"] at hp
    obtain rfl := List.mem_singleton.mp hp
    decide +kernel
  · obtain rfl := List.mem_singleton.mp tail
    change some (Held.ref (here "spare")) = some e at get
    cases get
    cases key

example : selectorRootsLive (fun _ => false) (machine .other).store (selection .other) = true := by decide +kernel

example : (machine .vacant).store.get? vacantSlot = none ∧
    selectorRootsLive (fun _ => false) (machine .vacant).store (selection .vacant) = false := by decide +kernel

end EntrySelectors
