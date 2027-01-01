module

public import Whitefoot.EntryBindings
public import Whitefoot.OwnProofs.RowCreate

/-! # Comparing writes with saved selector dependencies -/

@[expose] public section


namespace Kernel.EntryBindings

variable {C P T : Type} [Code C P] {c : C} {b : Body T}

/-- Isolate the remaining comparison after ownership of the selector
root has been established. All writes count, including the same argument's. -/
theorem keys_iff :
    entryKeysApart (Machine.start c : Machine P).store b (Code.entryStart c).act ↔
    ∀ q, EntryKey (Machine.start c : Machine P).store b (Code.entryStart c).act q →
      ∀ p ∈ writeEntryPlaces (Machine.start c : Machine P).store b (Code.entryStart c).act,
        p.covers q = false := by
  constructor
  · intro apart q key p mem
    obtain ⟨e, he, part⟩ := List.mem_flatMap.mp mem
    split at part
    · rename_i write
      exact (apart q key).2 e he (beq_iff_eq.mp write) p part
    · cases part
  · intro miss q key
    refine ⟨key.outside_start, fun e he write p part => miss q key p ?_⟩
    exact List.mem_flatMap.mpr ⟨e, he, by simpa [write] using part⟩

end Kernel.EntryBindings

namespace Kernel.EntryBindings

variable {C P T U : Type} [Code C P] {c : C} {b : Body T}

/-- No saved binding can be found under the entry activation. A caller
with bindings has a separate activation, even for a nullary entry. -/
theorem no_saved (plain : ∀ x h, (x, h) ∈ (Code.entryStart (P := P) c).args → machineName x = false)
    (y : String) :
    (Machine.start c : Machine P).store.root? (.binding (Code.entryStart c).act (entryName y)) = none := by
  apply Machine.start_root?_none _ (fun _ eq => by cases eq)
  intro h held
  generalize eq : Root.binding (Code.entryStart (P := P) c).act (entryName y) = r at held
  cases held with
  | arg mem =>
    have ordinary := plain _ _ mem
    rw [← (Root.binding.inj eq).2, Creation.entry_machine] at ordinary
    cases ordinary
  | caller mem =>
    have act := EntryStart.act_of_caller (s := Code.entryStart (P := P) c) (List.mem_map.mpr ⟨_, mem, rfl⟩)
    rw [act] at eq
    cases eq
  | object => exact ObjKind.root_ne_binding _ _ _ _ eq.symm

/-- The process signature discharges the stack and argument checks for
any root map. It places no restriction on objects the caller retains. -/
theorem arguments [DecidableEq T] {tc : TypeCells T} {ct : String → T} {ot : Nat → T}
    {constants : List (String × T × Owned)} {ps : List (String × U × Bool)}
    {inputs : T} {prog : OwnProgram T} (rt : Root → Option T)
    (typed : StartTyped tc (some b) constants (Code.entryStart (P := P) c) ct ot)
    (shape : processParams inputs b.params) (modes : sameModes ps b.params)
    (received : Receives ps (Code.entryStart c).args)
    (plain : ∀ x t, (x, t, BindMode.own) ∈ b.params → machineName x = false)
    (rows : rowsOnRefParams prog = true) (member : b ∈ prog) :
    EntryStackRoots (Code.entryStart (P := P) c) ∧
    writeEntryPlaces (Machine.start c : Machine P).store b (Code.entryStart c).act = [] ∧
    EntryArguments tc (Machine.start c : Machine P).store rt b (Code.entryStart c).act
      (Code.entryStart c).args := by
  have row := process_row shape rows member
  have empty : writeEntryPlaces (Machine.start c : Machine P).store b (Code.entryStart c).act = [] := by
    simp [writeEntryPlaces, row]
  have noRef : ∀ x t, (x, t, BindMode.ref) ∈ b.params → False := by
    rcases shape with none | ⟨x, single⟩
    · simp [none]
    · simp [single]
  have owned : ∀ x h, (x, h) ∈ (Code.entryStart (P := P) c).args →
      machineName x = false ∧ ∃ v, h = .owned v := by
    intro x h mem
    rcases process_args shape modes received typed with ⟨_, args⟩ | ⟨y, v, params, args, _⟩
    · rw [args] at mem; cases mem
    · rw [args] at mem
      cases List.mem_singleton.mp mem
      exact ⟨plain _ inputs (by simp [params]), v, rfl⟩
  obtain ⟨names, copies, _⟩ := of_received modes received typed
  refine ⟨?_, empty, names, copies, ?_, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro x h mem ref
    obtain ⟨v, rfl⟩ := (owned x h mem).2
    cases ref
  · exact fun x t h => (noRef x t h).elim
  · intro x t hp
    obtain ⟨v, arg, check⟩ := typed.args b rfl x t hp
    exact ⟨v, arg, startValue_fits check⟩
  · exact fun x t h => (noRef x t h).elim
  · exact fun x t h => (noRef x t h).elim
  · exact fun x t h => (noRef x t h).elim
  · simp [rowsApartHeld, row]
  · rintro q ⟨x, _, h, lookup, _⟩
    rw [no_saved (c := c) (P := P) (fun y a mem => (owned y a mem).1)] at lookup
    cases lookup
  · simp [empty]
  · simp [empty]

end Kernel.EntryBindings
