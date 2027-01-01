import Fixtures.ProgramEntryPoints
import Fixtures.TrustedStarts
import Fixtures.EntryExhaustion
import Whitefoot.ReadProgram.ReaderProof

namespace ProgramReader.ProcessStorage
open Kernel Kernel.ReadProgram Kernel.ReadProgram.Fixtures TrustedStarts
open OwnFixture.EntryStartTesting

local instance : DecidableEq Ty := Ty.decEq

def caller (hidden : Bool) (_ : String) : Ty :=
  .prelude "Frozen" [if hidden then .prelude "Shared" [.u64] else .u64]

def objectType (i : Nat) : Ty :=
  if i = 0 then .u64 else .prelude "Shared" [.u64]

/-- Use the reader's cells even in the stored release functions. The
shared-state judgment still has to be supplied for the inner object. -/
theorem formed {tc : TypeCells Ty} {b : Body Ty} {constants : List (String × Ty × Owned)}
    {hidden : Bool} {meets : (Nat → Ty) → Prop}
    (check : startCheck tc b (retainedWith tc hidden) (caller hidden) objectType constants = true)
    (states : meets objectType) :
    StartFormed tc (some b) (retainedWith tc hidden) meets constants := by
  refine startFormed_meets_of_check check ?_ states
  intro i x get
  match i with
  | 0 | 1 => cases hidden <;> cases get <;> rfl
  | _ + 2 => cases hidden <;> cases get

theorem contents (tc : TypeCells Ty) (hidden : Bool) :
    HandleOrigin.FrozenContents (retainedWith tc hidden) ↔ hidden = false := by
  cases hidden with
  | false =>
    refine ⟨fun _ => rfl, ?_⟩
    intro _ i x get _ o mem
    cases i with
    | zero => cases get; cases mem
    | succ => cases get
  | true =>
    constructor
    · intro safe
      exact False.elim (safe 1 _ rfl rfl ([], 0) List.mem_cons_self 0 _ rfl rfl rfl)
    · intro bad
      cases bad

/-- Check the whole function list, including the linked exit_status host.
The empty application table also rules out supplied resume points. -/
def confinedCheck (r : Parallel) : Bool :=
  r.outer.apps.isEmpty && r.calls.functions.all fun f => f.body.isSome || f.host

theorem confined (r : Parallel) (ok : confinedCheck r = true) :
    SuppliedConfined r.code r.calls.functions (r.calls.points.layout r.built r.outer) := by
  obtain ⟨empty, bodies⟩ := Bool.and_eq_true_iff.mp ok
  have nil : r.outer.apps = [] := List.isEmpty_iff.mp empty
  constructor
  · intro pt supplied
    apply False.elim
    apply supplied
    cases h : Prelude.LinkedPoints.linkedAt pt <;> simp [Points.layout, pointLayout, h, nil]
  · intro name f found missing ordinary
    unfold Prog.fn? at found
    have present := List.all_eq_true.mp bodies f (List.mem_of_find?_eq_some found)
    simp [missing, ordinary] at present

/-- Only object zero of the hidden case is shared. Check its integer
against the actual chapter setting, including any carried invariants. -/
def stateCheck (I : ChapterInput) : Bool :=
  typedHeld I.chapterSetting (.owned (.int 64 false 7)) (MT.owned Ty.u64) &&
    (I.chapterSetting.carries (MT.owned Ty.u64)).isEmpty

theorem states (I : ChapterInput) (tc : TypeCells Ty) (hidden : Bool)
    (h : I.chapterSetting.History) (store : Store) (ok : stateCheck I = true) :
    StatesMeet (σ := I.chapterSetting) MT.ownedTy? h store (retainedWith tc hidden) objectType := by
  intro i x get kind ty eq
  match i with
  | 0 =>
    cases hidden with
    | false => cases get; cases kind
    | true =>
      cases get
      change MT.ownedTy? ty = some Ty.u64 at eq
      cases ty with
      | owned t =>
        change some t = some Ty.u64 at eq
        cases eq
        obtain ⟨typed, empty⟩ := Bool.and_eq_true_iff.mp ok
        refine ⟨typed, ?_⟩
        intro c mem
        rw [List.isEmpty_iff.mp empty] at mem
        cases mem
      | ref | unread => cases eq
  | 1 => cases hidden <;> cases get; cases kind
  | _ + 2 => cases hidden <;> cases get

def observe (g : ReadProgram.Given) (p : SourceProgram) (hidden : Bool) :=
  let a := reader g p.stdRoot
  let r := project g p
  let tc := r.calls.cells
  let prog := r.calls.points.bodies.prog
  let start := retainedWith tc hidden
  let constants := prog.constants (Code.consts (a.code p))
  let checked := prog[0]?.any fun b =>
    b.params.isEmpty && startCheck tc b start (caller hidden) objectType constants
  (checked && stateCheck r.input, confinedCheck r, SafetyControls.entryChecked a p start,
    ((a.layout p).supplied (a.entryFrame p start).point).isNone,
    EntryExhaustion.localRow a p start)

-- Keep the reader projection fixed while transporting the code equality.
attribute [local irreducible] ReadProgram.project

private theorem reader_confined (g : ReadProgram.Given) (p : SourceProgram)
    (ok : confinedCheck (project g p) = true) :
    SuppliedConfined ((reader g p.stdRoot).code p) ((reader g p.stdRoot).functions p)
      ((reader g p.stdRoot).layout p) := by
  rw [actual_code]
  exact confined (project g p) ok

/-- The checks refer to one projection. This implication does not use
compiled evaluation as a proof of either the checks or acceptance. -/
theorem original_start (g : ReadProgram.Given) (p : SourceProgram) (hidden : Bool) (permits : HostPermits)
    (historyOK : permits [])
    (ok : observe g p hidden = (true, true, true, true, true)) :
    EntryExhaustion.Original (reader g p.stdRoot) permits p
      (retainedWith (project g p).calls.cells hidden) := by
  let r := project g p
  let a := reader g p.stdRoot
  have initial : permits (Kernel.history (a.startOf p (retainedWith r.calls.cells hidden)).trace) := by
    cases hidden <;> exact historyOK
  let m := a.startOf p (retainedWith r.calls.cells hidden)
  simp only [observe, Prod.mk.injEq, Bool.and_eq_true] at ok
  obtain ⟨⟨storage, state⟩, bound, entry, ordinary, row⟩ := ok
  refine EntryExhaustion.original entry ?_
    initial (reader_confined g p bound) (Option.isNone_iff_eq_none.mp ordinary) row
  obtain ⟨b, get, check⟩ := (Option.any_eq_true _ _).mp storage
  have body : ((reader g p.stdRoot).bodies p)[0]? = some b := get
  rw [body]
  exact formed (Bool.and_eq_true_iff.mp check).2
    (states r.input r.calls.cells hidden (a.history p m.trace) m.store state)

theorem trusted_iff (g : ReadProgram.Given) (p : SourceProgram) (hidden : Bool) (permits : HostPermits)
    (historyOK : permits [])
    (ok : observe g p hidden = (true, true, true, true, true)) :
    (reader g p.stdRoot).TrustedBase permits p EntryExhaustion.env
      (retainedWith (project g p).calls.cells hidden) ↔ hidden = false := by
  let r := project g p
  constructor
  · intro base
    exact (contents r.calls.cells hidden).mp base.frozen
  intro scalar
  exact (original_start g p hidden permits historyOK ok).trusted ((contents r.calls.cells hidden).mpr scalar)

/-- This is a conditional result about initial storage, independent of
source acceptance. It makes no claim about executions after the first step. -/
theorem hidden_initial (g : ReadProgram.Given) (p : SourceProgram) (permits : HostPermits)
    (historyOK : permits [])
    (ok : observe g p true = (true, true, true, true, true)) :
    let a := reader g p.stdRoot
    let start := retainedWith (project g p).calls.cells true
    EntryExhaustion.Original a permits p start ∧
      ¬ FrozenHoldsNoShared (a.startOf p start) := by
  refine ⟨original_start g p true permits historyOK ok, ?_⟩
  intro safe
  have bad := safe (.frozen ([], 1)) (.owned (.handle ([], 0))) rfl ⟨([], 1), Or.inl rfl⟩
  exact Bool.false_ne_true bad.symm

-- The second entry initializes a local before calling exit_status.
def observations (name : String) (hidden : Bool) :=
  observe (inputs processGraph (selecting name).entry 64) processGraph hidden

#eval show IO Unit from do
  for hidden in [false, true] do
    let direct := observations "first" hidden
    let actual := observations "second" hidden
    let (storage, confinedOK, entry, ordinary, _) := direct
    unless storage && confinedOK && entry && ordinary && actual == (true, true, true, true, true) do
      throw <| IO.userError s!"hidden={hidden}, (storage, confinement, entry, unsupplied, local row), first={reprStr direct}, second={reprStr actual}"

#print axioms hidden_initial
#print axioms original_start
#print axioms trusted_iff
#print axioms confined
#print axioms formed
#print axioms contents

end ProgramReader.ProcessStorage
