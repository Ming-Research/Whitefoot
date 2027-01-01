import Fixtures.ProgramEntryPoints
import Fixtures.TrustedStarts
import Fixtures.EntryExhaustion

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

-- Compiled evaluations of the initial call and storage on the same graph
-- as the three acceptance checks. These do not establish SuppliedConfined.
def observations (hidden : Bool) :=
  let p := processGraph
  let choice := (selecting "first").entry
  let a := programReader p choice 64
  let r := project (inputs p choice 64) p
  let tc := r.calls.cells
  let prog := r.calls.points.bodies.prog
  let start := retainedWith tc hidden
  let constants := prog.constants (Code.consts (a.code p))
  let checked := prog[0]?.any fun b =>
    b.params.isEmpty && startCheck tc b start (caller hidden) objectType constants
  (checked, SafetyControls.entryChecked a p start,
    ((a.layout p).supplied (a.entryFrame p start).point).isNone,
    EntryExhaustion.localRow a p start)

#guard observations false == (true, true, true, true)
#guard observations true == (true, true, true, true)

#print axioms formed
#print axioms contents

end ProgramReader.ProcessStorage
