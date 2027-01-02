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

/-- Transport only the body lookup, before instantiating the dependent
reader fields. All objects use the release walk of these same cells. -/
theorem formed {tc : TypeCells Ty} {b : Body Ty} {constants : List (String × Ty × Owned)}
    {s : EntryStart} {ct : String → Ty} {ot : Nat → Ty} {meets : (Nat → Ty) → Prop}
    {first : Option (Body Ty)} (body : first = some b)
    (check : startCheck tc b s ct ot constants = true)
    (walks : ∀ i x, s.objects[i]? = some x → x.walk = releaseWalk tc (ot i))
    (states : meets ot) : StartFormed tc first s meets constants := by
  subst first
  exact startFormed_meets_of_check check walks states

theorem retainedWalks (tc : TypeCells Ty) (hidden : Bool) :
    ∀ i x, (retainedWith tc hidden).objects[i]? = some x → x.walk = releaseWalk tc (objectType i) := by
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

def observeStart (g : ReadProgram.Given) (p : SourceProgram) (start : EntryStart)
    (ct : String → Ty) (ot : Nat → Ty) (stateOK : Bool) :=
  let a := reader g p.stdRoot
  let r := project g p
  let tc := r.calls.cells
  let prog := r.calls.points.bodies.prog
  let constants := prog.constants (Code.consts (a.code p))
  let checked := prog[0]?.any fun b =>
    b.params.isEmpty && startCheck tc b start ct ot constants
  (checked && stateOK, confinedCheck r, SafetyControls.entryChecked a p start,
    ((a.layout p).supplied (a.entryFrame p start).point).isNone,
    EntryExhaustion.localRow a p start)

def observe (g : ReadProgram.Given) (p : SourceProgram) (hidden : Bool) :=
  let r := project g p
  observeStart g p (retainedWith r.calls.cells hidden) (caller hidden) objectType (stateCheck r.input)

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
theorem original_of_checks (g : ReadProgram.Given) (p : SourceProgram) (permits : HostPermits)
    (s : EntryStart) (ct : String → Ty) (ot : Nat → Ty) (stateOK : Bool)
    (historyOK : permits (Kernel.history ((reader g p.stdRoot).startOf p s).trace))
    (walks : ∀ i x, s.objects[i]? = some x → x.walk = releaseWalk (project g p).calls.cells (ot i))
    (valid : stateOK = true →
      let a := reader g p.stdRoot
      let m := a.startOf p s
      StatesMeet (σ := (project g p).input.chapterSetting) MT.ownedTy? (a.history p m.trace) m.store s ot)
    (ok : observeStart g p s ct ot stateOK = (true, true, true, true, true)) :
    EntryExhaustion.Original (reader g p.stdRoot) permits p s := by
  simp only [observeStart, Prod.mk.injEq, Bool.and_eq_true] at ok
  obtain ⟨⟨storage, state⟩, bound, entry, ordinary, row⟩ := ok
  refine EntryExhaustion.original entry ?_
    historyOK (reader_confined g p bound) (Option.isNone_iff_eq_none.mp ordinary) row
  obtain ⟨b, get, check⟩ := (Option.any_eq_true _ _).mp storage
  exact formed (first := (project g p).calls.points.bodies.prog[0]?)
    (meets := StatesMeet (σ := (project g p).input.chapterSetting) MT.ownedTy?
    ((reader g p.stdRoot).history p ((reader g p.stdRoot).startOf p s).trace)
    ((reader g p.stdRoot).startOf p s).store s) get (Bool.and_eq_true_iff.mp check).2 walks (valid state)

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
  exact original_of_checks g p permits (retainedWith r.calls.cells hidden) (caller hidden)
    objectType (stateCheck r.input) initial (retainedWalks r.calls.cells hidden)
    (states r.input r.calls.cells hidden (a.history p m.trace) m.store) ok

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

namespace Parts
open TrustedStarts.InitialObjects

def callerType (word : Bool) (_ : String) := Ty.prelude "Frozen" [retainedPart word]

def contentType (word : Bool) (i : Nat) :=
  if i = 0 then retainedPart word else Ty.prelude "DecisionState" []

/-- A table recording the actual shared-access cell cannot certify
this frozen content type, regardless of the other instances checked. -/
theorem refused (word : Bool) (inv : Inventory) {tc : TypeCells Ty}
    {table : TypeTable} {number : Ty → Nat} {valid : Ty → Prop} {decision : Ty}
    (agree : HandleTypeAgreement tc table number valid decision)
    (cell : (table.facts (number (retainedPart word))).sharedAccess =
      (rowOf inv (retainedPart word)).shared.filled) :
    ¬ FrozenTypeCases table number valid (retainedPart word) := by
  intro checked
  apply HandleOrigin.frozen_root agree checked
  rw [cell]
  cases word <;> rfl

def check (g : ReadProgram.Given) (p : SourceProgram) (word : Bool) :=
  observeStart g p (partStart (project g p).calls.cells word) (callerType word) (contentType word) true

private theorem walks (tc : TypeCells Ty) (word : Bool) :
    ∀ i x, (partStart tc word).objects[i]? = some x → x.walk = releaseWalk tc (contentType word i) := by
  intro i x get
  match i with
  | 0 | 1 => cases word <;> cases get <;> rfl
  | _ + 2 => cases word <;> cases get

/-- Neither start has a shared object. A word object and a host handle
therefore need a separate creation check even under the value exclusion. -/
theorem trusted (g : ReadProgram.Given) (p : SourceProgram) (word : Bool)
    (permits : HostPermits) (historyOK : permits [])
    (ok : check g p word = (true, true, true, true, true)) :
    (reader g p.stdRoot).TrustedBase permits p EntryExhaustion.env
      (partStart (project g p).calls.cells word) := by
  let tc := (project g p).calls.cells
  refine EntryExhaustion.Original.trusted ?_ (partContents tc word)
  refine original_of_checks g p permits (partStart tc word) (callerType word)
    (contentType word) true ?_ (walks tc word) ?_ ok
  · cases word <;> exact historyOK
  · intro _
    dsimp only
    intro i x get shared
    match i with
    | 0 | 1 => cases word <;> cases get <;> cases shared
    | _ + 2 => cases word <;> cases get

/-- Exhibit one typing of this retained storage, without claiming that
it is unique. Object zero has the type used in the startup check. A
faithful sharing table cannot certify that type for frozen creation. -/
theorem checked_part (g : ReadProgram.Given) (p : SourceProgram) (word : Bool)
    (permits : HostPermits) (historyOK : permits [])
    (pass : checksPass (reader g p.stdRoot) p = true)
    (ok : check g p word = (true, true, true, true, true)) :
    let a := reader g p.stdRoot
    let r := project g p
    let s := partStart r.calls.cells word
    let prog := r.calls.points.bodies.prog
    a.Accepts p ∧ a.TrustedBase permits p EntryExhaustion.env s ∧
    StartTyped r.calls.cells prog[0]? (prog.constants (Code.consts (a.code p))) s
      (callerType word) (contentType word) ∧
    ∀ table number valid decision,
      HandleTypeAgreement r.calls.cells table number valid decision →
      (table.facts (number (contentType word 0))).sharedAccess =
        (rowOf r.built.inv (contentType word 0)).shared.filled →
      ¬ FrozenTypeCases table number valid (contentType word 0) := by
  intro a r s prog
  refine ⟨Kernel.ReadProgram.accepts pass, trusted g p word permits historyOK ok, ?_, ?_⟩
  · simp only [check, observeStart, Prod.mk.injEq, Bool.and_eq_true] at ok
    have storage := ok.1.1
    obtain ⟨b, get, test⟩ := (Option.any_eq_true _ _).mp storage
    have first : prog[0]? = some b := get
    rw [first]
    exact (checked_start (Bool.and_eq_true_iff.mp test).2 (walks r.calls.cells word)).2.2
  · intro table number valid decision agree cell
    exact refused word r.built.inv agree cell

#eval show IO Unit from do
  let g := inputs processGraph (selecting "second").entry 64
  for word in [false, true] do
    let actual := check g processGraph word
    unless actual == (true, true, true, true, true) do
      throw <| IO.userError s!"word={word}, (storage, confinement, entry, unsupplied, local row) = {reprStr actual}"

#print axioms checked_part
#print axioms trusted
#print axioms refused
end Parts

#print axioms hidden_initial
#print axioms original_start
#print axioms trusted_iff
#print axioms confined
#print axioms formed
#print axioms contents

end ProgramReader.ProcessStorage
