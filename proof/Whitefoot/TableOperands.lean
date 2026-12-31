module

public import Whitefoot.WriteActs
public import Whitefoot.WindowRecords

/-! # The operands read at a table call (#2263)

The symbolic call lists reference operands in contract order. The effect
view substitutes paths by argument number, including value arguments in
that count. A range input need not be written at all. -/

@[expose] public section


namespace Kernel

/-- The declaration names the operand itself or a part of its window.
An entry naming only a measure stops too far down. -/
def RowRegion.atWindow (r : RowRegion) : Prop :=
  r.path = [] ∧ r.suffix = [] ∧ r.rest = [] ∧ (r.selection = .whole ∨ ∃ part, r.selection = .window part)

namespace WindowRecords

theorem windowRef_written {op : WinOp} {x : String} {i : Nat} (mem : (x, i) ∈ windowRefs op) :
    ∃ r, (x, r) ∈ windowWrites op ∧ r.atWindow := by
  let matchesWindow := fun (r : RowRegion) =>
    (r.path.isEmpty && r.suffix.isEmpty && r.rest.isEmpty) && match r.selection with
      | .whole | .window _ => true
      | _ => false
  have checked : (windowRefs op).all (fun a =>
      (windowWrites op).any fun w => w.1 == a.1 && matchesWindow w.2) = true := by
    unfold matchesWindow
    cases op <;> decide
  obtain ⟨⟨y, r⟩, member, hit⟩ := List.any_eq_true.mp (List.all_eq_true.mp checked (x, i) mem)
  obtain ⟨name, shape⟩ := Bool.and_eq_true_iff.mp hit
  have eq : y = x := eq_of_beq name
  subst y
  obtain ⟨both, kind⟩ := Bool.and_eq_true_iff.mp shape
  obtain ⟨both, rest⟩ := Bool.and_eq_true_iff.mp both
  obtain ⟨path, suffix⟩ := Bool.and_eq_true_iff.mp both
  refine ⟨r, member, List.isEmpty_iff.mp path, List.isEmpty_iff.mp suffix, List.isEmpty_iff.mp rest, ?_⟩
  change (match r.selection with | .whole | .window _ => true | _ => false) = true at kind
  cases sel : r.selection <;> simp [sel] at kind ⊢

end WindowRecords

/-- Keep the ordinal and the name that actually selected this argument. -/
def CallInfo.tableOperand {σ : StateSetting} (info : CallInfo σ) (st : State σ)
    (i : Nat) (x ref : String) (t : RefTarget) : Prop :=
  info.contract.params[i]? = some x ∧ info.refs.lookup x = some ref ∧
    t ∈ st.targetsOf st.nodes.length (st.canon ref)

/-- A table declaration either takes a run here or writes this operand. -/
def TableOperandsListed {σ : StateSetting} (calls : List (SPt × Option (State σ) × CallInfo σ)) : Prop :=
  ∀ p st info, (p, some st, info) ∈ calls → ∀ op, σ.rowOp info.callee = some op →
    ∀ i x ref t, info.tableOperand st i x ref t →
      t.capture.isRun = true ∨ ∃ r, (x, r) ∈ σ.rowWrites info.callee ∧ r.atWindow

/-- The static prefix of the actual must already occur on the symbolic
target. In particular a saved prefix cannot justify one more field. -/
def CodePath.tablePrefix (path : CodePath) (d : FormalReads) (t : RefTarget) : Prop :=
  path.root = .refParam d.parameter ∧ staticSteps path.steps <+: t.path.map SStep.code

/-- The declaration and argument as read at the very same call. An indirect
call can rename a parameter or cover a part by the entire operand. -/
def TablePathsListed {σ : StateSetting} {T K : Type}
    (calls : List (SPt × Option (State σ) × CallInfo σ))
    (fns : List SourceFn) (nodeOf : SourcePt → Option (Nat × Nat)) (prog : Prog T K)
    (states : String → Nat → OverlapAt T) (vm : ViewMap) : Prop :=
  ∀ p st info, (p, some st, info) ∈ calls → ∀ op, σ.rowOp info.callee = some op →
    ∀ i x ref t, info.tableOperand st i x ref t → ∀ d, st.formal? t.root = some d →
    ∀ r, (x, r) ∈ σ.rowWrites info.callee → r.atWindow →
    ∀ g ∈ fns, p.fn = g.name → ∀ fn entry, nodeOf (entryOf g) = some (fn, entry) →
    ∃ pt j caller b n o site dests boundary paths path e,
      SPt.of pt = p ∧ nodeOf pt = some (fn, j) ∧ viewAt prog states vm fn j = some (caller, b, n, o) ∧
      n < b.nodes.length ∧ b.node n = .call site dests ∧ boundaryOf prog site.callee = some boundary ∧
      site.args[i]? = some (.ref paths) ∧ path ∈ paths ∧ CodePath.tablePrefix path d t ∧
      e ∈ boundary.row ∧ e.cat = .writes ∧ boundary.params.findIdx? (·.name == e.root) = some i ∧
      (e.steps = [] ∨ ∃ part, e.steps = [.part part] ∧ r.code = some [.part part])

end Kernel
