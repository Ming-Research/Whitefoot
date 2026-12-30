import Whitefoot.CallProof.ReturnBindings
import Whitefoot.OwnProofs.ReferenceTracking

/-!
# The last binding read at an ordered return

The declaration and range classification belong to one variable of one
body. The last binding belongs to its actual holder. Replacing that
binding starts a new record even if the variable had no value on entry.
The record concerns the kind read, independently of validity for use.
-/

namespace Kernel.DescribeProof.Loop

variable {T : Type} {b : Body T} {runs : String → Option Bool} {x : String}
  {v : Held} {own : ActId} {tr : History} {t u : Store} {e : Event}

/-- Keep the selection of the last write, including the base of an
empty range. Do not require a node at the member's return. -/
def ReturnRecord (b : Body T) (runs : String → Option Bool) (own : ActId) (x : String) (tr : History) : Prop :=
  (∃ ty, b.decl? x = some (ty, .ref)) ∧
    ∃ i ts support z, lastBind tr (.binding own x) = some (i, ts, support) ∧
      recordSel ts support.base = some z ∧ z.run? = runs x

theorem ReturnRecord.keep {later : History} (old : ReturnRecord b runs own x tr)
    (same : lastBind later (.binding own x) = lastBind tr (.binding own x)) :
    ReturnRecord b runs own x later := by
  obtain ⟨decl, i, ts, support, z, last, sel, kind⟩ := old
  exact ⟨decl, i, ts, support, z, same.trans last, sel, kind⟩

/-- An installed copy, a declaration, a reassignment and a write from
an inner member all record the selection of the value they write. -/
theorem ReturnValue.bind {ts : List Place} (value : ReturnValue b runs x v)
    (targets : v.targets = some ts) (event : e.kind = .refBind (.binding own x) ts v.support)
    (before : History) : ReturnRecord b runs own x (before.push e) := by
  obtain ⟨decl, z, sel, kind⟩ := value
  refine ⟨decl, before.size, ts, v.support, z, ?_, (WritableStates.record_sel targets).trans sel, kind⟩
  simp [Creation.last_push, event]

/-- Logging identifies the actual selection even when the target will
leave with the activation and the write must be skipped. -/
theorem ReturnRecord.value (record : ReturnRecord b runs own x tr) (log : ExitHistory.Logged t tr)
    (get : t.root? (.binding own x) = some v) (ref : v.targets.isSome = true) : ReturnValue b runs x v := by
  obtain ⟨decl, i, ts, support, z, last, sel, kind⟩ := record
  obtain ⟨places, targets⟩ := Option.isSome_iff_exists.mp ref
  obtain ⟨_, _, logged, _⟩ := log _ v places get targets
  have eq := last.symm.trans logged
  simp only [Option.some.injEq, Prod.mk.injEq] at eq
  obtain ⟨_, rfl, rfl⟩ := eq
  exact ⟨decl, z, (WritableStates.record_sel targets).symm.trans sel, kind⟩

variable {prog : OwnProgram T} {table : Nat → String → Option Bool}
  {start : List (String × Held)} {fn j : Nat} {node : Node T}

/-- A declaration or assignment. The place is resolved at this event,
not by reading the destination before its first assignment. -/
theorem ReturnValue.formRef {p : RPlace T} {z : Sel}
    (formed : referencesFormed prog table start = true)
    (body : prog[fn]? = some b) (atNode : b.nodes[j]? = some node)
    (event : Ev.formRef x p ∈ node.evs) (decl : ∃ ty, b.decl? x = some (ty, .ref))
    (sel : v.sel? = some z) (resolved : z.run? = placeRun (table fn) p) :
    ReturnValue b (table fn) x v := by
  have check : (placeRun (table fn) p == table fn x) = true :=
    ReferenceKinds.events_formed formed body atNode _ event
  exact ⟨decl, z, sel, resolved.trans (beq_iff_eq.mp check)⟩

/-- An inner member changes the classification evidence of the outer
binding only when it actually writes. An outer value is not required
before the first write. -/
theorem Handed.ownerValue {w : MemberAt} {ns : List String} (h : Handed w own ns t u)
    (mem : x ∈ ns)
    (inner : ∀ a, t.root? (.binding own x) = some a → ReturnValue b runs x a)
    (old : ∀ a, t.root? (.binding (w.owner own x) x) = some a → ReturnValue b runs x a)
    (get : u.root? (.binding (w.owner own x) x) = some v) : ReturnValue b runs x v := by
  obtain ⟨a, read, final⟩ := h.result x mem
  rw [final] at get
  split at get
  · exact old v get
  · cases get
    exact inner _ read

#print axioms ReturnRecord.value
#print axioms ReturnValue.formRef
#print axioms Handed.ownerValue

end Kernel.DescribeProof.Loop
