module

public import Whitefoot.DescribeProof.RowCalls
public import Whitefoot.DescribeProof.Expressions.InstanceGiven
public import Whitefoot.MemberRowsProof
public import Whitefoot.OwnProofs.CutRow

@[expose] public section


namespace Kernel.MemberEntry

/-- Operands retained by an inversion of the control. The predicate
on the destination and arguments distinguishes a separate result
from an update that puts the first argument back. -/
def HostInvocation (w : MemberAt) (own : ActId) (target : CallTarget)
    (shape : Place → List Held → Prop) (ctl : Control SourcePt) : Prop :=
  ∀ fn args dest ps q, ctl = .host fn args false dest ps q →
    ∃ writes hs xs original next,
      target.kind = .host fn writes false ∧ target.waits = false ∧
      passArgs target.params hs = .ok xs ∧ shape original hs ∧
      (hs.filterMap fun | .owned v => some v | _ => none) = args ∧
      w.place own original = dest ∧
      (writes.flatMap fun x =>
        (((boundArgs (referencesOf target.params) xs).lookup x).bind (·.targets)).getD []).map
          (w.place own) = ps ∧ w.next next = q

variable {w : MemberAt} {own act : ActId} {prm : RowParams} {src : Source} {caller : String}
    {e : Tree} {target : CallTarget} {ts : List Tree} {resume : Option SourcePt}
    {scope : List (String × String)} {fuel : Nat} {r : StrandReach}
    {s t : Store} {events : List RowEvent} {ctl : Control SourcePt}

private theorem invocation {hs : List Held} {dest : Place} {shape : Place → List Held → Prop}
    (found : instanceOf? prm src caller none e = some (target, ts)) (ok : shape dest hs) :
    RowFinishes (fun c => HostInvocation w own target shape (w.control own c))
      (enterTarget (fun q _ => q) target hs dest resume) := by
  apply DescribeProof.finishes_enterTarget found
  · intro _ _ _ _ _ _ _ _ _ _ eq
    cases eq
  · intro fn writes xs next kind pass fn' args d ps q eq
    simp only [MemberAt.control, Control.host.injEq] at eq
    obtain ⟨rfl, values, waits, location, places, after⟩ := eq
    exact ⟨writes, hs, xs, dest, next, kind, waits, pass, ok, values, location, places, after⟩
  · intro _ _ _ _ _ _ _ _ _ eq
    cases eq

theorem targetHostCut {dest : Place}
    (found : instanceOf? prm src caller none e = some (target, ts))
    (path : RowPrefix r (w.row own (targetRow (fun q _ => q) prm src act scope fuel
      target ts dest resume)) s (.finish ctl) t events) :
    HostInvocation w own target (fun p _ => p = dest) ctl := by
  have ran : execRow r _ s [] = .ok t events ctl :=
    (CutRow.path_runs path).trans (by rw [execRow])
  refine own_execRow_finishes (Q := HostInvocation w own target (fun p _ => p = dest)) r ?_ ran
  refine w.row_finishes own (Q := fun c =>
    HostInvocation w own target (fun p _ => p = dest) (w.control own c)) (fun _ h => h) ?_
  exact RowFinishes.of_withAtoms fun _ => invocation found rfl

theorem updateHostCut {stmt : Tree} {u : TargetUpdate}
    (found : targetUpdateOf? prm src caller stmt = some u)
    (path : RowPrefix r (w.row own (targetUpdateRow (fun q _ => q) prm src act scope fuel
      u resume)) s (.finish ctl) t events) :
    ∃ expr first, stmt.kids.find? (·.prod == "expr") = some expr ∧
      instanceOf? prm src caller none expr = some (u.target, first :: u.rest) ∧
      updatedPlace? first = some (u.place, u.moves) ∧
      HostInvocation w own u.target (fun _ hs => ∃ v rest, hs = v :: rest) ctl := by
  obtain ⟨expr, first, atStmt, inst, updated, _⟩ := DescribeProof.CallTaken.target_update found
  refine ⟨expr, first, atStmt, inst, updated, ?_⟩
  have ran : execRow r _ s [] = .ok t events ctl :=
    (CutRow.path_runs path).trans (by rw [execRow])
  refine own_execRow_finishes (Q := HostInvocation w own u.target
    (fun _ hs => ∃ v rest, hs = v :: rest)) r ?_ ran
  refine w.row_finishes own (Q := fun c =>
    HostInvocation w own u.target (fun _ hs => ∃ v rest, hs = v :: rest) (w.control own c))
    (fun _ h => h) ?_
  unfold targetUpdateRow takeUpdated
  refine RowFinishes.of_withPlace fun _ => ?_
  split
  · exact .consume _ _ fun v => RowFinishes.of_withAtoms fun hs => invocation inst ⟨v, hs, rfl⟩
  · exact .read _ _ fun v => RowFinishes.of_withAtoms fun hs => invocation inst ⟨v, hs, rfl⟩

#print axioms targetHostCut
#print axioms updateHostCut

end Kernel.MemberEntry
