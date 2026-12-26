import Whitefoot.InvariantReads
import Whitefoot.OwnProofs.EntryKeySets
import Whitefoot.OwnProofs.NodeAcceptance

/-!
# What chapter 7's judgment of a read says of the machine (part L8, #2028)

A body lists the read of a binding an invariant makes, and acceptance judged
it (`clause_not_rejected`). So in the state the read is judged in an own-mode
binding is live and a reference has a valid holder (`Usable`,
`usable_of_clean`). Of a machine whose store and trace agree with that state,
an own-mode binding then holds a value and a reference variable a reference
that is valid (`Stands`). It holds

- at a machine where the strand is ready at the node, in the state on entry
  (`stands_ready`);
- where a row has made a node's first events, in the state those leave
  (`stands_at_boundary`), the releases the row leaves to its strand not done.

What the reference refers to is of the symbolic state's type by
`ReferencesSelect`, so nothing here speaks of it.
-/

namespace Kernel
namespace DescribeProof.RootsLive

open RowBoundary

section Judged

variable {Ty : Type}

/-- The analysis's state `a` lets a relation read the binding `x`: an own-mode
one is live, and a reference variable has a valid holder. -/
def Usable (b : Body Ty) (a : AState Ty) (x : String) : Prop :=
  (b.isOwn x = true ∧ x ∈ a.live) ∨ (b.isRef x = true ∧ ∃ h ∈ a.holders, h.name = x ∧ h.invalid = none)

/-- What a machine has of a binding a relation may read. -/
def Stands (s : Store) (t : History) (b : Body Ty) (act : ActId) (x : String) : Prop :=
  (b.isOwn x = true ∧ ∃ v, s.root? (.binding act x) = some (.owned v)) ∨
    (b.isRef x = true ∧ ∃ h ts, s.root? (.binding act x) = some h ∧ h.targets = some ts ∧
      refValid t (.binding act x) = true)

variable [DecidableEq Ty]

/-- A read that is not refused is of a usable binding, where the body declares
the binding as the read takes it. -/
theorem usable_of_clean {c : Ctx Ty} {a : AState Ty} {p : RPlace Ty} (clean : accessRejection c a p = none)
    {m : BindMode} {x : String} (root : p.root = .binding x) (declared : Declares c.body p (some m)) :
    Usable c.body a x := by
  obtain ⟨mode, steps, _⟩ := declared m rfl x root
  obtain ⟨holder, own⟩ := FirstEvent.access clean
  obtain ⟨r, ss⟩ := p
  dsimp only at root steps
  subst root
  subst steps
  cases m with
  | own =>
    have owns : c.body.isOwn x = true := by simp [Body.isOwn, mode]
    exact .inl ⟨owns, own x (by simp [ownRoot, owns])⟩
  | ref =>
    have refs : c.body.isRef x = true := by simp [Body.isRef, mode]
    obtain ⟨h, found, valid⟩ := holder x (by simp [holderOf, refs])
    exact .inr ⟨refs, h, List.mem_of_find?_eq_some found, by simpa using List.find?_some found, valid⟩

/-- A binding usable after scopes end was usable before. -/
theorem usable_of_exit {c : Ctx Ty} {b : Body Ty} {a : AState Ty} {scopes : List (List String)} {x : String}
    (h : Usable b (evStep c a (.scopeExit scopes)).1 x) : Usable b a x := by
  rcases h with ⟨own, live⟩ | ⟨ref, h, mem, name, valid⟩
  · exact .inl ⟨own, scopeExit_live live⟩
  · exact .inr ⟨ref, h, scopeExit_holder mem valid, name, valid⟩

/-- A binding usable where a relation is judged was usable before the scopes
that end before it. -/
theorem usable_before {c : Ctx Ty} {b : Body Ty} {a : AState Ty} {evs : List (Ev Ty)} {r : ClauseRead Ty}
    {x : String} (h : Usable b (clauseState c a evs r) x) :
    Usable b ((evs.take r.after).foldl (fun s e => (evStep c s e).1) a) x := by
  unfold clauseState at h
  dsimp only at h
  split at h
  · exact usable_of_exit h
  · exact h

omit [DecidableEq Ty] in
theorem owned_root {tc : TypeCells Ty} {s : Store} {b : Body Ty} {act : ActId} {a : AState Ty} {x : String}
    (fit : liveFit tc s b act [] a = true) (own : b.isOwn x = true) (live : x ∈ a.live) :
    ∃ v, s.root? (.binding act x) = some (.owned v) := by
  obtain ⟨t, decl⟩ := RowEditEvents.isOwn_decl own
  have here := List.all_eq_true.mp fit x live
  simp only [decl] at here
  exact FirstEvent.owned_fit here

/-- A machine that agrees with a state has what the state says of a usable
binding. -/
theorem stands_of_agrees {tc : TypeCells Ty} {val : Valuation} {s : Store} {t : History} {rootTy : Root → Option Ty}
    {b : Body Ty} {act : ActId} {releasing : List Place} {a : AState Ty} {x : String}
    (agrees : frameAgrees tc val s t rootTy b act [] releasing a = true) (usable : Usable b a x) :
    Stands s t b act x := by
  rcases usable with ⟨own, live⟩ | ⟨ref, h, mem, rfl, valid⟩
  · simp only [frameAgrees, fitsIn, Bool.and_eq_true] at agrees
    exact .inl ⟨own, owned_root agrees.1.1.1.1.1 own live⟩
  · obtain ⟨held, ts, root, targets, _, _, still, _⟩ := holder_of_frameAgrees agrees mem valid
    exact .inr ⟨ref, held, ts, root, targets, still⟩

end Judged

section Machines

variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

/-- At a machine whose strand is ready at the node a read is listed at, judged
in the state on entry, the binding stands. -/
theorem stands_ready {R : Realized C P Ty} {m : Machine P} {s : StrandId} {st : Strand P} {f : Frame P}
    (run : R.AgreedRun m) (running : RunningFrame R.code R.env m s st f) {fn j : Nat} {b : Body Ty} {a : AState Ty}
    (point : R.nodeOf f.point = some (fn, j)) (body : R.prog[fn]? = some b) (state : R.stateAt fn j = some a)
    {x : String} (usable : Usable b a x) : Stands m.store m.trace b f.act x := by
  obtain ⟨callers, stack⟩ := running.2.2.2.2.2
  exact stands_of_agrees (SharesKept.agrees_top run.agree running stack point body state).1 usable

/-- Where a row has made the first events of its node and writes nothing
later, a binding usable in the state they leave stands. -/
theorem stands_at_boundary (d : RowDone C P Ty) {pre : List (Ev Ty)} {s : Store} {prior : List RowEvent}
    (cut : d.boundary pre s prior) (holes : boundaryHoles d.toRowContext pre = []) {x : String}
    (usable : Usable d.b (pre.foldl (fun s e => (evStep d.context s e).1) d.input) x) :
    Stands s (d.m.afterRow d.strand s prior).trace d.b d.f.act x := by
  have sound := boundary_sound d.toRowContext (EntryKeys.entryKeySetsHeld d.toRowContext) (RowShape.endShaped d)
    _ pre s prior rfl cut
  have state : (d.captures pre).input = pre.foldl (fun s e => (evStep d.context s e).1) d.input :=
    (d.toRowRun.capturePositions pre).2.2.1
  rcases usable with ⟨own, live⟩ | ⟨ref, h, mem, rfl, valid⟩
  · have fit := sound.shaped.1
    rw [holes, state] at fit
    exact .inl ⟨own, owned_root fit own live⟩
  · obtain ⟨w, chosen, _⟩ := sound.selected h (by rw [state]; exact mem) valid
    exact .inr ⟨ref, w.held, w.targets, chosen.root, chosen.places, chosen.valid⟩

/-- The scopes a node ends are its last event, which makes no access: the row
has made all its events before them. -/
theorem boundary_before_exit (d : RowRun C P Ty) {pre : List (Ev Ty)} {scopes : List (List String)}
    (split : d.node.evs = pre ++ [.scopeExit scopes]) : d.boundary pre d.store d.events := by
  obtain ⟨_, count, rest⟩ := d.finalBoundary
  refine ⟨⟨_, split.symm⟩, count.trans ?_, rest⟩
  rw [split, (d.capturePositions pre).2.2.2 [.scopeExit scopes]]
  simp [nodeAccessesFrom, evAccesses]

end Machines

end DescribeProof.RootsLive
end Kernel
