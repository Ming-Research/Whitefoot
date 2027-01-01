module

public import Whitefoot.ConcurrencyProof.EntryRoutes
public import Whitefoot.OwnProofs.CallerWrites
public import Whitefoot.OwnProofs.MemberConclusions
public import Whitefoot.SafetyProof.FirstLayers

/-! # An entry's borrows while members run in order [PROG-3, REF-2, SHARE-1]

An execution that has taken no permission is read as a run whose rows realize
the ownership program, members in order included (`MemberConclusions.lean`).
That run's machine has the store and the trace of the execution's, so what it
may write in the storage of the entry's caller (`CallerWrites.caller_events`)
bounds the execution too. The handles of the entry's routes are therefore in
place at its machine, and each keeps its object alive.
-/

@[expose] public section


namespace Kernel.FrozenBorrow

open _root_.Kernel.InOrder _root_.Kernel.InOrder.Numbering

variable {C P Ty : Type} [Code C P] [PointReading P] [DecidableEq Ty] {R : Realized C P Ty} {sizes : Extra}
  {m : Machine P} {b : Body Ty}

omit [PointReading P] in
/-- A run writes the bindings of the entry's caller only under the places the
entry's `writes` entries select. The run may make self-tail calls and owe the
ends of the activations they replace. -/
theorem run_writes {S : SeqRun C P Ty} (reach : S.Reached m) (body : S.prog[0]? = some b)
    (lent : (Code.entryStart (P := P) S.code).caller ≠ []) :
    ∀ e ∈ stepEvents (Machine.start S.code) m,
      CallerWritesUnder (startWrites b (Code.entryStart (P := P) S.code)) e := by
  obtain ⟨new, grows, all⟩ := CallerWrites.caller_events (b := b) reach body ⟨rfl, lent⟩
  have events : stepEvents (Machine.start S.code) m = new := by
    unfold stepEvents
    rw [grows, Array.toList_append, List.toList_toArray,
      show (Machine.start S.code : Machine P).trace.size = (Machine.start S.code : Machine P).trace.toList.length by simp,
      List.drop_left]
  intro e he a kind writes x root
  rw [events] at he
  exact (all e he).writes a kind (fun read => by simp [Access.writes, read] at writes) x root

/-- So does an execution that has taken no permission, whose run has its store
and its trace. -/
theorem serial_writes (reach : (inOrder R sizes m).Reached (InOrder.project (ofExtra sizes) R.nodeOf m))
    (body : R.prog[0]? = some b) (lent : (Code.entryStart (P := P) R.code).caller ≠ []) :
    ∀ e ∈ stepEvents (Machine.start R.code) m,
      CallerWritesUnder (startWrites b (Code.entryStart (P := P) R.code)) e :=
  run_writes (S := inOrder R sizes m) reach body lent

/-- Through a parameter the entry's row names, each frozen object the argument
reaches has a route that keeps it alive for a strand in the root's context, at
every machine such an execution reaches. -/
theorem EntryRoutes.retaining {env : Env} {actor : StrandId}
    (paths : EntryRoutes b (Code.entryStart (P := P) R.code))
    (path : Reaches R.code env (Machine.start R.code) m)
    (reach : (inOrder R sizes m).Reached (InOrder.project (ofExtra sizes) R.nodeOf m))
    (body : R.prog[0]? = some b) (stored : StoredHandlesLive m) (same : Ordinary.Same m actor [])
    {x : String} {t : Ty} {h : Held} (param : (x, t, BindMode.ref) ∈ b.params)
    (arg : (x, h) ∈ (Code.entryStart (P := P) R.code).args) (named : b.row.any (·.path.param == x) = true)
    {p : Place} (at_ : p ∈ h.targets.getD [] ∨ p ∈ h.support.places) {o : ObjId} (root : p.root = .frozen o) :
    Order.Keeps m actor o := by
  obtain ⟨ls, chain⟩ := paths x t h param arg p at_ o root
  rw [named, ite_eq_left rfl] at chain
  exact ⟨ls, chain.retaining path (serial_writes reach body chain.lent) stored same⟩

/-- Every frozen place an entry's reference rests on has its route and layers
at each step up to the first taken permission: the place read, its other
targets, its range base and the key sets that selected it. With
`Order.LoanLayered.each`, one access through the parameter then comes before
the first take on every one of them. -/
theorem Entry.loanLayered {Q : Type} {env : Env} {n : Machine P} {actor : StrandId} {y : Strand P}
    {x : String} {loan : Loan} {o : ObjId} (entry : Entry b (Code.entryStart (P := P) R.code) x loan o)
    (named : b.row.any (·.path.param == x) = true)
    (none : PrefixInduction.Before R.code env NoneTaken n) (taken : StepTaken R.code env n m actor)
    (look : m.strand? actor = some y)
    (reach : (inOrder R sizes m).Reached (InOrder.project (ofExtra sizes) R.nodeOf m))
    (body : R.prog[0]? = some b) (stored : StoredHandlesLive m) (same : Ordinary.Same m actor [])
    (V : Views Q) (den : Denotes Q) : Order.LoanLayered R.code env V den n m actor loan o := by
  have route : ∀ {ls : List Link} {u : ObjId}, EntryChain (Code.entryStart (P := P) R.code)
      (if b.row.any (·.path.param == x) then startWrites b (Code.entryStart (P := P) R.code) else []) ls u →
      Order.Layered R.code env V den n m actor ls u := by
    intro ls u chain
    rw [named, ite_eq_left rfl] at chain
    exact PrefixInduction.layered_of_none none taken look V den
      (chain.retaining taken.1 (serial_writes reach body chain.lent) stored same)
  refine ⟨entry.root, route entry.path, fun d hd u root => ?_⟩
  obtain ⟨i, at_, _, _, chain⟩ := entry.otherPaths d hd
  cases Root.frozen.inj (root.symm.trans at_)
  exact route chain

end Kernel.FrozenBorrow
