module

public import Whitefoot.ReferenceDeliveryProof
public import Whitefoot.ConcurrencyProof.JoinLaunch

/-! # Addressing reference deliveries by the launch that created them

An entry has the same origin and index whether it occupies a frame on the
starter or runs on a child strand. The lookup uses the suffix added by the
actual launch, also when an earlier execution reached the same source site.
-/

@[expose] public section


namespace Kernel
namespace Launch

private theorem lookupRecord (o : StrandId) (site : Nat) (taken : Bool) (d k len j : Nat)
    (lt : j < len) :
    (records o site taken d k len).lookup (o ++ [d + j]) = some ⟨o, site, k + j, taken⟩ := by
  induction len generalizing d k j with
  | zero => omega
  | succ len ih =>
    cases j with
    | zero => simp [records]
    | succ j =>
      rw [records, List.lookup]
      split
      · rename_i eq
        simp at eq
      rw [show d + j.succ = d + 1 + j by omega, show k + j.succ = k + 1 + j by omega]
      exact ih _ _ _ (by omega)

variable {P : Type} {m n : Machine P} {t parent : Strand P} {o : StrandId} {taken : Bool}
  {es : Entries P} {extra : Args} {store : Store} {evs : List RowEvent} {born : List (Strand P)}

theorem Launched.address (launch : Launched m n t o taken es extra store evs parent born)
    {j : Nat} {e : P × Args} (entry : es[j]? = some e) :
    let z := o ++ [(m.counts o).started + j]
    let added := n.members.drop m.members.length
    firstAmong added (z, 0) = true ∧ added.lookup z = some ⟨o, (m.counts o).sites, j, taken⟩ := by
  obtain ⟨_, batch, _, members, _⟩ := launch.batch
  have same : (prepare m t.id o store evs).members = m.members :=
    FrameSample.afterRow_members _ _ _ _
  have lt := (List.getElem?_eq_some_iff.mp entry).1
  dsimp only
  rw [members, batch.members, same, preparedCount, List.drop_left]
  refine ⟨?_, ?_⟩
  · have found := recordAt o (m.counts o).sites taken (m.counts o).started 0 es.length j lt
    exact Bool.and_eq_true_iff.mpr ⟨rfl, List.any_eq_true.mpr
      ⟨_, List.mem_of_getElem? found, beq_self_eq_true _⟩⟩
  · simpa only [Nat.zero_add] using lookupRecord o (m.counts o).sites taken (m.counts o).started 0 es.length j lt

end Launch

namespace Ledger
open Launch

variable {c : Started SiteCode} {env : Env} {m n : Machine SourcePt} {L : Ledger}
  {t : Strand SourcePt} {f : Frame SourcePt} {fs : List (Frame SourcePt)}
  {store : Store} {evs : List RowEvent} {es : Entries SourcePt} {cells : List Cell} {next : SourcePt}
  {j : Nat} {e : SourcePt × Args}

/-- The initial waiting position of an indexed entry. In order the starter
is below the entire group, not necessarily adjacent to this entry. -/
def WaitingAtBirth (n : Machine SourcePt) (t : Strand SourcePt) (f : Frame SourcePt)
    (fs : List (Frame SourcePt)) (cells : List Cell) (next : SourcePt)
    (taken : Bool) (j d : Nat) (e : SourcePt × Args) : Prop :=
  if taken then
    ∃ ids, n.strand? t.id = some { tick t with mode := .joining ids cells next } ∧
      ids[j]? = some (f.origin ++ [d]) ∧
      n.strand? (f.origin ++ [d]) = some (childStrand t.id f.origin cells t.reach d e)
  else
    ∃ group, n.strand? t.id = some { tick t with frames := group ++ { f with point := next } :: fs } ∧
      group[j]? = some (childFrame f.origin d e)

theorem launchPosition (past : Followed c env m L)
    (run : Running c env m t f fs store evs (.overlap es cells next))
    (step : stepBy c env m t.id = some n) (entry : es[j]? = some e) :
    let d := (m.counts f.origin).started + j
    let z := f.origin ++ [d]
    let taken := env.overlap f.origin (m.counts f.origin).sites
    let added := n.members.drop m.members.length
    (z, 0) ∉ m.store.acts ∧ firstAmong added (z, 0) = true ∧
      added.lookup z = some ⟨f.origin, (m.counts f.origin).sites, j, taken⟩ ∧
      WaitingAtBirth n t f fs cells next taken j d e := by
  have valid := reachedValid past.reached
  dsimp only
  cases choice : env.overlap f.origin (m.counts f.origin).sites with
  | false =>
    have address := (orderedExact run choice step).address entry
    obtain ⟨installed, parent⟩ := orderedLaunch valid run choice step
    exact ⟨(installed.entry j e entry).2.1, address.1, address.2, _, parent,
      columnAt (childFrame f.origin) _ entry⟩
  | true =>
    have launch := takenExact run choice step
    have parent := launch.parentAt (List.mem_of_find?_eq_some run.lookup) rfl
    obtain ⟨installed, _, child⟩ := takenLaunch valid run choice step parent rfl
    have address := launch.address entry
    exact ⟨(installed.entry j e entry).2.1, address.1, address.2, _, parent,
      columnAt (childId f.origin) _ entry, child j e entry⟩

/-- The source entry and the machine's member number agree at the
transition where the obligation is created. A counted site uses the same
body for each index, but a distinct key and child activation. -/
theorem atLaunchEntry (past : Followed c env m L)
    (run : Running c env m t f fs store evs (.overlap es cells next))
    (step : stepBy c env m t.id = some n) (live : n.ended = none) (entry : es[j]? = some e)
    {site : SourceSite} (here : c.code.siteAt f.point = some site)
    {fn : SourceFn} (found : c.code.base.source.fn? site.fn = some fn)
    {member : SoloMember} (source : site.solo[if site.form == .run then j else 0]? = some member) :
    let d := (m.counts f.origin).started + j
    let a : ActId := (f.origin ++ [d], 0)
    let taken := env.overlap f.origin (m.counts f.origin).sites
    let key : MemberKey := ⟨f.origin, (m.counts f.origin).sites, j, taken⟩
    let out := (FnReads.of c.code.base.params c.code.base.source fn).outputs member
    let after := L.step c.code m (.strand t.id) n
    let input := L.atLaunch c.code.base.params c.code.base.source f
    WaitingAtBirth n t f fs cells next taken j d e ∧
      after.refs a = input.refs f.act ∧ after.headers a = input.headers f.act ∧
      (∀ k, after.saved a k = false) ∧
      after.owed a = (if out.isEmpty then none else some ⟨key, f.act, out⟩) := by
  obtain ⟨fresh, first, lookup, position⟩ := launchPosition past run step entry
  have name := List.find?_some here
  simp only [Bool.and_eq_true, beq_iff_eq] at name
  have frame : rowFrame? m (.strand t.id) = some f := by
    simp [rowFrame?, run.lookup, run.empty, run.mode, run.frames]
  have flow : flowOf c.code.base.params c.code.base.source f.point =
      some (RefFlow.of (.of c.code.base.params c.code.base.source fn)) := by
    unfold flowOf
    rw [← name.1.1, found]
    rfl
  obtain ⟨refs, headers, saved, owed⟩ := atBirth (L := L) live frame flow fresh first
  dsimp only
  unfold atLaunch
  rw [flow]
  refine ⟨position, refs, headers, saved, owed.trans ?_⟩
  simp only [SiteCode.delivery, beq_self_eq_true, ↓reduceIte, lookup, here, found, source]

/-- An outstanding delivery in a live activation can disappear only at
its own hand-back row. This includes steps of nested and sibling groups. -/
theorem owed_until_return {a : ActId} {d : ReferenceDelivery} {src : StepSource}
    (owed : L.owed a = some d) (alive : a ∈ m.store.acts)
    (cleared : (L.step c.code m src n).owed a ≠ some d) :
    ∃ g v, rowFrame? m src = some g ∧ g.act = a ∧ c.code.siteAt g.point = none ∧
      g.point.caller = some (.member v) ∧ c.code.hasMember v = true ∧ g.point.phase = memberReturnPhase := by
  unfold step stepIn stepFrame at cleared
  split at cleared
  · cases frame : rowFrame? m src with
    | none => simp [frame, owed] at cleared
    | some g =>
      rw [frame] at cleared
      dsimp only at cleared
      split at cleared
      · simp [alive, owed] at cleared
      · dsimp only at cleared
        rw [ite_eq_left alive] at cleared
        unfold row at cleared
        split at cleared
        · split at cleared <;> exact (cleared owed).elim
        · rename_i away
          split at cleared
          · rename_i v role
            split at cleared
            · rename_i ret
              obtain ⟨valid, last⟩ := Bool.and_eq_true_iff.mp ret
              have same : g.act = a := by
                by_cases eq : g.act = a
                · exact eq
                · split at cleared
                  · simp [deliver, Ne.symm eq, owed] at cleared
                  · exact (cleared owed).elim
              exact ⟨g, v, rfl, same, away, role, valid, eq_of_beq last⟩
            · exact (cleared owed).elim
          · exact (cleared owed).elim
  · exact (cleared owed).elim

end Ledger

#print axioms Ledger.atLaunchEntry
#print axioms Ledger.owed_until_return

end Kernel
