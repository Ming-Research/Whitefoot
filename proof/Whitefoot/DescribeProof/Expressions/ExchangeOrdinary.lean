module

public import Whitefoot.DescribeProof.Expressions.ExchangeSecond

/-! # Ordinary exchange operands at the cut between writes [OP-11] -/

@[expose] public section

namespace Kernel.DescribeProof

open StateProof StateProof.Growing StateProof.Extend FormsProof HeldReferences

variable {R : Reader} {src : SourceProgram} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {u : ExchangeSite R src m prior} {w : Witness R} {env : Env} {start : EntryStart}
  {received : start.Formed} {permits : HostPermits} {A : Place → (R.setting src).Ty → Prop}

/-- All shape tests are on the operand before the write. Its path
may be nonempty and both destinations may share a root. -/
theorem ExchangePrefix.ordinary (c : ExchangePrefix u)
    (covered : StepStaysCovered) (formed : AcceptedCodeFormed)
    (h : DescribePremises w permits src env start received)
    (events : ExchangesAtTheirEvents (w.realized src env start received))
    (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m prior)
    (alive : Alive (R.setting src) c.T c.v u.endWalk A)
    {t : RefTarget} (one : (c.T.targetsOf c.T.nodes.length c.ref).filter
      (RefTarget.selected c.v (evalAll (R.setting src) c.v c.T)) = [t])
    (own : c.T.formal? t.root = none) (plain : t.capture = .plain)
    (keys : ∀ g, contentIn (evalAll (R.setting src) c.v c.T) (c.T.canon c.ref) = some g → g.selectors = [])
    (aliases : ∀ name, u.l.through = some name → 1 < (c.T.targetsOf c.T.nodes.length name).length →
      ∀ a ∈ c.T.holdersOf c.ref, ∀ b ∈ c.T.holdersOf c.ref, a.1 ≠ b.1 →
      ∀ loc, u.endWalk.place a.1 = some loc → (R.setting src).refValid u.endWalk.history loc.root = true)
    (temporary : c.T.holdersOf c.ref = [] →
      ((u.endWalk.place c.ref).bind u.endWalk.store.get?).isNone = true ∧
      Tracked (R.setting src) c.T c.v u.endWalk.store A (c.T.canon c.ref) ∧
      ∀ run es ks, contentIn (evalAll (R.setting src) c.v c.T) (c.T.canon c.ref) = some (.range run es ks) →
        ExchangeSlots run.toPlace es) :
    ({u.r with root := none} : PlaceAt).Is (c.T.perform u.c) c.b c.z u.q := by
  obtain ⟨⟨_,_,place⟩,_⟩ := (c.named c.v c.before c.cv).2.2 c.ref c.via
  obtain ⟨_,_,_,content,typed,_⟩ := HeldReferences.through_parts place
  have carry : Carried c.T (c.T.perform u.c) c.v c.z :=
    ⟨(c.edge.formed h.accepts h.reads h.laws).1,c.write.wf.wellFormed,c.write.rooted.adds,
      c.write.rooted.known,fun _ _ => by rw [c.write.rooted.canon],fun _ _ => by rw [c.memo],c.took,c.places⟩
  have same := (filter_carried carry (known_of_content content) (has_of_tyOf typed)).trans one
  apply c.target covered formed h events free so (A := A)
  refine ⟨alive,?_,?_,fun e => (temporary e).1,fun e => (temporary e).2.1,fun e => (temporary e).2.2,?_,?_,?_⟩
  · intro _ g key got mem
    rw [keys g got] at mem
    cases mem
  · intro name other k rv via among skip old was away
    obtain ⟨⟨chosen,only,_⟩,_⟩ := (c.named c.v c.before c.cv).1.2 name via
    have many : 1 < (c.T.targetsOf c.T.nodes.length name).length := by
      cases choices : c.T.targetsOf c.T.nodes.length name with
      | nil => rw [choices] at among; cases among
      | cons first rest =>
        cases rest with
        | cons => simp
        | nil =>
          rw [choices,List.mem_singleton] at among
          subst first
          rw [choices] at only
          simp [skip] at only
    obtain ⟨loc,placed,_⟩ := c.cv.2.2.2.1 rv (List.mem_filter.1 was).1
    exact ⟨rv,was,away,loc,placed,aliases name via many rv was (other.root,k) old (away other among) loc placed⟩
  · intro _ target unique formal
    cases (List.cons.inj (one.symm.trans unique)).1
    exact (formal own).elim
  · intro U target unique _ _ _ d at_
    cases (List.cons.inj (same.symm.trans unique)).1
    unfold U State.formal? at at_
    rw [c.write.rooted.names,c.write.rooted.known] at at_
    cases own.symm.trans at_
  · intro U target unique _ captured
    cases (List.cons.inj (same.symm.trans unique)).1
    exact (captured plain).elim

#print axioms ExchangePrefix.ordinary

end Kernel.DescribeProof
