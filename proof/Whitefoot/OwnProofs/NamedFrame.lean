module

public import Whitefoot.OwnProofs.NamedRows

/-! # Realizing the source reading of an ordered row

The access evidence is indexed by the original prefix. The construct
still owes the control, releases, writes and sources of formations.
-/

@[expose] public section


namespace Kernel.NamedRows

open MemberSelections

variable {T : Type} [DecidableEq T] {g : Root → Root} {ok : Held → Prop}
  {D : String → Control SourcePt → Prop} {C : Control SourcePt → Control SourcePt → Prop}
  {R : StrandReach} {entry source : Store} {r u : Row SourcePt} {locate : String → ActId}

def Checks.input (d : Checks T) (g : Root → Root) (ok : Held → Prop) (locate : String → ActId)
    (entry now : Store) (prior : List RowEvent) (a : Access) : Prop :=
  ∃ dests sa, d.dests = dests.map (Place.renamed g) ∧
    d.static[(RowEvent.accesses prior).length]? = some sa ∧
    a.kind = sa.kind ∧ a.updateTarget = sa.updateTarget ∧
    (a.updateTarget = true → dests = [a.place]) ∧
    LocatedAt d.c.tc d.v entry now locate d.act a sa ∧
    ∀ viewed, NamedAs g ok now viewed → d.before (RowEvent.accesses prior).length = some viewed →
      Checks.Operand d.c d.v entry now (d.types viewed) (d.judged g prior viewed) g locate d.act prior a sa

theorem Checks.checked (d : Checks T) (pair : NamedRows g ok D C R entry d.entry r u)
    (eq : ∀ n, g (.binding (locate n) n) = .binding d.act n)
    {row now prior a value} (past : RowPrefix R r entry row now prior)
    (attempt : row.attempt R = .access a value)
    (point : SourcePt) (before : d.before = u.storeBefore R point d.entry)
    (data : d.input g ok locate entry now prior a) :
    d.one (prior.map (RowEvent.renamed g)) (a.renamed g) := by
  obtain ⟨dests, sa, dest, at_, kind, mark, target, hit, operand⟩ := data
  exact (d.atAttempt pair eq past attempt point before dests dest sa at_ kind mark target hit operand).1

variable {tc : TypeCells T} {v : Valuation} {prog : OwnProgram T} {nodes : NodeMap SourcePt T}
  {pr : Nat → Nat → Query T → Bool} {fn j : Nat} {f : Frame SourcePt} {rest : List (Frame SourcePt)}
  {c : Ctx T} {st : AState T} {node : Node T}

theorem frame (pair : NamedRows g ok D C R entry source r u)
    (eq : ∀ n, g (.binding (locate n) n) = .binding f.readAct n)
    (at_ : nodeAt? tc prog pr fn j = some (c, st, node))
    {final es ctl} (ran : execRow R r entry [] = .ok final es ctl)
    (count : (RowEvent.accesses es).length = (nodeAccesses (keyWidths v) c st node.evs).length)
    {started : Nat} {result : Store} {raw control : Control SourcePt}
    (sourceRun : execRow R u source [] = .ok result (es.map (RowEvent.renamed g)) raw)
    (read : MemberControl.read result c.body fn nodes f rest started node raw = some control)
    (each : ∀ {row now prior a added next after}, RowPrefix R r entry row now prior →
      RowAdvance R row now a added next after → execRow R next after (prior ++ added) = .ok final es ctl →
      Checks.input ⟨c, v, source, u.storeBefore R f.point source,
        stackRootTy prog nodes (readFrames nodes (f :: rest)), f.readAct, control.pendingDest,
        nodeAccesses (keyWidths v) c st node.evs⟩ g ok locate entry now prior a)
    (crossings : completedCrossings c v source (u.storeBefore R f.point source) f.readAct
      (RowEvent.accesses (es.map (RowEvent.renamed g)))
      (nodeAccesses (keyWidths v) c st node.evs) none = true)
    (claims : ((es.map (RowEvent.renamed g)).all fun
      | .access a value => !a.claim || ((value.bind Held.targets).isNone &&
          !node.evs.any (fun e => e.boundRefs.any fun x => a.place == Place.binding f.readAct x))
      | .refBind .. => true) = true)
    (matchesCtl : controlMatches c fn prog nodes v st node.evs result f.readAct control = true)
    (leaves : stepLeaves c prog v source f.readAct (u.storeBefore R f.point source) st node
      result (es.map (RowEvent.renamed g)) control = true)
    (sources : rowSources c prog v source (stackRootTy prog nodes (readFrames nodes (f :: rest)))
      f.readAct (u.storeBefore R f.point source) ⟨st, 0, 0, []⟩ node.evs = true) :
    frameRealizes tc v prog nodes pr fn j source (u.storeBefore R f.point source) f rest started
      (execRow R u source []) = true := by
  let d : Checks T := ⟨c, v, source, u.storeBefore R f.point source,
    stackRootTy prog nodes (readFrames nodes (f :: rest)), f.readAct, control.pendingDest,
    nodeAccesses (keyWidths v) c st node.evs⟩
  have checks := d.complete g ran count (by
    intro row now prior a added next after past move finish
    obtain ⟨_, attempted, _⟩ := move.attempted
    exact d.checked pair eq past attempted f.point rfl (each past move finish)) crossings
  rw [sourceRun]
  simp only [frameRealizes, frameRealizesAt, at_, Option.any_some, seenResult, read, Option.map_some,
    stepRealizesAt, stepActs, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨claims, checks.1⟩, checks.2⟩, matchesCtl⟩, leaves⟩, sources⟩

/-- The successful source result in frame comes from the same row
simulation, including the final store. -/
theorem successful (pair : NamedRows g ok D C R entry source r u)
    {final es ctl} (ran : execRow R r entry [] = .ok final es ctl) :
    ∃ result raw, execRow R u source [] = .ok result (es.map (RowEvent.renamed g)) raw ∧
      NamedAs g ok final result ∧ C ctl raw := by
  have both := pair.along.run pair.names pair.inj pair.owned pair.plain [] pair.seen
  rw [ran, List.map_nil] at both
  cases h : execRow R u source [] <;> rw [h] at both <;> cases both
  exact ⟨_, _, rfl, by assumption, by assumption⟩

/-- The next attempted access may be the first failure. No RowAdvance
is needed here. The source of a write and of a claim are checked separately. -/
theorem attempted (pair : NamedRows g ok D C R entry source r u)
    (eq : ∀ n, g (.binding (locate n) n) = .binding f.readAct n)
    {row now prior a value} (past : RowPrefix R r entry row now prior)
    (attempt : row.attempt R = .access a value)
    (data : Checks.input ⟨c, v, source, u.storeBefore R f.point source,
      stackRootTy prog nodes (readFrames nodes (f :: rest)), f.readAct, [a.place.renamed g],
      nodeAccesses (keyWidths v) c st node.evs⟩ g ok locate entry now prior a)
    (other : let before := u.storeBefore R f.point source
             let acc := prior.map (RowEvent.renamed g)
             let k := (RowEvent.accesses acc).length
             let rt := stackRootTy prog nodes (readFrames nodes (f :: rest))
             let write := nodeWriteAt (keyWidths v) c before (RowEvent.accesses acc) 0 0 st node.evs k
             recordsFollow c.tc v source f.readAct (nodeCaptures c v f.readAct before st node.evs) acc = true ∧
             rowSourcesTo c prog v source rt f.readAct before k ⟨st, 0, 0, []⟩ node.evs = true ∧
             variantsHeldTo (keyWidths v) c before (RowEvent.accesses acc) 0 0 st node.evs = true ∧
             (∀ viewed, before k = some viewed → completedCrossings c v source before f.readAct (RowEvent.accesses acc)
               (nodeAccesses (keyWidths v) c st node.evs) (some viewed) = true) ∧
             (∀ sa, (nodeAccesses (keyWidths v) c st node.evs)[k]? = some sa → (!a.claim || sa.isWord) = true) ∧
             ((value.map (Held.renamed g)).all fun w => write.any (·.stores c.tc w)) = true ∧
             (((row.claimed R now).map (Held.renamed g)).all fun w => write.any (·.stores c.tc w)) = true) :
    ∃ src viewed, RowPrefix R u source src viewed (prior.map (RowEvent.renamed g)) ∧
      attemptRealizes c prog nodes R (readFrames nodes (f :: rest)) v source f.readAct
        (u.storeBefore R f.point source) st node src viewed (prior.map (RowEvent.renamed g)) = true := by
  let d : Checks T := ⟨c, v, source, u.storeBefore R f.point source,
    stackRootTy prog nodes (readFrames nodes (f :: rest)), f.readAct, [a.place.renamed g],
    nodeAccesses (keyWidths v) c st node.evs⟩
  obtain ⟨sa, store, at_, before, hm, hh⟩ := d.checked pair eq past attempt f.point rfl data
  obtain ⟨src, viewed, pre, cut⟩ := pair.atPrefix past
  have same : viewed = store := Option.some.inj ((pre.storeBefore (point := f.point)).symm.trans before)
  subst store
  obtain ⟨records, sources, variants, crossings, claim, write, claimed⟩ := other
  refine ⟨src, viewed, pre, ?_⟩
  simp only [attemptRealizes, cut.attempt attempt, cut.claimed, Bool.and_eq_true]
  refine ⟨⟨⟨⟨records, sources⟩, variants⟩, crossings _ (pre.storeBefore (point := f.point))⟩, ?_⟩
  exact (Option.any_eq_true _ _).mpr ⟨sa, at_, by
    simp only [Bool.and_eq_true]
    exact ⟨⟨⟨⟨claim sa at_, hm⟩, hh⟩, write⟩, claimed⟩⟩

#print axioms attempted
#print axioms frame
#print axioms successful

end Kernel.NamedRows
