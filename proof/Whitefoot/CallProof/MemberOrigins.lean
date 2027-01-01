module

public import Whitefoot.CallProof.MemberReleases
public import Whitefoot.CallProof.Members
public import Whitefoot.ConcurrencyProof.MemberHolders

/-! # Activation and node witnesses for an access under a launch [WAIT-2, EFF-2] -/

@[expose] public section


namespace Kernel.CallProof

attribute [local instance] PointReading.own
set_option allowUnsafeReducibility true
attribute [local reducible] Frame.readAct

variable {Q T K : Type} [DecidableEq T] [TypeSys T] [ContractReads K]
  {prog : Prog T K} {c : Started SiteCode} {env : Env} {r : Realization T SourcePt}
  {J : Judges Q} {view : LaunchReading SourcePt Q T} {ms : Nat → Machine SourcePt}
  {p t n : Nat} {s : StrandId} {x : ActId} {a : Access}
  {j : Nat} {st : Strand SourcePt} {g : Frame SourcePt}
  {members : List (SourcePt × List (String × Held))} {cells : List Cell} {next : SourcePt}
  {y : StrandId} {k : MemberKey}

omit [TypeSys T] [ContractReads K] in
/-- The prefix relation alone would allow a started context. Each strand
below this launch is a member, so the chain reaches the initial activation
even for a pending step that has already removed its frame. -/
theorem MemberEndpoint.actor_active (end_ : MemberEndpoint c env J view (ms p))
    (run : RunTo c env ms p) (L : MemberLaunch c env ms p j st g members cells next y k)
    (early : j < t) (lt : t < p) (below : y <+: s) (made : MadeAt ms t n s x a) :
    BegunFrom c env ms p (y, 0) x ∧
      ∃ u, (ms t).strand? y = some u ∧ u.completed = false := by
  obtain ⟨b, occurs, starts, first, _⟩ := L.occurs run L.begins.lt (Nat.le_refl _)
  have le := Nat.le_of_lt lt
  have reach := run.started le
  have path : Reaches c env b.start (ms t) := by rw [first]; exact run.reaches early le
  obtain ⟨sites, names, permitted⟩ := end_
  have kept := LaunchAccesses.keptThrough sites permitted names occurs starts path
    (run.reaches le (Nat.le_refl _))
  have present := (StrandTrace.growth (run.started L.begins.lt) (run.reaches early le)).present y L.child
  obtain ⟨actor, look, act⟩ := made.actor
  have under := MemberHolders.underBelow (StrandTrace.logged reach) present
    (fun w u pre found => (kept.records w u found pre).good.member)
    (s.length + 1) s actor (Nat.lt_succ_self _) look below
  obtain ⟨src, step⟩ := run.2 t lt
  obtain ⟨same, live, _⟩ := cause reach step made.listed
  obtain ⟨_, _, move⟩ := StrandTrace.moves reach step live
  refine ⟨?_, under_active (Invariants.Tree.reached reach) under actor look
    (move.adds.active _ _ same.symm look)⟩
  have ran := ran_actor run le (List.mem_of_find?_eq_some look) act
  rw [Lineage.foundId look] at ran
  have h := (under_first (run.before le) under actor look
    (move.adds.active _ _ same.symm look)).trans ran.begun
  rw [firstAct_of_ne (show y ≠ [] by rw [L.id]; simp)] at h
  exact h.mono le

omit [TypeSys T] [ContractReads K] in
theorem MemberEndpoint.actor (end_ : MemberEndpoint c env J view (ms p))
    (run : RunTo c env ms p) (L : MemberLaunch c env ms p j st g members cells next y k)
    (early : j < t) (lt : t < p) (below : y <+: s) (made : MadeAt ms t n s x a) :
    BegunFrom c env ms p (y, 0) x :=
  (end_.actor_active run L early lt below made).1

omit [DecidableEq T] [TypeSys T] [ContractReads K] in
/-- A member starts with no result destination. The starter's results
cannot be used to discharge the member's coverage. -/
theorem MemberLaunch.noResult (L : MemberLaunch c env ms p j st g members cells next y k)
    (run : RunTo c env ms p) {d : Place} : ¬ InResult (ms (j + 1)) (y, 0) d := by
  rintro ⟨_, ⟨u, mem, f, frame, same, dest, names, _⟩, _⟩
  have reach := run.started L.begins.lt
  have look := strand?_of_nodup (strandIds_nodup reach) mem
  have owner := (StrandOrigins.everyone reach _ _ look).owner f.act
    (List.mem_append_left _ (List.mem_map_of_mem frame))
  rw [same] at owner
  have eq : u.id = y := Lineage.equal owner.under
    (Lineage.lengthLe (owner.longest y L.child (List.prefix_refl _)))
  obtain ⟨_, _, _, ready⟩ := L.running
  have ok := Launch.reachedValid L.begins.begins.running.1
  have left := Launch.takenExact ready L.choice L.begins.begins.step
  have child := left.childAt ok (ok.strands _ (List.mem_of_find?_eq_some ready.lookup)).1
    (List.getElem?_eq_getElem L.index)
  rw [eq, L.id] at look
  cases Option.some.inj (look.symm.trans child)
  cases List.mem_singleton.mp frame
  cases names

/-- The activation at a launch cannot itself be a supplied implementation.
A supplied callee is still handled by Reading.both. -/
theorem RowPremises.member_body (R : RowPremises prog c r env ms p)
    (L : MemberLaunch c env ms p j st g members cells next y k) :
    ¬ SuppliedRun r ms p (y, 0) := by
  intro supplied
  obtain ⟨_, _, _, _, node, _, none_⟩ := L.node R.laid R.paths R.run
  obtain ⟨_, some_⟩ := supplied_call R.run R.laid R.paths L.begins.begins L.begins.lt supplied node
  rw [none_] at some_
  cases some_

/-- At a passed place, retain both the actual mode in the first store
and the node or reduction responsible for the access. -/
theorem Reading.member (F : Reading prog c r env ms p t n s x a)
    (ordinary : ¬ PassedHandBack c r env ms t n s x a)
    (L : MemberLaunch c env ms p j st g members cells next y k)
    (from_ : BegunFrom c env ms p (y, 0) x)
    (passed : PassedTo c env r ms p (y, 0) t a.place) :
    InstalledLayer c r env ms j st g (y, 0) t n s x a ∨
    RowCovers c env prog r ms t (y, 0) (ms (j + 1)).store a.writes a.place ∧
    NodeClaim prog c r env ms p t s x j (y, 0) a.writes a.place := by
  rcases F.both ordinary L.begins.begins L.begins.lt (F.all.member_body L) from_ passed with
      wrapper | ⟨claim, nodes⟩
  · exact .inl wrapper
  right
  obtain ⟨e, le, first, row⟩ := claim.resolve_left fun h => L.noResult F.all.run h.1
  have after := first.after
  have eq : e = j + 1 := by
    apply Nat.le_antisymm _ after
    apply Nat.le_of_not_gt
    intro more
    obtain ⟨_, _, _, running, act⟩ := (L.first F.all.run (by have := F.lt; omega)).runs
    exact first.first _ _ _ _ (Nat.lt_succ_self _) more running act
  subst e
  exact ⟨row, nodes⟩

end Kernel.CallProof
