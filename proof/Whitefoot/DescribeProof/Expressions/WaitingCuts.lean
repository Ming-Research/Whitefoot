import Whitefoot.DescribeProof.Others.Holds
import Whitefoot.DescribeProof.Forms.Waiting
import Whitefoot.DescribeProof.PointEdges
import Whitefoot.DescribeProof.Expressions.GuardPositions
import Whitefoot.DescribeProof.Forms.Opening
import Whitefoot.DescribeProof.Forms.Taken
import Whitefoot.DescribeProof.InPlaceCalls
import Whitefoot.DescribeProof.RootTypes.Proved
import Whitefoot.DescribeProof.Transfers

/-!
# The origin of a symbolic cut at an atomic entry

Even if the same acts occur later on the edge, the edge starts at the
waiting frame's reading. No call continuation starts there.
-/

namespace Kernel.DescribeProof.WaitingCuts

variable {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {src : Source}
  {fn : SourceFn} {pt : SourcePt} {stmt : Tree}

def Direct (p : Tree) : Prop :=
  ∃ rd : ActReads σ, ∃ name fuel acts q, placeActs rd name fuel p = some (acts, q) ∧ q.through = none

/-- A bare target on a real edge cannot be a leading dereference. -/
private theorem bare_direct {p : Tree} (direct : Direct (σ := σ) p) (bare : barePlace p = true) :
    ∃ x, p.kids = [.node "pbase" [.leaf x]] := by
  unfold barePlace at bare
  split at bare
  · exact ⟨_, by assumption⟩
  · rename_i x s kids
    have leaf : ∃ t, s.kids = [.leaf t] := by
      unfold isReferentStep at bare
      split at bare
      · exact ⟨_, by assumption⟩
      · cases bare
    obtain ⟨t, step⟩ := leaf
    obtain ⟨rd, name, fuel, acts, path, found, none_⟩ := direct
    cases fuel with
    | zero => cases found
    | succ fuel =>
      rw [placeActs, kids] at found
      have cut : [s].takeWhile (fun k => !hasNode k.kids "range_tail") = [s] := by
        rw [List.takeWhile_cons, step]; rfl
      simp only [cut, List.length_singleton, List.drop_succ_cons, List.drop_zero, bare, ite_true] at found
      obtain ⟨_, _, mapped⟩ := Option.bind_eq_some_iff.mp found
      obtain ⟨⟨_, _⟩, _, eq⟩ := Option.map_eq_some_iff.mp mapped
      cases eq
      cases none_
  · cases bare

/-- The inner reading can only walk a plain binding. All resolution
reads therefore use the scope at the entry point. -/
theorem target_scope {bound : List (String × Owned)} (reads : StateReading src prm sp bound)
    (hf : fn ∈ src.fns) (here : stmtAt fn.body pt.pos = some stmt)
    (atomic : stmt.stmt.prod = "atomic_stmt") {tree p : Tree} {rd : ActReads σ} {fuel : Nat}
    {q : SPos} {w : Tree → Tree} {x : String}
    (member : (tree, rd, fuel, q, w) ∈ rowReads prm sp src fn pt)
    (target : (x, p) ∈ atomicTargets tree) (walk : Walked fn q w p)
    (direct : (x, p) ∈ atomicTargets stmt.stmt → Direct (σ := σ) p) :
    tree = stmt.stmt ∧ fuel = stmt.stmt.tokens.length * 4 + 8 ∧
      (rd.names = scopeAt fn pt.pos ∨ ∃ y, p.kids = [.node "pbase" [.leaf y]]) := by
  have noMoves : heldMoves prm src fn pt.pos (SPt.of pt).phase = [] := by
    have ended : endedOwners (scopeAt fn pt.pos) stmt.stmt = [] := by simp [endedOwners, rowExprs, atomic] <;> rfl
    have stage : listStage? prm src fn.name stmt.stmt (SPt.of pt).phase = none := by
      rw [listStage?, atomic] <;> rfl
    simp only [heldMoves, here, stage, partMove?, ended, Option.toList_none]
  unfold rowReads at member
  rw [here] at member
  dsimp only at member
  rcases List.mem_cons.mp member with ordinary | other
  · cases ordinary
    exact ⟨rfl, rfl, .inl rfl⟩
  · simp only [noMoves, List.map_nil, List.append] at other
    split at other
    · cases List.mem_singleton.mp other
      refine ⟨rfl, rfl, .inr (bare_direct (direct target) ?_)⟩
      exact walk.resolve_left (GuardTokens.target_not_inner reads hf here atomic
        (List.mem_map.mpr ⟨(x, p), target, rfl⟩))
    · cases other

private theorem direct_of_reads {rd : ActReads σ} {nm : Nat → String → String} {fuel : Nat}
    {xs : List (Tree × Nat)} {acts : List (Act σ)} (read : handleReads rd fuel nm xs = some acts) :
    ∀ y ∈ xs, Direct (σ := σ) y.1 := by
  induction xs generalizing acts with
  | nil => simp
  | cons y xs ih =>
    obtain ⟨p, i⟩ := y
    rw [handleReads] at read
    obtain ⟨⟨as, q⟩, made, read⟩ := Option.bind_eq_some_iff.mp read
    dsimp only at read
    split at read
    · rename_i root _ through
      obtain ⟨rest, more, _⟩ := Option.bind_eq_some_iff.mp read
      intro z hz
      rcases List.mem_cons.mp hz with rfl | tail
      · exact ⟨rd, _, _, _, _, made, through⟩
      · exact ih more z tail
    · cases read

theorem atomic_edge (stands : stmtAt fn.body pt.pos = some stmt) (phase : pt.phase = 0)
    (kind : stmt.stmt.prod = "atomic_stmt") {e : SymEdge σ} (edge : e ∈ symEdgesOf prm sp src fn pt) :
    (e.call = none ∧ e.start = none) ∧ ∀ x p, (x, p) ∈ atomicTargets stmt.stmt → Direct (σ := σ) p := by
  have listed : listStage? prm src fn.name stmt.stmt pt.phase = none := by simp [listStage?, kind]
  simp only [symEdgesOf, stands, listed, Opening.whole_atomic kind] at edge
  obtain ⟨name, pos, ph, caller⟩ := pt
  dsimp only at phase edge
  subst ph
  have test : testKind? stmt.stmt = none := by simp [testKind?, valueForm?, kind]
  simp only [stmtEdges, Formed.early0, test, kind, Option.getD_none, ↓reduceIte] at edge
  split at edge
  · rename_i b bs handles binds gs entry _ read _ _ _
    refine ⟨CallEdges.quiet_mk e edge, fun x p mem => ?_⟩
    have target : p ∈ (atomicTargets stmt.stmt).map Prod.snd := List.mem_map.mpr ⟨(x, p), mem, rfl⟩
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp target
    exact direct_of_reads read (p, i) (List.mk_mem_zipIdx_iff_getElem?.mpr hi)
  · cases edge

section Point
variable {R : Reader} {prog : SourceProgram} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt}

open ReadyArrivalsProof AtomicPoints in
/-- Recover the ordinary source point and its phase before inverting any
particular transfer. The readiness witness belongs to the earlier row. -/
theorem waiting_origin {w : Witness R} {permits : HostPermits} {env : Env} {start : EntryStart}
    {received : start.Formed} (h : DescribePremises w permits prog env start received)
    (covered : StepStaysCovered) (free : RaceFreeRuns (R.started prog start received) env)
    (so : DescribedSoFar (R := R) prog env start received m prior)
    {st : Strand SourcePt} {o : ObjId} {hd : Atomic} {seen : List (Held × Nat)}
    {next : SourcePt} {callers : List (Frame SourcePt)}
    (look : m.strand? s = some st) (mode : st.mode = .atomic o hd seen next)
    (frames : st.frames = f :: callers) (found : (R.source prog).fn? f.point.fn = some fn) :
    f.point.caller = none ∧ f.point.phase = 0 ∧
      ∃ tree state, stmtAt fn.body f.point.pos = some tree ∧ tree.stmt.prod = "atomic_stmt" ∧
        R.stateAt prog (SPt.of f.point) = some state := by
  obtain ⟨made, earlier, _, g, _, _, _, sub, ready, _, ran, eq, _, _⟩ :=
    FormsProof.waited prior m so.execution st seen look mode
  rw [frames] at eq
  have same : f = g := (List.cons.inj eq).1
  subst g
  have before := soFar_before so sub
  have source := SiteCode.has_of_ran h.contexts.sites
    (Home.ready_home h free (newest_reached before.execution) ready).2 ran.row
  obtain ⟨_, fn', tree, state, _, H⟩ := FormsProof.here_of h covered free before (so.before _ sub) ready source
  obtain rfl := Option.some.inj (H.fn_.symm.trans found)
  have staged : AtomicPoints.Staged (R.source prog) f.point := by
    obtain ⟨_, y, hit, _, _, run, rest, stack⟩ := id ready
    have tops := (keeps h covered free earlier made before y (List.mem_of_find?_eq_some hit)).tops
    rw [run, stack, targets_run] at tops
    exact tops.staged _ List.mem_cons_self
  obtain ⟨phase, at_⟩ := (ready_turns h covered free before (so.before _ sub) ready staged
    (.atomicBegin o hd next) ⟨_, _, _, _, ran.row⟩).first o hd next rfl
  have kind := at_ _ found
  unfold AtomicAt Formed.prodAt at kind
  rw [H.stands] at kind
  exact ⟨H.caller, phase, tree, state, H.stands, Option.some.inj kind, H.state⟩

theorem at_point (reads : R.Reads prog) (caller : pt.caller = none)
    (found : (R.source prog).fn? pt.fn = some fn) {g : SourceFn} (mem : g ∈ (R.source prog).fns)
    {e : SymEdge (R.setting prog)}
    (edge : e ∈ Formed.liveEdges (R.params prog) (R.stateParams prog) (R.source prog) g ∨
      e ∈ Formed.exitEdges (R.params prog) (R.stateParams prog) (R.source prog) g)
    (same : SPt.of pt = SPt.of e.src) :
    e ∈ symEdgesOf (R.params prog) (R.stateParams prog) (R.source prog) fn pt := by
  obtain ⟨here, name, plain⟩ := Formed.edge_from edge
  rw [SPt.of_plain caller, SPt.of_plain plain] at same
  have eq : pt = e.src := RootTypes.source_same (congrArg SPt.fn same) (congrArg SPt.pos same)
    (congrArg SPt.phase same) (caller.trans plain.symm)
  rw [eq, name, Formed.found_fn reads mem] at found
  cases found
  rwa [eq]

/-- Existence of an edge suffices here. Its identity is needed only
when reasoning about the particular prefix taken. -/
theorem direct_at (accepts : R.Accepts prog) (reads : R.Reads prog) (caller : pt.caller = none)
    (found : (R.source prog).fn? pt.fn = some fn) (stands : stmtAt fn.body pt.pos = some stmt)
    (phase : pt.phase = 0) (kind : stmt.stmt.prod = "atomic_stmt") {st : State (R.setting prog)}
    (state : R.stateAt prog (SPt.of pt) = some st) {x : String} {p : Tree}
    (target : (x, p) ∈ atomicTargets stmt.stmt) : Direct (σ := R.setting prog) p := by
  obtain ⟨g, mem, _, _, _, e, edge, same⟩ := Formed.point_edge accepts reads caller state
  have here := at_point reads caller found mem edge (congrArg SPt.of same.symm)
  exact (atomic_edge stands phase kind here).2 x p target

theorem covered_cut {w : Witness R} {permits : HostPermits} {env : Env} {start : EntryStart}
    {received : start.Formed} (h : DescribePremises w permits prog env start received)
    (covered : StepStaysCovered) (caller : f.point.caller = none)
    (found : (R.source prog).fn? f.point.fn = some fn)
    (stands : stmtAt fn.body f.point.pos = some stmt) (phase : f.point.phase = 0)
    (kind : stmt.stmt.prod = "atomic_stmt")
    {acts : List (Act (R.setting prog))} {st : State (R.setting prog)} {a : ArrivalAt (R.setting prog)}
    {held : SValuation → Prop} (row : InRow R prog m prior s f [] acts st a held) :
    RootsPlaced R prog m prior s f a ∧
      ∃ st0 before after inputs, R.stateAt prog (SPt.of f.point) = some st0 ∧
        (SPt.of f.point, some st0, before ++ acts ++ after) ∈ (R.symbolic prog).transfers (R.derives prog) ∧
        ActsTaken (R.setting prog) st0 before (R.reading prog m prior s f) a inputs held ∧
        ∃ v, held v ∧ CoversUnder (R.setting prog) st a v := by
  obtain ⟨⟨st0, a0, before, after, inputs, listed, rfl, origin, taken⟩, _, placed⟩ := row
  cases origin with
  | point _ _ state standing =>
    have transfer := listed
    rw [List.append_assoc] at transfer
    obtain ⟨_, _, v, hv, cover⟩ := transfer_covers covered R prog h.accepts h.reads h.laws h.sound
      transfer state (FormsProof.standing_run standing) taken
    exact ⟨placed v hv cover, _, before, after, _, state, listed, taken, v, hv, cover⟩
  | called q pre post info base args out a1 ts own r into =>
    obtain ⟨g, mem, e, edge, same, _, c, call, _⟩ := InPlaceCalls.continuation_edge h.reads into
    have here := at_point h.reads caller found mem edge same
    rw [(atomic_edge stands phase kind here).1.1] at call
    cases call

end Point
end Kernel.DescribeProof.WaitingCuts
