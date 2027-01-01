module

public import Whitefoot.OwnProofs.CaptureOther
public import Whitefoot.OwnProofs.CaptureHostNow
public import Whitefoot.OwnProofs.StepSharesBinds

/-! # A start binds a new strand after the parent's row -/

@[expose] public section


namespace Kernel.CaptureArrival

open SharesKept CapturePrefix

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {d : RowDone C P Ty}
  {n : Machine P} {rest : List (Frame P)} {p entry : P}
  {args : List (String × Held)} {dest : Option Place} {walk : Option (Owned → List ObjId)}

/-- The home of the new activation follows from the run's order at the
next cut. It needs no agreement or captured values at that cut. -/
private theorem start_reads (ctl : d.ctl = .start entry args dest p walk)
    (stored : n.store = bindArgs d.store (RowControl.child d, 0) args)
    (home : d.R.order.home (RowControl.child d) = RowControl.child d) :
    rangesWellFormed n.store = true ∧
    d.R.rootTy d.st.frames n.store = d.R.rootTy d.st.frames d.store ∧
    ∀ g ∈ d.st.frames, RefsKept d.store n.store g.act ∧
      ∀ x r, ExitHistory.RootPoints d.store g.act x r → n.store.root? r = d.store.root? r := by
  have mem := List.mem_of_find?_eq_some d.running.2.2.1
  have same (g) (hg : g ∈ d.st.frames) (r : Root) (acc : ExitFacts.accessible d.R.order g.act r) :
      n.store.root? r = d.store.root? r := by
    have ne : d.R.order.home g.act.1 ≠ RowControl.child d := by
      rw [ExitHistory.frame_ids d.reached d.running.2.1 mem g hg]
      exact Hold.id_ne_started d.reached mem _
    have other := RowControl.elsewhere_of_accessible ne r acc
    rw [stored]
    refine bindArgs_other _ _ _ _ ?_
    intro x eq
    subst r
    exact other home
  refine ⟨?_, rootTy_same (fun g hg _ => same g hg _ ExitFacts.accessible.self), ?_⟩
  · obtain ⟨_, _, given⟩ := RowControl.start_args d ctl
    rw [stored]
    refine List.all_eq_true.mpr fun z hz => ?_
    rcases bindArgs_roots d.store _ args z hz with hit | ⟨x, held, hx, rfl⟩
    · exact List.all_eq_true.mp (ranges_after d) z hit
    · obtain ⟨w, hw⟩ := given.owned _ hx
      have eq : held = .owned w := hw
      subst held
      rfl
  · intro g hg
    refine ⟨.of_same (fun _ => same g hg _ ExitFacts.accessible.self), ?_⟩
    rintro x r ⟨held, ts, root, targets, sel⟩
    exact same g hg r (of_points (StackOrder.targetsAfterRow d.reached d.running d.ran root targets) sel)

theorem start_landings [PointReading P]
    {past future : ActId → List (Nat × Nat)} {old : ActId → Valuation}
    {origins : ActId → Holder Ty → Loc Ty → Prop}
    (accounts : ∀ act, Account d.R.toRealized d.m act (origins act) (past act) (old act))
    (values : ∀ g ∈ d.st.frames, d.R.val d.m g = old g.act)
    (free : d.R.toRealized.MemberFree)
    (before : Reaches d.R.code d.R.env (Machine.start d.R.code) d.m)
    (arrival : d.R.Arrival d.m)
    (stack : d.st.frames = d.f :: rest) (ctl : d.ctl = .start entry args dest p walk)
    (step : stepBy d.R.code d.R.env d.m d.strand = some n) (goes : d.R.Goes d.m (.strand d.strand) n)
    (starts : ∀ i c, d.R.nodeOf entry = some (i, 0) → d.R.prog[i]? = some c → 0 < c.nodes.length)
    (shape : ∀ (fn : Nat) (b : Body Ty), d.R.prog[fn]? = some b → CaptureFresh.sourceShape b = true)
    (same : ∀ act i z w, (i, z) ∈ future act → (i, w) ∈ future act → z = w)
    (silent : ∀ act ∈ waitingActs n, future act = [])
    (present : ∀ act, future act ≠ [] → ∃ t ∈ n.strands, ∃ h ∈ t.frames, h.act = act)
    (reading : ∀ t ∈ n.strands, ∀ h ∈ t.frames, future h.act ≠ [] →
      (∃ tail, t.frames = h :: tail) ∧ t.mode = .run ∧
      ∀ fn j b, d.R.nodeOf h.point = some (fn, j) → d.R.prog[fn]? = some b →
        ∀ i z, (i, z) ∈ future h.act → CaptureFresh.freshAt b j i = true) :
    ∀ act, ∃ next origin, Landing d.R.toRealized d.m n (.strand d.strand) act (old act)
      (origins act) (future act) next origin := by
  obtain ⟨u, e, control, done⟩ := actual_control d stack step
  rw [ctl] at control
  obtain ⟨S, set, id, frames, mode, _⟩ := Hold.start_out control
  have stored := start_store control
  rw [Machine.afterRow_strands] at set
  rw [Machine.afterRow_counts] at id
  rw [Machine.afterRow_store, Machine.afterRow_counts] at stored
  have store : n.store = bindArgs d.store (RowControl.child d, 0) args := by rw [done]; exact stored
  let parent := { d.f with point := p, children := d.f.children ++ [S.id] }
  let X := { d.st with steps := d.st.steps + 1, frames := parent :: rest }
  have strands : n.strands = Strands.setL (d.m.strands ++ [S]) X := by rw [done]; exact set
  have sid : X.id = d.strand := ExitOthers.strand_id (st := d.st) d.running.2.2.1
  have home : d.R.order.home S.id = S.id := by
    have all : ∀ x ∈ Strands.setL (d.m.strands ++ [S]) X, d.R.order.home x.id = x.id := by
      rw [← strands]
      exact fun _ h => (d.reached.2.2.1.tail goes).home h
    exact Strands.home_of_set all (List.mem_append_right _ List.mem_cons_self)
  rw [id] at home
  obtain ⟨wf, types, keeps⟩ := start_reads ctl store home
  have edge := RowControl.control_edge d
  rw [ctl] at edge
  have after := before.tail (s := .strand d.strand) step
  refine turn_landings (src := .strand d.strand) accounts free before d.reached arrival d.running.2.1
    step goes shape same present reading ?_ ?_
  · intro t found
    have hx : t = X := by
      rcases StepShares.started_after strands sid found with ⟨_, h⟩ | ⟨ne, _⟩ | ⟨eq, _⟩
      · exact h
      · exact (ne rfl).elim
      · exact (Hold.id_ne_started d.reached (List.mem_of_find?_eq_some d.running.2.2.1)
          d.f.origin ((ExitOthers.strand_id (st := d.st) d.running.2.2.1).trans (eq.trans id))).elim
    subst t
    refine edited_frames (p := p) (children := d.f.children ++ [S.id]) accounts values free before
      after goes stack found rfl edge.2.2 (by rw [ctl]; exact ⟨List.mem_singleton_self _, not_halts nofun nofun nofun⟩) ?_ ?_ wf (shape _ _ d.body) ?_ same silent
    · intro tr G chosen saved
      obtain ⟨refs, roots⟩ := keeps d.f (by rw [stack]; exact List.mem_cons_self)
      exact saved.kept (fun _ => rfl) (ranges_after d) refs (fun _ _ _ r _ hit => roots _ r hit)
        (fun _ _ _ r _ _ => congrFun types r)
    · intro g below _ _ _ _ _ _ _ tr G paths
      obtain ⟨refs, roots⟩ := keeps g (by rw [stack]; exact List.mem_cons_of_mem _ below)
      exact paths.kept (fun _ => rfl) (ranges_after d) refs (fun _ _ _ r _ hit => roots _ r hit)
        (fun _ _ _ r _ _ => congrFun types r)
    · intro k pos i v mem
      exact (reading X (List.mem_of_find?_eq_some found) parent List.mem_cons_self
        (List.ne_nil_of_mem mem)).2.2 _ _ _ pos d.body i v mem
  · intro t ht missing _ _ _ g hg
    have hit := strand?_of_nodup (strandIds_nodup after) ht
    rcases StepShares.started_after strands sid hit with ⟨eq, _⟩ | ⟨_, oldHit⟩ | ⟨_, eq⟩
    · rw [eq, d.running.2.2.1] at missing
      contradiction
    · rw [oldHit] at missing
      contradiction
    · subst t
      rw [id] at hit frames
      rw [frames] at hg
      obtain rfl := List.mem_singleton.mp hg
      exact Landing.started d ctl free before after hit frames mode store starts (same _) _ _

end Kernel.CaptureArrival
