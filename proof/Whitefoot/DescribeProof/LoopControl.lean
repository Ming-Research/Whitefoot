module

public import Whitefoot.DescribeProof.LoopIdentity
public import Whitefoot.DescribeProof.SiteReturn
public import Whitefoot.ConcurrencyProof.FrameSample

/-! Physical return and continuation steps on the actual strand. -/

@[expose] public section


namespace Kernel.DescribeProof.Loop

open ReadyArrivalsProof FrameStep StrandOrigins

variable {b : Started SiteCode} {env : Env} {m u : Machine SourcePt}
  {st : Strand SourcePt} {g f : Frame SourcePt} {fs : List (Frame SourcePt)}
  {t : Store} {evs : List RowEvent} {ctl : Control SourcePt} {next : SourcePt}

private theorem control (run : Launch.Running b env m st g fs t evs ctl)
    (step : stepBy b env m st.id = some u) :
    ∃ n e accs eff, applyControl env (m.afterRow st.id t evs) (Launch.tick st) g fs ctl accs eff = .next n e ∧
      commit n e = u := by
  obtain ⟨n, e, raw⟩ := stepBy_next step
  simp only [stepBy, raw] at step
  split at step
  · refine ⟨n, e, RowEvent.accesses evs,
      ((RowEvent.accesses evs).filter Access.shared).map fun _ => Effect.shared, ?_, Option.some.inj step⟩
    rw [stepStrand_row run.live run.lookup run.active run.room run.empty run.mode] at raw
    have row := run.row
    simp only [rowStep, Launch.tick, run.frames, Strand.reach] at row raw ⊢
    rw [row] at raw
    exact raw
  · cases step

theorem advance (run : Launch.Running b env m st g fs t evs (.goto next))
    (step : stepBy b env m st.id = some u) :
    u.strand? st.id = some {Launch.tick st with frames := {g with point := next} :: fs} ∧
    u.store = t ∧ u.members = m.members := by
  obtain ⟨n, e, _, _, raw, rfl⟩ := control run step
  simp only [applyControl] at raw
  cases raw
  refine ⟨strand?_setStrand_self _ rfl ((strand?_same (Machine.afterRow_strands _ _ _ _) _).trans run.lookup),
    Machine.afterRow_store _ _ _ _, FrameSample.afterRow_members _ _ _ _⟩

theorem invisible {c : SiteCode} (names : Root → Root) (frames : st.frames = g :: fs)
    (between_ : c.between g.point = true) :
    (st.asStatements c names).mode = .joining [] [] g.point := by
  simp [Strand.asStatements, frames, between_]

theorem returned {w : MemberAt} (run : Launch.Running b env m st g (f :: fs) t evs ctl)
    (step : stepBy b env m st.id = some u) (plain : st.reach.redirect = [])
    (role : g.point.caller = some (.member w)) (phase : g.point.phase = memberReturnPhase)
    (iter : b.code.iteration w = true) :
    b.code.loopStep g.point = true ∧ b.code.between g.point = true ∧
    Handed w g.act (w.bound.filter fun name => (Place.binding g.act name).outsideCopies) m.store t ∧
    u.store = t.dropActivation g.act ∧
    u.strand? st.id = some {Launch.tick st with frames := f :: fs} := by
  have site : b.code.siteAt g.point = none := by
    apply List.find?_eq_none.mpr
    intro s _
    cases s.form <;> simp [role, phase, memberReturnPhase]
  have has : b.code.hasMember w = true := by
    unfold SiteCode.iteration at iter
    simp [SiteCode.hasMember, iter]
  have row := run.row
  change execRow st.reach (b.code.rowAt g.point g.act) m.store [] = _ at row
  simp only [SiteCode.rowAt, site, role, has, phase, beq_self_eq_true, ↓reduceIte] at row
  obtain ⟨rfl, writes⟩ := handBack plain row
  obtain ⟨n, e, _, _, raw, rfl⟩ := control run step
  obtain ⟨classify, hidden⟩ := hidden_return role phase iter
  refine ⟨classify, hidden, writes, ?_, ?_⟩
  · change n.store = _
    rw [MemberStacks.ret_next raw, ReplayEffects.setStrand_store, Machine.dropActivation_store,
      Machine.emit_store, Machine.afterRow_store]
  · change n.strand? st.id = _
    rw [MemberStacks.ret_next raw]
    refine strand?_setStrand_self _ rfl ((strand?_same ?_ _).trans run.lookup)
    rw [Machine.dropActivation_strands, Machine.emit_strands, Machine.afterRow_strands]

/-- A parked binding survives the actual return when it belongs to a
different activation and is not one of the writeback targets. -/
theorem Handed.survives {w : MemberAt} {a other : ActId} {ns : List String} {name : String}
    (writes : Handed w a ns m.store t) (drop : u.store = t.dropActivation a)
    (different : other ≠ a)
    (apart : ∀ n ∈ ns, Root.binding other name ≠ .binding (w.owner a n) n) :
    u.store.root? (.binding other name) = m.store.root? (.binding other name) := by
  rw [drop, root?_drop_other _ _ (fun n => by simp [different])]
  exact writes.keeps _ apart

variable {ms : History} {j n k : Nat} {d : Range} {x : Strand SourcePt}
  {p : Frame SourcePt} {rest : List (Frame SourcePt)}

/-- At the first return to this depth, identify the continuation from the
original installation. Only the depth of the callers is observed at the
return. Their identities and points follow from the actual intervening steps. -/
theorem Installed.handoff (h : Installed d (ms j) (ms (j+1)) st g next fs)
    (settle : RowsSettle b b.code.Good) {installed : MemberAt} (member : d.entry.inside = some installed)
    (run : RunTo b env ms (n+1)) (lt : j < n) (index : k < d.size)
    (live : (ms (n+1)).ended = none)
    (id_ : x.id = st.id) {w : MemberAt}
    (row : Launch.Running b env (ms n) x p (f :: rest) t evs ctl)
    (step : stepBy b env (ms n) x.id = some (ms (n+1)))
    (plain : x.reach.redirect = []) (role : p.point.caller = some (.member w))
    (phase : p.point.phase = memberReturnPhase) (iter : b.code.iteration w = true) :
    let base := ((ms j).counts g.origin).started
    let tail := {g with point := next} :: fs
    let pending := d.remaining g.origin base tail (k+1)
    (∀ i, j < i → i < n → ∀ z, (ms i).strand? st.id = some z → pending.length < z.frames.length) →
    (f :: rest).length = pending.length →
    p.act = (d.child g.origin base k).act ∧ p.origin = (d.child g.origin base k).origin ∧
    w = installed ∧ Handed w p.act (w.bound.filter fun name => (Place.binding p.act name).outsideCopies) (ms n).store t ∧
    (ms (n+1)).store = t.dropActivation p.act ∧
    (ms (n+1)).strand? st.id = some {Launch.tick x with frames := pending} ∧
    ((k+1 < d.size ∧ pending = d.child g.origin base (k+1) :: d.remaining g.origin base tail (k+2) ∧
      d.value (k+1) = .owned (.int 64 false (d.lo + (k : Int) + 1))) ∨
     (k+1 = d.size ∧ pending = tail ∧ d.lo + (k : Int) + 1 = d.hi)) := by
  intro base tail pending deeper depth
  have found := row.lookup
  rw [id_] at found
  obtain ⟨act, origin_, inside⟩ := h.identity settle (run.before (Nat.le_succ n)) row.live lt index
    member found row.mode row.frames deeper depth
  have same : w = installed := by simpa [SourcePt.inside, role] using inside
  obtain ⟨_, _, writes, drop, after⟩ := returned row step plain role phase iter
  rw [id_] at after
  have start : ∃ z, (ms (j+1)).strand? st.id = some z ∧ pending <:+ z.frames := by
    refine ⟨_, h.left, (d.stack g.origin base).take (k+1), ?_⟩
    change _ ++ ((d.stack g.origin base).drop (k+1) ++ tail) = d.stack g.origin base ++ tail
    rw [← List.append_assoc, List.take_append_drop]
  have strict : ∀ i, j < i → i < n+1 → ∀ z, (ms i).strand? st.id = some z →
      pending.length < z.frames.length := by
    intro i l hi z get
    by_cases eq : i = n
    · subst i
      rw [← id_, row.lookup] at get
      cases get
      rw [row.frames, List.length_cons, depth]
      exact Nat.lt_succ_self _
    · exact deeper i l (by omega) z get
  obtain ⟨z, found, sub⟩ := waiting run live (Nat.le_succ_of_le lt) start strict
  rw [after] at found
  cases found
  have eq : pending = f :: rest := sub.eq_of_length depth.symm
  refine ⟨act, origin_, same, writes, drop, by rw [eq]; exact after, ?_⟩
  by_cases more : k+1 < d.size
  · obtain ⟨value, frames⟩ := d.successor g.origin base tail more
    exact .inl ⟨more, frames, value⟩
  · have last : k+1 = d.size := by omega
    exact .inr ⟨last, d.last g.origin base tail last⟩

#print axioms Installed.handoff
#print axioms returned

end Kernel.DescribeProof.Loop
