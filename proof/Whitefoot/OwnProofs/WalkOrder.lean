import Whitefoot.OwnProofs.Consequences
import Whitefoot.OwnProofs.HostCalls
import Whitefoot.OwnProofs.RowNext
import Whitefoot.Determinism

/-!
# Part L4, block G, part 7. Derived release walks [STOR-3]

The object clause of `ReleaseWalkOrder` uses `CreationsWalkTheirType`
when a creation adds a record. The edge clause is `releaseWalkOrder_edges`
and applies independently of the two release-list properties.

The object clause holds of every strand of a realized run, whatever its
mode: a step a strand owes, a joining step, a host call's outcome and an
atomic statement's step add no record, and a realized row step ends with a
control `controlMatches` admits (`stepRealizes_controls`), of which only the
creation adds one.
-/

namespace Kernel
namespace WalkOrder

variable {P : Type} {m m' : Machine P}

theorem emit_walks (m : Machine P) (s : StrandId) (ks : List EvKind) :
    (m.emit s ks).walks = m.walks := by
  unfold Machine.emit
  split <;> rfl

theorem claims_walks : ∀ (as : List Access) (m : Machine P),
    (m.noteClaims as).walks = m.walks
  | [], _ => rfl
  | a :: as, m => by
    have ih := claims_walks as
    unfold Machine.noteClaims at ih ⊢
    rw [List.foldl_cons, ih]
    split <;> (try split) <;> rfl

theorem write_walks {s : StrandId} {holding : List ObjId} {dest : Place} {v : Held}
    (h : lifecycleWrite m s holding dest v = .ok m') : m'.walks = m.walks := by
  simp only [lifecycleWrite] at h
  split at h
  · cases h
    exact emit_walks _ _ _
  · cases h

theorem writes_walks {s : StrandId} {holding : List ObjId} {pairs : List (Place × Held)}
    (h : writePairs m s holding pairs = .ok m') : m'.walks = m.walks := by
  induction pairs generalizing m with
  | nil =>
    simp only [writePairs] at h
    cases h
    rfl
  | cons pair rest ih =>
    obtain ⟨p, v⟩ := pair
    simp only [writePairs] at h
    split at h
    · rename_i hw
      exact (ih h).trans (write_walks hw)
    · cases h

/-! A pending step may schedule more releases, but keeps the walks even
when it ends the last handle or delivers the state to a receiver. -/

theorem end_walks {s : StrandId} {o : ObjId} {ps : List Pending} {r : Option Place}
    (h : endHandle m s o r = .ok (m', ps)) : m'.walks = m.walks := by
  simp only [endHandle] at h
  repeat' split at h
  all_goals cases h
  all_goals exact emit_walks _ _ _

private theorem ends_walks {s : StrandId} {os : List ObjId} {ps : List Pending}
    (h : endHandles m s os = .ok (m', ps)) : m'.walks = m.walks := by
  induction os generalizing m m' ps with
  | nil => cases h; rfl
  | cons o os ih =>
    simp only [endHandles] at h
    split at h
    · cases h
    · rename_i m₁ p h₁
      split at h
      · cases h
      · rename_i m₂ q h₂
        cases h
        exact (ih h₂).trans (end_walks h₁)

theorem release_walks {w : Owned → List ObjId} {s : StrandId} {q : Place} {ps : List Pending}
    (h : release w m s q = .ok (m', ps)) : m'.walks = m.walks := by
  simp only [release] at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (cases h; exact emit_walks _ _ _)
    | (rw [ends_walks h]; simp [emit_walks])

theorem close_walks {s : StrandId} {hs : List ObjId} {p d : Place} {ps : List Pending}
    (h : Kernel.close m s hs p d = .ok (m', ps)) : m'.walks = m.walks := by
  simp only [Kernel.close] at h
  split at h
  · rw [end_walks h, emit_walks]
  · cases h
  · cases h

theorem life_walks {s : StrandId} {o : ObjId} {r : Option Place} {ps : List Pending}
    (h : endOfLife m s o r = .ok (m', ps)) : m'.walks = m.walks := by
  simp only [endOfLife] at h
  repeat' split at h
  all_goals cases h
  all_goals simp [emit_walks, Machine.setObj]

private theorem pending_walks {st : Strand P} {p : Pending} {e : List Effect}
    (h : pendingStep m st p = .next m' e) : m'.walks = m.walks := by
  cases p <;> simp only [pendingStep] at h
  case drop =>
    split at h <;> cases h
    simp [Machine.setStrand, Machine.dropActivation, Machine.dropActivations, emit_walks]
  all_goals split at h
  all_goals
    first
      | (cases h; done)
      | (rename_i m₂ _ hr; cases h; exact release_walks (m' := m₂) hr)
      | (rename_i m₂ _ hr; cases h; exact life_walks (m' := m₂) hr)

theorem create_walks {s : StrandId} {holding : List ObjId} {o : ObjId} {k : ObjKind}
    {w : Owned → List ObjId} {v : Owned} {d : Place}
    (h : create m s holding o k w v d = .ok m') : m'.walks = m.walks ++ [(o, w)] := by
  simp only [create] at h
  rw [write_walks h, emit_walks]

/-- A further handle adds no record. -/
theorem share_walks {s : StrandId} {holding : List ObjId} {o : ObjId} {d : Place}
    (h : Kernel.share m s holding o d = .ok m') : m'.walks = m.walks := by
  simp only [Kernel.share] at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (rw [write_walks h, emit_walks]; rfl)

/-- An atomic statement's begin adds no record. -/
theorem begin_walks {s : StrandId} {o : ObjId} (h : beginStatement m s o = .ok m') :
    m'.walks = m.walks := by
  simp only [beginStatement] at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (cases h; rw [emit_walks]; rfl)

theorem begins_walks {s : StrandId} {os : List ObjId} (h : beginStatements m s os = .ok m') :
    m'.walks = m.walks :=
  beginStatements_keeps (R := fun x => x.walks = m.walks) (fun _ kept one => (begin_walks one).trans kept) rfl h

/-- An atomic statement's completion adds no record. -/
theorem complete_walks {s : StrandId} :
    ∀ (os : List ObjId) {m₁ m₂ : Machine P} {ps : List Pending},
      completeStatement m₁ s os = .ok (m₂, ps) → m₂.walks = m₁.walks
  | [], m₁, m₂, ps, h => by
    simp only [completeStatement, Except.ok.injEq, Prod.mk.injEq] at h
    rw [← h.1]
  | o :: os, m₁, m₂, ps, h => by
    cases h1 : endHandle (m₁.emit s [.atomicEnd o]) s o none with
    | error e => simp [completeStatement, h1] at h
    | ok r1 =>
      obtain ⟨m3, p⟩ := r1
      cases h2 : completeStatement m3 s os with
      | error e => simp [completeStatement, h1, h2] at h
      | ok r2 =>
        obtain ⟨m4, q⟩ := r2
        simp only [completeStatement, h1, h2, Except.ok.injEq, Prod.mk.injEq] at h
        rw [← h.1, complete_walks os h2, end_walks h1, emit_walks]

/-- Reducing a join's cells adds no record. -/
private theorem cell_walks {s : StrandId} {r : StrandReach} {acts : List ActId} {c : CellPart}
    (h : reduceCell m s r acts c = .ok m') : m'.walks = m.walks := by
  simp only [reduceCell] at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | exact (write_walks h).trans (emit_walks _ _ _)
    | (cases h; exact emit_walks _ _ _)

theorem cells_walks {s : StrandId} {r : StrandReach} {acts : List ActId} (cs : List Cell) (i : Nat)
    (m₁ m₂ : Machine P) (h : reduceCells m₁ s r acts i cs = .ok m₂) : m₂.walks = m₁.walks :=
  reduceCells_keeps (R := fun n => n.walks = m₁.walks) h (fun _ _ => emit_walks _ _ _)
    (fun _ _ _ _ g first => (cell_walks first).trans g)

/-- Writing the joined strands' results adds no record. -/
theorem results_walks {s : StrandId} {r : StrandReach} :
    ∀ (ids : List StrandId) (m₁ m₂ : Machine P),
      joinResults m₁ s r ids = .ok m₂ → m₂.walks = m₁.walks
  | [], _, _, h => by simp only [joinResults] at h; cases h; rfl
  | i :: ids, m₁, m₂, h => by
    simp only [joinResults] at h
    repeat' split at h
    all_goals first
      | (cases h; done)
      | exact results_walks ids _ _ h
      | (rename_i m₃ h₃; exact (results_walks ids _ _ h).trans (write_walks h₃))

/-- A step of an atomic statement adds no record. -/
private theorem atomic_walks {st : Strand P} {o : ObjId} {hd : Atomic} {seen : List (Held × Nat)}
    {next : P} {e : List Effect} (h : atomicStep m st o hd seen next = .next m' e) :
    m'.walks = m.walks := by
  simp only [atomicStep] at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (cases h; simp [Machine.setStrand, emit_walks])

/-- Only the creation control appends a walk, using the function the row gave. -/
private theorem control_walks {env : Env} {st : Strand P} {f : Frame P} {callers : List (Frame P)}
    {ctl : Control P} {accs : List Access} {eff e : List Effect}
    (hc : (ctl.realizable || ctl.concurrent) = true)
    (h : applyControl env m st f callers ctl accs eff = .next m' e) :
    m'.walks = m.walks ++ (match ctl with
      | .create _ w _ _ _ => [((f.origin, (m.counts f.origin).creations), w)]
      | _ => []) := by
  cases ctl
  case goto =>
    simp only [applyControl] at h
    cases h
    simp [Machine.setStrand]
  case call =>
    simp only [applyControl] at h
    cases h
    simp [Machine.setStrand, Machine.setCounts, emit_walks]
  case tail =>
    simp only [applyControl] at h
    split at h
    · cases h
    split at h
    · cases h
    cases h
    simp [Machine.setStrand, Machine.setCounts, emit_walks]
  case ret =>
    cases callers <;> simp only [applyControl] at h
    all_goals repeat' split at h
    all_goals first
      | (cases h; done)
      | (cases h; simp [Machine.setStrand, emit_walks]; done)
      | (cases h
         rcases Machine.lastReturn_cases m st.id f.act with ⟨_, eq⟩ | ⟨_, eq⟩ <;>
           simp [eq, Machine.setStrand, Machine.dropActivation, Machine.dropActivations, emit_walks]
         done)
      | (rename_i hw; have eq := write_walks hw; cases h
         simpa only [Machine.setStrand, List.append_nil] using eq)
      | (rename_i _ hw; have eq := writes_walks hw; cases h
         simp [Machine.setStrand, Machine.dropActivation, Machine.dropActivations, eq, emit_walks])
  case scopeExit =>
    simp only [applyControl] at h
    repeat' split at h
    all_goals cases h
    all_goals simp [Machine.setStrand, emit_walks]
  case create =>
    simp only [applyControl] at h
    split at h
    · rename_i m₂ hnew
      cases h
      exact create_walks (m' := m₂) hnew
    · cases h
  case start =>
    simp only [applyControl] at h
    cases h
    simp [Machine.setStrand, Machine.setCounts, emit_walks]
  case join =>
    simp only [applyControl] at h
    cases h
    simp [Machine.setStrand]
  case joinOne =>
    simp only [applyControl] at h
    split at h
    · cases h
      simp [Machine.setStrand]
    · cases h
  case share =>
    simp only [applyControl] at h
    split at h
    · rename_i m₂ hs
      cases h
      simp [Machine.setStrand, share_walks hs]
    · cases h
  case close =>
    simp only [applyControl] at h
    split at h
    · rename_i m₂ ps hs
      cases h
      simp [Machine.setStrand, close_walks hs]
    · cases h
  case atomicBegin =>
    simp only [applyControl] at h
    split at h
    · cases h
    · split at h
      · rename_i m₂ hs
        cases h
        simp [Machine.setStrand, begins_walks hs]
      · cases h
  case atomicEnd =>
    simp only [applyControl] at h
    split at h
    · rename_i m₂ ps hs
      cases h
      simp [Machine.setStrand, complete_walks _ hs]
    · cases h
  case input =>
    simp only [applyControl] at h
    split at h
    · rename_i hw
      cases h
      simp [Machine.setStrand, Machine.setCounts, write_walks hw]
    · cases h
  case host name args waits dest writes n =>
    simp only [applyControl] at h
    cases waits with
    | true =>
      simp only [↓reduceIte] at h
      split at h
      · cases h
      · cases h
        simp [Machine.setStrand, Machine.setCounts, emit_walks]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      split at h
      · cases h
      · rename_i hw
        split at h
        · rename_i hw'
          cases h
          simp [Machine.setStrand, Machine.setCounts, write_walks hw', writes_walks hw, emit_walks]
        · cases h
  case endExecution =>
    simp only [applyControl] at h
    split at h
    · cases h
    · cases h
      simp [Machine.setCounts, emit_walks]
  all_goals simp [Control.realizable, Control.concurrent] at hc

/-- A row of a realized run ends with a control the model realizes. -/
theorem row_controls {C Ty : Type} [Code C P] [DecidableEq Ty] {R : Realized C P Ty}
    (hreal : RealizesProgram R.code R.env R.tc R.pr R.prog R.nodeOf R.val) {s : StrandId} {st : Strand P}
    {f : Frame P} {store : Store} {es : List RowEvent} {ctl : Control P}
    (hrun : RunningFrame R.code R.env m s st f)
    (hex : execRow st.reach (Code.rowAt R.code f.point f.act) m.store [] = .ok store es ctl) :
    (ctl.realizable || ctl.concurrent) = true := by
  obtain ⟨fn, j, _, hrz⟩ := realizes_at hreal hrun
  rw [hex] at hrz
  exact stepRealizes_controls hrz

/-- A strand's step adds the walk of the object its row creates to the walks
recorded, and no other walk. Only the row the step runs is read. -/
theorem step_walks {C Ty : Type} [Code C P] {R : Realized C P Ty}
    (hrm : Reaches R.code R.env (Machine.start R.code) m) {s : StrandId}
    (controls : ∀ st f store es ctl, RunningFrame R.code R.env m s st f →
      execRow st.reach (Code.rowAt R.code f.point f.act) m.store [] = .ok store es ctl →
      (ctl.realizable || ctl.concurrent) = true)
    (hstep : stepBy R.code R.env m s = some m') :
    (m'.walks = m.walks ∧ ∀ st f store es k w v d n, RunningFrame R.code R.env m s st f →
      execRow st.reach (Code.rowAt R.code f.point f.act) m.store [] ≠ .ok store es (.create k w v d n)) ∨
    ∃ st f store es k w v d n, RunningFrame R.code R.env m s st f ∧
      execRow st.reach (Code.rowAt R.code f.point f.act) m.store [] = .ok store es (.create k w v d n) ∧
      m'.walks = m.walks ++ [((f.origin, (m.counts f.origin).creations), w)] := by
  obtain ⟨m₂, e, hss⟩ := stepBy_next hstep
  have eq : m' = commit m₂ e := by
    unfold stepBy at hstep
    simp only [hss] at hstep
    split at hstep
    · exact (Option.some.inj hstep).symm
    · cases hstep
  have walked : m'.walks = m₂.walks := by rw [eq]; rfl
  rw [walked]
  obtain ⟨hend, ⟨st, hs, hcomp⟩, hexh⟩ := stepStrand_next_shape hss
  have still : m₂.walks = m.walks → (∀ f, ¬ RunningFrame R.code R.env m s st f) →
      (m₂.walks = m.walks ∧ ∀ st f store es k w v d n, RunningFrame R.code R.env m s st f →
        execRow st.reach (Code.rowAt R.code f.point f.act) m.store [] ≠ .ok store es (.create k w v d n)) ∨
      ∃ st f store es k w v d n, RunningFrame R.code R.env m s st f ∧
        execRow st.reach (Code.rowAt R.code f.point f.act) m.store [] = .ok store es (.create k w v d n) ∧
        m₂.walks = m.walks ++ [((f.origin, (m.counts f.origin).creations), w)] := by
    intro same idle
    refine .inl ⟨same, fun st' f _ _ _ _ _ _ _ run _ => idle f ?_⟩
    obtain rfl := Option.some.inj (run.2.2.1.symm.trans hs)
    exact run
  cases hp : st.pending with
  | cons p rest =>
    rw [stepStrand_pending hend hs hcomp hexh hp] at hss
    exact still (pending_walks hss) fun f run => by
      have := run.2.2.2.1
      rw [hp] at this
      cases this
  | nil =>
    cases hmode : st.mode with
    | run =>
      rw [stepStrand_row hend hs hcomp hexh hp hmode] at hss
      have hreach : ({ st with steps := st.steps + 1 } : Strand P).reach = st.reach := rfl
      unfold rowStep at hss
      rw [hreach] at hss
      cases hfr : st.frames with
      | nil => simp [hfr] at hss
      | cons f callers =>
        have hrun : RunningFrame R.code R.env m s st f := ⟨hrm, hend, hs, hp, hmode, callers, hfr⟩
        cases hex : execRow st.reach (Code.rowAt R.code f.point f.act) m.store [] with
        | stuck why => simp [hfr, hex] at hss
        | ok store evs ctl =>
          simp only [hfr, hex] at hss
          have walks := control_walks (controls st f store evs ctl hrun hex) hss
          rw [claims_walks, emit_walks] at walks
          by_cases creates : ∃ k w v d n, ctl = .create k w v d n
          · obtain ⟨k, w, v, d, n, rfl⟩ := creates
            refine .inr ⟨st, f, store, evs, k, w, v, d, n, hrun, hex, walks.trans ?_⟩
            show _ ++ [((f.origin, ((m.afterRow st.id store evs).counts f.origin).creations), w)] = _
            rw [Machine.afterRow_counts]
          · refine .inl ⟨?_, fun st' f' _ _ _ _ _ _ _ run other => creates ?_⟩
            · split at walks
              · exact (creates ⟨_, _, _, _, _, rfl⟩).elim
              · rw [List.append_nil] at walks
                exact walks
            · obtain rfl := Option.some.inj (run.2.2.1.symm.trans hs)
              obtain ⟨callers', top⟩ := run.2.2.2.2.2
              rw [hfr] at top
              obtain rfl := (List.cons.inj top).1
              rw [hex] at other
              cases other
              exact ⟨_, _, _, _, _, rfl⟩
    | joining ids cells next =>
      refine still ?_ fun f run => by
        have := run.2.2.2.2.1
        rw [hmode] at this
        cases this
      simp only [stepStrand, hend, hs, hcomp, hexh, hp, hmode, Bool.false_eq_true,
        ↓reduceIte] at hss
      split at hss
      · cases hss
      split at hss
      · rename_i m₃ h₃
        split at hss
        · rename_i m₄ h₄
          cases hss
          simp only [Machine.setStrand, Machine.dropActivations, emit_walks,
            results_walks ids _ _ h₄, cells_walks cells 0 _ _ h₃]
        · cases hss
      · cases hss
    | host k dest writes next produced =>
      refine still ?_ fun f run => by
        have := run.2.2.2.2.1
        rw [hmode] at this
        cases this
      cases produced with
      | none =>
        simp only [stepStrand, hend, hs, hcomp, hexh, hp, hmode, Bool.false_eq_true,
          ↓reduceIte] at hss
        all_goals first | cases hss | simp at hss
      | some v =>
        simp only [stepStrand, hend, hs, hcomp, hexh, hp, hmode, Bool.false_eq_true,
          ↓reduceIte] at hss
        split at hss
        · rename_i m₃ h₃
          cases hss
          simp only [Machine.setStrand, emit_walks, write_walks h₃]
        · cases hss
    | atomic target hd seen next =>
      refine still ?_ fun f run => by
        have := run.2.2.2.2.1
        rw [hmode] at this
        cases this
      simp only [stepStrand, hend, hs, hcomp, hexh, hp, hmode, Bool.false_eq_true,
        ↓reduceIte] at hss
      exact atomic_walks hss

/-- The end of the execution by the host records no walk. -/
theorem terminate_walks {C : Type} [Code C P] {c : C} {env : Env} (hstep : stepAt c env m .terminate = some m') :
    m'.walks = m.walks := by
  simp only [stepAt, terminateStep] at hstep
  repeat' split at hstep
  all_goals cases hstep
  all_goals rfl

/-- Each recorded walk comes from a successful creation of this object.
Retain its declared type even when distinct types have equal walks. -/
theorem objects {C Ty : Type} [Code C P] [DecidableEq Ty] {R : Realized C P Ty}
    (hreal : RealizesProgram R.code R.env R.tc R.pr R.prog R.nodeOf R.val)
    (hr : Reaches R.code R.env (Machine.start R.code) m) :
    ∀ o w, (o, w) ∈ m.walks →
      ∃ t, CreatedAs R.code R.env R.prog R.nodeOf m o t ∧ w = releaseWalk R.tc t := by
  have creates : CreationsWalkTheirType R.code R.env R.tc R.prog R.nodeOf := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hreal
    exact h.1
  refine reaches_invariant (fun m => ∀ o w, (o, w) ∈ m.walks →
      ∃ t, CreatedAs R.code R.env R.prog R.nodeOf m o t ∧ w = releaseWalk R.tc t)
    (by
      intro o w hw
      obtain ⟨i, x, rfl, get, rfl⟩ := Machine.start_walk_mem hw
      obtain ⟨_, t, typed, _, walk⟩ := (StartState.realized hreal).objects i x get
      exact ⟨t, .inl ⟨i, x, rfl, get, typed⟩, walk⟩) ?_ hr
  intro m m' s hrm ih hstep o w hw
  have oldRecord (mem : (o, w) ∈ m.walks) :
      ∃ t, CreatedAs R.code R.env R.prog R.nodeOf m' o t ∧ w = releaseWalk R.tc t := by
    obtain ⟨t, made, eq⟩ := ih o w mem
    exact ⟨t, made.later hstep, eq⟩
  cases s
  case host =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, given, rfl⟩ := Strands.stepAt_host hstep
    obtain ⟨_, written, rfl⟩ := HostCalls.produce_step given
    refine oldRecord ?_
    rw [← emit_walks m _ _, ← writes_walks written]
    exact hw
  case terminate =>
    rw [terminate_walks hstep] at hw
    exact oldRecord hw
  rename_i s
  change stepBy R.code R.env m s = some m' at hstep
  rcases step_walks hrm (fun _ _ _ _ _ run res => row_controls hreal run res) hstep with ⟨same, _⟩ | ⟨st, f, store, evs, k, walk, v, d, n, hrun, hex, added⟩
  · rw [same] at hw
    exact oldRecord hw
  · rw [added] at hw
    rcases List.mem_append.mp hw with old | fresh
    · exact oldRecord old
    obtain ⟨fn, j, b, node, x, src, t, point, hb, hn, share, ht⟩ :=
      creates m s st f store evs _ _ _ _ _ hrun hex
    obtain ⟨key, same⟩ := Prod.mk.inj (List.mem_singleton.mp fresh)
    exact ⟨t, .inr ⟨m, _, s, st, f, store, evs, _, _, _, _, _, fn, j, b, node, x, src,
      hrun, hex, point, hb, hn, share, key, hstep, .refl _⟩, same.trans ht⟩

end WalkOrder

/-- Each recorded object walk and each indexed scope-exit walk follows
the release walk of its type [STOR-3]. -/
theorem releaseWalkOrder : ReleaseWalkOrder := by
  intro C P Ty _ _ R m hp
  refine ⟨?_, ?_⟩
  · intro o w hw
    obtain ⟨t, _, eq⟩ := WalkOrder.objects (R := R) hp.1 hp.2.2.1 o w hw
    exact ⟨t, eq⟩
  intro st f fn j hr store evs ctl rel hres hc b node a hb hn ha
  exact releaseWalkOrder_edges hr hres hc hb hn ha

end Kernel
