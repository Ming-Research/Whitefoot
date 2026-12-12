import Whitefoot.OwnProofs.Consequences

/-!
# Part L4, block G, part 7. Derived release walks [STOR-3]

The object clause of `ReleaseWalkOrder` uses `CreationsWalkTheirType`
when a creation adds a record. The edge clause is `releaseWalkOrder_edges`
and applies independently of the two release-list properties.
-/

namespace Kernel
namespace WalkOrder

variable {P : Type} {m m' : Machine P}

private theorem emit_walks (m : Machine P) (s : StrandId) (ks : List EvKind) :
    (m.emit s ks).walks = m.walks := by
  unfold Machine.emit
  split <;> rfl

private theorem claims_walks : ∀ (as : List Access) (m : Machine P),
    (m.noteClaims as).walks = m.walks
  | [], _ => rfl
  | a :: as, m => by
    have ih := claims_walks as
    unfold Machine.noteClaims at ih ⊢
    rw [List.foldl_cons, ih]
    split <;> (try split) <;> rfl

private theorem write_walks {s : StrandId} {holding : List ObjId} {dest : Place} {v : Held}
    (h : lifecycleWrite m s holding dest v = .ok m') : m'.walks = m.walks := by
  simp only [lifecycleWrite] at h
  split at h
  · cases h
    exact emit_walks _ _ _
  · cases h

private theorem writes_walks {s : StrandId} {holding : List ObjId} {pairs : List (Place × Held)}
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

private theorem end_walks {s : StrandId} {o : ObjId} {ps : List Pending}
    (h : endHandle m s o none = .ok (m', ps)) : m'.walks = m.walks := by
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

private theorem release_walks {w : Owned → List ObjId} {s : StrandId} {q : Place} {ps : List Pending}
    (h : release w m s q = .ok (m', ps)) : m'.walks = m.walks := by
  simp only [release] at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (cases h; exact emit_walks _ _ _)
    | (rw [ends_walks h]; simp [emit_walks])

private theorem life_walks {s : StrandId} {o : ObjId} {r : Option Place} {ps : List Pending}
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
    simp [Machine.setStrand, emit_walks]
  all_goals split at h
  all_goals
    first
      | (cases h; done)
      | (rename_i m₂ _ hr; cases h; exact release_walks (m' := m₂) hr)
      | (rename_i m₂ _ hr; cases h; exact life_walks (m' := m₂) hr)

private theorem create_walks {s : StrandId} {holding : List ObjId} {o : ObjId} {k : ObjKind}
    {w : Owned → List ObjId} {v : Owned} {d : Place}
    (h : create m s holding o k w v d = .ok m') : m'.walks = m.walks ++ [(o, w)] := by
  simp only [create] at h
  rw [write_walks h, emit_walks]

/-- Only the creation control appends a walk, using the function the row gave. -/
private theorem control_walks {env : Env} {st : Strand P} {f : Frame P} {callers : List (Frame P)}
    {ctl : Control P} {accs : List Access} {eff e : List Effect} (hc : ctl.realizable = true)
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
  case ret =>
    cases callers <;> simp only [applyControl] at h
    all_goals repeat' split at h
    all_goals first
      | (cases h; done)
      | (cases h; simp [Machine.setStrand, emit_walks]; done)
      | (rename_i _ hw; have eq := writes_walks hw; cases h; simp [Machine.setStrand, eq, emit_walks])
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
  all_goals cases hc

/-- A later state of an object may differ from its initial value. The
creation premise identifies the entire function retained for that object. -/
private theorem objects {C Ty : Type} [Code C P] [DecidableEq Ty] {R : Realized C P Ty}
    (hreal : RealizesProgram R.code R.env R.tc R.pr R.prog R.nodeOf R.val)
    (hr : Reaches R.code R.env (Machine.start R.code) m) :
    ∀ o w, (o, w) ∈ m.walks → ∃ t, w = releaseWalk R.tc t := by
  have creates : CreationsWalkTheirType R.code R.env R.tc R.prog R.nodeOf := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := hreal
    exact h
  refine reaches_invariant (fun m => ∀ o w, (o, w) ∈ m.walks → ∃ t, w = releaseWalk R.tc t)
    (by simp [Machine.start]) ?_ hr
  intro m m' s hrm ih hstep o w hw
  obtain ⟨x, hsts, hmode, _⟩ := reached_shape hreal hrm
  cases s
  case host => exact (RunShape.no_production hsts hmode hstep).elim
  case terminate =>
    simp only [stepAt, terminateStep] at hstep
    repeat' split at hstep
    all_goals cases hstep
    all_goals exact ih o w hw
  rename_i s
  change stepBy R.code R.env m s = some m' at hstep
  obtain ⟨m₂, e, hss⟩ := stepBy_next hstep
  unfold stepBy at hstep
  simp only [hss] at hstep
  split at hstep <;> cases hstep
  change (o, w) ∈ m₂.walks at hw
  obtain ⟨hend, ⟨st, hs, hcomp⟩, hexh⟩ := stepStrand_next_shape hss
  have hst := RunShape.strand_eq hsts hs
  subst hst
  cases hp : st.pending with
  | cons p rest =>
    rw [stepStrand_pending hend hs hcomp hexh hp] at hss
    rw [pending_walks hss] at hw
    exact ih o w hw
  | nil =>
    rw [stepStrand_row hend hs hcomp hexh hp hmode] at hss
    have hreach : ({ st with steps := st.steps + 1 } : Strand P).reach = st.reach := rfl
    unfold rowStep at hss
    rw [hreach] at hss
    cases hfr : st.frames with
    | nil => simp [hfr] at hss
    | cons f callers =>
      have hrun : RunningFrame R.code R.env m s st f := ⟨hrm, hend, hs, hp, hmode, callers, hfr⟩
      obtain ⟨fn, j, _, hrz⟩ := realizes_at hreal hrun
      cases hex : execRow st.reach (Code.rowAt R.code f.point f.act) m.store [] with
      | stuck why => simp [hfr, hex] at hss
      | ok store evs ctl =>
        rw [hex] at hrz
        simp only [hfr, hex] at hss
        rw [control_walks (stepRealizes_realizable hrz) hss, claims_walks, emit_walks] at hw
        rcases List.mem_append.mp hw with old | fresh
        · exact ih o w old
        split at fresh
        · obtain ⟨_, _, _, _, _, _, t, _, _, _, _, ht⟩ :=
            creates m s st f store evs _ _ _ _ _ hrun hex
          exact ⟨t, (congrArg Prod.snd (List.mem_singleton.mp fresh)).trans ht⟩
        · contradiction

end WalkOrder

/-- Each recorded object walk and each indexed scope-exit walk follows
the release walk of its type [STOR-3]. -/
theorem releaseWalkOrder : ReleaseWalkOrder := by
  intro C P Ty _ _ R m hp
  refine ⟨WalkOrder.objects (R := R) hp.1 hp.2.2.1, ?_⟩
  intro st f fn j hr store evs ends rel n hres b node a hb hn ha
  exact releaseWalkOrder_edges hr hres hb hn ha

end Kernel
