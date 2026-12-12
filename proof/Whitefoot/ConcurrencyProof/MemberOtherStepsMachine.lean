import Whitefoot.ConcurrencyProof.MemberOtherStepsRows

/-! # The invariant along the actual execution

For a step of a prefix use the site's facts at that prefix. Only the
committed step extends the path. No definedness premise is needed.
-/

namespace Kernel.OtherStep

variable {C P Q : Type} [Code C P] {J : Judges Q} {V : Views Q} {den : Denotes Q}
  {c : C} {env : Env} {m n last : Machine P} {s : StrandId} {x : Strand P}
  {eff : List Effect} {r : StrandReach} {acts : List ActId}

private theorem reduction {i : Nat} {cl : Cell}
    (h : reduceCell m s r acts i cl = .ok n) : Quiet m n := by
  simp only [reduceCell] at h
  split at h
  · split at h <;> try contradiction
    split at h <;> try contradiction
    exact (quiet_emit _ _ _).trans (quiet_write h)
  · split at h
    · exact (quiet_emit _ _ _).trans (quiet_write h)
    · cases h; exact quiet_emit _ _ _

private theorem reductions {i : Nat} {cs : List Cell}
    (h : reduceCells m s r acts i cs = .ok n) : Quiet m n := by
  induction cs generalizing m i with
  | nil => simp [reduceCells] at h; subst n; exact .refl _
  | cons cl cs ih =>
    rw [reduceCells] at h
    split at h <;> try contradiction
    rename_i u hu
    exact (reduction hu).trans (ih h)

private theorem join_results {ids : List StrandId}
    (h : joinResults m s r ids = .ok n) : Quiet m n := by
  induction ids generalizing m with
  | nil => simp [joinResults] at h; subst n; exact .refl _
  | cons i ids ih =>
    rw [joinResults] at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    · split at h <;> try contradiction
      rename_i u hu
      exact (quiet_write hu).trans (ih h)
    · exact ih h

private theorem atomic_step (a : Turn J V m x) (empty : x.pending = []) {o : ObjId}
    {hd : Atomic} {seen : List (Held × Nat)} {pt : P}
    (h : atomicStep m (tick x) o hd seen pt = .next n eff) : Result J V m n x := by
  simp only [atomicStep] at h
  split at h
  · split at h <;> try contradiction
    cases h
    exact a.quiet (quiet_emit _ _ _) rfl rfl a.loc.frames empty
  · split at h <;> try contradiction
    split at h <;> try contradiction
    · cases h
      exact a.go (quiet_emit _ _ _) rfl rfl rfl empty
    · split at h <;> try contradiction
      cases h
      exact a.quiet (.refl _) rfl rfl a.loc.frames empty

private theorem pending_step (a : Turn J V m x) {p : Pending} {rest : List Pending}
    (queue : x.pending = p :: rest)
    (h : pendingStep m { tick x with pending := rest } p = .next n eff) : Result J V m n x := by
  have before := a.loc.queue
  rw [queue] at before
  have tail : Queue m x.writes rest := fun _ mem => before _ (List.mem_cons_of_mem _ mem)
  have finishPending : ∀ u : Machine P, ∀ ps, u.strands = m.strands → u.origins = m.origins →
      u.members = m.members → Life m u → Ends u ps →
      Result J V m (u.setStrand { tick x with pending := ps ++ rest }) x := by
    intro u ps hs ho hm l ends
    refine a.put (.sameLists ho hm) l hs rfl rfl a.loc.frames ?_ ?_
    · intro entry mem
      exact (List.mem_append.mp mem).elim (ends _ entry) (l.queue tail entry)
    · intro e
      exact absurd e (by change x.completed ≠ true; simp [a.active])
  cases p with
  | release place walk =>
    simp only [pendingStep] at h
    split at h <;> try contradiction
    rename_i u ps hu
    cases h
    obtain ⟨q, e⟩ := quiet_release hu
    exact finishPending u ps q.strands q.origins q.members q.life e
  | endOfLife i dest =>
    simp only [pendingStep] at h
    split at h <;> try contradiction
    rename_i u ps hu
    cases h
    obtain ⟨hs, ho, hm, l, e⟩ := end_life (before _ List.mem_cons_self) hu
    exact finishPending u ps hs ho hm l e

private theorem row_step (a : Turn J V m x)
    (sites : SitesFaithfulIn c J V den env last) (permitted : PermittedChoice J V env)
    (past : PassesThrough c env last m) (run : x.mode = .run) (empty : x.pending = [])
    (h : rowStep c env m (tick x) = .next n eff) : Result J V m n x := by
  unfold rowStep at h
  cases stack : x.frames with
  | nil => simp [tick, stack] at h
  | cons f fs =>
    simp only [show (tick x).frames = f :: fs from stack] at h
    split at h <;> try contradiction
    rename_i store evs ctl row
    have row' : execRow x.reach (Code.rowAt c f.point f.act) m.store [] = .ok store evs ctl := row
    have mem := lookup_mem a.here
    refine row_control a ?_ empty stack ?_ ?_ h
    · refine Quiet.trans ?_ (quiet_claims _ _)
      apply Quiet.trans _ (quiet_emit _ _ _)
      exact .same rfl rfl rfl rfl
    · rintro wait y ⟨k, hk, tk⟩ pre
      have forbidden := sites.2.1 m x f fs store evs ctl y k past mem run empty stack row' wait hk pre
      exact Bool.noConfusion (((a.valid.views y k hk tk).2).symm.trans forbidden)
    · intro xs cs pt eq take i hi
      subst ctl
      have fits := (sites.1 m x f fs store evs xs cs pt past mem run empty stack row').1
      rw [take] at fits
      have good := SiteView.unbarred _ J fits (permitted _ _ take) hi
      simp [Member.barred] at good
      exact good.1.1.1

set_option maxHeartbeats 800000 in
private theorem raw (v : Valid J V m) (sites : SitesFaithfulIn c J V den env last)
    (permitted : PermittedChoice J V env) (past : PassesThrough c env last m)
    (hx : m.strand? x.id = some x) (inc : x.completed = false)
    (h : stepStrand c env m x.id = .next n eff) : Result J V m n x := by
  obtain ⟨alive, _, active⟩ := stepStrand_next_shape h
  simp only [stepStrand, alive, hx, inc, active, Bool.false_eq_true, ite_false] at h
  cases queue : x.pending with
  | cons p rest =>
    have a : Turn J V m x := ⟨v, hx, inc, by simp [Ready, queue]⟩
    simp only [queue] at h
    exact pending_step a queue h
  | nil =>
    simp only [queue] at h
    cases mode : x.mode with
    | run =>
      have a : Turn J V m x := ⟨v, hx, inc, by simp [Ready, mode, Mode.joins]⟩
      simp only [mode] at h
      exact row_step a sites permitted past mode queue h
    | host d pt =>
      have a : Turn J V m x := ⟨v, hx, inc, by simp [Ready, mode, Mode.joins]⟩
      simp only [mode] at h
      split at h <;> try contradiction
      rename_i u hu
      cases h
      exact a.go ((quiet_emit _ _ _).trans (quiet_write hu)) rfl rfl rfl queue
    | atomic o hd seen pt =>
      have a : Turn J V m x := ⟨v, hx, inc, by simp [Ready, mode, Mode.joins]⟩
      simp only [mode] at h
      exact atomic_step a queue h
    | joining ids cells pt =>
      simp only [mode] at h
      split at h <;> try contradiction
      rename_i can
      have a : Turn J V m x := by
        refine ⟨v, hx, inc, ?_⟩
        intro _ i j b hb live
        have mem : i ∈ ids := by simpa [mode, Mode.joins] using j
        unfold waitingAtJoin at can
        have e := List.find?_eq_none.mp can i mem
        simp [hb, live] at e
      split at h <;> try contradiction
      rename_i u hu
      split at h <;> try contradiction
      rename_i z hz
      cases h
      have q := ((quiet_emit _ _ _).trans (reductions hu)).trans (join_results hz)
      refine a.go ?_ rfl rfl rfl queue
      have qe := q.trans (quiet_emit z x.id ((ids.map fun i => (i, 0)).flatMap (activationEnd z.store)))
      exact qe.trans (.same rfl rfl rfl rfl)

theorem step (v : Valid J V m) (sites : SitesFaithfulIn c J V den env last)
    (permitted : PermittedChoice J V env) (past : PassesThrough c env last m)
    (h : stepBy c env m s = some n) :
    ∃ x, m.strand? s = some x ∧ x.completed = false ∧ Result J V m n x := by
  obtain ⟨u, e, hu⟩ := stepBy_next h
  obtain ⟨_, ⟨x, hx, inc⟩, _⟩ := stepStrand_next_shape hu
  obtain rfl := lookup_id hx
  unfold stepBy at h
  rw [hu] at h
  simp only at h
  split at h <;> try contradiction
  cases h
  exact ⟨x, hx, inc, (raw v sites permitted past hx inc hu).commit _⟩

private theorem chain (left : Reaches c env m n) (right : Reaches c env n last) :
    Reaches c env m last := by
  induction left with
  | refl => exact right
  | step _ _ _ i h _ ih => exact .step _ _ _ i h (ih right)

private theorem along (sites : SitesFaithfulIn c J V den env last)
    (permitted : PermittedChoice J V env) (path : Reaches c env m n)
    (before : Reaches c env (Machine.start c) m) (after : Reaches c env n last)
    (v : Valid J V m) : Valid J V n := by
  induction path with
  | refl => exact v
  | step u t w i h rest ih =>
    have reach : Reaches c env u last := .step _ _ _ i h (chain rest after)
    obtain ⟨_, _, _, g⟩ := step v sites permitted ⟨before, reach⟩ h
    exact ih (before.tail h) after g.valid

theorem valid {T : Place → Owned → Prop} (facts : MemberFacts c env J V den T m) :
    Valid J V m :=
  along facts.faithful.sites facts.permitted facts.reached (.refl _) (.refl _) (.initial _)

end Kernel.OtherStep
