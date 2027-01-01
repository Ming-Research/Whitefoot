module

public import Whitefoot.LaunchViewsProof
public import Whitefoot.ConcurrencyProof.JoinLaunch
public import Whitefoot.ConcurrencyProof.SoloAgreement

/-!
# The members a step adds (PAR-1, PAR-2)

A step adds to the list of members the records of one launch, or nothing
(`newMembers`). Two machines that agree for a strand add the same records by
the strand's next step alone (`SoloAgreement.Agree.born`), whatever other
strands have added before.

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine.
-/

@[expose] public section


namespace Kernel.SoloAgreement

open FrameStep Lineage Launch

variable {C P : Type} [Code C P] {c : C} {env : Env} {m n u u' v v' : Machine P}
  {y : StrandId} {gone : ActId → Prop}

/-- What a step adds to the members: the records of the site its strand
launches, if it launches one. -/
theorem newMembers (step : stepBy c env m y = some n) :
    n.members = m.members ∨ ∃ st f fs, m.strand? y = some st ∧ st.frames = f :: fs ∧
      ∃ len, n.members = m.members ++ records f.origin (m.counts f.origin).sites
          (env.overlap f.origin (m.counts f.origin).sites) (m.counts f.origin).started 0 len ∧
        (n.counts f.origin).started = (m.counts f.origin).started + len := by
  rcases LaunchViews.stepAt_launches (show stepAt c env m (.strand y) = some n from step) with
    ⟨_, _, same⟩ | ⟨st, f, es, cs, q, who, site, _⟩
  · exact .inl same
  obtain rfl := StepSource.strand.inj who
  obtain ⟨look, empty, mode, ⟨fs, frames⟩, store, evs, row⟩ := site
  obtain ⟨u, eff, next⟩ := stepBy_next step
  obtain ⟨live, ⟨a, found, active⟩, room⟩ := stepStrand_next_shape next
  obtain rfl := Option.some.inj (look.symm.trans found)
  have run : Launch.Running c env m st f fs store evs (.overlap es cs q) :=
    ⟨live, look, active, room, empty, mode, frames, row⟩
  have done : ∀ {taken : Bool} {extra : List (String × Held)} {parent : Strand P} {born : List (Strand P)},
      env.overlap f.origin (m.counts f.origin).sites = taken →
      Launch.Launched m n st f.origin taken es extra store evs parent born →
      ∃ len, n.members = m.members ++ records f.origin (m.counts f.origin).sites
          (env.overlap f.origin (m.counts f.origin).sites) (m.counts f.origin).started 0 len ∧
        (n.counts f.origin).started = (m.counts f.origin).started + len := by
    intro taken extra parent born choice launch
    obtain ⟨⟨u, batch, counts, members, _⟩, _⟩ := launch
    have same : (prepare m st.id f.origin store evs).members = m.members := FrameSample.afterRow_members _ _ _ _
    refine ⟨es.length, ?_, ?_⟩
    · simp only [members, batch.members, same, preparedCount, choice]
    · simp only [counts, batch.count, preparedCount, bump]
  cases choice : env.overlap f.origin (m.counts f.origin).sites with
  | false =>
    have all := done choice (orderedExact run choice step)
    exact .inr ⟨st, f, fs, look, frames, all⟩
  | true =>
    have all := done choice (takenExact run choice step)
    exact .inr ⟨st, f, fs, look, frames, all⟩

omit [Code C P] in
private theorem headOrigin {st : Strand P} {f : Frame P} {fs : List (Frame P)} (look : m.strand? y = some st)
    (frames : st.frames = f :: fs) : m.originOf y = f.origin := by
  unfold Machine.originOf
  rw [look]
  show st.origin = f.origin
  rw [Strand.origin, frames]

/-- The next steps of a strand from two machines that agree for it add the
same members. Each machine has given an origin to every member it lists. -/
theorem Agree.born (A : Agree gone y u v) (hu : Sound u) (hv : Sound v) (far : ∀ act, gone act → ¬ y <+: act.1)
    (near : Local gone y u u') (ku : ∀ d ∈ u.members, Reserved u d.1) (kv : ∀ d ∈ v.members, Reserved v d.1)
    (step : stepBy c env.solo u y = some u') (stepV : stepBy c env.solo v y = some v') :
    ∃ added, u'.members = u.members ++ added ∧ v'.members = v.members ++ added := by
  have step₀ : stepAt c ({ env.inOrder with inputs := { env.inputs with termination := none } } : Env).unordered u
      (.strand y) = some u' := step
  obtain ⟨w, sw, _, _, counts, _, _, _, _, listed, _⟩ :=
    FrameRepeated.repeats hu.framed hv.framed step₀ (A.reads hu hv far near rfl step₀)
  obtain rfl : w = v' := Option.some.inj (sw.symm.trans stepV)
  have counts : w.counts (u.originOf y) = u'.counts (u.originOf y) := counts
  have unused : ∀ {a : Machine P} {o : StrandId} {k : MemberKey}, (∀ d ∈ a.members, Reserved a d.1) →
      (o ++ [(a.counts o).started], k) ∉ a.members := by
    intro a o k used mem
    exact Nat.lt_irrefl _ (used _ mem o _ (List.prefix_refl _))
  have under : ∀ {st : Strand P} {f : Frame P} {fs : List (Frame P)}, u.strand? y = some st → st.frames = f :: fs →
      v.counts f.origin = u.counts f.origin := by
    intro st f fs look frames
    have own := ((hu.everyone y st look).origin hu.inv look).under
    rw [headOrigin look frames] at own
    exact A.counts _ own
  rcases newMembers step with same | ⟨st, f, fs, look, frames, len, eq, count⟩ <;>
    rcases newMembers stepV with same' | ⟨st', f', fs', look', frames', len', eq', count'⟩
  · exact ⟨[], by rw [same, List.append_nil], by rw [same', List.append_nil]⟩
  · have here := under (A.strand.symm.trans look') frames'
    cases len' with
    | zero => exact ⟨[], by rw [same, List.append_nil], eq'⟩
    | succ k =>
      have mem : (f'.origin ++ [(v.counts f'.origin).started],
          (⟨f'.origin, (v.counts f'.origin).sites, 0,
            env.solo.overlap f'.origin (v.counts f'.origin).sites⟩ : MemberKey)) ∈ w.members := by
        rw [eq']
        exact List.mem_append_right _ List.mem_cons_self
      rcases (listed _).2 mem with old | new
      · exact (unused kv old).elim
      · rw [same, here] at new
        exact (unused ku new).elim
  · have here := under look frames
    cases len with
    | zero => exact ⟨[], eq, by rw [same', List.append_nil]⟩
    | succ k =>
      have mem : (f.origin ++ [(u.counts f.origin).started],
          (⟨f.origin, (u.counts f.origin).sites, 0,
            env.solo.overlap f.origin (u.counts f.origin).sites⟩ : MemberKey)) ∈ u'.members := by
        rw [eq]
        exact List.mem_append_right _ List.mem_cons_self
      rcases (listed _).1 mem with old | new
      · exact (unused ku old).elim
      · rw [same', ← here] at new
        exact (unused kv new).elim
  · have here := under look frames
    obtain rfl := Option.some.inj (look.symm.trans (A.strand.symm.trans look'))
    obtain ⟨rfl, rfl⟩ := List.cons.inj (frames.symm.trans frames')
    rw [headOrigin look frames] at counts
    have size : len' = len := by
      rw [counts, count, here] at count'
      omega
    refine ⟨_, eq, ?_⟩
    rw [eq', here, size]

#print axioms newMembers
#print axioms Agree.born

end Kernel.SoloAgreement
