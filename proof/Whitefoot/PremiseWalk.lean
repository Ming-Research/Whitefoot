module

public import Whitefoot.PremiseFormsProof
public import Whitefoot.ConcurrencyLemmas
public import Whitefoot.ConcurrencyProof.FrameStep
public import Whitefoot.ConcurrencyProof.MemberHandles

/-!
# What a walk of every interleaving gives part L12's per-machine premises

A walk under one environment `e₀` with every order open, which names no
termination, whose test at each machine gives `premisesAt`
(`PremiseForms.lean`), and every one of whose strands that reads the
implementation's choice reads it at one key `k₀`, speaks of every environment
`env` that chooses at `k₀` as `e₀` does (`PremisesWalked.of_walk`): every
machine an execution under `env` reaches, with its orders or with every order
open, is one the walk reaches or the host's termination of one
(`reaches_choice`), since a step the inputs allow is one with every order open
(`openOrdersAllowEveryStep`). Every machine the walk reaches passes
`premisesAt`. The host's termination of a machine keeps its strands, store,
objects, counts and members and adds only its own event to the trace
(`TerminatedFrom`), so the premises that speak of every machine an execution
passes through hold at it too; a machine at which a step is taken is one the
walk reaches (`PremisesWalked.live`). A member's run alone, overlapping
nothing, takes only steps the walk takes, since only the root strand reads the
choice (`rootChoosesAt`) and no member is the root (`PremisesWalked.solo`): so
its machines pass `premisesAt` too, with no walk of their own.

From the forms' soundness (`PremiseFormsProof.lean`) this gives part L12's
per-machine premises at every machine an execution under `env` reaches:
`StepsFaithful`, `CellsLawfulIn`, `ObligationsSound`, the members done at a
final the host did not terminate (`HostTerminated`) where the trusted base
reports no exhaustion (`PremisesWalked.finals`: a machine with a step no order
blocks is final under no such environment, while the host may terminate an
execution wherever its members are), and the parts of `MemberFacts` that are
facts of the execution (`sites`, `resources`), and `HandleFacts`.

Nothing here formalizes a sentence of the specification: it is proof
machinery for part L14's first case of automatic overlap.
-/

@[expose] public section


namespace Kernel

variable {C P Q α : Type} [Code C P]

section

variable {c : C} {J : Judges Q} {S : SitesOf Q} {e₀ : Env} {k₀ : StrandId × Nat}

theorem premisesAt_base {m : Machine P} (h : premisesAt c J S e₀ k₀ m = true) :
    premisesAtBase c J S e₀ k₀ m = true := by
  simp only [premisesAt, Bool.and_eq_true] at h
  exact h.1

/-- At a machine that passes `premisesAt`, a strand at a member's first frame
makes a self-tail transfer only where the member's view has a row that leaves
it. -/
theorem premisesAt_firstFrame {m : Machine P} (h : premisesAt c J S e₀ k₀ m = true) :
    firstFrameChecks S c m = true := by
  simp only [premisesAt, Bool.and_eq_true] at h
  exact h.2

theorem premisesAt_parts {m : Machine P} (h : premisesAt c J S e₀ k₀ m = true) :
    checkedAt c e₀ k₀ m = true ∧ rootChoosesAt c k₀ m = true ∧ readsNoInput c m = true ∧
      sitesAtChoice e₀ J S c m = true ∧ rowsStayLocalAt c e₀.unordered m = true ∧
      handlesCountedAt m = true ∧ noCellsAt c m = true ∧ coveredInB S m = true ∧ copyNamesAt c m = true ∧
      soloRowsAt c e₀.unordered m = true ∧ doneOrInnerStepB c e₀.unordered m = true ∧ resourcesB m = true := by
  simpa only [premisesAtBase, Bool.and_eq_true, and_assoc] using premisesAt_base h

/-- The parts of `premisesAt` that say how a machine reads the inputs and
the choice. -/
theorem premisesAt_reads {m : Machine P} (h : premisesAt c J S e₀ k₀ m = true) :
    inputFree c m = true ∧ choiceAt c k₀ m = true := by
  obtain ⟨hin, _, _, hch⟩ := checkedAt_parts m (premisesAt_parts h).1
  exact ⟨hin, hch⟩

end

/-- A machine at which a strand steps has not ended. -/
theorem ended_of_stepBy {c : C} {env : Env} {m m' : Machine P} {s : StrandId}
    (h : stepBy c env m s = some m') : m.ended = none := by
  obtain ⟨_, _, hn⟩ := stepBy_next h
  exact (stepStrand_next_shape hn).1

/-- A machine at which the host produces an outcome has not ended. -/
theorem ended_of_produce {c : C} {env : Env} {m m' : Machine P} {s : StrandId}
    (h : stepAt c env m (.host s) = some m') : m.ended = none := by
  simp only [stepAt] at h
  split at h
  · rename_i hmay
    simp only [Machine.hostMay, Bool.and_eq_true, Option.isNone_iff_eq_none] at hmay
    exact hmay.1
  · cases h

/-! ## The host's termination of a machine -/

/-- Machine `m` is the host's termination of machine `x`, which had not
ended: it keeps `x`'s state but for its end, its counts of host effects and
of ends, and its trace, to which it adds its one event where the trace is
kept [HOST-2]. -/
structure TerminatedFrom (x m : Machine P) : Prop where
  store : m.store = x.store
  objects : m.objects = x.objects
  walks : m.walks = x.walks
  strands : m.strands = x.strands
  origins : m.origins = x.origins
  members : m.members = x.members
  shared : m.shared = x.shared
  hostDone : m.hostDone = x.hostDone + 1
  ends : m.ends = x.ends + 1
  live : x.ended = none
  ended : m.ended.isSome = true
  byHost : m.endedByHost = true
  trace : ∃ v, m.trace = if x.record then
    x.trace.push { strand := [], kind := .hostTermination v, origin := [], byHost := true } else x.trace

theorem terminate_from {c : C} {env : Env} {x m : Machine P} (h : stepAt c env x .terminate = some m) :
    TerminatedFrom x m := by
  simp only [stepAt] at h
  split at h
  · rename_i hmay
    have hxe : x.ended = none := by
      simp only [Machine.hostMay, Bool.and_eq_true, Option.isNone_iff_eq_none] at hmay
      exact hmay.1
    unfold terminateStep at h
    split at h
    · rename_i k v _
      split at h
      · cases h
        exact { store := rfl, objects := rfl, walks := rfl, strands := rfl, origins := rfl, members := rfl,
                shared := by first | rfl | simp [commit],
                hostDone := by first | rfl | simp [commit],
                ends := by first | rfl | simp [commit],
                live := hxe, ended := rfl, byHost := rfl, trace := ⟨v, rfl⟩ }
      · cases h
    · cases h
  · cases h

/-- Where the machine at which the host produces outcomes and terminates
holds no objects and has taken no ordered effect, orders naming one host
effect and one end cover its termination. -/
theorem ordersWithin_terminated {x m : Machine P} (h : TerminatedFrom x m) (hx : ordersWithin 0 0 0 x = true) :
    ordersWithin 0 1 1 m = true := by
  unfold ordersWithin at hx ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hx ⊢
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hx
  rw [h.shared, h.hostDone, h.ends, h.objects]
  exact ⟨⟨⟨h1, by omega⟩, by omega⟩, h4⟩

/-- Whether an event is at an index of the trace and the machine's release
of an object there: what reads only the trace up to that index and the
objects. -/
theorem objectReleaseAt_eq {x m : Machine P} (hobj : m.objects = x.objects) {i : Nat}
    (hget : m.trace[i]? = x.trace[i]?) (htake : m.trace.toList.take i = x.trace.toList.take i) :
    m.objectReleaseAt i = x.objectReleaseAt i := by
  unfold Machine.objectReleaseAt Machine.cleanupObject? Machine.obj?
  rw [hget, htake, hobj]

namespace TerminatedFrom

variable {x m : Machine P}

theorem counts_eq (h : TerminatedFrom x m) : m.counts = x.counts := by
  funext o
  simp only [Machine.counts, h.origins]

theorem obj?_eq (h : TerminatedFrom x m) (o : ObjId) : m.obj? o = x.obj? o := by
  simp only [Machine.obj?, h.objects]

theorem not_live (h : TerminatedFrom x m) : m.ended ≠ none := by
  intro he
  have hs := h.ended
  simp [he] at hs

/-- Where the trace is kept, the host's termination is in it. -/
theorem hostTerminated (h : TerminatedFrom x m) (hrec : x.record = true) : HostTerminated m := by
  obtain ⟨v, htr⟩ := h.trace
  rw [hrec, ite_eq_left rfl] at htr
  exact ⟨{ strand := [], kind := .hostTermination v, origin := [], byHost := true },
    by rw [htr, Array.toList_push]; exact List.mem_append_right _ (List.mem_singleton_self _), v, rfl⟩

theorem handlesHeld_eq (h : TerminatedFrom x m) (o : ObjId) : handlesHeld m o = handlesHeld x o := by
  unfold handlesHeld Machine.joinsLater
  rw [h.store, h.strands, h.byHost, h.live]
  simp

theorem handlesCountedAt_of (h : TerminatedFrom x m) (hx : handlesCountedAt x = true) :
    handlesCountedAt m = true := by
  unfold handlesCountedAt at hx ⊢
  rw [List.all_eq_true] at hx ⊢
  intro p hp
  rw [h.objects] at hp
  obtain ⟨o, ob⟩ := p
  have hp' := hx (o, ob) hp
  simpa only [h.handlesHeld_eq] using hp'

theorem resourcesB_of (h : TerminatedFrom x m) (hx : resourcesB x = true) : resourcesB m = true := by
  have owned : pendingOwnedB m = pendingOwnedB x := by
    funext st
    unfold pendingOwnedB Machine.walk?
    simp only [h.store, h.objects, h.walks, h.obj?_eq]
  unfold resourcesB at hx ⊢
  rw [h.store, h.strands, owned]
  exact hx

theorem privateWord_eq (h : TerminatedFrom x m) (y : StrandId) (r : Root) :
    m.privateWord y r = x.privateWord y r := by
  cases r with
  | word o =>
    simp only [Machine.privateWord, Machine.handlesConfined, h.obj?_eq, h.store, h.strands, h.byHost,
      h.live, Bool.true_or, Option.any, Bool.not_false, Bool.or_true]
  | _ => rfl

theorem wordCallsIn_of (h : TerminatedFrom x m) {V : Views Q} {J : Judges Q} (hx : wordCallsIn J V x = true) :
    wordCallsIn J V m = true := by
  obtain ⟨v, htr⟩ := h.trace
  unfold wordCallsIn at hx ⊢
  simp only [h.members, h.privateWord_eq, h.obj?_eq, htr]
  split
  · rw [Array.toList_push, List.all_append, Bool.and_eq_true]
    exact ⟨hx, rfl⟩
  · exact hx

theorem coveredIn_of (h : TerminatedFrom x m) {V : Views Q} {den : Denotes Q} (hx : CoveredIn V den x) :
    CoveredIn V den m := by
  intro i e a y k hi hkind hrel hmem htaken hpre
  have hcov : AccessCovered V den m y k a ↔ AccessCovered V den x y k a := by
    unfold AccessCovered
    rw [h.members]
  obtain ⟨v, htr⟩ := h.trace
  have old : x.trace[i]? = some e ∧ x.objectReleaseAt i = false := by
    split at htr
    · by_cases hlt : i < x.trace.size
      · have hget : m.trace[i]? = x.trace[i]? := by
          rw [htr, ← Array.getElem?_toList, ← Array.getElem?_toList, Array.toList_push,
            List.getElem?_append_left (by simpa using hlt)]
        have htake : m.trace.toList.take i = x.trace.toList.take i := by
          rw [htr, Array.toList_push,
            List.take_append_of_le_length (by simpa using Nat.le_of_lt hlt)]
        rw [hget] at hi
        rw [objectReleaseAt_eq h.objects hget htake] at hrel
        exact ⟨hi, hrel⟩
      · exfalso
        rw [htr, ← Array.getElem?_toList, Array.toList_push,
          List.getElem?_append_right (by simp; omega)] at hi
        cases hd : i - x.trace.toList.length with
        | zero =>
          rw [hd] at hi
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
          subst hi
          cases hkind
        | succ n =>
          rw [hd] at hi
          simp at hi
    · have hget : m.trace[i]? = x.trace[i]? := by rw [htr]
      have htake : m.trace.toList.take i = x.trace.toList.take i := by rw [htr]
      rw [hget] at hi
      rw [objectReleaseAt_eq h.objects hget htake] at hrel
      exact ⟨hi, hrel⟩
  exact hcov.mpr (hx i e a y k old.1 hkind old.2 (by rw [← h.members]; exact hmem) htaken hpre)

end TerminatedFrom

/-- What a walk under `e₀`, which names no termination, gives an
environment `env` that chooses at `k₀` as `e₀` does: every machine the walk
reaches passes `premisesAt`, and every machine an execution under `env` with
every order open reaches is one the walk reaches or the host's termination of
one. -/
structure PremisesWalked (c : C) (J : Judges Q) (S : SitesOf Q) (e₀ : Env) (k₀ : StrandId × Nat)
    (env : Env) : Prop where
  choice : env.overlap k₀.1 k₀.2 = e₀.overlap k₀.1 k₀.2
  free : e₀.inputs.termination = none
  passes : ∀ m : Machine P, Reaches c e₀.unordered (Machine.start c) m → premisesAt c J S e₀ k₀ m = true
  reach : ∀ m : Machine P, Reaches c env.unordered (Machine.start c) m →
    Reaches c e₀.unordered (Machine.start c) m ∨
      ∃ x, Reaches c e₀.unordered (Machine.start c) x ∧ stepAt c env.unordered x .terminate = some m

namespace PremisesWalked

variable {c : C} {J : Judges Q} {S : SitesOf Q} {e₀ env : Env} {k₀ : StrandId × Nat}

theorem of_walk {node : Machine P → Bool} {carry : α → Machine P → α} {leaf : α → Machine P → Bool}
    {n : Nat} {a : α} (hw : walk c e₀.unordered node carry leaf n a (Machine.start c) = true)
    (hnode : ∀ x, node x = true → premisesAt c J S e₀ k₀ x = true) (h0 : e₀.inputs.termination = none)
    (hk : env.overlap k₀.1 k₀.2 = e₀.overlap k₀.1 k₀.2) : PremisesWalked c J S e₀ k₀ env :=
  ⟨hk, h0, fun _ hm => hnode _ (walk_reaches hw hm),
    fun _ hr => reaches_choice h0 hw (fun x hx => premisesAt_reads (hnode x hx)) hk hr⟩

/-- A machine an execution under `env` reaches that has not ended is one the
walk reaches. -/
theorem live (hw : PremisesWalked c J S e₀ k₀ env) {m : Machine P} (hr : Reaches c env (Machine.start c) m)
    (he : m.ended = none) : Reaches c e₀.unordered (Machine.start c) m := by
  rcases hw.reach m (reaches_unordered hr) with hm | ⟨_, _, ht⟩
  · exact hm
  · exact absurd he (terminate_from ht).not_live

/-- Every machine an execution under `env` reaches passes `premisesAt`, or
is the host's termination of a machine the walk reaches. -/
theorem reached (hw : PremisesWalked c J S e₀ k₀ env) {m : Machine P}
    (hr : Reaches c env (Machine.start c) m) :
    premisesAt c J S e₀ k₀ m = true ∨
      ∃ x, Reaches c e₀.unordered (Machine.start c) x ∧ premisesAt c J S e₀ k₀ x = true ∧
        TerminatedFrom x m := by
  rcases hw.reach m (reaches_unordered hr) with hm | ⟨x, hx, ht⟩
  · exact .inl (hw.passes m hm)
  · exact .inr ⟨x, hx, hw.passes x hx, terminate_from ht⟩

/-- Every machine an execution under `env` passes through has the strands,
store, counts and members of a machine that passes `premisesAt`. -/
theorem passed (hw : PremisesWalked c J S e₀ k₀ env) {m₀ : Machine P}
    (hr : Reaches c env (Machine.start c) m₀) :
    ∃ m₁, premisesAt c J S e₀ k₀ m₁ = true ∧ m₀.strands = m₁.strands ∧ m₀.store = m₁.store ∧
      m₀.counts = m₁.counts ∧ m₀.members = m₁.members := by
  rcases hw.reached hr with hm | ⟨x, _, hm, ht⟩
  · exact ⟨m₀, hm, rfl, rfl, rfl, rfl⟩
  · exact ⟨x, hm, ht.strands, ht.store, ht.counts_eq, ht.members⟩

/-- At a machine that passes `premisesAt`, each strand's next step with
every order open under `env` is its step under `e₀`. -/
theorem stepStrand_eq (hw : PremisesWalked c J S e₀ k₀ env) {m : Machine P}
    (hm : premisesAt c J S e₀ k₀ m = true) (s : StrandId) :
    stepStrand c env.unordered m s = stepStrand c e₀.unordered m s := by
  obtain ⟨hin, hch⟩ := premisesAt_reads hm
  exact stepStrand_choice (readsInputs_of_inputFree hin s) (agree_of_choiceAt hch hw.choice s)

/-- At a machine that passes `premisesAt`, a step the inputs of `env` allow
is a step under `e₀` with every order open. -/
theorem stepBy_walked (hw : PremisesWalked c J S e₀ k₀ env) {m m' : Machine P}
    (hm : premisesAt c J S e₀ k₀ m = true) {s : StrandId} (h : stepBy c env m s = some m') :
    stepBy c e₀.unordered m s = some m' := by
  obtain ⟨hin, hch⟩ := premisesAt_reads hm
  exact stepBy_choice hw.free (readsInputs_of_inputFree hin s) (agree_of_choiceAt hch hw.choice s)
    (stepBy_open h)

/-- A strand's step that an execution under `env` takes is one the walk
takes, from a machine it reaches. -/
theorem step_walked (hw : PremisesWalked c J S e₀ k₀ env) {m m' : Machine P}
    (hr : Reaches c env (Machine.start c) m) {s : StrandId} (h : stepBy c env m s = some m') :
    Reaches c e₀.unordered (Machine.start c) m ∧ stepBy c e₀.unordered m s = some m' := by
  have hm := hw.live hr (ended_of_stepBy h)
  exact ⟨hm, hw.stepBy_walked (hw.passes m hm) h⟩

/-- A strand that is not the root's takes, run alone overlapping nothing,
only steps the walk takes: only the root strand reads the choice. -/
theorem solo (hw : PremisesWalked c J S e₀ k₀ env) {y : StrandId} (hy : y ≠ [])
    {inside : Machine P → Prop} {start n : Machine P} (h : StepsAlone c env.solo y inside start n) :
    Reaches c e₀.unordered (Machine.start c) start → Reaches c e₀.unordered (Machine.start c) n := by
  induction h with
  | refl _ => exact id
  | step u u' _ _ hs _ ih =>
    intro hr
    apply ih
    obtain ⟨hcheck, hroot, _⟩ := premisesAt_parts (hw.passes u hr)
    obtain ⟨hin, _⟩ := checkedAt_parts u hcheck
    let e : Env := { env.inOrder with inputs := { env.inputs with termination := none } }
    have hs' : stepBy c e.unordered u y = some u' := hs
    have hs'' := stepBy_choice (env := e) hw.free (readsInputs_of_inputFree hin y)
      (fun st hst k' hk' => absurd ((id_of_strand? hst).symm.trans
        (rootChoosesAt_key hroot (mem_of_strand? hst) hk')) hy) hs'
    exact hr.tail (s := .strand y) hs''

/-! ## The premises at every machine -/

theorem sitesFaithful (hw : PremisesWalked c J S e₀ k₀ env) (m : Machine P) :
    SitesFaithfulIn c J S.view S.denotes env m := by
  unfold SitesFaithfulIn
  refine ⟨?_, ?_, ?_⟩
  · intro m₀ st f callers s' accs members cells next hp hst hmode hpend hf hrow
    obtain ⟨m₁, hm, es, est, ec, _⟩ := hw.passed hp.1
    rw [es] at hst
    rw [est] at hrow
    rw [ec]
    obtain ⟨_, hroot, _, hsites, _⟩ := premisesAt_parts hm
    have hkey := (rootChoosesAt_site hroot hst hmode hpend hf hrow).2
    unfold sitesAtChoice at hsites
    simp only [Bool.and_eq_true] at hsites
    obtain ⟨hfit, hacc, hcells⟩ := siteChecks_site hsites.1 hst hmode hpend hf hrow
    refine ⟨?_, hacc, hcells⟩
    have h1 : f.origin = k₀.1 := congrArg Prod.fst hkey
    have h2 : (m₁.counts f.origin).sites = k₀.2 := congrArg Prod.snd hkey
    have hov : env.overlap f.origin (m₁.counts f.origin).sites =
        e₀.overlap f.origin (m₁.counts f.origin).sites := by
      rw [h2, h1]
      exact hw.choice
    rw [hov]
    exact hfit
  · intro m₀ st f callers s' accs ctl y k hp hst hmode hpend hf hrow hwait hmem hpre
    obtain ⟨m₁, hm, es, est, _, em⟩ := hw.passed hp.1
    rw [es] at hst
    rw [est] at hrow
    rw [em] at hmem
    obtain ⟨_, _, _, hsites, _⟩ := premisesAt_parts hm
    unfold sitesAtChoice at hsites
    simp only [Bool.and_eq_true] at hsites
    exact siteChecks_waits hsites.1 hst hmode hpend hf hrow hwait hmem hpre
  · intro n hp
    rcases hw.reached hp.1 with hm | ⟨x, _, hm, ht⟩
    · obtain ⟨_, _, _, hsites, _⟩ := premisesAt_parts hm
      unfold sitesAtChoice at hsites
      simp only [Bool.and_eq_true] at hsites
      exact hsites.2
    · obtain ⟨_, _, _, hsites, _⟩ := premisesAt_parts hm
      unfold sitesAtChoice at hsites
      simp only [Bool.and_eq_true] at hsites
      exact ht.wordCallsIn_of hsites.2

/-- No strand of a machine that passes `premisesAt` reads an input in the
row at its running frame. -/
theorem readsInputs_ctl {m : Machine P} (h : readsNoInput c m = true) {st : Strand P} (hst : st ∈ m.strands)
    {f : Frame P} {callers : List (Frame P)} (hf : st.frames = f :: callers) {s' : Store}
    {evs : List RowEvent} {ctl : Control P}
    (hrow : execRow st.reach (Code.rowAt c f.point f.act) m.store [] = .ok s' evs ctl) :
    ctl.readsInputs = false := by
  have h1 := List.all_eq_true.mp h st hst
  simp only [Bool.and_eq_true] at h1
  have h2 := h1.2
  unfold rowReadsInputs at h2
  simp only [hf, hrow, Bool.not_eq_true'] at h2
  exact h2

theorem rowsStayLocal (hw : PremisesWalked c J S e₀ k₀ env) (m : Machine P) :
    RowsStayLocalIn c env m := by
  unfold RowsStayLocalIn
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m₀ st f callers s' evs ctl ht hst hmode hp hf hrow
    obtain ⟨hreach, m₁, hstep, _⟩ := ht
    have hm := hw.passes m₀ (hw.live hreach (ended_of_stepBy hstep))
    obtain ⟨_, _, hinput, _, hlocal, _⟩ := premisesAt_parts hm
    have hstep' := hw.stepBy_walked hm hstep
    have hsrc := rowsStayLocalAt_row hlocal hst hmode hp hf hrow (by simp [hstep'])
    exact rowSources_of_rowSourcesB hsrc (readsInputs_ctl hinput hst hf hrow)
  · intro m₀ m₁ st k dest writes next hr₀ hstep _ hst hmode
    have hm := hw.passes m₀ (hw.live hr₀ (ended_of_produce hstep))
    obtain ⟨_, _, hinput, _⟩ := premisesAt_parts hm
    have h1 := List.all_eq_true.mp hinput st (mem_of_strand? hst)
    simp [hmode] at h1
  · intro m₀ st f callers o hd seen next p ht hst hmode hp hf hwd
    obtain ⟨hreach, m₁, hstep, _⟩ := ht
    have hm := hw.passes m₀ (hw.live hreach (ended_of_stepBy hstep))
    obtain ⟨_, _, _, _, hlocal, _⟩ := premisesAt_parts hm
    have hstep' := hw.stepBy_walked hm hstep
    exact rowsStayLocalAt_word hlocal hst hmode hp hf hwd (by simp [hstep'])
  · intro m₀ st f callers o hd seen next b reads hpass hst hmode hf hlen htest
    refine ⟨fun ht => ?_, ?_⟩
    · obtain ⟨hreach, m₁, hstep, _⟩ := ht
      have hm := hw.passes m₀ (hw.live hreach (ended_of_stepBy hstep))
      obtain ⟨_, _, _, _, hlocal, _⟩ := premisesAt_parts hm
      exact (rowsStayLocalAt_test _ hlocal hst hmode hf hlen htest).1 (by simp [hw.stepBy_walked hm hstep])
    · obtain ⟨m₁, hm, es, est, _, _⟩ := hw.passed hpass.1
      rw [es] at hst
      rw [est] at htest ⊢
      obtain ⟨_, _, _, _, hlocal, _⟩ := premisesAt_parts hm
      exact (rowsStayLocalAt_test (fun _ => False) hlocal hst hmode hf hlen htest).2

/-- Each walked step reads the handle of every object it uses, so no route is
needed for any. -/
theorem rowsKeptBy (hw : PremisesWalked c J S e₀ k₀ env) (kept : Machine P → StrandId → ObjId → Prop)
    (m : Machine P) : RowsKeptBy kept c env m := by
  constructor
  · intro m₀ st f callers s' evs ctl ht hst hmode hp hf hrow
    obtain ⟨hreach, m₁, hstep, _⟩ := ht
    have hm := hw.passes m₀ (hw.live hreach (ended_of_stepBy hstep))
    obtain ⟨_, _, _, _, hlocal, _⟩ := premisesAt_parts hm
    exact rowHandles_of_rowSourcesB _
      (rowsStayLocalAt_row hlocal hst hmode hp hf hrow (by simp [hw.stepBy_walked hm hstep]))
  · intro m₀ st f callers o hd seen next b reads ht hst hmode hf hlen htest
    obtain ⟨hreach, m₁, hstep, _⟩ := ht
    have hm := hw.passes m₀ (hw.live hreach (ended_of_stepBy hstep))
    obtain ⟨_, _, _, _, hlocal, _⟩ := premisesAt_parts hm
    exact (rowsStayLocalAt_test _ hlocal hst hmode hf hlen htest).1 (by simp [hw.stepBy_walked hm hstep])

theorem names (hw : PremisesWalked c J S e₀ k₀ env) (m : Machine P) :
    CopiesUnnamedIn c env m := by
  intro n y ht
  obtain ⟨hreach, _, hstep, _⟩ := ht
  obtain ⟨_, _, _, _, _, _, _, _, hnames, _⟩ :=
    premisesAt_parts (hw.passes n (hw.live hreach (ended_of_stepBy hstep)))
  exact copyNamesApart_of_copyNamesAt hnames y

theorem stepsFaithful (hw : PremisesWalked c J S e₀ k₀ env) {m : Machine P}
    (hr : Reaches c env (Machine.start c) m) : StepsFaithful c env J S.view S.denotes m where
  coverage := by
    suffices all : ∀ u, Reaches c env (Machine.start c) u → CoveredIn S.view S.denotes u from
      ⟨all m hr, fun u path => all u path.1⟩
    intro u reach
    rcases hw.reached reach with hm | ⟨x, _, hm, ht⟩
    · obtain ⟨_, _, _, _, _, _, _, hcov, _⟩ := premisesAt_parts hm
      exact coveredIn_of_coveredInB hcov
    · obtain ⟨_, _, _, _, _, _, _, hcov, _⟩ := premisesAt_parts hm
      exact ht.coveredIn_of (coveredIn_of_coveredInB hcov)
  positions := S.positionsApart J
  sites := hw.sitesFaithful m
  stayLocal := hw.rowsStayLocal m
  layered := hw.rowsKeptBy _ m
  counted := fun m₀ hp => by
    rcases hw.reached hp.1 with hm | ⟨x, _, hm, ht⟩
    · obtain ⟨_, _, _, _, _, hcount, _⟩ := premisesAt_parts hm
      exact handlesCounted_of_handlesCountedAt hcount
    · obtain ⟨_, _, _, _, _, hcount, _⟩ := premisesAt_parts hm
      exact handlesCounted_of_handlesCountedAt (ht.handlesCountedAt_of hcount)
  firstFrame := by
    intro m₀ st f callers s' accs ctl y k hp hst hmode hpend hf hrow htail hmem hact
    obtain ⟨m₁, hm, es, est, _, em⟩ := hw.passed hp.1
    rw [es] at hst
    rw [est] at hrow
    rw [em] at hmem
    exact firstFrameChecks_tail (premisesAt_firstFrame hm) hst hmode hpend hf hrow htail hmem hact
  names := hw.names m

theorem cellsLawful (hw : PremisesWalked c J S e₀ k₀ env) (T : CellDomain) (m : Machine P) :
    CellsLawfulIn c T env m := by
  intro m₀ st f callers s' accs members cells next cl hp hst hmode hpend hf hrow hcl
  obtain ⟨m₁, hm, es, est, _, _⟩ := hw.passed hp.1
  rw [es] at hst
  rw [est] at hrow
  obtain ⟨_, _, _, _, _, _, hcells, _⟩ := premisesAt_parts hm
  rw [cells_nil_of_noCellsAt hcells hst hmode hpend hf hrow] at hcl
  exact absurd hcl (by simp)

/-- `SoloRow` of a strand that is not the root's, at a machine that passes
`premisesAt`. -/
theorem soloRow {m : Machine P} (hm : premisesAt c J S e₀ k₀ m = true) {y : StrandId} (hy : y ≠ [])
    (env' : Env) : SoloRow c env' m y := by
  intro st f fs store evs ctl hst hmode hp hf hrow
  obtain ⟨_, _, hinput, _, _, _, _, _, hnames, hsolo, _⟩ := premisesAt_parts hm
  have hid := id_of_strand? hst
  have hmem := mem_of_strand? hst
  have hsl : soloLocations c e₀.unordered m st = true := by
    have h1 := List.all_eq_true.mp hsolo st hmem
    simp only [Bool.or_eq_true] at h1
    rcases h1 with h1 | h1
    · exact absurd (hid.symm.trans (List.isEmpty_iff.mp h1)) hy
    · exact h1
  have hin : rowReadsInputs c m st = false := by
    have h1 := List.all_eq_true.mp hinput st hmem
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1
    exact h1.2
  have hst' : m.strand? st.id = some st := by
    rw [hid]
    exact hst
  have hrow' := soloRow_of_soloLocations (env := env') hsl (copyNamesApart_of_copyNamesAt hnames st.id) hst' hin
  rw [hid] at hrow'
  exact hrow' st f fs store evs ctl hst hmode hp hf hrow

/-- `SoloLayers` of a strand that is not the root's, at a machine that passes
`premisesAt`: its row reads the handles it uses. -/
theorem soloLayers {n : Machine P} (hn : premisesAt c J S e₀ k₀ n = true) {y : StrandId} (hy : y ≠ [])
    {Q' : Type} (env' : Env) (V : Views Q') (den : Denotes Q') (start m : Machine P) :
    SoloLayers c env' V den start m n y := by
  intro st f fs store evs ctl hst hmode hp hf hrow
  obtain ⟨_, _, _, _, _, _, _, _, hnames, hsolo, _⟩ := premisesAt_parts hn
  have hid := id_of_strand? hst
  have h1 := List.all_eq_true.mp hsolo st (mem_of_strand? hst)
  simp only [Bool.or_eq_true] at h1
  have hsl := h1.resolve_left fun h => hy (hid.symm.trans (List.isEmpty_iff.mp h))
  exact rowHandles_of_rowSourcesB _ (rowSourcesB_of_soloLocations hsl
    (copyNamesApart_of_copyNamesAt hnames st.id) (by rw [hid]; exact hst) hmode hp hf hrow)

theorem obligationsSound (hw : PremisesWalked c J S e₀ k₀ env) (m : Machine P) :
    ObligationsSound c J S.view S.denotes env m := by
  intro y k start hstart _ n hn
  obtain ⟨before, s, hbefore, hstep, _, _, hmem, _⟩ := hstart
  obtain ⟨hb, hstep'⟩ := hw.step_walked hbefore hstep
  have hrs : Reaches c e₀.unordered (Machine.start c) start := hb.tail (s := .strand s) hstep'
  have hy : y ≠ [] := rootChoosesAt_member (premisesAt_parts (hw.passes start hrs)).2.1 hmem
  have hrn := hw.solo hy hn hrs
  have hnode := hw.passes n hrn
  obtain ⟨hcheck, hroot, _, _, _, _, _, hcov, hnames, _⟩ := premisesAt_parts hnode
  obtain ⟨hin, hstuck, _⟩ := checkedAt_parts n hcheck
  refine ⟨fun why => ?_, soloRow hnode hy env, copyNamesApart_of_copyNamesAt hnames y, ?_,
    soloLayers hnode hy env S.view S.denotes start m⟩
  · have e : stepStrand c env.solo n y = stepStrand c e₀.unordered n y :=
      stepStrand_choice (env₁ := env.inOrder) (env₂ := e₀) (readsInputs_of_inputFree hin y)
        (fun st hst k' hk' => absurd ((id_of_strand? hst).symm.trans
          (rootChoosesAt_key hroot (mem_of_strand? hst) hk')) hy)
    rw [e]
    exact stepStrand_not_stuck hstuck y why
  · intro i e a hi hpre hkind hrel z k' hmem' htaken hz
    exact coveredIn_of_coveredInB hcov i e a z k' hi hkind hrel hmem' htaken (prefix_trans hz hpre)

/-- Where the trusted base reports no exhaustion, every final machine an
execution under `env` reaches that the host did not terminate has every
taken member completed and joined, every member returned and no strand owing a
step. The host's termination of a machine keeps its trace's event (`TerminatedFrom.hostTerminated`): the
walk's machines keep their trace. -/
theorem finals (hw : PremisesWalked c J S e₀ k₀ env) (hno : NoExhaustion env) {m : Machine P}
    (hr : Reaches c env (Machine.start c) m) (hnt : ¬ HostTerminated m) (hf : Final c env m) :
    MembersComplete m ∧ MembersReturned m ∧
      (∀ (y : StrandId) (k : MemberKey), (y, k) ∈ m.members → k.taken = true →
        ∀ st ∈ m.strands, st.mode.joins y = false) ∧ m.OwesNothing := by
  rcases hw.reach m (reaches_unordered hr) with hm | ⟨x, hx, ht⟩
  · have hm' := hw.passes m hm
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hdone, _⟩ := premisesAt_parts hm'
    exact finals_of_doneOrInnerStepB hdone hno (hw.stepStrand_eq hm') hf
  · exact absurd ((terminate_from ht).hostTerminated
      (FrameStep.inv_reaches hx (FrameStep.inv_start c)).record) hnt

/-- No root holds a handle at any machine an execution under `env` reaches. -/
theorem noHandles (hw : PremisesWalked c J S e₀ k₀ env) {m : Machine P}
    (hr : Reaches c env (Machine.start c) m) : ∀ x ∈ m.store.roots, x.2.handleList = [] := by
  obtain ⟨x, hx, _, es, _⟩ := hw.passed hr
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hres⟩ := premisesAt_parts hx
  unfold resourcesB at hres
  simp only [Bool.and_eq_true, List.all_eq_true] at hres
  intro y hy
  rw [es] at hy
  exact List.isEmpty_iff.mp (hres.1 y hy)

/-- No root of a machine an execution under `env` reaches holds a handle.
Where the machine has no object either, no step a strand owes is an object's
cleanup, and what a rearrangement takes of the handles holds. -/
theorem handleFacts (hw : PremisesWalked c J S e₀ k₀ env) {m : Machine P}
    (hr : Reaches c env (Machine.start c) m) (bare : m.objects = []) : HandleFacts c env m := by
  have placed : ∀ {n : Machine P}, Reaches c env (Machine.start c) n → ∀ {p : Place} {h : Held},
      n.store.get? p = some h → ∀ x : Machine P, x.holdsShared h = false := by
    intro n hn p h get x
    have empty : h.handleList = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro o ho
      obtain ⟨w, stored, has⟩ := Store.handleAtRoot get ho
      rw [show w.handleList = [] from hw.noHandles hn _ stored] at has
      cases has
    simp [Machine.holdsShared, empty]
  have root : ∀ {n : Machine P}, Reaches c env (Machine.start c) n → ∀ {r : Root} {h : Held},
      n.store.root? r = some h → n.holdsShared h = false := by
    intro n hn r h hv
    have empty : h.handleList = [] := hw.noHandles hn _ (mem_roots_of_root? hv)
    simp [Machine.holdsShared, empty]
  refine ⟨?_, fun _ _ hv _ => root hr hv,
    fun x hx o ho => ?_, fun o ob found => ?_, fun _ _ x _ => ?_⟩
  · intro m₀ m₁ s r₀ hs _
    exact ⟨fun _ _ _ _ _ _ _ hv => root (r₀.tail hs) hv,
      fun _ _ _ _ _ _ _ _ _ _ _ _ hv => placed r₀ hv m₀⟩
  · rw [hw.noHandles hr x hx] at ho
    cases ho
  · simp [Machine.obj?, bare] at found
  · have unshared : ∀ o : ObjId, m.unshared o = false := fun o => by
      simp [Machine.unshared, Machine.obj?, bare]
    cases x with
    | release p walk =>
      intro cleanup
      simp only [Machine.cleanupEntry] at cleanup
      cases found : m.cleanupObject? p with
      | none => simp [found] at cleanup
      | some o => simp [found, unshared] at cleanup
    | endOfLife o r =>
      intro cleanup
      simp [Machine.cleanupEntry, unshared] at cleanup
    | drop act =>
      intro cleanup
      simp [Machine.cleanupEntry] at cleanup

theorem resources (hw : PremisesWalked c J S e₀ k₀ env) (m : Machine P) :
    ∀ n, PassesThrough c env m n → ∀ st ∈ n.strands, st.member = true → MemberResources n st := by
  intro n hp st hst _
  rcases hw.reached hp.1 with hm | ⟨x, _, hm, ht⟩
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hres⟩ := premisesAt_parts hm
    exact memberResources_of_resourcesB hres hst
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hres⟩ := premisesAt_parts hm
    exact memberResources_of_resourcesB (ht.resourcesB_of hres) hst

/-- A member's run alone from its launch takes only steps the walk takes
(`PremisesWalked.solo`), and at every machine the walk reaches no root holds
a handle and every live object's count is the handles held. -/
theorem soloHandles (hw : PremisesWalked c J S e₀ k₀ env) (m : Machine P) :
    ∀ y k start, MemberStart c env m y k start →
      ∀ n, StepsAlone c env.solo y (fun _ => True) start n → StoredHandlesLive n ∧ HandlesCountedIn n := by
  intro y k start hstart n hn
  obtain ⟨before, s, hbefore, hstep, _, _, hmem, _⟩ := hstart
  obtain ⟨hb, hstep'⟩ := hw.step_walked hbefore hstep
  have hrs : Reaches c e₀.unordered (Machine.start c) start := hb.tail (s := .strand s) hstep'
  have hy : y ≠ [] := rootChoosesAt_member (premisesAt_parts (hw.passes start hrs)).2.1 hmem
  obtain ⟨_, _, _, _, _, hcount, _, _, _, _, _, hres⟩ := premisesAt_parts (hw.passes n (hw.solo hy hn hrs))
  refine ⟨?_, handlesCounted_of_handlesCountedAt hcount⟩
  unfold resourcesB at hres
  simp only [Bool.and_eq_true, List.all_eq_true] at hres
  intro x hx o ho
  rw [List.isEmpty_iff.mp (hres.1 x hx)] at ho
  cases ho

/-- Every launch on the path: its site lists no cell, so its targets hold
with no cell, and each child's runs alone from its one start, the launch's
own, are runs the walk takes. -/
theorem sites (hw : PremisesWalked c J S e₀ k₀ env) (T : CellDomain) (m : Machine P) :
    ∀ b : MemberSite P, b.Occurs c env m → b.Targets c env S.view S.denotes T ∧ b.Contributions c env T := by
  intro b hocc
  obtain ⟨hreach, hpresent, hrun, hpend, ⟨fs, hframes⟩, ⟨evs, hrow⟩, _, hstep, _⟩ := hocc
  obtain ⟨hb, hstep'⟩ := hw.step_walked hreach hstep
  obtain ⟨_, _, _, _, _, _, hcells, _⟩ := premisesAt_parts (hw.passes _ hb)
  have hnil : b.cells = [] := cells_nil_of_noCellsAt hcells (mem_of_strand? hpresent) hrun hpend hframes hrow
  have hrs : Reaches c e₀.unordered (Machine.start c) b.start := hb.tail (s := .strand b.starter.id) hstep'
  refine ⟨?_, ?_⟩
  · exact MemberSite.targets_none hnil
  · unfold MemberSite.Contributions
    intro y k hmem _
    have hy : y ≠ [] := rootChoosesAt_member (premisesAt_parts (hw.passes b.start hrs)).2.1 hmem
    have hcopy : ∀ s, b.CopyStarts T y s → s = b.start.store := by
      intro s hs
      unfold MemberSite.CopyStarts at hs
      rw [hnil] at hs
      rcases hs.1 with h | ⟨_, h⟩
      · exact h
      · exact h.trans rfl
    refine ⟨fun x hcl => by simp [hnil] at hcl, ?_, ?_⟩
    · unfold MemberSite.CopyStarts
      rw [hnil]
      exact And.intro (Or.inl rfl) (fun x hcl => by simp at hcl)
    · intro s t hs ht u hu
      have es := hcopy s hs
      have et := hcopy t ht
      subst es et
      have hu' : StepsAlone c env.solo y (fun _ => True) b.start u := hu
      have hru := hw.solo hy hu' hrs
      obtain ⟨_, _, _, _, _, _, _, _, hnames, _⟩ := premisesAt_parts (hw.passes u hru)
      refine ⟨⟨copyNamesApart_of_copyNamesAt hnames y, (soloRow (hw.passes u hru) hy env).endsNoStatement⟩, u, hu, rfl, rfl, rfl, ⟨rfl, rfl⟩, rfl,
        fun _ _ => rfl, fun _ _ _ _ => ⟨fun x hcl => by simp [hnil] at hcl, fun i hi => by simp [hnil] at hi⟩,
        fun _ _ _ x hcl => by simp [hnil] at hcl⟩

end PremisesWalked

end Kernel
