import Whitefoot.OwnProofs.ConsumeKeeps
import Whitefoot.OwnProofs.ExitOthers
import Whitefoot.OwnProofs.ExitRootKept
import Whitefoot.OwnProofs.RowNext

/-!
# Part L4, block E (#1630): the steps a strand owes once it has no frame left

A context whose first activation returns a result no binding receives keeps no
frame: it releases that result (`OwedDiscardAgrees`), and then its last
activation retires (`OwedDropAgrees`) [WAIT-3]. Its own stack is empty, so its
frames agree after either step. Both steps change only bindings of the strand's
own activations, which no frame of another strand reads
(`StrandLocal.Readable`), so `frameless_step_agrees` keeps the other strands'
stacks in agreement as a scope exit does (`OwnProofs/ExitOthers.lean`).
-/

namespace Kernel
namespace OwedRetire

open StrandLocal

section
variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

/-- A step of a strand with no frame, before or after it, keeps the invariant
where it leaves the other strands and every root they can read as they were,
adds only events apart from those roots, and adds no root. -/
theorem frameless_step_agrees {R : SeqRun C P Ty} {m m' : Machine P} {s : StrandId} {st : Strand P}
    (hS : StateRootsHeld) (hfrom : R.StepFrom m s st m')
    (hmine : ∀ st', m'.strand? s = some st' → st'.frames = [])
    (hothers : ∀ t st', t ≠ s → m'.strand? t = some st' → m.strand? t = some st')
    (hsame : ∀ t holding, t ≠ s → SameOn (Readable R.order.home t holding) m.store m'.store)
    (hnew : ∃ new : List Event, m'.trace = m.trace ++ new.toArray ∧
      ∀ t holding, t ≠ s → ∀ e ∈ new, EvApart (Readable R.order.home t holding) e)
    (hrec : m'.record = m.record) (hroots : ∀ x ∈ m'.store.roots, x ∈ m.store.roots) :
    R.AllAgree m' := by
  obtain ⟨reach, agree, _, step, _, _, _, goes⟩ := hfrom
  have hend : m.ended = none := by
    obtain ⟨u, e, hu⟩ := stepBy_next step
    exact (stepStrand_next_shape hu).1
  refine ⟨hrec.trans agree.1, fun _ t other hother' => ?_⟩
  by_cases hts : t = s
  · subst hts
    rw [hmine other hother']
    simp [SeqRun.StackAgrees]
  have hother := hothers t other hts hother'
  have old := agree.2 hend t other hother
  cases hfr : other.frames with
  | nil => simp [SeqRun.StackAgrees]
  | cons g0 rest =>
    have hrangeOld : rangesWellFormed m.store = true := by
      rw [hfr] at old
      simp only [SeqRun.StackAgrees] at old
      obtain ⟨⟨fn, j, b, a, _, _, _, hag⟩, _⟩ := old
      exact ExitOthers.rangesWellFormed_of_frameAgrees hag
    have hrange : rangesWellFormed m'.store = rangesWellFormed m.store := by
      rw [hrangeOld]
      unfold rangesWellFormed at hrangeOld ⊢
      rw [List.all_eq_true] at hrangeOld ⊢
      exact fun x hx => hrangeOld x (hroots x hx)
    rw [← hfr]
    have hadd : ∃ new0 new1 : List Event, m'.trace = (m.trace ++ new0.toArray) ++ new1.toArray ∧
        (∀ e ∈ new0, EvApart (Readable R.order.home t other.holding) e) ∧
        ∀ e ∈ new1, EvApart (Readable R.order.home t other.holding) e := by
      obtain ⟨new, htrace, hapart⟩ := hnew
      exact ⟨new, [], by simpa using htrace, hapart t other.holding hts, by simp⟩
    exact ExitOthers.stackAgrees_of_unread hS reach hend goes hother hother' rfl (hsame t other.holding hts)
      hrangeOld hrange hadd old

end

/-- A binding of an activation strand `s` runs is none another strand reads. -/
theorem own_unread {home : StrandId → StrandId} {s t : StrandId} {holding : List ObjId} {a : ActId} {x : String}
    (ha : home a.1 = s) (hts : t ≠ s) : ¬ Readable home t holding (.binding a x) :=
  fun h => hts ((show home a.1 = t from h).symm.trans ha)

/-- The events of a release are apart from every root but the one it consumes. -/
theorem evApart_of_harmless {Z : Root → Prop} {d : Root} {e : Event} (h : ConsumeKeeps.Harmless d e)
    (hd : ¬ Z d) : EvApart Z e := by
  have h' : ConsumeKeeps.InertKind e.kind ∨ ConsumeKeeps.ConsumeKind d e.kind := h
  refine ⟨fun q ts b hk => ?_, fun a hk _ hz => ?_, fun rs hk => ?_, fun o hk => ?_⟩
  · rw [hk] at h'
    exact (h'.elim id id : False).elim
  · rw [hk] at h'
    rcases h' with h' | h'
    · exact h'
    · obtain ⟨_, _, hr⟩ := h'
      exact hd (hr ▸ hz)
  · rw [hk] at h'
    exact (h'.elim id id : False).elim
  · rw [hk] at h'
    exact (h'.elim id id : False).elim

/-- The scope end of a retiring activation names bindings of it only. -/
theorem activationEnd_own {P : Type} {m : Machine P} {act : ActId} {k : EvKind}
    (h : k ∈ activationEnd m act) :
    ∃ roots, k = .scopeEnd roots ∧ ∀ r ∈ roots, ∃ n, r = .binding act n := by
  unfold activationEnd at h
  generalize hl : (m.store.activationRoots act).filter (fun r => !m.endedBindings.contains r) = l at h
  cases l with
  | nil => cases h
  | cons r0 rs =>
    refine ⟨r0 :: rs, List.mem_singleton.mp h, fun r hr => ?_⟩
    rw [← hl] at hr
    obtain ⟨n, e, _⟩ := (SameOn.mem_activationRoots m.store act r).mp (List.mem_filter.mp hr).1
    exact ⟨n, e⟩

/-- The step that retires an activation: the activation's end and its removal,
and the strand after it, with the frames it had. -/
theorem drop_step_shape {C P : Type} [Code C P] {c : C} {env : Env} {m m' : Machine P} {s : StrandId}
    {st : Strand P} {a : ActId} {tail : List Pending} (hstep : stepBy c env m s = some m')
    (hst : m.strand? s = some st) (hp : st.pending = Pending.drop a :: tail) :
    ∃ (X : Strand P) (e : List Effect), X.id = s ∧ X.frames = st.frames ∧
      m' = commit (((m.emit s (activationEnd m a)).dropActivation a).setStrand X) e := by
  obtain ⟨n, e, hs, hm'⟩ := ConsumeKeeps.stepBy_commit hstep
  obtain ⟨hend, ⟨st0, hst0, hc⟩, hx⟩ := stepStrand_next_shape hs
  have e0 : st0 = st := Option.some.inj (hst0.symm.trans hst)
  subst e0
  have hid : st0.id = s := strand?_id hst
  rw [stepStrand_pending hend hst hc hx hp] at hs
  simp only [pendingStep] at hs
  split at hs
  · cases hs
  · injection hs with h1 h2
    subst h1
    rw [hid] at hm'
    refine ⟨_, e, ?_, ?_, hm'⟩ <;> rfl

end OwedRetire

open StrandLocal

/-- Block E (#1630): the release of a result no binding receives, which a
strand owes once its last frame has returned, keeps the invariant. It is
`OwedStepAgrees` for the third origin `PendingHeadOrigin` gives a release. -/
def OwedDiscardAgrees : Prop :=
  StateRootsHeld →
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty) (m m' : Machine P) (s : StrandId)
    (st : Strand P) (a : ActId) (walk : Owned → List ObjId) (tail : List Pending),
    R.StepFrom m s st m' → st.pending = Pending.release (discardedResultPlace a) walk :: tail →
    st.frames = [] → R.order.home a.1 = s → R.AllAgree m'

theorem owedDiscardAgrees : OwedDiscardAgrees := by
  intro hS C P Ty _ _ R m m' s st a walk tail hfrom hp hnil ha
  obtain ⟨_, agree, hst, hstep, _⟩ := id hfrom
  obtain ⟨m1, pend, e, hrelease, hm'⟩ := ConsumeKeeps.release_step_shape hstep hst hp
  obtain ⟨store, hput, hext, _⟩ := ConsumeKeeps.release_shape hrelease
  have hX : ({ st with steps := st.steps + 1, pending := pend ++ tail } : Strand P).id = s := by
    show st.id = s
    exact strand?_id hst
  have hstore : m'.store = store := by
    rw [hm']
    exact hext.store
  have hrel := ConsumeKeeps.Released.of_put hput
  obtain ⟨evs, htrace, hkinds⟩ := hext.trace agree.1
  refine OwedRetire.frameless_step_agrees hS hfrom ?_ ?_ ?_ ?_ ?_ ?_
  · intro st' hst'
    obtain ⟨b, _, hb⟩ := ConsumeKeeps.strand?_replace hX hext.strands (by rw [hm'] at hst'; exact hst')
    rw [ite_eq_left rfl] at hb
    rw [hb]
    exact hnil
  · intro t st' hts hst'
    obtain ⟨b, hmb, hb⟩ := ConsumeKeeps.strand?_replace hX hext.strands (by rw [hm'] at hst'; exact hst')
    rw [ite_eq_right hts] at hb
    rw [hb]
    exact hmb
  · intro t holding hts
    rw [hstore]
    refine ⟨fun r hr => hrel.root r ?_, fun b n _ => by rw [hrel.acts]⟩
    rintro rfl
    exact OwedRetire.own_unread ha hts hr
  · refine ⟨evs, ?_, fun t holding hts ev hev => ?_⟩
    · rw [hm']
      exact htrace
    · exact OwedRetire.evApart_of_harmless (hkinds ev hev) (OwedRetire.own_unread ha hts)
  · rw [hm']
    exact hext.record
  · obtain ⟨v, hv, hnone, _⟩ := ConsumeKeeps.put_shape hput
    intro x hx
    rw [hstore, hv, hnone rfl] at hx
    exact (List.mem_filter.mp hx).1

/-- Block E (#1630): the retirement of the last activation of a strand with no
frame left keeps the invariant. It is `OwedStepAgrees` for a queue whose head
is a retirement. -/
def OwedDropAgrees : Prop :=
  StateRootsHeld →
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty) (m m' : Machine P) (s : StrandId)
    (st : Strand P) (a : ActId) (tail : List Pending),
    R.StepFrom m s st m' → st.pending = Pending.drop a :: tail → st.frames = [] → R.order.home a.1 = s → R.AllAgree m'

theorem owedDropAgrees : OwedDropAgrees := by
  intro hS C P Ty _ _ R m m' s st a tail hfrom hp hnil ha
  obtain ⟨_, agree, hst, hstep, _⟩ := id hfrom
  obtain ⟨X, e, hX, hXf, hm'⟩ := OwedRetire.drop_step_shape hstep hst hp
  have hstrands : ((m.emit s (activationEnd m a)).dropActivation a).strands = m.strands :=
    (Machine.dropActivation_strands _ _).trans (Machine.emit_strands m s _)
  have hstore : m'.store = m.store.dropActivation a := by
    rw [hm']
    show ((m.emit s (activationEnd m a)).dropActivation a).store = _
    rw [Machine.dropActivation_store, Machine.emit_store]
  obtain ⟨evs, htrace, hkinds⟩ := ExitSeparate.emit_new m s (activationEnd m a) agree.1
  refine OwedRetire.frameless_step_agrees hS hfrom ?_ ?_ ?_ ?_ ?_ ?_
  · intro st' hst'
    obtain ⟨b, _, hb⟩ := ConsumeKeeps.strand?_replace hX hstrands (by rw [hm'] at hst'; exact hst')
    rw [ite_eq_left rfl] at hb
    rw [hb, hXf]
    exact hnil
  · intro t st' hts hst'
    obtain ⟨b, hmb, hb⟩ := ConsumeKeeps.strand?_replace hX hstrands (by rw [hm'] at hst'; exact hst')
    rw [ite_eq_right hts] at hb
    rw [hb]
    exact hmb
  · intro t holding hts
    rw [hstore]
    refine ⟨fun r hr => RootKept.dropActivation_same m.store a ?_, fun b n hb => ?_⟩
    · rintro x rfl
      exact OwedRetire.own_unread ha hts hr
    · have hne : b ≠ a := by
        rintro rfl
        exact OwedRetire.own_unread ha hts hb
      show b ∈ m.store.acts.filter (· != a) ↔ _
      simp [hne]
  · refine ⟨evs, ?_, fun t holding hts ev hev => ?_⟩
    · rw [hm']
      exact htrace
    · obtain ⟨roots, hk, hown⟩ := OwedRetire.activationEnd_own (hkinds ev hev)
      refine ExitOthers.evApart_scopeEnd hk fun x hx => ?_
      obtain ⟨n, rfl⟩ := hown x hx
      exact OwedRetire.own_unread ha hts
  · rw [hm']
    exact Machine.emit_record m s (activationEnd m a)
  · intro x hx
    rw [hstore] at hx
    exact (List.mem_filter.mp hx).1

end Kernel
