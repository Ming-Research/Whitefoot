import Whitefoot.OwnProofs.ConsumeKeeps
import Whitefoot.OwnProofs.ExitOthers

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
theorem frameless_step_agrees {R : Realized C P Ty} {m m' : Machine P} {s : StrandId} {st : Strand P}
    (hS : StateRootsHeld) (hfrom : R.StepFrom m s st m')
    (hmine : ∀ st', m'.strand? s = some st' → st'.frames = [])
    (hothers : ∀ t st', t ≠ s → m'.strand? t = some st' → m.strand? t = some st')
    (hsame : ∀ t holding, t ≠ s → SameOn (Readable t holding) m.store m'.store)
    (hnew : ∃ new : List Event, m'.trace = m.trace ++ new.toArray ∧
      ∀ t holding, t ≠ s → ∀ e ∈ new, EvApart (Readable t holding) e)
    (hrec : m'.record = m.record) (hroots : ∀ x ∈ m'.store.roots, x ∈ m.store.roots) :
    R.AllAgree m' := by
  obtain ⟨reach, agree, _, step, _⟩ := hfrom
  have hend : m.ended = none := by
    obtain ⟨u, e, hu⟩ := stepBy_next step
    exact (stepStrand_next_shape hu).1
  refine ⟨hrec.trans agree.1, fun _ t other hother' => ?_⟩
  by_cases hts : t = s
  · subst hts
    rw [hmine other hother']
    simp [Realized.StackAgrees]
  have hother := hothers t other hts hother'
  have old := agree.2 hend t other hother
  have memT : other ∈ m.strands := List.mem_of_find?_eq_some hother
  have hidt : other.id = t := ExitOthers.strand_id hother
  cases hfr : other.frames with
  | nil => simp [Realized.StackAgrees]
  | cons g0 rest =>
    have hrangeOld : rangesWellFormed m.store = true := by
      rw [hfr] at old
      simp only [Realized.StackAgrees] at old
      obtain ⟨⟨fn, j, b, a, _, _, _, hag⟩, _⟩ := old
      exact ExitOthers.rangesWellFormed_of_frameAgrees hag
    have hrange : rangesWellFormed m'.store = rangesWellFormed m.store := by
      rw [hrangeOld]
      unfold rangesWellFormed at hrangeOld ⊢
      rw [List.all_eq_true] at hrangeOld ⊢
      exact fun x hx => hrangeOld x (hroots x hx)
    rw [← hfr]
    have hSame := hsame t other.holding hts
    have wf0 := reachableWellFormed C P R.code R.env m reach.2.2.1
    have reach' : Reaches R.code R.env (Machine.start R.code) m' :=
      Reaches.tail (s := StepSource.strand s) reach.2.2.1 step
    have wf1 := reachableWellFormed C P R.code R.env m' reach'
    have hwalk : WalkFacts (Readable t other.holding) m.store :=
      walkFacts_readable reach t other.holding hrangeOld
    have hids : ∀ g ∈ other.frames, g.act.1 = t :=
      fun g hg => (ExitHistory.frame_ids reach hend memT g hg).trans hidt
    have hframes : ∀ g ∈ other.frames, ∀ n, Readable t other.holding (.binding g.act n) :=
      fun g hg _ => hids g hg
    have origins := (exitStackOrigins C P Ty R m t other reach hend hother).2.2
    have stateF := hS C P Ty R m t other reach hend hother
    have hval := val_of_kept (R := R) reach.1 reach.2.2.1 step hother hother' rfl
    have hadd : ∃ new0 new1 : List Event, m'.trace = (m.trace ++ new0.toArray) ++ new1.toArray ∧
        (∀ e ∈ new0, EvApart (Readable t other.holding) e) ∧
        ∀ e ∈ new1, EvApart (Readable t other.holding) e := by
      obtain ⟨new, htrace, hapart⟩ := hnew
      exact ⟨new, [], by simpa using htrace, hapart t other.holding hts, by simp⟩
    refine stackAgrees_local other.frames ?_ ?_ old
    · intro g hg holes rel ha
      exact frameAgreesAt_local (holding := other.holding) hSame wf0.2.1 wf1.2.1 hwalk hframes hg
        (readable_of_accessible (hids g hg)) hrange (origins g hg) (stateF g hg).2 hadd (hval g hg) ha
    · intro g hg above habove hw
      exact waitsHeldAt_local hSame wf0.2.1 wf1.2.1 (hframes g hg) (hframes above habove) hw

end

/-- A binding of an activation of strand `s` is none another strand reads. -/
theorem own_unread {s t : StrandId} {holding : List ObjId} {a : ActId} {x : String} (ha : a.1 = s)
    (hts : t ≠ s) : ¬ Readable t holding (.binding a x) :=
  fun h => hts ((show a.1 = t from h).symm.trans ha)

/-- The events of a release are apart from every root but the one it consumes. -/
theorem evApart_of_harmless {Z : Root → Prop} {d : Root} {e : Event} (h : ConsumeKeeps.Harmless d e)
    (hd : ¬ Z d) : EvApart Z e := by
  have h' : ConsumeKeeps.InertKind e.kind ∨ ConsumeKeeps.ConsumeKind d e.kind := h
  refine ⟨fun q ts b hk => ?_, fun a hk _ hz => ?_, fun rs hk => ?_⟩
  · rw [hk] at h'
    exact (h'.elim id id : False).elim
  · rw [hk] at h'
    rcases h' with h' | h'
    · exact h'
    · obtain ⟨_, _, hr⟩ := h'
      exact hd (hr ▸ hz)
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

theorem find?_filter_of_imp {α : Type} {keep f : α → Bool} (h : ∀ x, f x = true → keep x = true) :
    ∀ l : List α, (l.filter keep).find? f = l.find? f
  | [] => rfl
  | x :: xs => by
    have ih := find?_filter_of_imp h xs
    by_cases hf : f x = true
    · simp [List.find?_cons, h x hf, hf]
    · by_cases hk : keep x = true
      · simp [List.find?_cons, hk, hf, ih]
      · simp [List.find?_cons, hk, hf, ih]

/-- The retirement of an activation leaves every root but its bindings. -/
theorem root?_dropActivation_other (u : Store) (act : ActId) {r : Root} (hr : ∀ x, r ≠ .binding act x) :
    (u.dropActivation act).root? r = u.root? r := by
  unfold Store.root? Store.dropActivation
  refine congrArg (Option.map Prod.snd) (find?_filter_of_imp ?_ u.roots)
  rintro ⟨q, v⟩ hq
  have e : q = r := beq_iff_eq.mp hq
  subst e
  cases q with
  | binding a x =>
    have hne : a ≠ act := fun e => hr x (by rw [e])
    simpa using hne
  | _ => rfl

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
    exact ⟨_, e, hid, rfl, hm'⟩

end OwedRetire

open StrandLocal

/-- Block E (#1630): the release of a result no binding receives, which a
strand owes once its last frame has returned, keeps the invariant. It is
`OwedStepAgrees` for the third origin `PendingHeadOrigin` gives a release. -/
def OwedDiscardAgrees : Prop :=
  StateRootsHeld →
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : Realized C P Ty) (m m' : Machine P) (s : StrandId)
    (st : Strand P) (a : ActId) (walk : Owned → List ObjId) (tail : List Pending),
    R.StepFrom m s st m' → st.pending = Pending.release (discardedResultPlace a) walk :: tail →
    st.frames = [] → a.1 = s → R.AllAgree m'

theorem owedDiscardAgrees : OwedDiscardAgrees := by
  intro hS C P Ty _ _ R m m' s st a walk tail hfrom hp hnil ha
  obtain ⟨_, agree, hst, hstep, _⟩ := id hfrom
  obtain ⟨m1, pend, e, hrelease, hm'⟩ := ConsumeKeeps.release_step_shape hstep hst hp
  obtain ⟨store, hput, hext, _⟩ := ConsumeKeeps.release_shape hrelease
  have hX : ({ st with steps := st.steps + 1, pending := pend ++ tail } : Strand P).id = s := strand?_id hst
  have hstore : m'.store = store := by
    rw [hm']
    exact hext.store
  have hrel := ConsumeKeeps.Released.of_put hput
  obtain ⟨evs, htrace, hkinds⟩ := hext.trace agree.1
  refine OwedRetire.frameless_step_agrees hS hfrom ?_ ?_ ?_ ?_ ?_ ?_
  · intro st' hst'
    obtain ⟨b, _, hb⟩ := ConsumeKeeps.strand?_replace hX hext.strands (by rw [hm'] at hst'; exact hst')
    rw [if_pos rfl] at hb
    rw [hb]
    exact hnil
  · intro t st' hts hst'
    obtain ⟨b, hmb, hb⟩ := ConsumeKeeps.strand?_replace hX hext.strands (by rw [hm'] at hst'; exact hst')
    rw [if_neg hts] at hb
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
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : Realized C P Ty) (m m' : Machine P) (s : StrandId)
    (st : Strand P) (a : ActId) (tail : List Pending),
    R.StepFrom m s st m' → st.pending = Pending.drop a :: tail → st.frames = [] → a.1 = s → R.AllAgree m'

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
    rw [if_pos rfl] at hb
    rw [hb, hXf]
    exact hnil
  · intro t st' hts hst'
    obtain ⟨b, hmb, hb⟩ := ConsumeKeeps.strand?_replace hX hstrands (by rw [hm'] at hst'; exact hst')
    rw [if_neg hts] at hb
    rw [hb]
    exact hmb
  · intro t holding hts
    rw [hstore]
    refine ⟨fun r hr => OwedRetire.root?_dropActivation_other m.store a ?_, fun b n hb => ?_⟩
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
    show (m.emit s (activationEnd m a)).record = m.record
    unfold Machine.emit
    split <;> rfl
  · intro x hx
    rw [hstore] at hx
    exact (List.mem_filter.mp hx).1

end Kernel
