module

public import Whitefoot.OwnProofs.ConsumeKeeps
public import Whitefoot.OwnProofs.ExitOthers
public import Whitefoot.OwnProofs.ExitRootKept
public import Whitefoot.OwnProofs.RowNext

/-!
# Part L4, block E (#1630): the retirement of an activation, and the steps a strand owes with no frame left

A context whose first activation returns a result no binding receives keeps no
frame: it releases that result (`OwedDiscardAgrees`), and then its last
activation retires (`OwedDropAgrees`) [WAIT-3]. Its own stack is empty, so its
frames agree after either step. An activation a self-tail transfer replaced
retires while the strand has frames [FN-10]: these read only what lies below
that activation, or in the first frame's own (`replaced_stack_agrees`). Each
step changes only bindings of the strand's own activations, which no frame of
another strand reads (`StrandLocal.Readable`), so `own_step_agrees` keeps the
other strands' stacks in agreement as a scope exit does
(`OwnProofs/ExitOthers.lean`).
-/

@[expose] public section


namespace Kernel
namespace OwedRetire

open StrandLocal

section
variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

/-- A step of a strand whose own frames agree after it keeps the invariant
where it leaves the other strands and every root they can read as they were,
adds only events apart from those roots, and adds no root. -/
theorem own_step_agrees {R : SeqRun C P Ty} {m m' : Machine P} {s : StrandId} {st : Strand P}
    (hS : StateRootsHeld) (hfrom : R.StepFrom m s st m')
    (hmine : ∀ st', m'.strand? s = some st' →
      R.StackAgrees m' st'.awaited (pendingPlaces st'.pending) st'.frames)
    (hothers : ∀ t st', t ≠ s → m'.strand? t = some st' → m.strand? t = some st')
    (hsame : ∀ t holding, t ≠ s → SameOn (Readable R.order.home t holding) m.store m'.store)
    (hnew : ∃ new : List Event, m'.trace = m.trace ++ new.toArray ∧
      ∀ t holding, t ≠ s → ∀ e ∈ new, EvApart (Readable R.order.home t holding) e)
    (hrec : m'.record = m.record) (hroots : ∀ x ∈ m'.store.roots, x ∈ m.store.roots) :
    R.AllAgree m' := by
  have carries := hfrom.carries
  have goes := hfrom.goes
  obtain ⟨reach, agree, _, step, _⟩ := hfrom
  have hend : m.ended = none := by
    obtain ⟨u, e, hu⟩ := stepBy_next step
    exact (stepStrand_next_shape hu).1
  refine ⟨hrec.trans agree.1, fun _ t other hother' => ?_⟩
  by_cases hts : t = s
  · subst hts
    exact hmine other hother'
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
    exact ExitOthers.stackAgrees_of_unread hS reach carries hend goes hother hother' rfl (hsame t other.holding hts)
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
  refine ⟨fun q ts b hk => ?_, fun a hk _ hz => ?_, fun rs hk => ?_, fun o hk => ?_,
    fun w hk => by rw [hk] at h'; exact (h'.elim id id : False).elim⟩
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
and the strand after it, with the frames and the mode it had and the rest of
what it owed. -/
theorem drop_step_shape {C P : Type} [Code C P] {c : C} {env : Env} {m m' : Machine P} {s : StrandId}
    {st : Strand P} {a : ActId} {tail : List Pending} (hstep : stepBy c env m s = some m')
    (hst : m.strand? s = some st) (hp : st.pending = Pending.drop a :: tail) :
    ∃ (X : Strand P) (e : List Effect), X.id = s ∧ X.frames = st.frames ∧
      (X.pending = tail ∧ X.mode = st.mode) ∧ m' = commit (((m.emit s (activationEnd m a)).dropActivation a).setStrand X) e := by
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
    refine ⟨_, e, ?_, ?_, ⟨?_, ?_⟩, hm'⟩ <;> rfl

/-! ## The end of a replaced activation -/

/-- The roots the frames of strand `s` read while it owes the end of the
activation `a` its first frame, of activation `top`, replaced. -/
def Kept (ord : ActOrder) (s : StrandId) (top a : ActId) (holding : List ObjId) : Root → Prop
  | .binding b _ => ord.home b.1 = s ∧ (b = top ∨ ord.rank b < ord.rank a)
  | .constant _ => True
  | .state o => o ∈ holding
  | .frozen _ | .word _ => False

/-- What lies below `a` in its strand. -/
def Below (ord : ActOrder) (a : ActId) (r : Root) : Prop := ExitFacts.accessible ord a r ∧ ∀ z, r ≠ .binding a z

variable {ord : ActOrder}

theorem Below.binding {a b : ActId} {n : String} (h : Below ord a (.binding b n)) :
    ord.home b.1 = ord.home a.1 ∧ ord.rank b < ord.rank a :=
  ⟨h.1.1, h.1.2.resolve_left fun eq => h.2 n (by rw [eq])⟩

theorem Below.kept {a top : ActId} {holding : List ObjId} {r : Root} (h : Below ord a r)
    (held : ExitFacts.stateHeld holding r) : Kept ord (ord.home a.1) top a holding r := by
  cases r with
  | binding b n => exact ⟨h.binding.1, .inr h.binding.2⟩
  | constant _ => exact trivial
  | state _ => exact held
  | frozen _ => exact h.1.elim
  | word _ => exact h.1.elim

theorem Below.closed {a top : ActId} {holding : List ObjId} {r : Root} (h : Below ord a r) :
    Kept ord (ord.home a.1) top a holding r ∨ NB r := by
  cases r with
  | binding b n => exact .inl ⟨h.binding.1, .inr h.binding.2⟩
  | constant c => exact .inr (NB.constant c)
  | state o => exact .inr (NB.state o)
  | frozen _ => exact h.1.elim
  | word _ => exact h.1.elim

section
variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

/-- The frames of a strand agree after the end of an activation its first frame
replaced: no frame reads a binding of it [FN-10]. -/
theorem replaced_stack_agrees {R : SeqRun C P Ty} {m m' : Machine P} {s : StrandId} {st st' : Strand P}
    {a : ActId} (hS : StateRootsHeld) (hfrom : R.StepFrom m s st m') (howed : Pending.drop a ∈ st.pending)
    (hrep : ExitFacts.replaced R.order st.frames a) (hid : R.order.home a.1 = s) (hst' : m'.strand? s = some st')
    (hfr : st'.frames = st.frames) (hstore : m'.store = m.store.dropActivation a)
    (hnew : ∃ new : List Event, m'.trace = m.trace ++ new.toArray ∧
      ∀ e ∈ new, ∃ roots, e.kind = .scopeEnd roots ∧ ∀ r ∈ roots, ∃ n, r = .binding a n)
    {holes releasing : List Place} (old : R.StackAgrees m holes releasing st.frames) :
    R.StackAgrees m' holes releasing st.frames := by
  have carries := hfrom.carries
  have goes := hfrom.goes
  obtain ⟨reach, _, hst, step, _⟩ := hfrom
  have hend : m.ended = none := by
    obtain ⟨u, e, hu⟩ := stepBy_next step
    exact (stepStrand_next_shape hu).1
  have hmem : st ∈ m.strands := List.mem_of_find?_eq_some hst
  have away := hrep.ne
  obtain ⟨g0, rest, frames, _, _, above⟩ := hrep
  have top : g0 ∈ st.frames := by rw [frames]; exact List.mem_cons_self
  subst hid
  -- the bindings the frames read hold references to what lies below `a` alone
  have bounded : ∀ b x, Kept R.order (R.order.home a.1) g0.act a st.holding (.binding b x) → ∀ held ts,
      m.store.root? (.binding b x) = some held → held.targets = some ts →
      ExitFacts.rootsOf ts held.support (Below R.order a) := by
    rintro b x ⟨own, same | lt⟩ held ts root targets
    · subst same
      exact StackOrder.replacedRefs reach hmem howed frames root targets
    · refine rootsOf_mono (StackOrder.targetsAt reach root targets) fun r acc => ⟨?_, ?_⟩
      · cases r with
        | binding c n => exact ⟨acc.1.trans own, .inr (Nat.lt_of_le_of_lt acc.le lt)⟩
        | constant _ => exact trivial
        | state _ => exact trivial
        | frozen _ => exact acc.elim
        | word _ => exact acc.elim
      · rintro z rfl
        exact Nat.not_le_of_lt lt acc.le
  have inFrames : ∀ k ∈ st.frames, ∀ n, Kept R.order (R.order.home a.1) g0.act a st.holding (.binding k.act n) := by
    intro k hk n
    refine ⟨(ExitHistory.frame_ids reach hend hmem k hk).trans (strand?_id hst), ?_⟩
    rw [frames] at hk
    rcases List.mem_cons.mp hk with rfl | hk
    · exact .inl rfl
    · exact .inr (above k hk)
  have gone : ∀ x, ¬ Kept R.order (R.order.home a.1) g0.act a st.holding (.binding a x) := by
    rintro x ⟨_, same | lt⟩
    · exact away g0 top same.symm
    · exact Nat.lt_irrefl _ lt
  have same : SameOn (Kept R.order (R.order.home a.1) g0.act a st.holding) m.store m'.store := by
    rw [hstore]
    refine ⟨fun r hr => RootKept.dropActivation_same m.store a ?_, fun b n hb => ?_⟩
    · rintro x rfl
      exact gone x hr
    · have hne : b ≠ a := by
        rintro rfl
        exact gone n hb
      show b ∈ m.store.acts.filter (· != a) ↔ _
      simp [hne]
  have hrangeOld : rangesWellFormed m.store = true := by
    rw [frames] at old
    simp only [SeqRun.StackAgrees] at old
    obtain ⟨⟨_, _, _, _, _, _, _, hag⟩, _⟩ := old
    exact ExitOthers.rangesWellFormed_of_frameAgrees hag
  have hrange : rangesWellFormed m'.store = rangesWellFormed m.store := by
    rw [hrangeOld, hstore]
    exact RootKept.dropActivation_ranges a hrangeOld
  have walk : WalkFacts (Kept R.order (R.order.home a.1) g0.act a st.holding) m.store := by
    refine ⟨fun r held ts root targets => StackOrder.refsAt reach root targets, fun r held hr root => ?_,
      fun r b es ks root => range_roots hrangeOld root⟩
    cases held with
    | owned v => exact trivial
    | ref p ks =>
      obtain ⟨b, x, rfl⟩ := StackOrder.refsAt reach root rfl
      exact ((bounded b x hr _ _ root rfl).1 p (List.mem_singleton_self p)).closed
    | range base es ks =>
      obtain ⟨b, x, rfl⟩ := StackOrder.refsAt reach root rfl
      exact ((bounded b x hr _ _ root rfl).2 base.toPlace
        (by simp [Held.support, RefSupport.places, Held.base])).closed
  have origins := (exitStackOrigins C P Ty R m (R.order.home a.1) st reach hend hst).2.2
  have held := hS C P Ty R m (R.order.home a.1) st reach hend hst
  have named : ∀ k ∈ st.frames, ∀ x, ExitFacts.selectionHeld m.store st.holding k.act x →
      NamedIn (Kept R.order (R.order.home a.1) g0.act a st.holding) m.store k.act x := fun k hk x states =>
    namedIn_of (A := Below R.order a) (fun _ below held => below.kept held) (bounded k.act x (inFrames k hk x)) states
  have reach' : R.At m' := reach.2.2.1.tail goes
  have carried := val_of_kept (R := R) (src := .strand (R.order.home a.1)) carries reach.2.2.1 (fun h => nomatch h) goes hst hst' hfr
  have apart : ∃ new0 new1 : List Event, m'.trace = (m.trace ++ new0.toArray) ++ new1.toArray ∧
      (∀ e ∈ new0, EvApart (Kept R.order (R.order.home a.1) g0.act a st.holding) e) ∧
      ∀ e ∈ new1, EvApart (Kept R.order (R.order.home a.1) g0.act a st.holding) e := by
    obtain ⟨new, grows, ends⟩ := hnew
    refine ⟨new, [], by simpa using grows, fun e he => ?_, by simp⟩
    obtain ⟨roots, kind, own⟩ := ends e he
    refine ExitOthers.evApart_scopeEnd kind fun x hx => ?_
    obtain ⟨n, rfl⟩ := own x hx
    exact gone n
  refine stackAgrees_local st.frames ?_ ?_ ?_ old
  · intro k hk holed rel
    refine frameAgreesAt_named same reach.2.2.1.wellFormed.2.1
      reach'.wellFormed.2.1 walk (inFrames k hk)
      (stackRootTy_congr (prog := R.prog) (nodeOf := R.nodeOf) same st.frames fun g hg => .of_all (inFrames g hg))
      hrange (fun fn j b sa hn hb hs => ?_) apart (carried k hk)
    obtain ⟨holders, passed⟩ := (held k hk).2 fn j b sa hn hb hs
    obtain ⟨_, records⟩ := origins k hk fn j b sa hn hb hs
    exact ⟨fun x t mem row => named k hk _ (passed x t mem row), fun h hh valid =>
      ⟨named k hk _ (holders h hh valid), fun v ts root targets => ((records h hh valid).2 v ts root targets).1⟩⟩
  · exact fun k hk up hup => waitsHeldAt_local same (inFrames k hk) (inFrames up hup)
  · exact ExitOthers.pendingHeld_roots same inFrames fun up hup d hd => by
      have states := (held up hup).1 d hd
      have near := StackOrder.destsBelow reach hmem up hup d hd
      rw [frames] at hup
      rcases List.mem_cons.mp hup with rfl | low
      · obtain ⟨_, below⟩ := StackOrder.replacedOrder reach hmem howed frames
        exact Below.kept (below d hd) states
      · refine Below.kept ⟨?_, ?_⟩ states
        · cases root : d.root with
          | binding b n =>
            have acc := near.1
            rw [root] at acc
            exact ⟨acc.1.trans ((ExitHistory.frame_ids reach hend hmem up (by rw [frames]; exact .tail _ low)).trans
              (strand?_id hst)), .inr (Nat.lt_of_le_of_lt acc.le (above up low))⟩
          | constant _ => exact trivial
          | state _ => exact trivial
          | frozen _ => have acc := near.1; rw [root] at acc; exact acc.elim
          | word _ => have acc := near.1; rw [root] at acc; exact acc.elim
        · intro n root
          have acc := near.1
          rw [root] at acc
          exact Nat.not_le_of_lt (above up low) acc.le

end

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
  refine OwedRetire.own_step_agrees hS hfrom ?_ ?_ ?_ ?_ ?_ ?_
  · intro st' hst'
    obtain ⟨b, _, hb⟩ := ConsumeKeeps.strand?_replace hX hext.strands (by rw [hm'] at hst'; exact hst')
    rw [ite_eq_left rfl] at hb
    have none : st'.frames = [] := by rw [hb]; exact hnil
    rw [none]
    simp [SeqRun.StackAgrees]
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
frame left, and of one a self-tail transfer replaced, keeps the invariant. It is
`OwedStepAgrees` for a queue whose head is a retirement. -/
def OwedDropAgrees : Prop :=
  StateRootsHeld →
  ∀ (C P Ty : Type) [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty) (m m' : Machine P) (s : StrandId)
    (st : Strand P) (a : ActId) (tail : List Pending),
    R.StepFrom m s st m' → st.pending = Pending.drop a :: tail → (st.frames = [] ∨ ExitFacts.replaced R.order st.frames a) →
    R.order.home a.1 = s → R.AllAgree m'

theorem owedDropAgrees : OwedDropAgrees := by
  intro hS C P Ty _ _ R m m' s st a tail hfrom hp hleft ha
  obtain ⟨_, agree, hst, hstep, _⟩ := id hfrom
  obtain ⟨X, e, hX, hXf, ⟨hXp, hXm⟩, hm'⟩ := OwedRetire.drop_step_shape hstep hst hp
  have hstrands : ((m.emit s (activationEnd m a)).dropActivation a).strands = m.strands :=
    (Machine.dropActivation_strands _ _).trans (Machine.emit_strands m s _)
  have hstore : m'.store = m.store.dropActivation a := by
    rw [hm']
    show ((m.emit s (activationEnd m a)).dropActivation a).store = _
    rw [Machine.dropActivation_store, Machine.emit_store]
  obtain ⟨evs, htrace, hkinds⟩ := ExitSeparate.emit_new m s (activationEnd m a) agree.1
  refine OwedRetire.own_step_agrees hS hfrom ?_ ?_ ?_ ?_ ?_ ?_
  · intro st' hst'
    obtain ⟨b, _, hb⟩ := ConsumeKeeps.strand?_replace hX hstrands (by rw [hm'] at hst'; exact hst')
    rw [ite_eq_left rfl] at hb
    rw [hb]
    rw [hb] at hst'
    rcases hleft with hnil | hrep
    · rw [hXf, hnil]
      simp [SeqRun.StackAgrees]
    obtain ⟨n, _, hs, _⟩ := ConsumeKeeps.stepBy_commit hstep
    have old := agree.2 (stepStrand_next_shape hs).1 s st hst
    have owed : pendingPlaces X.pending = pendingPlaces st.pending := by
      rw [hXp, hp]
      rfl
    rw [owed, Strand.awaited_mode hXm, hXf]
    refine OwedRetire.replaced_stack_agrees hS hfrom (by rw [hp]; exact List.mem_cons_self) hrep ha hst' hXf
      hstore ⟨evs, by rw [hm']; exact htrace, fun ev hev => OwedRetire.activationEnd_own (hkinds ev hev)⟩ old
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
