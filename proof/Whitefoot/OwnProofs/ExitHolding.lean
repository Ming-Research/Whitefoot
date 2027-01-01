module

public import Whitefoot.OwnProofs.RecordlessRuns
public import Whitefoot.Reachability
public import Whitefoot.OwnProofs.ExitHoldEnd
public import Whitefoot.OwnProofs.ExitHoldCall
public import Whitefoot.OwnProofs.ExitHoldWait
public import Whitefoot.OwnProofs.ExitExclusive
public import Whitefoot.OwnProofs.ExitStacks

/-!
# What an atomic statement holds, and what excludes it (#1584)

`HoldInv` holds of every machine a realized run reaches: the strand's frames read at the
labels of their nodes hold what the strand holds, the binding of every statement open at
a frame or awaited by a strand keeps the reference to its object, and no place a frame
saves is such a binding. The start of a run has one strand with one frame at the first
node of the program; a step of any strand keeps the invariant (`hold_step`), whether it
owes a release, waits at a join or a guard, or runs the row of its head frame and takes
its control.

`atomicStackHolds` follows with the strands' exclusion and the modes' holdings, which
`ExitExclusive` proves.
-/

@[expose] public section


namespace Kernel
namespace Hold

open ExitFacts BinderSet Pr Strands ControlSame

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : SeqRun C P Ty} {m : Machine P}

/-! ## The start of a run -/

/-- The first function of a realized program has a body, where the start's one frame runs. -/
theorem start_body {now : Prop} {K : Machine P → Prop} (h : R.ReachedOver now K m) : ∃ b, R.prog[0]? = some b :=
  let ⟨b, body, _⟩ := h.2.2.2.2.2
  ⟨b, body⟩

/-- The start of a run holds the invariant: its one frame is at the first node of the
first function, closed on entry, and no statement is open or awaited. -/
theorem hold_start {now : Prop} {K : Machine P → Prop} (h : R.ReachedOver now K m) : HoldInv R (Machine.start R.code : Machine P) := by
  obtain ⟨b, hb⟩ := start_body h
  have hentry : R.nodeOf (Code.entry R.code) = some (0, 0) := h.1.2.2.2.2.2.2.2.2.2.1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro y hy
    simp only [Machine.start, Machine.startAt, List.mem_singleton] at hy
    subst hy
    exact sh_single (c := { point := Code.entry R.code, act := (Code.entryStart R.code).act, origin := [] }) hentry hb
  · intro y hy
    simp only [Machine.start, Machine.startAt, List.mem_singleton] at hy
    subst hy
    exact wr_run rfl
  · intro y hy
    simp only [Machine.start, Machine.startAt, List.mem_singleton] at hy
    subst hy
    exact wl_run rfl
  · intro y hy
    simp only [Machine.start, Machine.startAt, List.mem_singleton] at hy
    subst hy
    exact pn_nil rfl
  · intro y hy f hf d hd
    simp only [Machine.start, Machine.startAt, List.mem_singleton] at hy
    subst hy
    simp only [List.mem_singleton] at hf
    subst hf
    simp at hd

/-! ## The places a strand waits for the host at -/

/-- No place the call a strand waits for the host at names is the binding of
a statement open in that strand. -/
def HostAvoids (R : SeqRun C P Ty) (y : Strand P) : Prop :=
  ∀ k dest writes next produced, y.mode = .host k dest writes next produced →
    ∀ q ∈ dest :: writes, q.path = [] → ∀ a x, PrS R y a x → q.root ≠ .binding a x

/-- Nor is it the binding of a statement open or awaited in another strand,
whose activations are its own. -/
theorem place_avoids {now : Prop} {K : Machine P → Prop} (reach : R.ReachedOver now K m) {y : Strand P} (hy : y ∈ m.strands) (own : HostAvoids R y)
    {k : Nat} {dest : Place} {writes : List Place} {next : P} {produced : Option Held}
    (mode : y.mode = .host k dest writes next produced) {a : ActId} {x : String} (hpr : Pr R m a x) :
    ∀ q ∈ dest :: writes, q.path = [] → q.root ≠ .binding a x := by
  intro q hq whole root
  obtain ⟨f, rest, frames, near⟩ := StackOrder.waitingPlaces reach hy mode
  have within := near q hq
  rw [root] at within
  obtain ⟨z, hz, g, hg, act, opened⟩ := hpr
  have acts := reached_inv1 reach.1 reach.2.2.1
  have o1 := acts.2 z hz g hg
  have o2 := acts.2 y hy f (by rw [frames]; exact List.mem_cons_self)
  have same : z = y := strand_eq_of_id reach hz hy (by rw [← o1.1, act, within.1, o2.1])
  subst same
  exact own k dest writes next produced mode q hq whole a x ⟨g, hg, act, opened⟩ root

/-- A strand's step leaves each strand waiting on the host at places that are
no statement's binding. -/
theorem avoids_step {K : Machine P → Prop} (reach : R.ReachedWith K m) (hinv : HoldInv R m)
    (avoids : ∀ y ∈ m.strands, HostAvoids R y) {s : StrandId} {m' : Machine P} (step : stepBy R.code R.env m s = some m') :
    ∀ y ∈ m'.strands, HostAvoids R y := by
  intro y hy k dest writes next produced hm
  rcases HostCalls.step_waits reach.1 reach.2.2.1 step
      (fun z hz hh => HostCalls.idle reach.1 reach.2.2.1 hz hh) hy ⟨_, _, _, _, _, hm⟩ with
    ⟨mem, _⟩ | ⟨st, f, callers, store, evs, name, args, d, ws, n, made, rfl⟩
  · exact avoids y mem k dest writes next produced hm
  · have same : (Mode.host (m.counts f.origin).hostCalls d ws n none : Mode P) =
        .host k dest writes next produced := hm
    cases same
    have mem : st ∈ m.strands := List.mem_of_find?_eq_some made.running.2.2.1
    have res : R.result m st f = .ok store evs (.host name args true dest writes next) := made.row
    obtain ⟨fn, j, b, node, rf⟩ := row_facts_outside reach made.running res
    intro q hq whole a x opened
    refine host_avoids reach hinv made.running res rf made.frames ?_ q hq whole
    obtain ⟨g, hg, act, at'⟩ := opened
    have open' : OpenAt R g x := by
      rcases at' with h | ⟨⟨_, _, _, _, h⟩, _⟩
      · exact h
      · cases h
    rcases List.mem_cons.mp hg with rfl | hg
    · exact ⟨st, mem, f, by rw [made.frames]; exact List.mem_cons_self, act,
        .inl (open_moved hinv mem made.frames rf rf.edge.1 rf.edge.2 open')⟩
    · exact ⟨st, mem, g, by rw [made.frames]; exact List.mem_cons_of_mem _ hg, act, .inl open'⟩

/-! ## A step -/

/-- A step of any strand from a machine a realized run reaches keeps the invariant. -/
theorem hold_step {K : Machine P → Prop} (reach : R.ReachedWith K m) (hinv : HoldInv R m)
    (avoids : ∀ y ∈ m.strands, HostAvoids R y) {s : StrandId} {m₂ : Machine P}
    {e : List Effect} (hss : stepStrand R.code R.env m s = .next m₂ e) : HoldInv R m₂ := by
  obtain ⟨hend, ⟨st, hs, hcomp⟩, hexh⟩ := stepStrand_next_shape hss
  have hmem : st ∈ m.strands := List.mem_of_find?_eq_some hs
  have hshape := (reached_inv1 reach.1 reach.2.2.1).1.2.2 st hmem
  cases hp : st.pending with
  | cons p rest =>
    rw [stepStrand_pending hend hs hcomp hexh hp] at hss
    exact pending_inv reach hinv hs hp hss
  | nil =>
    rcases hshape.mode with hmode | ⟨g, rest, ids, next, hfr, hmode, hjoin⟩ |
        ⟨g, rest, o, hd, seen, next, hfr, hmode, hh0, hwait⟩ |
        ⟨g, rest, k, dest, writes, produced, hfr, hmode⟩
    · rw [stepStrand_row hend hs hcomp hexh hp hmode] at hss
      have hreach : ({ st with steps := st.steps + 1 } : Strand P).reach = st.reach := rfl
      unfold rowStep at hss
      rw [hreach] at hss
      cases hfr : st.frames with
      | nil => simp [hfr] at hss
      | cons f callers =>
        cases hex : execRow st.reach (Code.rowAt R.code f.point f.act) m.store [] with
        | stuck why => simp [hfr, hex] at hss
        | ok store evs ctl =>
          have hrun : R.Running m s st f :=
            ⟨⟨reach.2.2.1, reach.2.2.1.busy_row hex, reach.2.2.1.calm hexh⟩, hend, hs, hp, hmode, callers, hfr⟩
          have res : R.result m st f = .ok store evs ctl := hex
          simp only [hfr, hex] at hss
          replace hss := reach.plain hrun hfr hss
          obtain ⟨M1, accs, eff, hM1s, hM1c, hM1t, hss⟩ : ∃ (M1 : Machine P) (accs : List Access)
              (eff : List Effect), M1.strands = m.strands ∧ (∀ o, M1.counts o = m.counts o) ∧
              M1.store = store ∧
              applyControl R.env M1 { st with frames := f :: callers, steps := st.steps + 1 } f
                callers ctl accs eff = .next m₂ e :=
            ⟨_, _, _, by simp only [Machine.noteClaims_strands, Machine.emit_strands],
              fun o => by rw [noteClaims_counts, StepWalk.counts_emit] <;> rfl,
              by simp only [Machine.noteClaims_store, Machine.emit_store], hss⟩
          have ran : RowRan R m st f callers store ctl M1 := row_ran reach hinv hrun res hfr hM1s hM1t hM1c
          rcases row_facts_cases reach hrun res with ⟨fn, j, b, node, rf⟩ | library
          rotate_left
          · have S := ran
            have goes : ∀ n ∈ ctl.continuations, Goes R f n := fun n mem =>
              .inl ⟨library.absent, (library.stays _ _ _ res n mem).1⟩
            have top : f ∈ st.frames := by rw [hfr]; exact List.mem_cons_self
            cases ctl with
            | goto n => exact goto_inv hinv S (goes n (by simp [Control.continuations])) hss
            | scopeExit es rs n =>
              exact scopeExit_inv hinv S (goes n (by simp [Control.continuations]))
                (fun _ _ _ _ _ _ _ point _ => nomatch library.absent.symm.trans point) hss
            | ret r => exact ret_inv reach hinv S (fun _ opened => opened.not_library library.absent) hss
            | create kind w v dest n => exact create_inv hinv S (goes n (by simp [Control.continuations])) hss
            | share o dest n => exact share_inv hinv S (goes n (by simp [Control.continuations])) hss
            | close handle dest n =>
              refine close_inv hinv S (goes n (by simp [Control.continuations])) (fun a x hpr root => ?_) hss
              obtain ⟨⟨y, rfl⟩, _⟩ := library.closed res
              have root : Root.binding f.act y = .binding a x := root
              exact library_other reach hmem top library.absent hpr (Root.binding.inj root).1.symm
            | input dest n => exact input_inv hinv S (goes n (by simp [Control.continuations])) hss
            | _ => exact (Bool.false_ne_true (library.control res)).elim
          have S : RowStep R m st f callers store ctl M1 fn j b node :=
            ⟨ran, rf⟩
          cases ctl with
          | goto n => exact goto_inv hinv S.toRowRan (S.goes hinv rf.edge.1 rf.edge.2) hss
          | scopeExit es rs n =>
            refine scopeExit_inv hinv S.toRowRan (S.goes hinv rf.edge.1 rf.edge.2) ?_ hss
            intro pw mem x root fn' j' b' point body
            obtain ⟨b₀, body₀, own⟩ := ScopeOwn.scope_places_own reach hrun res rfl point
            obtain rfl := Option.some.inj (body₀.symm.trans body)
            obtain ⟨y, at_, free⟩ := own pw mem
            obtain ⟨_, rfl⟩ := Root.binding.inj (root.symm.trans at_)
            exact free
          | call entry args dests resume => exact call_inv reach hinv S hss
          | tail entry args rel => exact tail_inv reach hinv hrun res S hss
          | ret r => exact ret_inv reach hinv S.toRowRan (ret_closed rf) hss
          | create kind w v dest n => exact create_inv hinv S.toRowRan (S.goes hinv rf.edge.1 rf.edge.2) hss
          | start entry args dest n walk => exact start_inv reach hinv S hss
          | join n => exact join_inv hinv S hss
          | joinOne dest n => exact joinOne_inv hinv S hss
          | share o dest n => exact share_inv hinv S.toRowRan (S.goes hinv rf.edge.1 rf.edge.2) hss
          | close handle dest n =>
            exact close_inv hinv S.toRowRan (S.goes hinv rf.edge.1 rf.edge.2)
              (fun _ _ hpr => close_apart reach S hpr) hss
          | atomicBegin o hd n => exact atomicBegin_inv reach hinv S hss
          | atomicEnd n => exact atomicEnd_inv hinv S hss
          | input dest n => exact input_inv hinv S.toRowRan (S.goes hinv rf.edge.1 rf.edge.2) hss
          | host name args waits dest writes n =>
            exact host_inv hinv S (fun a x hpr => host_avoids reach hinv hrun res rf hfr hpr) hss
          | endExecution name args status dest => exact end_inv hinv S hss
          | _ => exact False.elim S.rf.edge
    · exact joining_inv reach hinv hend hs hcomp hexh hp hmode hfr hjoin hss
    · exact atomic_inv reach hinv hend hs hcomp hexh hp hmode hfr hh0 hwait hss
    · refine keep_inv hinv hmem (resumed_strands hend hs hcomp hexh hp hfr hmode hss) rfl rfl rfl
        (fun _ _ _ _ h => by cases h) (fun _ _ h => by cases h) (fun it hit => .inl hit) ?_
      intro a x hpr
      obtain ⟨o, ho⟩ := pr_ref hinv hpr
      exact resume_same hend hs hcomp hexh hp hmode hshape.redirect hss
        (.under ho (place_avoids reach hmem (avoids st hmem) hmode hpr dest List.mem_cons_self))

omit [DecidableEq Ty] in
/-- A shift keeps the invariant: its frame stays at its node, and the only
bindings it may add or end are of an activation no frame runs. -/
theorem shift_inv {m' : Machine P} {s : StrandId} (here : R.At m) (hinv : HoldInv R m) (sh : R.Shift m s m') :
    HoldInv R m' := by
  have hmem : sh.st ∈ m.strands := List.mem_of_find?_eq_some sh.found
  have mem : ∀ g ∈ sh.rest, g ∈ sh.st.frames := fun g hg => by rw [sh.frames]; exact List.mem_cons_of_mem _ hg
  have top : sh.f ∈ sh.st.frames := by rw [sh.frames]; exact List.mem_cons_self
  have same : ∀ a x, Pr R m a x → RootKept.Same (.binding a x) m.store m'.store := by
    rintro a x ⟨y, hy, g, hg, rfl, _⟩
    exact sh.root fun _ changes _ e => sh.unframed changes hy hg (here.allocated hy hg) (Root.binding.inj e).1
  have hs : m'.strands = setL m.strands (SeqRun.shiftedTo sh.st sh.f sh.rest sh.pt sh.origin) := by
    rw [sh.strands]
    exact setStrand_strands _ _
  refine set_inv hinv hmem hs rfl same ?_ ?_ ?_ (wr_run sh.mode) (wl_run sh.mode) ?_
  · rintro a x ⟨g, hg, act, at'⟩
    have opened : OpenAt R g x := by
      rcases at' with h | ⟨⟨_, _, _, _, h⟩, _⟩
      · exact h
      · have h : sh.st.mode = _ := h
        rw [sh.mode] at h
        cases h
    rcases List.mem_cons.mp hg with rfl | hg
    · obtain ⟨fn, j, b, point, rest⟩ := opened
      exact ⟨sh.st, hmem, sh.f, top, act, .inl ⟨fn, j, b, sh.node.symm.trans point, rest⟩⟩
    · exact ⟨sh.st, hmem, g, mem g hg, act, .inl opened⟩
  · intro g hg d hd
    rcases List.mem_cons.mp hg with rfl | hg
    · exact ⟨sh.f, top, hd⟩
    · exact ⟨g, mem g hg, hd⟩
  · have old : stackHolding R m'.store sh.st.frames sh.st.holding :=
      sh_congr (store := m.store) _ _ (fun g hg x ho => same g.act x ⟨sh.st, hmem, g, hg, rfl, .inl ho⟩)
        (hinv.sh _ hmem)
    rw [sh.frames] at old
    rcases old with ⟨absent, rest⟩ | ⟨fn, j, b, point, body, rest⟩
    · exact .inl ⟨sh.node.trans absent, rest⟩
    · exact .inr ⟨fn, j, b, sh.node.trans point, body, rest⟩
  · intro g rest _ p w hit
    cases hit

/-- Every machine a realized run reaches holds the invariant. -/
theorem hold_inv {now : Prop} {K : Machine P → Prop} (h : R.ReachedOver now K m) : HoldInv R m := by
  refine (h.invariant (fun m => HoldInv R m ∧ ∀ y ∈ m.strands, HostAvoids R y) ⟨hold_start h, ?_⟩ ?_).1
  · intro y hy k dest writes next produced hm
    simp only [Machine.start, Machine.startAt, List.mem_singleton] at hy
    subst hy
    cases hm
  intro m₁ m₂ src hr _ ⟨inv, avoids⟩ step
  have hrm := hr.2.2.1
  cases hrm.steps step with
  | shift sh =>
    refine ⟨shift_inv hrm inv sh, fun y hy k dest writes next produced hm => ?_⟩
    rw [sh.strands, setStrand_strands] at hy
    rcases HostCalls.mem_setL hy with rfl | ⟨old, _⟩
    · have hm : sh.st.mode = _ := hm
      rw [sh.mode] at hm
      cases hm
    · exact avoids y old k dest writes next produced hm
  | honest step => ?_
  cases src with
  | strand s =>
    have hstep : stepBy R.code R.env m₁ s = some m₂ := step
    refine ⟨?_, avoids_step hr inv avoids hstep⟩
    obtain ⟨u, e, hu⟩ := stepBy_next hstep
    have eq : m₂ = commit u e := by
      unfold stepBy at hstep
      simp only [hu] at hstep
      split at hstep
      · exact (Option.some.inj hstep).symm
      · cases hstep
    rw [eq]
    exact store_inv (hold_step hr inv avoids hu) rfl (fun a x _ => RootKept.Same.of_eq rfl)
  | host s =>
    obtain ⟨st, k, dest, writes, next, _, hs, mem, _, _, hm, eq⟩ := HostCalls.produced_strands step
    constructor
    · refine keep_inv inv mem eq rfl rfl rfl (fun _ _ _ _ h => by cases h) (fun _ _ h => by cases h)
        (fun it hit => .inl hit) ?_
      intro a x hpr
      obtain ⟨o, ho⟩ := pr_ref inv hpr
      exact production_same step hs hm ((reached_strands hr.1 hrm).2.2 st mem).redirect fun q hq =>
        .under ho (place_avoids hr mem (avoids st mem) hm hpr q (List.mem_cons_of_mem _ hq))
    · intro y hy k' dest' writes' next' produced' hm' q hq whole a x opened
      rw [eq] at hy
      rcases HostCalls.mem_setL hy with rfl | ⟨old, _⟩
      · have same : (Mode.host k dest writes next (some (R.env.inputs.hostOutcome st.origin k)) : Mode P) =
            .host k' dest' writes' next' produced' := hm'
        cases same
        obtain ⟨g, hg, act, at'⟩ := opened
        refine avoids st mem _ _ _ _ _ hm q hq whole a x ⟨g, hg, act, ?_⟩
        rcases at' with h | ⟨⟨_, _, _, _, h⟩, _⟩
        · exact .inl h
        · cases h
      · exact avoids y old _ _ _ _ _ hm' q hq whole a x opened
  | terminate =>
    obtain ⟨_, _, _, hs, _, _, hst, _⟩ := stepAt_terminate step
    exact ⟨store_inv inv hs (fun a x _ => RootKept.Same.of_eq hst), by rw [hs]; exact avoids⟩

/-- The object a creation makes is none its strand holds: those exist, and
their identities are below the origin's count. -/
theorem unheld {s : StrandId} {st : Strand P} (reach : R.Reached m) (hs : m.strand? s = some st) (z : StrandId) :
    (z, (m.counts z).creations) ∉ st.holding := by
  intro held
  obtain ⟨ob, found, _⟩ := reach.statementsLive st
    (List.mem_of_find?_eq_some hs) _ (.inl held)
  obtain ⟨⟨q, ob'⟩, hq, _⟩ := Option.map_eq_some_iff.mp found
  have same : q = (z, (m.counts z).creations) := by simpa using List.find?_some hq
  subst same
  have wf := reach.2.2.1.wellFormed
  exact Nat.lt_irrefl _ (wf.2.2.2.2.1 _ ob' (List.mem_of_find?_eq_some hq))

end Hold

/-- A strand's frames read at the labels of their nodes hold what the strand holds, with
the binding of each open statement still referencing its object; a strand waiting at a
guard holds nothing; and two strands hold no object in common. -/
theorem atomicStackHolds : AtomicStackHolds := by
  intro C P Ty _ _ R _ _ m s st hr _ hs
  have hmem : st ∈ m.strands := List.mem_of_find?_eq_some hs
  exact ⟨(Hold.hold_inv hr).sh st hmem,
    fun o h seen next hm => atomicModeHoldsNothing hr hmem hm,
    fun t other hne ht => holdingsDisjoint hr hne hs ht⟩

end Kernel
