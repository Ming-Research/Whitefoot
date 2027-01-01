module

public import Whitefoot.OwnProofs.RecordlessRuns
public import Whitefoot.OwnProofs.ConstantsKept
public import Whitefoot.OwnProofs.OpenStateShaped

/-!
# What the steps of the other strands leave of a strand's roots (#1876)

A strand's step writes only what its own frames read: a binding of one of its
activations, the state of an object it holds or creates, and nothing at a
constant. So each root another strand reads (`StrandLocal.Readable`) holds
after the step what it held before it (`step_root`), and the host's production
of an outcome is such a step of the strand that waits for it
(`production_root`).

A strand that waits for the host therefore finds, when the host writes and
when the strand resumes, the store at its own roots as its call left it.
`waiting` is the induction that carries a fact of those roots from the call to
either machine.
-/

@[expose] public section


namespace Kernel
namespace OtherRoots

open ExitFacts Strands ControlSame StrandLocal OpenStates
open StoreSame (Spares)

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : SeqRun C P Ty} {m m₂ : Machine P} {s : StrandId}
  {st y z : Strand P} {f g : Frame P} {callers : List (Frame P)} {e : List Effect} {r : Root}

theorem strand_of (reach : R.Reached m) (hy : y ∈ m.strands) : m.strand? y.id = some y :=
  strand?_of_nodup (reached_inv1 reach.1 reach.2.2.1).1.1 hy

omit [Code C P] [DecidableEq Ty] in
/-- A root outside frozen values that a frame reaches, whose object's state its
strand holds, is one the strand reads. -/
theorem readable_of {r : Root} (nf : r.isFrozen = false) (near : accessible R.order g.act r) (held : stateHeld y.holding r)
    (own : R.order.home g.act.1 = y.id) : Readable R.order.home y.id y.holding r := by
  cases r with
  | binding a x => exact near.1.trans own
  | constant c => exact True.intro
  | state o => exact held
  | frozen o => cases nf
  | word o => exact near

theorem dest_readable (reach : R.Reached m) (live : m.ended = none) (hy : y ∈ m.strands) (hg : g ∈ y.frames)
    {d : Place} (hd : d ∈ g.dests) (nf : d.root.isFrozen = false) : Readable R.order.home y.id y.holding d.root :=
  readable_of nf (StackOrder.destsBelow reach hy g hg d hd).1
    ((stateRootsHeld C P Ty R m y.id y reach live (strand_of reach hy) g hg).1 d hd)
    (ExitHistory.frame_ids reach live hy g hg)

/-- The places a strand that waits for the host has it write are ones the
strand reads. -/
theorem host_readable (reach : R.Reached m) (hy : y ∈ m.strands) {k : Nat} {dest : Place}
    {writes : List Place} {next : P} {produced : Option Held} (mode : y.mode = .host k dest writes next produced) :
    ∀ q ∈ dest :: writes, q.root.isFrozen = false → Readable R.order.home y.id y.holding q.root := by
  obtain ⟨g, rest, frames, within⟩ := StackOrder.waitingPlaces reach hy mode
  intro q hq nf
  exact readable_of nf (within q hq) (StateHeld.waiting_held atomicStackHolds reach hy mode q hq)
    ((reached_inv1 reach.1 reach.2.2.1).2 y hy g (by rw [frames]; exact List.mem_cons_self)).1

omit [DecidableEq Ty] in
/-- A host call that waits leaves the store of its row. -/
theorem made_store {m₁ : Machine P} {store : Store} {evs : List RowEvent} {name : String} {args : List Owned}
    {dest : Place} {writes : List Place} {next : P}
    (made : HostCalls.Made R m s st f callers store evs name args dest writes next)
    (step : stepBy R.code R.env m s = some m₁) : m₁.store = store := by
  obtain ⟨n, e, hn, rfl⟩ := ConsumeKeeps.stepBy_commit step
  obtain ⟨_, live, found, pending, mode, _⟩ := made.running
  obtain ⟨_, _, more⟩ := stepStrand_next_shape hn
  rw [stepStrand_row live found made.live more pending mode] at hn
  unfold rowStep at hn
  rw [show ({ st with steps := st.steps + 1 } : Strand P).reach = st.reach from rfl] at hn
  simp only [made.frames, made.row, applyControl, ↓reduceIte] at hn
  split at hn
  · cases hn
  · cases hn
    unfold commit
    simp only [setStrand_store, Machine.emit_store, setCounts_store, Machine.noteClaims_store]

/-- The host's production for a strand that waits records its event, writes the
values the host gives to the places of the call, in order, and marks the
events as the host's. -/
theorem produced_event {m' : Machine P} (reach : R.Reached m) (hy : y ∈ m.strands) {k : Nat} {dest : Place}
    {writes : List Place} {next : P} (mode : y.mode = .host k dest writes next none)
    (step : stepAt R.code R.env m (.host y.id) = some m') :
    ∃ (vs : List Held) (u : Machine P),
      writePairs (m.emit y.id [.hostProduce k (R.env.inputs.hostOutcome y.origin k) vs]) y.id y.writes
        (writes.zip (R.env.inputs.hostWrites y.origin k)) = .ok u ∧
      m' = commit ((u.markHost m.trace.size).setStrand
        { y with mode := .host k dest writes next (some (R.env.inputs.hostOutcome y.origin k)) }) [.host] := by
  obtain ⟨x, k', dest', writes', next', n, _, found, _, mode', made, rfl⟩ := stepAt_host step
  obtain rfl := Option.some.inj ((strand_of reach hy).symm.trans found)
  cases mode.symm.trans mode'
  obtain ⟨u, wrote, rfl⟩ := HostCalls.produce_step made
  have red : y.redirect = [] := ((reached_inv1 reach.1 reach.2.2.1).1.2.2 y hy).redirect
  have same : writes.map y.reached = writes := by
    have here : y.reached = id := funext fun q => Strand.reached_nil red q
    rw [here, List.map_id]
  rw [same] at wrote
  exact ⟨_, u, wrote, rfl⟩

/-- `produced_event`, for whoever reads the writes alone. -/
theorem produced_writes {m' : Machine P} (reach : R.Reached m) (hy : y ∈ m.strands) {k : Nat} {dest : Place}
    {writes : List Place} {next : P} (mode : y.mode = .host k dest writes next none)
    (step : stepAt R.code R.env m (.host y.id) = some m') :
    ∃ (ks : List EvKind) (u : Machine P), writePairs (m.emit y.id ks) y.id y.writes
      (writes.zip (R.env.inputs.hostWrites y.origin k)) = .ok u ∧
      m' = commit ((u.markHost m.trace.size).setStrand
        { y with mode := .host k dest writes next (some (R.env.inputs.hostOutcome y.origin k)) }) [.host] := by
  obtain ⟨_, u, wrote, eq⟩ := produced_event reach hy mode step
  exact ⟨_, u, wrote, eq⟩

/-- The frames of two strands can both read only constants. -/
theorem both_read (reach : R.Reached m) (hy : y ∈ m.strands) (hz : z ∈ m.strands) (ne : y.id ≠ z.id) {r : Root}
    (left : Readable R.order.home y.id y.holding r) (right : Readable R.order.home z.id z.holding r) : ∃ c, r =
      .constant c := by
  cases r with
  | binding a x => exact (ne (Eq.trans (Eq.symm left) right)).elim
  | constant c => exact ⟨c, rfl⟩
  | state o =>
    exact (holdingsDisjoint reach (fun eq => ne eq.symm) (strand_of reach hy) (strand_of reach hz) o left right).elim
  | frozen o => exact (show False from left).elim
  | word o => exact (show False from left).elim

/-- A root a strand reads is in no frozen value. -/
theorem readable_unfrozen {home : StrandId → StrandId} {id : StrandId} {holding : List ObjId} (read : Readable home id holding r) : r.isFrozen = false := by
  cases r with
  | frozen o => exact (show False from read).elim
  | _ => rfl

/-! ## One step -/

/-- A step of strand `s` leaves each root another strand with a frame reads,
but for the constants, of which this says nothing. -/
theorem step_root (reach : R.Reached m) (run : R.AgreedRun m) (hss : stepStrand R.code R.env m s = .next m₂ e)
    (later : m₂.statementsLive)
    (homes : ∀ x ∈ m₂.strands, R.order.home x.id = x.id)
    (hy : y ∈ m.strands) (ne : y.id ≠ s) (busy : y.frames ≠ []) (read : Readable R.order.home y.id y.holding r)
    (plain : ∀ c, r ≠ .constant c) : RootKept.Same r m.store m₂.store := by
  obtain ⟨hend, ⟨st, hs, hcomp⟩, hexh⟩ := stepStrand_next_shape hss
  have mem : st ∈ m.strands := List.mem_of_find?_eq_some hs
  have id : st.id = s := ExitOthers.strand_id hs
  have shapes := (reached_inv1 reach.1 reach.2.2.1).1
  have shape := shapes.2.2 st mem
  have red : st.redirect = [] := shape.redirect
  have other : ∀ r', Readable R.order.home st.id st.holding r' → r' ≠ r := by
    rintro _ mine rfl
    obtain ⟨c, root⟩ := both_read reach hy mem (by rw [id]; exact ne) read mine
    exact plain c root
  have off : ∀ (a : ActId) (x : String), R.order.home a.1 = s → r ≠ .binding a x := by
    rintro a x own rfl
    exact ne ((show R.order.home a.1 = y.id from read).symm.trans own)
  cases hp : st.pending with
  | cons p rest =>
    rw [stepStrand_pending hend hs hcomp hexh hp] at hss
    have origin := pendingHeadOrigin C P Ty R m s st p rest reach hend hs hp
    cases p with
    | release q walk =>
      cases hr : release walk m st.id q with
      | error err => simp [pendingStep, hr] at hss
      | ok res =>
        obtain ⟨m₃, pend⟩ := res
        simp only [pendingStep, hr] at hss
        cases hss
        show RootKept.Same r m.store m₃.store
        refine StoreSame.release_same hr (.other fun root => ?_)
        rcases origin with ⟨kind, o, rfl⟩ | ⟨f, callers, stack, x, bound, _⟩ | ⟨a, none, own, rfl, _⟩ |
          ⟨a, x, _, own, bound, _⟩
        · rw [← root] at read
          cases kind with
          | shared =>
            obtain ⟨ob, found, dead⟩ := ExitHistory.pendingObjectsEnded reach st mem
              (⟨ObjKind.root .shared o, []⟩ : Place) walk .shared o (by rw [hp]; exact List.mem_cons_self) rfl
            obtain ⟨ob', found', alive⟩ := reach.statementsLive y hy o (.inl read)
            rw [found] at found'
            obtain rfl := Option.some.inj found'
            rw [dead] at alive
            cases alive
          | frozen => exact read
          | word => exact read
        · exact off f.act x ((ExitHistory.frame_ids reach hend mem f (by rw [stack]; exact List.mem_cons_self)).trans id)
            (root.symm.trans bound)
        · exact off a _ own root.symm
        · exact off a x own (root.symm.trans bound)
    | endOfLife o recv =>
      have due : ExitFacts.lifeReceiver R st.frames recv rest := origin
      cases hr : endOfLife m st.id o recv with
      | error err => simp [pendingStep, hr] at hss
      | ok res =>
        obtain ⟨m₃, pend⟩ := res
        simp only [pendingStep, hr] at hss
        cases hss
        have h2 := setStrand_strands m₃ { st with steps := st.steps + 1, pending := pend ++ rest }
        rw [endOfLife_strands hr] at h2
        show RootKept.Same r m.store m₃.store
        refine StoreSame.endOfLife_same hr fun d to => ?_
        subst to
        obtain ⟨f, callers, x, stack, rfl⟩ := due.root
        refine ⟨fun root => ?_, fun root => ?_, fun root => ?_, ?_⟩
        · -- the object has no handle left, and the statement of another strand holds one
          rw [root] at read
          exact ConsumeKeeps.life_unheld later hr rfl h2 (fun same => (ne (same.trans id)).elim) hy read
        · rw [root] at read
          exact read
        · rw [root] at read
          exact read
        · exact off f.act x ((ExitHistory.frame_ids reach hend mem f (by rw [stack]; exact List.mem_cons_self)).trans id)
    | drop act =>
      obtain ⟨_, own, _⟩ := origin
      simp only [pendingStep] at hss
      split at hss
      · cases hss
      · cases hss
        rw [setStrand_store, Machine.dropActivation_store, Machine.emit_store]
        exact RootKept.dropActivation_same _ _ fun x => off act x own
  | nil =>
    rcases shape.mode with hmode | ⟨g, rest, ids, next, hfr, hmode, hjoin⟩ |
        ⟨g, rest, o, hd, seen, next, hfr, hmode, hh0, hwait⟩ | ⟨g, rest, k, dest, writes, produced, hfr, hmode⟩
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
          have running : R.Running m s st f :=
            ⟨⟨reach.2.2.1, reach.2.2.1.busy_row hex, reach.2.2.1.calm hexh⟩, hend, hs, hp, hmode, callers, hfr⟩
          have top : f ∈ st.frames := by
            rw [hfr]
            exact List.mem_cons_self
          have ids := ExitHistory.frame_ids reach hend mem f top
          have fid : R.order.home f.act.1 = s := ids.trans id
          have origin : R.order.home f.origin = s := (((reached_inv1 reach.1 reach.2.2.1).2 st mem f top).2).trans id
          have res : R.result m st f = .ok store evs ctl := hex
          simp only [hfr, hex] at hss
          replace hss := reach.plain running hfr hss
          obtain ⟨M1, accs, eff, hM1c, hM1t, hss⟩ : ∃ (M1 : Machine P) (accs : List Access) (eff : List Effect),
              (∀ o, M1.counts o = m.counts o) ∧ M1.store = store ∧
              applyControl R.env M1 { st with frames := f :: callers, steps := st.steps + 1 } f
                callers ctl accs eff = .next m₂ e :=
            ⟨_, _, _, fun o => by rw [noteClaims_counts, StepWalk.counts_emit] <;> rfl,
              by simp only [Machine.noteClaims_store, Machine.emit_store], hss⟩
          refine (row_other reach run running hfr res hy (by rw [id]; exact ne) read).trans ?_
          rw [← hM1t]
          have own : ctl.sends = false → ∀ q ∈ ctl.pendingDest, Spares M1.store r q := by
            intro sends q hq
            obtain ⟨x, rfl⟩ := dest_own reach running res sends q hq
            exact .other fun root => off f.act x fid root.symm
          cases ctl with
          | goto n => exact .of_eq (goto_store hss)
          | scopeExit es rs n => exact .of_eq (scopeExit_store hss)
          | join n => exact .of_eq (join_store hss)
          | joinOne dest n => exact .of_eq (joinOne_store hss)
          | atomicBegin o hd n => exact .of_eq (atomicBegin_store hss)
          | atomicEnd n => exact .of_eq (atomicEnd_store hss)
          | call entry args dests resume => exact call_same hss fun x => off _ x origin
          | start entry args dest n walk =>
            refine start_same hss fun x root => ?_
            rw [root, hM1c] at read
            have started := started_home hss homes
            rw [hM1c] at started
            exact Hold.id_ne_started reach hy f.origin ((Eq.symm read).trans started)
          | ret rs =>
            exact ret_same hss red (fun x => off f.act x fid) fun p hp =>
              .other fun root => other p.root (dest_readable reach hend mem top hp
                (by rw [root]; exact readable_unfrozen read)) root
          | share o dest n => exact share_ctl_same hss red (own rfl dest List.mem_cons_self)
          | close handle dest n =>
            obtain ⟨x, place⟩ := Hold.closed_own reach running res
            exact close_ctl_same hss red (.other fun root => off f.act x fid (by rw [← root, place]; rfl))
          | create kind w v dest n =>
            refine create_ctl_same hss ?_ red (own rfl dest List.mem_cons_self)
            intro same
            rw [same, hM1c] at read
            cases kind with
            | frozen => exact read
            | word => exact read
            | shared => exact Hold.unheld reach (strand_of reach hy) f.origin read
          | input dest n => exact input_ctl_same hss red (own rfl dest List.mem_cons_self)
          | host name args waits d ws n =>
            exact host_ctl_same hss red fun q hq => .other fun root => other q.root
              (readable_of (by rw [root]; exact readable_unfrozen read) (StackOrder.hostPlaces reach running res q hq)
                (StateHeld.host_held atomicStackHolds reach running hfr res q hq) ids) root
          | endExecution name args status dest => exact .of_eq (StackOrder.end_store hss)
          | tail entry args rel => exact ControlSame.tail_same hss fun x => off _ x origin
          | overlap => exact (Bool.false_ne_true (admitted_control reach.1 running res)).elim
    · have waitedHome := hjoin.home reach.2.2.1
      obtain ⟨fn, j, b, node, hn1, hb, _, ⟨k, hn2, _⟩, results, _⟩ := hjoin
      have waited := Hold.joining_done hend hs hcomp hexh hp hmode hss
      refine Hold.joining_same hend hs hcomp hexh hp hmode red ?_ ?_ hss
      · intro i hi x hx hxi d hd
        refine .other fun root => ?_
        have hsa : strandAt m.strands i = some x := by
          rw [← hxi]
          exact strand?_of_nodup shapes.1 hx
        rcases results with ⟨_, none_⟩ | ⟨name, i0, z, _, hids, hz, hres⟩
        · have hn := none_ i hi
          rw [hsa] at hn
          simp [hd] at hn
        · obtain rfl : i = i0 := by
            rw [hids] at hi
            exact List.mem_singleton.mp hi
          obtain rfl := Option.some.inj (hsa.symm.trans hz)
          rw [hres] at hd
          rw [← Option.some.inj hd] at root
          exact off g.act name ((ExitHistory.frame_ids reach hend mem g (by rw [hfr]; exact List.mem_cons_self)).trans id)
            root.symm
      · rintro i hi x rfl
        have own : i = y.id := (waitedHome i hi).symm.trans read
        have all : ids.find? (fun i => match m.strand? i with | some x => !x.completed | none => false) = none := waited
        have one := List.find?_eq_none.mp all i hi
        rw [own] at one
        simp only [strand_of reach hy] at one
        exact busy ((shapes.2.2 y hy).done (by simpa using one))
    · exact .of_eq (StackOrder.atomic_store hend hs hcomp hexh hp hmode hss)
    · exact resume_same hend hs hcomp hexh hp hmode red hss
        (.other fun root => other dest.root (host_readable reach mem hmode dest List.mem_cons_self
          (by rw [root]; exact readable_unfrozen read)) root)

/-- The host's production of the outcome strand `s` waits for leaves each root
another strand reads. -/
theorem production_root {m' : Machine P} (reach : R.Reached m) (step : stepAt R.code R.env m (.host s) = some m')
    (hy : y ∈ m.strands) (ne : y.id ≠ s) (read : Readable R.order.home y.id y.holding r)
      (plain : ∀ c, r ≠ .constant c) :
    RootKept.Same r m.store m'.store := by
  obtain ⟨st, k, dest, writes, next, live, hs, mem, id, _, mode, _⟩ := HostCalls.produced_strands step
  have red : st.redirect = [] := ((reached_inv1 reach.1 reach.2.2.1).1.2.2 st mem).redirect
  refine production_same step hs mode red fun q hq => .other fun root => ?_
  obtain ⟨c, eq⟩ := both_read reach hy mem (by rw [id]; exact ne) read
    (by rw [← root]; exact host_readable reach mem mode q (List.mem_cons_of_mem _ hq)
          (by rw [root]; exact readable_unfrozen read))
  exact plain c eq

/-! ## From a host call to the machines at which it waits -/

omit [Code C P] [DecidableEq Ty] in
/-- A shift leaves each root another strand reads. -/
theorem shift_root {m' : Machine P} {s id : StrandId} {holding : List ObjId} (sh : R.Shift m s m') (ne : id ≠ s)
    (read : Readable R.order.home id holding r) : RootKept.Same r m.store m'.store := by
  refine sh.root fun t changes x e => ne ?_
  subst e
  exact read.symm.trans changes.1

/-- A fact `Q` of the strands that wait for the host holds at every machine of
an agreed run where it holds after each host call that waits, the steps of the
other strands keep it, which leave the roots the strand reads, and the host's
production of the outcome gives it of the strand that has one. -/
theorem waiting {last : Machine P} {Q : Machine P → Strand P → Prop}
    (call : ∀ {m m₁ : Machine P} {s : StrandId} {st : Strand P} {f : Frame P} {callers : List (Frame P)}
      {store : Store} {evs : List RowEvent} {name : String} {args : List Owned} {dest : Place} {writes : List Place}
      {next : P}, R.Reached m → R.AgreedRun m → R.AgreedRun m₁ → stepBy R.code R.env m s = some m₁ →
      HostCalls.Made R m s st f callers store evs name args dest writes next →
      R.Passes m last → Q m₁ (HostCalls.waiting st f callers (m.counts f.origin).hostCalls dest writes next none))
    (other : ∀ {m m' : Machine P} {x : Strand P}, R.Reached m → R.AgreedRun m → x ∈ m.strands → x ∈ m'.strands →
      x.atHost → (∀ r, Readable R.order.home x.id x.holding r → RootKept.Same r m.store m'.store) →
      Q m x → Q m' x)
    (produce : ∀ {m m' : Machine P} {x : Strand P} {k : Nat} {dest : Place} {writes : List Place} {next : P},
      R.Reached m → R.AgreedRun m → stepAt R.code R.env m (.host x.id) = some m' → x ∈ m.strands →
      x.mode = .host k dest writes next none → Q m x →
      Q m' { x with mode := .host k dest writes next (some (R.env.inputs.hostOutcome x.origin k)) })
    (reach : R.Reached last) (run : R.AgreedRun last) : ∀ x ∈ last.strands, x.atHost → Q last x := by
  suffices ∀ {m}, R.Reached m → R.AgreedRun m → R.Passes m last →
      ∀ x ∈ m.strands, x.atHost → Q m x from this reach run (.refl _)
  intro m reach run
  induction run with
  | start _ _ =>
    intro _ x hx ⟨_, _, _, _, _, mode⟩
    simp only [Machine.start, Machine.startAt, List.mem_singleton] at hx
    subst hx
    cases mode
  | @step m m' src run step agree share fits old =>
    have here : R.Reached m := reach.before (reaches_of_agreed run) step
    have goes := step
    -- the constants are the start's at both machines
    have whole : ∀ {x : Strand P}, (∀ r, Readable R.order.home x.id x.holding r → (∀ c, r ≠ .constant c) →
        RootKept.Same r m.store m'.store) → ∀ r, Readable R.order.home x.id x.holding r →
          RootKept.Same r m.store m'.store := by
      intro x kept r read
      cases r with
      | constant c =>
        have next : R.At m' := here.2.2.1.tail goes
        exact (next.constants c).trans (here.2.2.1.constants c).symm
      | binding a x => exact kept _ read fun _ h => nomatch h
      | state o => exact kept _ read fun _ h => nomatch h
      | frozen o => exact kept _ read fun _ h => nomatch h
      | word o => exact kept _ read fun _ h => nomatch h
    intro rest x hx waits
    have path : R.Passes m last := .step _ _ _ src goes rest
    have old := old here path
    cases here.2.2.1.steps goes with
    | shift sh =>
      rcases sh.mem hx with rfl | ⟨before, ne⟩
      · obtain ⟨_, _, _, _, _, mode⟩ := waits
        have mode : sh.st.mode = _ := mode
        rw [sh.mode] at mode
        cases mode
      · exact other here run before hx waits (fun _ read => shift_root sh ne read) (old x before waits)
    | honest step => ?_
    cases src with
    | strand s =>
      have taken : stepBy R.code R.env m s = some m' := step
      rcases HostCalls.step_waits here.1 here.2.2.1 taken (fun y hy h => HostCalls.idle here.1 here.2.2.1 hy h) hx
        waits with ⟨before, ne⟩ | ⟨st, f, callers, store, evs, name, args, dest, writes, next, made, rfl⟩
      · obtain ⟨n, e, hn, eq⟩ := ConsumeKeeps.stepBy_commit taken
        refine other here run before hx waits (whole fun r read plain => ?_) (old x before waits)
        have busy : x.frames ≠ [] := by
          obtain ⟨_, _, _, _, _, mode⟩ := waits
          obtain ⟨_, _, frames, _⟩ := StackOrder.waitingPlaces here before mode
          rw [frames]
          exact List.cons_ne_nil _ _
        have next : R.At m' := here.2.2.1.tail goes
        rw [eq] at next reach ⊢
        have same := step_root here run hn reach.statementsLive (fun _ hx => next.home hx) before ne busy read plain
        exact same
      · exact call here run (.step _ run goes agree share fits) taken made path
    | host s =>
      obtain ⟨st, k, dest, writes, next, _, _, mem, id, _, mode, strands⟩ := HostCalls.produced_strands step
      subst id
      rw [strands] at hx
      rcases mem_setL hx with ⟨rfl, _⟩ | ⟨before, ne⟩
      · exact produce here run step mem mode (old st mem ⟨_, _, _, _, _, mode⟩)
      · refine other here run before (by rw [strands]; exact hx) waits (whole fun r read plain => ?_) (old x before waits)
        exact production_root here step before ne read plain
    | terminate =>
      obtain ⟨_, _, _, strands, _, _, store, _⟩ := stepAt_terminate step
      rw [strands] at hx
      exact other here run hx (by rw [strands]; exact hx) waits (fun _ _ => .of_eq store) (old x hx waits)

end OtherRoots
end Kernel
