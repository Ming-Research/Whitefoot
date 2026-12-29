import Whitefoot.OwnProofs.Strands

/-!
# A strand that waits on the host

A strand waits on the host only from the row that made its host call. This
module says so for every machine a realized run reaches (`hostCall_made`), and
gives the induction that carries a fact from that row to the machine
(`hostCall_induction`): the row's step makes it, a step of another strand and
the host's production keep it.
-/

namespace Kernel

namespace HostCalls

open Strands

variable {Ty : Type} [DecidableEq Ty] {C P : Type} [Code C P]

/-- What a host call that waits leaves of the strand `st` that made it from
its running frame `f` above `callers`: the frame stands where the call goes
on, and the strand waits for the outcome of call `k` [HOST-2, WAIT-2]. -/
def waiting (st : Strand P) (f : Frame P) (callers : List (Frame P)) (k : Nat) (dest : Place)
    (writes : List Place) (next : P) (produced : Option Held) : Strand P :=
  { st with steps := st.steps + 1, frames := { f with point := next } :: callers,
            mode := .host k dest writes next produced }

/-- The row that made a host call that waits: strand `st` runs it at machine
`m` in its frame `f` above `callers`. -/
structure Made (c : C) (env : Env) (m : Machine P) (s : StrandId) (st : Strand P) (f : Frame P)
    (callers : List (Frame P)) (store : Store) (evs : List RowEvent) (name : String) (args : List Owned)
    (dest : Place) (writes : List Place) (next : P) : Prop where
  running : RunningFrame c env m s st f
  live : st.completed = false
  frames : st.frames = f :: callers
  row : execRow st.reach (Code.rowAt c f.point f.act) m.store [] =
    .ok store evs (.host name args true dest writes next)

omit [DecidableEq Ty] [Code C P] in
theorem mem_setL {xs : List (Strand P)} {y x : Strand P} (h : x ∈ setL xs y) :
    x = y ∨ (x ∈ xs ∧ x.id ≠ y.id) := by
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp h
  by_cases e : z.id == y.id
  · exact .inl (by rw [ite_eq_left e])
  · exact .inr ⟨by rw [ite_eq_right e]; exact hz, by rw [ite_eq_right e]; simpa using e⟩

/-- A strand that waits on the host after a step of strand `s` waited before
it and is another strand, or made its call in that step. -/
theorem step_waits_at {c : C} {env : Env} {tc : TypeCells Ty} {pr : Nat → Nat → Query Ty → Bool}
    {prog : OwnProgram Ty} {nodeOf : NodeMap P Ty} {val : Machine P → Frame P → Valuation}
    {on : Machine P → Prop} {over : Machine P → StepSource → Machine P → Prop}
    (hreal : RealizesOn on over c env tc pr prog nodeOf val) {m m' : Machine P} {s : StrandId}
    (hrm : Reaches c env (Machine.start c) m) (hstep : stepBy c env m s = some m')
    (idle : ∀ y ∈ m.strands, y.atHost → y.pending = []) {x : Strand P} (hx : x ∈ m'.strands) (hh : x.atHost)
    (here : Reaches c env (Machine.start c) m → on m)
    (hsh : StrandsShape tc prog nodeOf m) :
    (x ∈ m.strands ∧ x.id ≠ s) ∨
      ∃ st f callers store evs name args dest writes next,
        Made c env m s st f callers store evs name args dest writes next ∧
          x = waiting st f callers (m.counts f.origin).hostCalls dest writes next none := by
  obtain ⟨m₂, e, hss⟩ := stepBy_next hstep
  have hm' : m' = commit m₂ e := by
    unfold stepBy at hstep
    simp only [hss] at hstep
    split at hstep
    · exact (Option.some.inj hstep).symm
    · cases hstep
  subst hm'
  have hx2 : x ∈ m₂.strands := hx
  obtain ⟨hend, ⟨st, hs, hcomp⟩, hexh⟩ := stepStrand_next_shape hss
  have hmem : st ∈ m.strands := List.mem_of_find?_eq_some hs
  have hid : st.id = s := (strandAt_some (xs := m.strands) hs).2
  have hshape := hsh.2.2 st hmem
  -- a step that leaves the strand in a mode that is not a host's
  have quiet : ∀ {y : Strand P} {ys : List (Strand P)}, m₂.strands = setL ys y → y.id = st.id → ¬ y.atHost →
      (∀ z ∈ ys, z.atHost → z ∈ m.strands) → x ∈ m.strands ∧ x.id ≠ s := by
    intro y ys eq idy off old
    rw [eq] at hx2
    rcases mem_setL hx2 with rfl | ⟨mem, ne⟩
    · exact absurd hh off
    · exact ⟨old x mem hh, by rw [← hid, ← idy]; exact ne⟩
  have same : ∀ z ∈ m.strands, z.atHost → z ∈ m.strands := fun _ h _ => h
  have running : ∀ {y : Strand P}, y.mode = .run → ¬ y.atHost := by
    rintro y h ⟨_, _, _, _, _, h'⟩
    rw [h] at h'
    cases h'
  cases hp : st.pending with
  | cons p rest =>
    have off : ¬ st.atHost := fun h => by
      rw [idle st hmem h] at hp
      cases hp
    rw [stepStrand_pending hend hs hcomp hexh hp] at hss
    cases p with
    | release q walk =>
      cases hr : release walk m st.id q with
      | error err => simp [pendingStep, hr] at hss
      | ok res =>
        obtain ⟨m₃, pend⟩ := res
        simp only [pendingStep, hr] at hss
        cases hss
        exact .inl (quiet (setStrand_strands _ _) rfl off (by rw [release_strands hr]; exact same))
    | endOfLife o recv =>
      cases hr : endOfLife m st.id o recv with
      | error err => simp [pendingStep, hr] at hss
      | ok res =>
        obtain ⟨m₃, pend⟩ := res
        simp only [pendingStep, hr] at hss
        cases hss
        exact .inl (quiet (setStrand_strands _ _) rfl off (by rw [endOfLife_strands hr]; exact same))
    | drop act =>
      simp only [pendingStep] at hss
      split at hss
      · cases hss
      · cases hss
        refine .inl (quiet (setStrand_strands _ _) rfl off ?_)
        simp only [Machine.dropActivation, Machine.dropActivations, Machine.emit_strands]
        exact same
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
        have hrun : RunningFrame c env m s st f := ⟨hrm, hend, hs, hp, hmode, callers, hfr⟩
        cases hex : execRow st.reach (Code.rowAt c f.point f.act) m.store [] with
        | stuck why => simp [hfr, hex] at hss
        | ok store evs ctl =>
          have ok : (ctl.realizable || ctl.concurrent) = true := by
            obtain ⟨fn, j, _, hrz⟩ := realizes_at hreal hrun
            rw [hex] at hrz
            obtain ⟨cx, st0, node, _, hacts, _⟩ := stepRealizes_ok hrz
            unfold stepActs at hacts
            simp only [Bool.and_eq_true] at hacts
            exact controlMatches_realizable hacts.2
          simp only [hfr, hex] at hss
          obtain ⟨M1, accs, eff, hM1s, hM1c, hss⟩ : ∃ (M1 : Machine P) (accs : List Access)
              (eff : List Effect), M1.strands = m.strands ∧ (∀ o, M1.counts o = m.counts o) ∧
              applyControl env M1 { st with frames := f :: callers, steps := st.steps + 1 } f callers
                ctl accs eff = .next m₂ e :=
            ⟨_, _, _, by simp only [Machine.noteClaims_strands, Machine.emit_strands],
              fun o => by rw [noteClaims_counts, StepWalk.counts_emit] <;> rfl, hss⟩
          have keep : ∀ z ∈ M1.strands, z.atHost → z ∈ m.strands := by
            rw [hM1s]
            exact same
          have here : ∀ {y : Strand P}, y.mode = st.mode → ¬ y.atHost := fun h => running (h.trans hmode)
          cases ctl with
          | goto n => exact .inl (quiet (goto_strands hss) rfl (here rfl) keep)
          | scopeExit es rs n =>
            obtain ⟨ps, h2⟩ := scopeExit_strands hss
            exact .inl (quiet h2 rfl (here rfl) keep)
          | call entry args dests resume => exact .inl (quiet (call_strands hss) rfl (here rfl) keep)
          | ret r =>
            rcases ret_strands hss with h2 | ⟨_, res, _, h2⟩ | ⟨_, _, _, h2⟩ | ⟨g, rest, _, h2⟩
            · rw [h2, hM1s] at hx2
              refine .inl ⟨hx2, fun e => ?_⟩
              have found := strand?_of_nodup (strandIds_nodup hrm) hx2
              rw [e, hs] at found
              rw [← Option.some.inj found] at hh
              exact running hmode hh
            · exact .inl (quiet h2 rfl (here rfl) keep)
            · exact .inl (quiet h2 rfl (here rfl) keep)
            · exact .inl (quiet h2 rfl (here rfl) keep)
          | create kind walk value dest n => exact .inl (quiet (ctlCreate_strands hss) rfl (here rfl) keep)
          | start entry args dest n walk =>
            obtain ⟨S, h2, _, _, _, hSm, _⟩ := start_strands hss
            refine .inl (quiet h2 rfl (here rfl) ?_)
            intro z hz hzh
            rcases List.mem_append.mp hz with hz | hz
            · exact keep z hz hzh
            · rw [List.mem_singleton.mp hz] at hzh
              exact absurd hzh (running hSm)
          | join n =>
            refine .inl (quiet (join_strands hss) rfl ?_ keep)
            rintro ⟨_, _, _, _, _, h⟩
            cases h
          | joinOne dest n =>
            obtain ⟨i, y, _, _, _, h2⟩ := joinOne_strands hss
            refine .inl (quiet h2 rfl ?_ keep)
            rintro ⟨_, _, _, _, _, h⟩
            cases h
          | share o dest n => exact .inl (quiet (ctlShare_strands hss) rfl (here rfl) keep)
          | close handle dest n =>
            obtain ⟨_, _, _, _, h2⟩ := ctlClose_strands hss
            exact .inl (quiet h2 rfl (here rfl) keep)
          | atomicBegin o hd n =>
            refine .inl (quiet (ctlAtomicBegin_strands hss).2 rfl ?_ keep)
            rintro ⟨_, _, _, _, _, h⟩
            cases h
          | atomicEnd n =>
            obtain ⟨ps, h2⟩ := ctlAtomicEnd_strands hss
            exact .inl (quiet h2 rfl (here rfl) keep)
          | input dest n => exact .inl (quiet (ctlInput_strands hss) rfl (here rfl) keep)
          | host name args waits dest writes n =>
            obtain ⟨mode, h2, hm⟩ := ctlHost_strands hss
            rcases hm with ⟨_, rfl⟩ | ⟨rfl, rfl⟩
            · exact .inl (quiet h2 rfl (here rfl) keep)
            · rw [h2] at hx2
              rcases mem_setL hx2 with eq | ⟨mem, ne⟩
              · refine .inr ⟨st, f, callers, store, evs, name, args, dest, writes, n,
                  ⟨hrun, hcomp, hfr, hex⟩, ?_⟩
                rw [eq, hM1c]
                rfl
              · exact .inl ⟨keep x mem hh, by rw [← hid]; exact ne⟩
          | endExecution name args status dest =>
            rw [ctlEnd_strands hss, hM1s] at hx2
            refine .inl ⟨hx2, fun e => ?_⟩
            have found := strand?_of_nodup (strandIds_nodup hrm) hx2
            rw [e, hs] at found
            rw [← Option.some.inj found] at hh
            exact running hmode hh
          | tail entry args rel => exact .inl (quiet (tail_strands hss) rfl (here rfl) keep)
          | _ => simp [Control.realizable, Control.concurrent] at ok
    · obtain ⟨st', h2, id', _, _, _, _, _, _, hmd, _⟩ := joining_strands hend hs hcomp hexh hp hmode hfr hss
      exact .inl (quiet h2 id' (running hmd) same)
    · obtain ⟨st', h2, id', _, _, _, _, _, hcase⟩ := atomic_strands hend hs hcomp hexh hp hmode hfr hss
      refine .inl (quiet h2 id' ?_ same)
      rcases hcase with ⟨_, _, _, hmd⟩ | ⟨_, hmd, _⟩
      · rintro ⟨_, _, _, _, _, h⟩
        rw [hmd] at h
        cases h
      · exact running hmd
    · have h2 := resume_strands hend hs hcomp hexh hp hmode hss
      refine .inl (quiet h2 ?_ (running ?_) same)
      · unfold Strand.goto
        split <;> rfl
      · unfold Strand.goto
        split <;> rfl

theorem step_waits {c : C} {env : Env} {tc : TypeCells Ty} {pr : Nat → Nat → Query Ty → Bool}
    {prog : OwnProgram Ty} {nodeOf : NodeMap P Ty} {val : Machine P → Frame P → Valuation}
    {on : Machine P → Prop} {over : Machine P → StepSource → Machine P → Prop}
    (hreal : RealizesOn on over c env tc pr prog nodeOf val) {m m' : Machine P} {s : StrandId}
    (hrm : Reaches c env (Machine.start c) m) (hstep : stepBy c env m s = some m')
    (idle : ∀ y ∈ m.strands, y.atHost → y.pending = []) {x : Strand P} (hx : x ∈ m'.strands) (hh : x.atHost)
    (here : Reaches c env (Machine.start c) m → on m := by realized_here)
    (past : ∀ u, StrictlyBefore c env m u → on u := by realized_past) :
    (x ∈ m.strands ∧ x.id ≠ s) ∨
      ∃ st f callers store evs name args dest writes next,
        Made c env m s st f callers store evs name args dest writes next ∧
          x = waiting st f callers (m.counts f.origin).hostCalls dest writes next none := by
  exact step_waits_at hreal hrm hstep idle hx hh here (reached_strands hreal hrm past)

/-- A fact of a machine and a strand that waits on the host there, by
induction over the run: the step of the row that made the call gives it, and
each later step keeps it, one of another strand, the host's production of the
strand's outcome, which the strand then holds, one for another strand, and
the host's termination. -/
theorem hostCall_induction {c : C} {env : Env} {tc : TypeCells Ty} {pr : Nat → Nat → Query Ty → Bool}
    {prog : OwnProgram Ty} {nodeOf : NodeMap P Ty} {val : Machine P → Frame P → Valuation}
    {on : Machine P → Prop} {over : Machine P → StepSource → Machine P → Prop}
    (hreal : RealizesOn on over c env tc pr prog nodeOf val) (Q : Machine P → Strand P → Prop)
    (call : ∀ {m m' : Machine P} {s : StrandId} {st : Strand P} {f : Frame P} {callers : List (Frame P)}
      {store : Store} {evs : List RowEvent} {name : String} {args : List Owned} {dest : Place}
      {writes : List Place} {next : P}, stepBy c env m s = some m' →
      Made c env m s st f callers store evs name args dest writes next →
      Q m' (waiting st f callers (m.counts f.origin).hostCalls dest writes next none))
    (other : ∀ {m m' : Machine P} {src : StepSource} {x : Strand P}, Reaches c env (Machine.start c) m →
      stepAt c env m src = some m' → m.strand? x.id = some x → m'.strand? x.id = some x → x.atHost →
      (∀ s, src = .strand s ∨ src = .host s → x.id ≠ s) → Q m x → Q m' x)
    (produce : ∀ {m m' : Machine P} {x : Strand P} {k : Nat} {dest : Place} {writes : List Place} {next : P},
      Reaches c env (Machine.start c) m → stepAt c env m (.host x.id) = some m' → m.strand? x.id = some x →
      x.mode = .host k dest writes next none → Q m x →
      Q m' { x with mode := .host k dest writes next (some (env.inputs.hostOutcome x.origin k)) })
    {m : Machine P} (reach : Reaches c env (Machine.start c) m) {x : Strand P} (hx : x ∈ m.strands)
    (hh : x.atHost) (past : ∀ u, StrictlyBefore c env m u → on u := by realized_past) :
    x.pending = [] ∧ Q m x := by
  suffices all : ∀ x ∈ m.strands, x.atHost → x.pending = [] ∧ Q m x from all x hx hh
  refine reaches_invariant_past (on := on) (fun m => ∀ x ∈ m.strands, x.atHost → x.pending = [] ∧ Q m x) ?_ ?_ reach past
  · intro x hx hh
    simp only [Machine.start, Machine.startAt, List.mem_singleton] at hx
    subst hx
    obtain ⟨_, _, _, _, _, h⟩ := hh
    cases h
  · intro m m' src hrm here past inv step x hx hh
    have reach' := hrm.tail step
    have found' := strand?_of_nodup (strandIds_nodup reach') hx
    cases src with
    | strand s =>
      rcases step_waits hreal hrm step (fun y hy hh => (inv y hy hh).1) hx hh with ⟨mem, ne⟩ |
          ⟨st, f, callers, store, evs, name, args, dest, writes, next, made, rfl⟩
      · obtain ⟨idle, q⟩ := inv x mem hh
        refine ⟨idle, other hrm step (strand?_of_nodup (strandIds_nodup hrm) mem) found' hh ?_ q⟩
        rintro t (h | h)
        · cases h
          exact ne
        · cases h
      · exact ⟨made.running.2.2.2.1, call step made⟩
    | host s =>
      obtain ⟨st, k, dest, writes, next, n, _, hs, _, hm, hn, hm'⟩ := stepAt_host step
      have hmem : st ∈ m.strands := List.mem_of_find?_eq_some hs
      have hid : st.id = s := (strandAt_some (xs := m.strands) hs).2
      have eq : m'.strands = setL m.strands
          { st with mode := .host k dest writes next (some (env.inputs.hostOutcome st.origin k)) } := by
        rw [hm']
        show (n.setStrand _).strands = _
        rw [setStrand_strands, produce_strands hn]
      rw [eq] at hx
      rcases mem_setL hx with rfl | ⟨mem, ne⟩
      · obtain ⟨idle, q⟩ := inv st hmem ⟨_, _, _, _, _, hm⟩
        subst hid
        exact ⟨idle, produce hrm step hs hm q⟩
      · obtain ⟨idle, q⟩ := inv x mem hh
        refine ⟨idle, other hrm step (strand?_of_nodup (strandIds_nodup hrm) mem) found' hh ?_ q⟩
        rintro t (h | h)
        · cases h
        · cases h
          rw [← hid]
          exact ne
    | terminate =>
      obtain ⟨_, _, _, hs, _⟩ := stepAt_terminate step
      rw [hs] at hx
      obtain ⟨idle, q⟩ := inv x hx hh
      refine ⟨idle, other hrm step (strand?_of_nodup (strandIds_nodup hrm) hx) found' hh ?_ q⟩
      rintro t (h | h) <;> cases h

/-- Every strand that waits on the host at a machine of a realized run made
its call at an earlier machine of the run, and is what the call left of it but
for the outcome, once the host has produced it. -/
theorem hostCall_made {c : C} {env : Env} {tc : TypeCells Ty} {pr : Nat → Nat → Query Ty → Bool}
    {prog : OwnProgram Ty} {nodeOf : NodeMap P Ty} {val : Machine P → Frame P → Valuation}
    {on : Machine P → Prop} {over : Machine P → StepSource → Machine P → Prop}
    (hreal : RealizesOn on over c env tc pr prog nodeOf val) {m : Machine P}
    (reach : Reaches c env (Machine.start c) m) {x : Strand P} (hx : x ∈ m.strands) (hh : x.atHost)
    (past : ∀ u, StrictlyBefore c env m u → on u := by realized_past) :
    ∃ m₀ m₁ s st f callers store evs name args dest writes next produced,
      Made c env m₀ s st f callers store evs name args dest writes next ∧
        stepBy c env m₀ s = some m₁ ∧ Reaches c env m₁ m ∧
        x = waiting st f callers (m₀.counts f.origin).hostCalls dest writes next produced ∧
        (produced = none ∨
          produced = some (env.inputs.hostOutcome x.origin (m₀.counts f.origin).hostCalls)) := by
  refine (hostCall_induction hreal (fun m x => ∃ m₀ m₁ s st f callers store evs name args dest writes next produced,
      Made c env m₀ s st f callers store evs name args dest writes next ∧
        stepBy c env m₀ s = some m₁ ∧ Reaches c env m₁ m ∧
        x = waiting st f callers (m₀.counts f.origin).hostCalls dest writes next produced ∧
        (produced = none ∨
          produced = some (env.inputs.hostOutcome x.origin (m₀.counts f.origin).hostCalls)))
    ?_ ?_ ?_ reach hx hh).2
  · intro m m' s st f callers store evs name args dest writes next step made
    exact ⟨m, m', s, st, f, callers, store, evs, name, args, dest, writes, next, none, made, step,
      .refl m', rfl, .inl rfl⟩
  · intro m m' src x _ step _ _ _ _ ⟨m₀, m₁, s, st, f, callers, store, evs, name, args, dest, writes, next,
      produced, made, first, path, eq, out⟩
    exact ⟨m₀, m₁, s, st, f, callers, store, evs, name, args, dest, writes, next, produced, made, first,
      path.tail step, eq, out⟩
  · intro m m' x k dest writes next _ step _ hm ⟨m₀, m₁, s, st, f, callers, store, evs, name, args, dest',
      writes', next', produced, made, first, path, eq, out⟩
    subst eq
    have same : (Mode.host (m₀.counts f.origin).hostCalls dest' writes' next' produced : Mode P) =
        .host k dest writes next none := hm
    cases same
    exact ⟨m₀, m₁, s, st, f, callers, store, evs, name, args, _, _, _, _, made, first,
      path.tail step, rfl, .inr rfl⟩

/-- A strand that waits on the host owes no step. -/
theorem idle {c : C} {env : Env} {tc : TypeCells Ty} {pr : Nat → Nat → Query Ty → Bool}
    {prog : OwnProgram Ty} {nodeOf : NodeMap P Ty} {val : Machine P → Frame P → Valuation}
    {on : Machine P → Prop} {over : Machine P → StepSource → Machine P → Prop}
    (hreal : RealizesOn on over c env tc pr prog nodeOf val) {m : Machine P}
    (reach : Reaches c env (Machine.start c) m) {x : Strand P} (hx : x ∈ m.strands) (hh : x.atHost)
    (past : ∀ u, StrictlyBefore c env m u → on u := by realized_past) :
    x.pending = [] :=
  (hostCall_induction hreal (fun _ _ => True) (fun _ _ => trivial) (fun _ _ _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ => trivial) reach hx hh).1

omit [DecidableEq Ty] in
/-- The step in which a strand takes the outcome of its host call: it writes
the outcome where the call says and runs rows from there on [HOST-2]. -/
theorem resume_step {c : C} {env : Env} {m m₂ : Machine P} {s : StrandId} {st : Strand P} {e : List Effect}
    {k : Nat} {dest : Place} {writes : List Place} {next : P} {produced : Option Held} (hend : m.ended = none)
    (hs : m.strand? s = some st) (hc : st.completed = false) (hx : m.exhausted env = false)
    (hp : st.pending = []) (hm : st.mode = .host k dest writes next produced)
    (h : stepStrand c env m s = .next m₂ e) :
    ∃ v m₁, produced = some v ∧
      lifecycleWrite (m.emit s [.hostResume k]) s st.writes (st.reached dest) v = .ok m₁ ∧
      m₂ = m₁.setStrand (Strand.goto { { st with steps := st.steps + 1 } with mode := .run } next) := by
  cases st
  dsimp only at hc hp hm
  subst hc hp hm
  simp only [stepStrand, hend, hs, hx, Bool.false_eq_true, ↓reduceIte] at h
  split at h
  · cases h
  · split at h
    · rename_i hw
      cases h
      exact ⟨_, _, rfl, hw, rfl⟩
    · cases h

omit [DecidableEq Ty] [Code C P] in
/-- The host's production of an outcome writes what the host gives through
the call's arguments, and marks the events as the host's [HOST-2]. -/
theorem produce_step {m n : Machine P} {s : StrandId} {holding : List ObjId} {k : Nat} {v : Held}
    {ws : List (Place × Held)} (h : produce m s holding k v ws = .ok n) :
    ∃ u, writePairs (m.emit s [.hostProduce k v (ws.map Prod.snd)]) s holding ws = .ok u ∧
      n = u.markHost m.trace.size := by
  unfold produce at h
  cases hw : writePairs (m.emit s [.hostProduce k v (ws.map Prod.snd)]) s holding ws with
  | error _ => simp [hw, Except.map] at h
  | ok u =>
    simp only [hw, Except.map, Except.ok.injEq] at h
    exact ⟨u, rfl, h.symm⟩

omit [DecidableEq Ty] [Code C P] in
/-- Marking events as the host's keeps all else of them. -/
theorem mark_map {α : Type} (f : Event → α) (off : ∀ e : Event, f { e with byHost := true } = f e)
    (m : Machine P) (n : Nat) : (m.markHost n).trace.toList.map f = m.trace.toList.map f := by
  unfold Machine.markHost
  simp only [Array.toList_append, Array.toList_map, Array.toList_extract, List.extract_eq_take_drop,
    List.drop_zero, Nat.sub_zero, List.map_append, List.map_map]
  have whole : List.take (m.trace.size - n) (List.drop n m.trace.toList) = List.drop n m.trace.toList := by
    apply List.take_of_length_le
    rw [List.length_drop, Array.length_toList]
    exact Nat.le_refl _
  rw [whole]
  have same : (f ∘ fun e : Event => { e with byHost := true }) = f := funext off
  rw [same, ← List.map_append, List.take_append_drop]

omit [DecidableEq Ty] [Code C P] in
theorem mark_kinds (m : Machine P) (n : Nat) :
    (m.markHost n).trace.toList.map Event.kind = m.trace.toList.map Event.kind :=
  mark_map Event.kind (fun _ => rfl) m n

omit [DecidableEq Ty] [Code C P] in
theorem mark_strand (m : Machine P) (n : Nat) :
    (m.markHost n).trace.toList.map Event.strand = m.trace.toList.map Event.strand :=
  mark_map Event.strand (fun _ => rfl) m n

omit [DecidableEq Ty] [Code C P] in
/-- The last binding of a root is read from the kinds of the events alone. -/
theorem lastBind_kinds {t t' : History} (h : t'.toList.map Event.kind = t.toList.map Event.kind) (r : Root) :
    lastBind t' r = lastBind t r := by
  have size : t'.size = t.size := by
    have := congrArg List.length h
    rwa [List.length_map, List.length_map, Array.length_toList, Array.length_toList] at this
  have kinds : ∀ i : Nat, (t'[i]?).map Event.kind = (t[i]?).map Event.kind := by
    intro i
    have := congrArg (fun l : List EvKind => l[i]?) h
    simpa only [List.getElem?_map, Array.getElem?_toList] using this
  unfold lastBind
  rw [size]
  congr 1
  funext acc i
  have k := kinds i
  cases h1 : t'[i]? with
  | none =>
    cases h2 : t[i]? with
    | none => rfl
    | some b =>
      rw [h1, h2] at k
      cases k
  | some a =>
    cases h2 : t[i]? with
    | none =>
      rw [h1, h2] at k
      cases k
    | some b =>
      rw [h1, h2] at k
      have k : a.kind = b.kind := Option.some.inj k
      dsimp only
      rw [k]

omit [DecidableEq Ty] in
/-- The host's production of an outcome changes the strand that waits for it
in its mode alone. -/
theorem produced_strands {c : C} {env : Env} {m m' : Machine P} {s : StrandId}
    (step : stepAt c env m (.host s) = some m') :
    ∃ st k dest writes next, m.ended = none ∧ m.strand? s = some st ∧ st ∈ m.strands ∧ st.id = s ∧
      st.completed = false ∧ st.mode = .host k dest writes next none ∧
      m'.strands = setL m.strands
        { st with mode := .host k dest writes next (some (env.inputs.hostOutcome st.origin k)) } := by
  obtain ⟨st, k, dest, writes, next, n, live, hs, hc, hm, hn, rfl⟩ := stepAt_host step
  refine ⟨st, k, dest, writes, next, live, hs, List.mem_of_find?_eq_some hs,
    (strandAt_some (xs := m.strands) hs).2, hc, hm, ?_⟩
  show (n.setStrand _).strands = _
  rw [setStrand_strands, produce_strands hn]

/-! ## What a host call passes, writes and is given -/

omit [DecidableEq Ty] in
theorem option_any {α : Type} {o : Option α} {p : α → Bool} (h : o.any p = true) : ∃ a, o = some a ∧ p a = true := by
  cases o with
  | none => cases h
  | some a => exact ⟨a, rfl, h⟩

omit [DecidableEq Ty] in
theorem ownedFits_owned {tc : TypeCells Ty} {t : Ty} {v : Held} (h : ownedFits tc t v = true) :
    ∃ w, v = .owned w ∧ fitsTy tc t w = true := by
  cases v with
  | owned w => exact ⟨w, rfl, h⟩
  | ref => cases h
  | range => cases h

/-- The value a reference argument is passed as selects what one of the
argument's locations does [REF-1]. -/
theorem argsMatch_ref {c : Ctx Ty} {val : Valuation} {store : Store} {act : ActId} {sa : AState Ty} :
    ∀ {tys : List Ty} {as : List (Arg Ty)} {vs : List Held}, argsMatch c val store act sa tys as vs = true →
      ∀ {i : Nat} {v : Held} {ts : List Place}, vs[i]? = some v → v.targets = some ts →
        ∃ p, as[i]? = some (.ref p) ∧ ∃ l ∈ resolve sa p, argLocHolds c.tc val store act l ts v.base = true := by
  intro tys
  induction tys with
  | nil =>
    intro as vs hm i v ts hv ht
    cases as <;> cases vs <;> simp [argsMatch] at hm
    simp at hv
  | cons t tys ih =>
    intro as vs hm i v ts hv ht
    cases as with
    | nil => cases vs <;> simp [argsMatch] at hm
    | cons a as =>
      cases vs with
      | nil => cases a <;> simp [argsMatch] at hm
      | cons w vs =>
        cases i with
        | succ i =>
          have rest : argsMatch c val store act sa tys as vs = true := by
            cases a with
            | own _ => cases w <;> simp only [argsMatch, Bool.and_eq_true] at hm <;> exact hm.2
            | ref _ =>
              simp only [argsMatch, Bool.and_eq_true] at hm
              exact hm.2
          exact ih rest (i := i) hv ht
        | zero =>
          have eq : w = v := Option.some.inj hv
          subst eq
          cases a with
          | own _ =>
            cases w with
            | owned _ => cases ht
            | ref _ => simp [argsMatch] at hm
            | range _ _ => simp [argsMatch] at hm
          | ref p =>
            simp only [argsMatch, ht, Bool.and_eq_true] at hm
            obtain ⟨l, hl, holds⟩ := List.any_eq_true.mp hm.1.1.1.1.2
            exact ⟨p, rfl, l, hl, holds⟩

omit [DecidableEq Ty] [Code C P] in
theorem apart_of : ∀ {qs : List Place}, placesApart qs = true → qs.Pairwise fun q r => q.overlaps r = false
  | [], _ => .nil
  | q :: rest, h => by
    obtain ⟨first, later⟩ := Bool.and_eq_true_iff.mp h
    exact .cons (fun r hr => by simpa using List.all_eq_true.mp first r hr) (apart_of later)

/-- What the relation says of a host call that ends a node with a call or an
update of a host function: the values it passes are an update's target's
value, for a value parameter, and those of the written arguments, in order,
and it names the places the host function's row lets the host write
[HOST-2, OP-12]. -/
structure Passes (c : Ctx Ty) (prog : OwnProgram Ty) (val : Valuation) (store : Store) (act : ActId)
    (st0 : AState Ty) (evs : List (Ev Ty)) (rows : List RowEvent) (dest : Place) (writes : List Place)
    (e : Ev Ty) (f : Nat) (cb : Body Ty) (eargs : List (Arg Ty)) (lead : List Owned) (vs : List Held) : Prop where
  matched : argsMatch c val store act (stateBeforeLast c st0 evs) ((cb.params.map (·.2.1)).drop lead.length)
    eargs vs = true
  written : writes = (hostWriteTargets c.tc cb (lead.map Held.owned ++ vs)).map (·.1)
  holds : ∀ y ∈ hostWriteTargets c.tc cb (lead.map Held.owned ++ vs), ∃ t v,
    y.2 = some t ∧ store.get? y.1 = some (.owned v) ∧ fitsTy c.tc t v = true
  apart : writes.Pairwise fun q r => q.overlaps r = false
  typed : hostWritesTyped c.tc cb store (lead.map Held.owned ++ vs) = true
  kind : ((∃ ws d, e = .call f eargs ws d false) ∧ lead = []) ∨
    ∃ p ws v t, e = .update p f eargs ws ∧ lead = [v] ∧ (cb.params.map (·.2.1))[0]? = some t ∧
      fitsTy c.tc t v = true ∧ updateMatches c val store act st0 (stateBeforeLast c st0 evs) evs rows p [dest] v =
        true ∧ variantsProved (fun q => q.holds c.tc val store act) p = true ∧
      ∃ x u, cb.params[0]? = some (x, u, .own)

/-- The event a host call ends its node with, the host function it calls and
the values it passes (`Passes`). -/
theorem host_passes {c : Ctx Ty} {fn : Nat} {prog : OwnProgram Ty} {nodeOf : NodeMap P Ty}
    {val : Valuation} {st0 : AState Ty} {evs : List (Ev Ty)} {rows : List RowEvent} {store : Store}
    {act : ActId} {name : String} {args : List Owned} {waits : Bool} {dest : Place} {writes : List Place}
    {n : P} (matched : controlMatches c fn prog nodeOf val st0 evs store act
      (.host name args waits dest writes n) = true)
    (passed : callArgsMatch c prog val store act st0 evs rows (.host name args waits dest writes n) = true) :
    ∃ e f ws cb eargs lead vs, evs.getLast? = some e ∧ e.callee = some (f, ws) ∧ prog[f]? = some cb ∧
      cb.host = some ⟨name, waits⟩ ∧ hostPassed c val store act e args = some (lead.map Held.owned ++ vs) ∧
      Passes c prog val store act st0 evs rows dest writes e f cb eargs lead vs := by
  have written : ∀ {f cb hs}, prog[f]? = some cb → hostWritesMatch c.tc prog store f hs writes = true →
      writes = (hostWriteTargets c.tc cb hs).map (·.1) ∧ (∀ y ∈ hostWriteTargets c.tc cb hs, ∃ t v,
        y.2 = some t ∧ store.get? y.1 = some (.owned v) ∧ fitsTy c.tc t v = true) ∧
        (writes.Pairwise fun q r => q.overlaps r = false) ∧ hostWritesTyped c.tc cb store hs = true := fun hb h => by
    simp only [hostWritesMatch, hb, Bool.and_eq_true, beq_iff_eq] at h
    refine ⟨h.1.1.1, fun y hy => ?_, apart_of h.1.2, h.2⟩
    obtain ⟨t, ty, some'⟩ := option_any (List.all_eq_true.mp h.1.1.2 y hy)
    obtain ⟨w, held, fits⟩ := option_any some'
    obtain ⟨v, rfl, fit⟩ := ownedFits_owned fits
    exact ⟨t, v, ty, held, fit⟩
  obtain ⟨_, last⟩ := controlMatches_host matched
  have callee : ∀ {f}, hostCallee prog f name waits = true →
      ∃ cb, prog[f]? = some cb ∧ cb.host = some ⟨name, waits⟩ := fun h => by
    obtain ⟨cb, hb, e⟩ := option_any h
    exact ⟨cb, hb, beq_iff_eq.mp e⟩
  rcases last with ⟨f, eargs, ws, x, hl, hc, _⟩ | ⟨p, f, eargs, ws, hl, hc, _⟩
  · obtain ⟨cb, hb, host⟩ := callee hc
    have tys : paramTys prog f = cb.params.map (·.2.1) := by simp [paramTys, hb]
    simp only [callArgsMatch, hl] at passed
    obtain ⟨hs, given, both⟩ := option_any passed
    obtain ⟨formed, places⟩ := Bool.and_eq_true_iff.mp both
    obtain ⟨places, fits, apart, typed⟩ := written hb places
    rw [tys] at formed
    exact ⟨_, f, ws, cb, eargs, [], hs, hl, rfl, hb, host, given,
      ⟨formed, places, fits, apart, typed, .inl ⟨⟨_, _, rfl⟩, rfl⟩⟩⟩
  · obtain ⟨cb, hb, host⟩ := callee hc
    have tys : paramTys prog f = cb.params.map (·.2.1) := by simp [paramTys, hb]
    simp only [callArgsMatch, hl, tys, Bool.and_eq_true] at passed
    obtain ⟨inner, tags, own⟩ := passed
    obtain ⟨cb', hb', own⟩ := option_any own
    obtain rfl := Option.some.inj (hb.symm.trans hb')
    obtain ⟨⟨x, u, m⟩, first, own⟩ := option_any own
    have own : m = .own := beq_iff_eq.mp own
    subst own
    cases params : cb.params.map (·.2.1) with
    | nil => simp [params] at inner
    | cons t ts =>
      cases args with
      | nil => simp [params] at inner
      | cons v rest =>
        simp only [params, Bool.and_eq_true] at inner
        obtain ⟨hs, given, both⟩ := option_any inner.2
        obtain ⟨formed, places⟩ := Bool.and_eq_true_iff.mp both
        obtain ⟨places, fits, apart, typed⟩ := written hb places
        exact ⟨_, f, ws, cb, eargs, [v], hs, hl, rfl, hb, host,
          by simp only [hostPassed, given, Option.map_some, List.map_cons, List.map_nil, List.cons_append,
            List.nil_append],
          ⟨by rw [params]; exact formed, places, fits, apart, typed,
            .inr ⟨p, ws, v, t, rfl, rfl, by rw [params]; rfl, inner.1.1, inner.1.2, tags, x, u, first⟩⟩⟩

/-- The event a host call ends its node with: a call or an update of a host
function `cb` of its name that waits or not as it does, the values `hs` it
passes, each owned or one its own argument forms, and the places it lets the host
write, those `cb`'s row selects of them, each holding a value of its type
[HOST-2]. -/
theorem host_event {c : Ctx Ty} {fn : Nat} {prog : OwnProgram Ty} {nodeOf : NodeMap P Ty}
    {val : Valuation} {st0 : AState Ty} {evs : List (Ev Ty)} {rows : List RowEvent} {store : Store}
    {act : ActId} {name : String} {args : List Owned} {waits : Bool} {dest : Place} {writes : List Place}
    {n : P} (matched : controlMatches c fn prog nodeOf val st0 evs store act
      (.host name args waits dest writes n) = true)
    (passed : callArgsMatch c prog val store act st0 evs rows (.host name args waits dest writes n) = true) :
    ∃ e x cb hs, evs.getLast? = some e ∧ e.callee = some x ∧ prog[x.1]? = some cb ∧
      cb.host = some ⟨name, waits⟩ ∧ hostPassed c val store act e args = some hs ∧
      writes = (hostWriteTargets c.tc cb hs).map (·.1) ∧
      (∀ y ∈ hostWriteTargets c.tc cb hs, ∃ t v,
        y.2 = some t ∧ store.get? y.1 = some (.owned v) ∧ fitsTy c.tc t v = true) ∧
      ∀ v ∈ hs, (∃ w, v = .owned w) ∨ ∃ tys eargs vs, v ∈ vs ∧
        argsMatch c val store act (stateBeforeLast c st0 evs) tys eargs vs = true ∧
        ((∃ f ws d, e = .call f eargs ws d false) ∨ ∃ p f ws, e = .update p f eargs ws) := by
  obtain ⟨e, f, ws, cb, eargs, lead, vs, hl, called, hb, host, given, all⟩ := host_passes matched passed
  refine ⟨e, (f, ws), cb, _, hl, called, hb, host, given, all.written, all.holds, fun v hv => ?_⟩
  rcases List.mem_append.mp hv with own | arg
  · obtain ⟨w, _, rfl⟩ := List.mem_map.mp own
    exact .inl ⟨w, rfl⟩
  · refine .inr ⟨_, eargs, vs, arg, all.matched, ?_⟩
    rcases all.kind with ⟨⟨ws, d, eq⟩, _⟩ | ⟨p, ws, _, _, eq, _⟩
    · exact .inl ⟨f, ws, d, eq⟩
    · exact .inr ⟨p, f, ws, eq⟩

/-- What the environment gives the control a row ends with holds no reference
[HOST-3, EXEC-7, REF-3]. -/
def supplied (env : Env) (m : Machine P) (o : StrandId) : Control P → Prop
  | .input _ _ => (env.inputs.inputValue o (m.counts o).inputs).targets = none
  | .host _ _ _ _ writes _ => env.inputs.hostValues o (m.counts o).hostCalls writes = true
  | _ => True

omit [DecidableEq Ty] [Code C P] in
/-- What the host supplies for a call goes in as values, wherever the strand
that runs the call reaches its places. -/
theorem host_pairs {env : Env} {o : StrandId} {k : Nat} {writes : List Place} {at' : Place → Place}
    (h : env.inputs.hostValues o k writes = true) :
    (env.inputs.hostOutcome o k).targets = none ∧
      ∀ q ∈ (writes.map at').zip (env.inputs.hostWrites o k), q.2.targets = none := by
  unfold Inputs.hostValues at h
  simp only [Bool.and_eq_true, List.all_eq_true, Option.isNone_iff_eq_none] at h
  refine ⟨h.1, fun q hq => ?_⟩
  rw [List.zip_map_left] at hq
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hq
  exact h.2 y hy

omit [DecidableEq Ty] [Code C P] in
/-- What the environment gives is read from the counts of the machine. -/
theorem supplied_counts {env : Env} {m m' : Machine P} (h : m'.counts = m.counts) {o : StrandId}
    {ctl : Control P} (k : supplied env m o ctl) : supplied env m' o ctl := by
  cases ctl
  case input =>
    show (env.inputs.inputValue o (m'.counts o).inputs).targets = none
    rw [h]
    exact k
  case host =>
    show env.inputs.hostValues o (m'.counts o).hostCalls _ = true
    rw [h]
    exact k
  all_goals exact trivial

/-- Every value the environment gives a step of a realized run is of its
declared type (`HostValuesFit`). -/
theorem values_fit {c : C} {env : Env} {tc : TypeCells Ty} {pr : Nat → Nat → Query Ty → Bool}
    {prog : OwnProgram Ty} {nodeOf : NodeMap P Ty} {val : Machine P → Frame P → Valuation}
    {on : Machine P → Prop} {over : Machine P → StepSource → Machine P → Prop}
    (hreal : RealizesOn on over c env tc pr prog nodeOf val) {m : Machine P} {s : StrandId} {st : Strand P}
    {f : Frame P} {store : Store} {evs : List RowEvent} {ctl : Control P} (run : RunningFrame c env m s st f)
    (live : st.completed = false)
    (row : execRow st.reach (Code.rowAt c f.point f.act) m.store [] = .ok store evs ctl) {fn j : Nat} {b : Body Ty}
    {node : Node Ty} (point : nodeOf f.point = some (fn, j)) (body : prog[fn]? = some b)
    (atNode : b.nodes[j]? = some node)
    (here : Reaches c env (Machine.start c) m → on m := by realized_here) :
    controlValuesFit env { tc, pr := pr fn, body := b, node := j, counted := countedAt b j } (val m f) prog node store
      m f ctl = true :=
  hreal.2.2.2.2.2.2.2.2.2.2.2.2.1.2 m (here run.1) s st f store evs ctl fn j b node run live row point body atNode

/-- Every value the environment gives a step of a realized run holds no
reference (`HostValuesFit`). -/
theorem supplied_at {c : C} {env : Env} {tc : TypeCells Ty} {pr : Nat → Nat → Query Ty → Bool}
    {prog : OwnProgram Ty} {nodeOf : NodeMap P Ty} {val : Machine P → Frame P → Valuation}
    {on : Machine P → Prop} {over : Machine P → StepSource → Machine P → Prop}
    (hreal : RealizesOn on over c env tc pr prog nodeOf val) {m : Machine P} {s : StrandId} {st : Strand P}
    {f : Frame P} {store : Store} {evs : List RowEvent} {ctl : Control P} (run : RunningFrame c env m s st f)
    (live : st.completed = false)
    (row : execRow st.reach (Code.rowAt c f.point f.act) m.store [] = .ok store evs ctl)
    (here : Reaches c env (Machine.start c) m → on m := by realized_here) :
    supplied env m f.origin ctl := by
  obtain ⟨fn, j, point, hz⟩ := realizes_at hreal run
  rw [row] at hz
  obtain ⟨cx, st0, node, hat, hacts, hleaves⟩ := stepRealizes_ok hz
  obtain ⟨b, hb, _, hnd, rfl⟩ := nodeAt?_some hat
  unfold stepActs at hacts
  simp only [Bool.and_eq_true] at hacts
  have matched := hacts.2
  have passed := (stepLeaves_parts hleaves).callArgsMatch
  have fit := values_fit hreal run live row point hb hnd
  cases ctl with
  | input dest n =>
    obtain ⟨x, t, hl, _⟩ := controlMatches_input matched
    simp only [controlValuesFit, hl] at fit
    obtain ⟨w, eq, _⟩ := ownedFits_owned fit
    show (env.inputs.inputValue f.origin (m.counts f.origin).inputs).targets = none
    rw [eq]
    rfl
  | host name args waits dest writes n =>
    obtain ⟨e, x, cb, hs, hl, called, body, _, given, places, _⟩ := host_event matched passed
    simp only [controlValuesFit, hl, called, Option.bind_some, body, given, Bool.and_eq_true] at fit
    obtain ⟨outcome, values⟩ := fit
    obtain ⟨t, _, fits⟩ := option_any outcome
    obtain ⟨w, eq, _⟩ := ownedFits_owned fits
    show env.inputs.hostValues f.origin (m.counts f.origin).hostCalls writes = true
    unfold Inputs.hostValues
    simp only [Bool.and_eq_true]
    refine ⟨by rw [eq]; rfl, ?_⟩
    rw [places, List.zip_map_left, List.all_eq_true]
    intro z hz
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
    obtain ⟨t, _, fits⟩ := option_any (List.all_eq_true.mp values y hy)
    obtain ⟨w, eq, _⟩ := ownedFits_owned fits
    show y.2.targets.isNone = true
    rw [eq]
    rfl
  | _ => exact trivial

/-- Each place a row's call to the host lets the host write holds a value in
the store the row leaves [HOST-2]. -/
theorem written_value {c : C} {env : Env} {tc : TypeCells Ty} {pr : Nat → Nat → Query Ty → Bool}
    {prog : OwnProgram Ty} {nodeOf : NodeMap P Ty} {val : Machine P → Frame P → Valuation}
    {on : Machine P → Prop} {over : Machine P → StepSource → Machine P → Prop}
    (hreal : RealizesOn on over c env tc pr prog nodeOf val) {m : Machine P} {s : StrandId} {st : Strand P}
    {f : Frame P} {store : Store} {evs : List RowEvent} {name : String} {args : List Owned} {waits : Bool}
    {dest : Place} {writes : List Place} {n : P} (run : RunningFrame c env m s st f)
    (row : execRow st.reach (Code.rowAt c f.point f.act) m.store [] =
      .ok store evs (.host name args waits dest writes n)) (q : Place) (hq : q ∈ writes)
    (here : Reaches c env (Machine.start c) m → on m := by realized_here) :
    ∃ v, store.get? q = some (.owned v) := by
  obtain ⟨fn, j, _, hz⟩ := realizes_at hreal run
  rw [row] at hz
  obtain ⟨cx, st0, node, _, hacts, hleaves⟩ := stepRealizes_ok hz
  unfold stepActs at hacts
  simp only [Bool.and_eq_true] at hacts
  obtain ⟨_, _, _, _, _, _, _, _, _, places, fits, _⟩ :=
    host_event hacts.2 (stepLeaves_parts hleaves).callArgsMatch
  rw [places] at hq
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hq
  obtain ⟨_, v, _, held, _⟩ := fits y hy
  exact ⟨v, held⟩

/-- The outcome and the values the host writes for a strand that waits on it
hold no reference. -/
theorem supplied_waiting {c : C} {env : Env} {tc : TypeCells Ty} {pr : Nat → Nat → Query Ty → Bool}
    {prog : OwnProgram Ty} {nodeOf : NodeMap P Ty} {val : Machine P → Frame P → Valuation}
    {on : Machine P → Prop} {over : Machine P → StepSource → Machine P → Prop}
    (hreal : RealizesOn on over c env tc pr prog nodeOf val) {m : Machine P}
    (reach : Reaches c env (Machine.start c) m) {x : Strand P} (hx : x ∈ m.strands) {k : Nat} {dest : Place}
    {writes : List Place} {next : P} {produced : Option Held} (mode : x.mode = .host k dest writes next produced)
    (past : ∀ u, StrictlyBefore c env m u → on u := by realized_past) :
    env.inputs.hostValues x.origin k writes = true ∧
      (produced = none ∨ produced = some (env.inputs.hostOutcome x.origin k)) := by
  obtain ⟨m₀, m₁, s, st, f, callers, store, evs, name, args, d, ws, n, out, made, first, path, rfl, given⟩ :=
    hostCall_made hreal reach hx ⟨_, _, _, _, _, mode⟩
  have same : (Mode.host (m₀.counts f.origin).hostCalls d ws n out : Mode P) = .host k dest writes next produced :=
    mode
  cases same
  exact ⟨supplied_at hreal made.running made.live made.row
    (fun start => past m₀ ⟨start, m₁, .strand s, first, path⟩), given⟩

end HostCalls

end Kernel
