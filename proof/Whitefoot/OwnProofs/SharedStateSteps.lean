module

public import Whitefoot.OwnProofs.OtherRoots
public import Whitefoot.ConcurrencyProof.ReplaySteps
public import Whitefoot.ConcurrencyProof.OwnStep
public import Whitefoot.OwnProofs.RecordlessRows

/-!
# What a step leaves of the state of an object no strand holds (#2011)

A strand writes the state of an object only while it holds the object, or in
the step that makes it. So a step at a machine where no strand holds an object
leaves its state as it was, except when released or delivered to a close, after which the state holds no value (`run_state`). The host writes
only what the strand that waits for it names, which is no such state
(`run_production`).
-/

@[expose] public section


namespace Kernel
namespace UnheldStates

open ExitFacts Strands ControlSame StrandLocal OpenStates OtherRoots
open StoreSame (Spares)

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : SeqRun C P Ty} {m m₂ m' : Machine P} {s : StrandId}
  {e : List Effect} {o : ObjId}

/-- The state of an object after a step: what it was, or nothing where the
object's life had ended. -/
def Left (o : ObjId) (m m' : Machine P) : Prop :=
  RootKept.Same (.state o) m.store m'.store ∨
    m'.store.root? (.state o) = none ∧ (∃ ob, m.obj? o = some ob ∧ ob.live = false) ∨
    m'.store.root? (.state o) = none ∧ ∃ ob, m'.obj? o = some ob ∧ ob.live = false

omit [Code C P] [DecidableEq Ty] in
/-- A release of a whole root leaves nothing there. -/
theorem release_gone {walk : Owned → List ObjId} {u : Machine P} {pend : List Pending} {sid : StrandId} {r : Root}
    (h : release walk m sid ⟨r, []⟩ = .ok (u, pend)) : u.store.root? r = none := by
  unfold release at h
  split at h
  · rename_i v t _ hp
    have gone : t.root? r = none := by
      have eq : m.store.setRoot r none = t := Option.some.inj hp
      rw [← eq]
      exact Store.root?_setRoot_self _ _ _
    repeat' split at h
    all_goals first
      | (rw [RootsExist.handles h]; simp only [Machine.emit_store]; exact gone)
      | (cases h; rw [Machine.emit_store]; exact gone)
  · cases h

/-- A step of a strand, at a machine where no strand holds `o`, an object it
has. -/
theorem run_state (reach : R.Reached m) (hss : stepStrand R.code R.env m s = .next m₂ e)
    (unheld : ∀ y ∈ m.strands, o ∉ y.holding) (here : m.obj? o ≠ none) : Left o m m₂ := by
  obtain ⟨hend, ⟨st, hs, hcomp⟩, hexh⟩ := stepStrand_next_shape hss
  have mem : st ∈ m.strands := List.mem_of_find?_eq_some hs
  have away : o ∉ st.holding := unheld st mem
  have shapes := (reached_inv1 reach.1 reach.2.2.1).1
  have shape := shapes.2.2 st mem
  have red : st.redirect = [] := shape.redirect
  have off : ∀ (a : ActId) (x : String), (Root.state o) ≠ .binding a x := fun _ _ h => nomatch h
  have spared : ∀ {t : Store} {q : Place}, stateHeld st.holding q.root → Spares t (.state o) q := by
    intro t q held
    refine .other fun root => ?_
    rw [root] at held
    exact away held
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
        have store : m₂.store = m₃.store := by
          cases hss
          rfl
        have other : q.root ≠ .state o → Left o m m₂ := fun ne => .inl (by
          rw [store]
          exact StoreSame.release_same hr (.other ne))
        rcases origin with ⟨kind, o', rfl⟩ | ⟨f, callers, stack, x, bound, _⟩ | ⟨a, none, own, rfl, _⟩ | ⟨a, x, _, _, bound, _⟩
        · cases kind with
          | shared =>
            by_cases eq : o' = o
            · subst eq
              obtain ⟨ob, found, dead⟩ := ExitHistory.pendingObjectsEnded reach st mem
                (⟨ObjKind.root .shared o', []⟩ : Place) walk .shared o' (by rw [hp]; exact List.mem_cons_self) rfl
              exact .inr (.inl ⟨by rw [store]; exact release_gone hr, ob, found, dead⟩)
            · exact other fun root => eq (Root.state.inj root)
          | frozen => exact other fun root => nomatch root
          | word => exact other fun root => nomatch root
        · exact other fun root => off f.act x (root.symm.trans bound)
        · exact other fun root => off a "%spawn-result" root.symm
        · exact other fun root => off a x (root.symm.trans bound)
    | endOfLife o' recv =>
      have due : ExitFacts.lifeReceiver R st.frames recv rest := origin
      cases hr : endOfLife m st.id o' recv with
      | error err => simp [pendingStep, hr] at hss
      | ok res =>
        obtain ⟨m₃, pend⟩ := res
        simp only [pendingStep, hr] at hss
        cases hss
        cases recv with
        | none => exact .inl (.of_eq (StoreSame.endOfLife_none_store (u := m₃) hr))
        | some d =>
          obtain ⟨f, callers, x, _, rfl⟩ := due.root
          obtain ⟨ob, _, _, _, _, _, put, _⟩ := life_put hr
          have kept := RootKept.put_same put (Ne.symm (off f.act x))
          by_cases eq : Root.state o = ob.kind.root o'
          · have same : o = o' := by
              cases kind : ob.kind <;> rw [kind] at eq <;> cases eq <;> rfl
            subst o'
            refine .inr (.inr ⟨?_, ConsumeKeeps.endOfLife_dead (u := m₃) hr⟩)
            change m₃.store.root? (.state o) = none
            unfold RootKept.Same at kept
            rw [kept, ← eq, Store.root?_setRoot_self]
          · exact .inl ((RootKept.setRoot_same _ _ eq).trans kept)
    | drop act =>
      simp only [pendingStep] at hss
      split at hss
      · cases hss
      · cases hss
        refine .inl ?_
        rw [setStrand_store, Machine.dropActivation_store, Machine.emit_store]
        exact RootKept.dropActivation_same _ _ fun x => off act x
  | nil =>
    refine .inl ?_
    rcases shape.mode with hmode | ⟨g, rest, ids, next, hfr, hmode, hjoin⟩ |
        ⟨g, rest, o', hd, seen, next, hfr, hmode, hh0, hwait⟩ | ⟨g, rest, k, dest, writes, produced, hfr, hmode⟩
    · rw [stepStrand_row hend hs hcomp hexh hp hmode] at hss
      have hreach : ({ st with steps := st.steps + 1 } : Strand P).reach = st.reach := rfl
      unfold rowStep at hss
      rw [hreach] at hss
      cases hfr : st.frames with
      | nil => simp [hfr] at hss
      | cons f callers =>
        have top : f ∈ st.frames := by
          rw [hfr]
          exact List.mem_cons_self
        cases hex : execRow st.reach (Code.rowAt R.code f.point f.act) m.store [] with
        | stuck why => simp [hfr, hex] at hss
        | ok store evs ctl =>
          have running : R.Running m s st f :=
            ⟨⟨reach.2.2.1, reach.2.2.1.busy_row hex, reach.2.2.1.calm hexh⟩, hend, hs, hp, hmode, callers, hfr⟩
          have res : R.result m st f = .ok store evs ctl := hex
          simp only [hfr, hex] at hss
          replace hss := reach.plain running hfr hss
          obtain ⟨M1, accs, eff, hM1c, hM1t, hss⟩ : ∃ (M1 : Machine P) (accs : List Access) (eff : List Effect),
              (∀ o, M1.counts o = m.counts o) ∧ M1.store = store ∧
              applyControl R.env M1 { st with frames := f :: callers, steps := st.steps + 1 } f
                callers ctl accs eff = .next m₂ e :=
            ⟨_, _, _, fun o => by rw [noteClaims_counts, StepWalk.counts_emit] <;> rfl,
              by simp only [Machine.noteClaims_store, Machine.emit_store], hss⟩
          have row : RootKept.Same (.state o) m.store store :=
            RootKept.execRow_same _ _ hex _ fun c hc write eq => away (ExitSeparate.writeHolding_mem shape.within (by
              have adm := row_admitted hex c hc write
              simp only [Access.admitted, eq] at adm
              exact List.contains_iff_mem.mp adm))
          refine row.trans ?_
          rw [← hM1t]
          have own : ctl.sends = false → ∀ q ∈ ctl.pendingDest, Spares M1.store (.state o) q := by
            intro sends q hq
            obtain ⟨x, rfl⟩ := dest_own reach running res sends q hq
            exact .other fun root => off f.act x root.symm
          cases ctl with
          | goto n => exact .of_eq (goto_store hss)
          | scopeExit es rs n => exact .of_eq (scopeExit_store hss)
          | join n => exact .of_eq (join_store hss)
          | joinOne dest n => exact .of_eq (joinOne_store hss)
          | atomicBegin o hd n => exact .of_eq (atomicBegin_store hss)
          | atomicEnd n => exact .of_eq (atomicEnd_store hss)
          | call entry args dests resume => exact call_same hss fun x => off _ x
          | start entry args dest n walk => exact start_same hss fun x => off _ x
          | ret rs =>
            exact ret_same hss red (fun x => off f.act x) fun p hp =>
              spared ((stateRootsHeld C P Ty R m s st reach hend hs f top).1 p hp)
          | share o dest n => exact share_ctl_same hss red (own rfl dest List.mem_cons_self)
          | create kind w v dest n =>
            refine create_ctl_same hss ?_ red (own rfl dest List.mem_cons_self)
            intro same
            rw [hM1c] at same
            cases kind with
            | shared =>
              obtain ⟨ob, found⟩ := Option.ne_none_iff_exists'.mp here
              obtain ⟨⟨q, ob'⟩, hq, _⟩ := Option.map_eq_some_iff.mp found
              have at_ : q = o := by simpa using List.find?_some hq
              rw [at_] at hq
              have wf := reach.2.2.1.wellFormed
              have below := wf.2.2.2.2.1 _ ob' (List.mem_of_find?_eq_some hq)
              rw [show o = (f.origin, (m.counts f.origin).creations) from Root.state.inj same] at below
              exact Nat.lt_irrefl _ below
            | frozen | word => cases same
          | close handle dest n =>
            obtain ⟨x, place⟩ := Hold.closed_own reach running res
            exact close_ctl_same hss red (.other fun root => off f.act x (by rw [← root, place]; rfl))
          | input dest n => exact input_ctl_same hss red (own rfl dest List.mem_cons_self)
          | host name args waits d ws n =>
            exact host_ctl_same hss red fun q hq =>
              spared (StateHeld.host_held atomicStackHolds reach running hfr res q hq)
          | tail entry args rel => exact tail_same hss (off _)
          | endExecution name args status dest => exact .of_eq (StackOrder.end_store hss)
          | _ => exact (Bool.false_ne_true (admitted_control reach.1 running res)).elim
    · exact joining_states reach hend hs hcomp hexh hp hmode hjoin hss o
    · exact .of_eq (StackOrder.atomic_store hend hs hcomp hexh hp hmode hss)
    · exact resume_same hend hs hcomp hexh hp hmode red hss
        (spared (StateHeld.waiting_held atomicStackHolds reach mem hmode dest List.mem_cons_self))

/-- The host's production of an outcome. -/
theorem run_production (reach : R.Reached m) (step : stepAt R.code R.env m (.host s) = some m')
    (unheld : ∀ y ∈ m.strands, o ∉ y.holding) : RootKept.Same (.state o) m.store m'.store := by
  obtain ⟨st, k, dest, writes, next, live, hs, mem, id, _, mode, _⟩ := HostCalls.produced_strands step
  have red : st.redirect = [] := ((reached_inv1 reach.1 reach.2.2.1).1.2.2 st mem).redirect
  refine production_same step hs mode red fun q hq => .other fun root => ?_
  have held := StateHeld.waiting_held atomicStackHolds reach mem mode q (List.mem_cons_of_mem _ hq)
  rw [root] at held
  exact unheld st mem held

/-- Any step. -/
theorem run_left {src : StepSource} (reach : R.Reached m) (step : stepAt R.code R.env m src = some m')
    (unheld : ∀ y ∈ m.strands, o ∉ y.holding) (here : m.obj? o ≠ none) : Left o m m' := by
  cases src with
  | strand s =>
    obtain ⟨n, e, hn, rfl⟩ := ConsumeKeeps.stepBy_commit step
    have left := run_state reach hn unheld here
    unfold Left at left ⊢
    exact left
  | host s => exact .inl (run_production reach step unheld)
  | terminate =>
    obtain ⟨_, _, _, _, _, _, store, _⟩ := stepAt_terminate step
    exact .inl (.of_eq store)

end UnheldStates
end Kernel

namespace Kernel
namespace HoldingEnds

open ExitFacts Strands StrandLocal

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : SeqRun C P Ty} {m m₂ m' : Machine P} {s : StrandId}
  {e : List Effect} {o : ObjId}

omit [Code C P] [DecidableEq Ty] in
/-- A strand replaced by one that holds the same holds it still. -/
theorem kept {xs : List (Strand P)} {st X : Strand P} (mem : st ∈ xs) (id : X.id = st.id) (same : X.holding = st.holding)
    (held : o ∈ st.holding) : ∃ y ∈ setL xs X, o ∈ y.holding :=
  ⟨X, List.mem_map.mpr ⟨st, mem, by simp [id]⟩, by rw [same]; exact held⟩

omit [Code C P] [DecidableEq Ty] in
theorem goto_same (st : Strand P) (p : P) : (st.goto p).id = st.id ∧ (st.goto p).holding = st.holding := by
  unfold Strand.goto
  split <;> exact ⟨rfl, rfl⟩

/-- Where the step of a strand leaves an object it held held by none, the strand
ran the row that completes its atomic statement. -/
theorem run_ends_step (reach : R.Reached m) (hss : stepStrand R.code R.env m s = .next m₂ e) {st : Strand P}
    (hs : m.strand? s = some st) (held : o ∈ st.holding) (free : ∀ y ∈ m₂.strands, o ∉ y.holding) :
    ∃ f store evs n, R.Running m s st f ∧
      execRow st.reach (Code.rowAt R.code f.point f.act) m.store [] = .ok store evs (.atomicEnd n) ∧
      m₂.store = store := by
  obtain ⟨hend, ⟨st', hs', hcomp⟩, hexh⟩ := stepStrand_next_shape hss
  obtain rfl := Option.some.inj (hs.symm.trans hs')
  have mem : st ∈ m.strands := List.mem_of_find?_eq_some hs
  have shapes := (reached_inv1 reach.1 reach.2.2.1).1
  have shape := shapes.2.2 st mem
  have never : ∀ {X : Strand P}, m₂.strands = setL m.strands X → X.id = st.id → X.holding = st.holding → False := by
    intro X same id holding
    obtain ⟨y, hy, there⟩ := kept mem id holding held
    exact free y (same ▸ hy) there
  cases hp : st.pending with
  | cons p rest =>
    rw [stepStrand_pending hend hs hcomp hexh hp] at hss
    rcases ReplaySteps.pending_strands hss with ⟨_, _, _, same⟩ | ⟨_, _, same⟩
    · exact (never same rfl rfl).elim
    · exact (never same rfl rfl).elim
  | nil =>
    rcases shape.mode with hmode | ⟨g, rest, ids, next, hfr, hmode, hjoin⟩ |
        ⟨g, rest, o', hd, seen, next, hfr, hmode, hh0, hwait⟩ | ⟨g, rest, k, dest, writes, produced, hfr, hmode⟩
    · cases hfr : st.frames with
      | nil =>
        rw [stepStrand_row hend hs hcomp hexh hp hmode] at hss
        unfold rowStep at hss
        simp [hfr] at hss
      | cons f callers =>
        obtain ⟨store, evs, ctl, hex, hss⟩ := reach.rowRaw hss hs hp hmode hfr
        have running : R.Running m s st f :=
          ⟨⟨reach.2.2.1, reach.2.2.1.busy_row hex, reach.2.2.1.calm hexh⟩, hend, hs, hp, hmode, callers, hfr⟩
        have res : R.result m st f = .ok store evs ctl := hex
        have never : ∀ {X : Strand P}, m₂.strands = setL (ReplaySteps.rowMachine m st.id store evs).strands X →
            X.id = st.id → X.holding = st.holding → False := by
          intro X same
          rw [ReplaySteps.rowMachine_strands] at same
          exact never same
        have always : m₂.strands = (ReplaySteps.rowMachine m st.id store evs).strands → False := by
          intro same
          rw [ReplaySteps.rowMachine_strands] at same
          exact free st (same ▸ mem) held
        cases ctl with
        | atomicEnd n =>
          exact ⟨f, store, evs, n, running, hex, (ControlSame.atomicEnd_store hss).trans (ReplaySteps.rowMachine_store ..)⟩
        | goto n => exact (never (goto_strands hss) rfl rfl).elim
        | scopeExit es rs n =>
          obtain ⟨_, same⟩ := scopeExit_strands hss
          exact (never same rfl rfl).elim
        | join n => exact (never (join_strands hss) rfl rfl).elim
        | joinOne dest n =>
          obtain ⟨_, _, _, _, _, same⟩ := joinOne_strands hss
          exact (never same rfl rfl).elim
        | atomicBegin o' hd n => exact (never (ctlAtomicBegin_strands hss).2 rfl rfl).elim
        | call entry args dests resume => exact (never (call_strands hss) rfl rfl).elim
        | start entry args dest n walk =>
          obtain ⟨S, same, _⟩ := start_strands hss
          rw [ReplaySteps.rowMachine_strands] at same
          obtain ⟨y, hy, there⟩ := kept (List.mem_append_left [S] mem) (X := { st with
            steps := st.steps + 1
            frames := { f with point := n, children := f.children ++ [S.id] } :: callers }) rfl rfl held
          exact (free y (same ▸ hy) there).elim
        | ret rs =>
          rcases ret_strands hss with same | ⟨_, _, _, same⟩ | ⟨_, _, _, same⟩ | ⟨_, _, _, same⟩
          · exact (always same).elim
          all_goals exact (never same rfl rfl).elim
        | share o' dest n => exact (never (ctlShare_strands hss) rfl rfl).elim
        | close handle dest n =>
          obtain ⟨_, _, _, _, same⟩ := ctlClose_strands hss
          exact (never same rfl rfl).elim
        | create kind w v dest n => exact (never (ctlCreate_strands hss) rfl rfl).elim
        | input dest n => exact (never (ctlInput_strands hss) rfl rfl).elim
        | host name args waits d ws n =>
          obtain ⟨_, same, _⟩ := ctlHost_strands hss
          exact (never same rfl rfl).elim
        | tail entry args rel => exact (never (Strands.tail_strands hss) rfl rfl).elim
        | endExecution name args status dest => exact (always (ctlEnd_strands hss)).elim
        | _ => exact (Bool.false_ne_true (admitted_control reach.1 running res)).elim
    · have same := ReplaySteps.joining_strands hend hs hcomp hexh hp hmode hss
      exact (never same (goto_same _ _).1 (goto_same _ _).2).elim
    · rw [hh0] at held
      cases held
    · have same := ReplaySteps.resume_strands hend hs hcomp hexh hp hmode hss
      exact (never same (goto_same _ _).1 (goto_same _ _).2).elim

/-- The same of any step: one of the host or of the end of the execution leaves
each strand what it holds. -/
theorem run_ends_at {source : StepSource} (reach : R.Reached m) (step : stepAt R.code R.env m source = some m') {y : Strand P}
    (mem : y ∈ m.strands) (held : o ∈ y.holding) (free : ∀ y ∈ m'.strands, o ∉ y.holding) :
    ∃ s st f store evs n, source = .strand s ∧ o ∈ st.holding ∧ R.Running m s st f ∧
      execRow st.reach (Code.rowAt R.code f.point f.act) m.store [] = .ok store evs (.atomicEnd n) ∧
      m'.store = store := by
  have shapes := (reached_inv1 reach.1 reach.2.2.1).1
  have found : m.strand? y.id = some y := strand?_of_nodup shapes.1 mem
  -- A strand whose record is as before still holds it.
  have changed : ¬ m'.strand? y.id = m.strand? y.id := fun same =>
    free y (List.mem_of_find?_eq_some (same.trans found)) held
  cases source with
  | terminate =>
    obtain ⟨_, _, _, same, _⟩ := stepAt_terminate step
    exact (free y (same ▸ mem) held).elim
  | host s =>
    obtain ⟨st, k, dest, writes, next, _, there, mem', id, _, _, same⟩ := HostCalls.produced_strands step
    have eq : y = st := by
      apply Classical.byContradiction
      intro ne
      have other : y.id ≠ s := fun e => ne (Option.some.inj ((e ▸ found).symm.trans there))
      have gone := ((reach.2.2.1.records step).1 y.id other changed).1
      rw [found] at gone
      cases gone
    subst eq
    obtain ⟨z, hz, holds⟩ := kept mem' (X := { y with
      mode := .host k dest writes next (some (R.env.inputs.hostOutcome y.origin k)) }) rfl rfl held
    exact (free z (same ▸ hz) holds).elim
  | strand s =>
    have eq : y.id = s := by
      apply Classical.byContradiction
      intro other
      have gone := ((reach.2.2.1.records step).1 y.id other changed).1
      rw [found] at gone
      cases gone
    subst eq
    obtain ⟨m₂, e, next, rfl⟩ := ConsumeKeeps.stepBy_commit step
    obtain ⟨f, store, evs, n, running, row, stores⟩ := run_ends_step reach next found held free
    exact ⟨_, y, f, store, evs, n, rfl, held, running, row, stores⟩

end HoldingEnds
end Kernel
