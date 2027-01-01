module

public import Whitefoot.OwnProofs.RecordlessRuns
public import Whitefoot.OwnProofs.OtherRoots

/-!
# What a run leaves of a binding no frame can name (#1890)

An activation that ranks above every one a frame of the run runs is in no
frame's reach (`ExitFacts.accessible`): no reference a frame holds, no place it
writes and no destination it waits with is one of its bindings. The first
activation of an in-order member is one. So a step of the machine leaves such a
binding what it holds, or ends it (`step_fewer`, `host_same`), and what the
binding holds is always the reference the member was passed (`refs_along`).
Nothing such an activation holds is therefore released when the member ends.

Nothing here formalizes a sentence of the specification: it is proof machinery
over part L4's relation and part L1's machine.
-/

@[expose] public section


namespace Kernel
namespace UnnamedRoots

open ExitFacts Strands ControlSame StrandLocal OpenStates
open StoreSame (Spares)

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : SeqRun C P Ty} {m m₂ : Machine P} {s : StrandId}
  {st y : Strand P} {f g : Frame P} {callers : List (Frame P)} {store : Store} {evs : List RowEvent}
  {ctl : Control P} {e : List Effect} {a : ActId} {x : String}

/-- Activation `a` ranks above every one a frame runs. -/
def Above (R : SeqRun C P Ty) (m : Machine P) (a : ActId) : Prop :=
  ∀ y ∈ m.strands, ∀ g ∈ y.frames, R.order.rank g.act < R.order.rank a

omit [Code C P] [DecidableEq Ty] in
/-- No frame reaches a binding of such an activation. -/
theorem Above.off (above : Above R m a) (hy : y ∈ m.strands) (hg : g ∈ y.frames) :
    ¬ accessible R.order g.act (.binding a x) := by
  intro near
  have lt := above y hy g hg
  rcases near.2 with same | under
  · rw [same] at lt
    exact Nat.lt_irrefl _ lt
  · exact Nat.lt_asymm lt under

omit [Code C P] [DecidableEq Ty] in
theorem Above.ne (above : Above R m a) (hy : y ∈ m.strands) (hg : g ∈ y.frames) (z : String) :
    Root.binding g.act z ≠ .binding a x := by
  intro same
  have near : accessible R.order g.act (.binding g.act z) := accessible.self
  rw [same] at near
  exact above.off hy hg near

/-- What root `r` holds in `t` it held in `s`. -/
def Fewer (r : Root) (s t : Store) : Prop := ∀ v, t.root? r = some v → s.root? r = some v

theorem Fewer.of_same {r : Root} {s t : Store} (h : RootKept.Same r s t) : Fewer r s t :=
  fun _ found => (show t.root? r = s.root? r from h).symm.trans found

/-- A release leaves a root it does not enter below what it held, or nothing. -/
theorem release_fewer {walk : Owned → List ObjId} {m u : Machine P} {pend : List Pending} {p : Place}
    {sid : StrandId} {r : Root} (h : Kernel.release walk m sid p = .ok (u, pend))
    (whole : p.root = r → p.path = []) : Fewer r m.store u.store := by
  by_cases at_ : p.root = r
  · subst at_
    have gone : u.store.root? p.root = none := by
      unfold Kernel.release at h
      split at h
      · rename_i v t _ put
        obtain ⟨w, eq, all, _⟩ := Occupancy.put_root put
        have empty : t.root? p.root = none := by
          rw [eq, Store.root?_setRoot_self, all (whole rfl)]
        repeat' split at h
        all_goals first
          | (rw [RootsExist.handles h]; simp only [Machine.emit_store]; exact empty)
          | (cases h; rw [Machine.emit_store]; exact empty)
      · cases h
    intro v found
    rw [gone] at found
    cases found
  · exact .of_same (StoreSame.release_same h (.other at_))

/-! ## One step -/

/-- A row writes no binding of an activation above the frames'. -/
theorem row_same (reach : R.Reached m) (run : R.AgreedRun m) (running : R.Running m s st f)
    (stack : st.frames = f :: callers) (res : R.result m st f = .ok store evs ctl) (above : Above R m a) :
    RootKept.Same (.binding a x) m.store store := by
  have mem : st ∈ m.strands := List.mem_of_find?_eq_some running.2.2.1
  have top : f ∈ st.frames := by
    rw [stack]
    exact List.mem_cons_self
  obtain ⟨fn, j, b, now, hn, hb, hstate, agree⟩ := (running_agrees run running stack).1
  have exec := res
  unfold Realized.result at exec
  refine RootKept.execRow_same _ _ exec _ fun c hc write root => ?_
  have writes : c.writes = true := by
    unfold Access.writes
    simpa using write
  have other : a ≠ f.act := fun same => above.off (x := x) mem top ⟨by rw [same], .inl same⟩
  have out : OutsideActivation f.act c.place := ⟨a, x, root, other⟩
  obtain ⟨entry, _, _, q, hq, cover⟩ :=
    writesUnderRow C P Ty R m s st f fn j b now store evs ctl reach running hn hb hstate agree res c hc writes out
  cases held : m.store.root? (.binding f.act (entryName entry.path.param)) with
  | none =>
    rw [held] at hq
    simp at hq
  | some v =>
    rw [held] at hq
    obtain ⟨z, hz, rfl⟩ := heldRowPlaces_target hq
    cases targets : v.targets with
    | none =>
      rw [targets] at hz
      simp at hz
    | some ts =>
      rw [targets] at hz
      have hz : z ∈ ts := hz
      have near := (StackOrder.targetsAt reach held targets).1 z hz
      have same : z.root = .binding a x := (ov_covers_iff.mp cover).1.symm.trans root
      rw [same] at near
      exact above.off mem top near

/-- A step of a strand leaves a binding of an activation above the frames',
which another strand's origin than its own numbered first, what it held, or
nothing. -/
theorem step_fewer (reach : R.Reached m) (run : R.AgreedRun m) (hss : stepStrand R.code R.env m s = .next m₂ e)
    (homes : ∀ z ∈ m₂.strands, R.order.home z.id = z.id) (above : Above R m a) (zero : a.2 = 0)
    (member : R.order.home a.1 ≠ a.1) : Fewer (.binding a x) m.store m₂.store := by
  obtain ⟨hend, ⟨st, hs, hcomp⟩, hexh⟩ := stepStrand_next_shape hss
  have mem : st ∈ m.strands := List.mem_of_find?_eq_some hs
  have shapes := (reached_inv1 reach.1 reach.2.2.1).1
  have shape := shapes.2.2 st mem
  have red : st.redirect = [] := shape.redirect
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
        show Fewer (.binding a x) m.store m₃.store
        refine release_fewer hr fun root => ?_
        rcases origin with ⟨kind, o, rfl⟩ | ⟨f, callers, stack, z, bound, _⟩ | ⟨b, _, _, rfl, _⟩ |
          ⟨b, z, ⟨g, below, frames, _, lt, _⟩, _, bound, _⟩
        · cases kind <;> cases root
        · exact absurd (bound.symm.trans root) (above.ne mem (by rw [stack]; exact List.mem_cons_self) z)
        · rfl
        · obtain ⟨rfl, _⟩ := Root.binding.inj (bound.symm.trans root)
          exact absurd lt (Nat.lt_asymm (above st mem g (by rw [frames]; exact List.mem_cons_self)))
    | endOfLife o recv =>
      have due : lifeReceiver R st.frames recv rest := origin
      cases hr : endOfLife m st.id o recv with
      | error err => simp [pendingStep, hr] at hss
      | ok res =>
        obtain ⟨m₃, pend⟩ := res
        simp only [pendingStep, hr] at hss
        cases hss
        show Fewer (.binding a x) m.store m₃.store
        refine .of_same (StoreSame.endOfLife_same hr fun d to => ?_)
        subst to
        obtain ⟨f, callers, z, stack, rfl⟩ := due.root
        refine ⟨fun root => (by cases root), fun root => (by cases root), fun root => (by cases root), fun root => ?_⟩
        exact above.ne mem (by rw [stack]; exact List.mem_cons_self) z root.symm
    | drop act =>
      simp only [pendingStep] at hss
      split at hss
      · cases hss
      · cases hss
        intro v found
        rw [setStrand_store, Machine.dropActivation_store, Machine.emit_store] at found
        exact Store.root?_of_dropActivation found
  | nil =>
    refine .of_same ?_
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
          have res : R.result m st f = .ok store evs ctl := hex
          simp only [hfr, hex] at hss
          replace hss := reach.plain running hfr hss
          obtain ⟨M1, accs, eff, hM1c, hM1t, hss⟩ : ∃ (M1 : Machine P) (accs : List Access) (eff : List Effect),
              (∀ o, M1.counts o = m.counts o) ∧ M1.store = store ∧
              applyControl R.env M1 { st with frames := f :: callers, steps := st.steps + 1 } f
                callers ctl accs eff = .next m₂ e :=
            ⟨_, _, _, fun o => by rw [noteClaims_counts, StepWalk.counts_emit] <;> rfl,
              by simp only [Machine.noteClaims_store, Machine.emit_store], hss⟩
          refine (row_same reach run running hfr res above).trans ?_
          rw [← hM1t]
          have self : ∀ z, Root.binding f.act z ≠ .binding a x := above.ne mem top
          have own : ctl.sends = false → ∀ q ∈ ctl.pendingDest, Spares M1.store (.binding a x) q := by
            intro sends q hq
            obtain ⟨z, rfl⟩ := dest_own reach running res sends q hq
            exact .other (self z)
          have later : ∀ z, Root.binding a x ≠ .binding (f.origin, (M1.counts f.origin).acts) z := by
            intro z same
            have number : a.2 = (M1.counts f.origin).acts := congrArg Prod.snd (Root.binding.inj same).1
            rw [zero, hM1c] at number
            exact Nat.lt_irrefl _ (number ▸ reach.2.2.1.inv.first f.origin)
          cases ctl with
          | goto n => exact .of_eq (goto_store hss)
          | scopeExit es rs n => exact .of_eq (scopeExit_store hss)
          | join n => exact .of_eq (join_store hss)
          | joinOne dest n => exact .of_eq (joinOne_store hss)
          | atomicBegin o hd n => exact .of_eq (atomicBegin_store hss)
          | atomicEnd n => exact .of_eq (atomicEnd_store hss)
          | call entry args dests resume => exact call_same hss later
          | start entry args dest n walk =>
            refine start_same hss fun z same => ?_
            have first : a.1 = f.origin ++ [(M1.counts f.origin).started] :=
              congrArg Prod.fst (Root.binding.inj same).1
            exact member (by rw [first]; exact started_home hss homes)
          | ret rs =>
            refine ret_same hss red (fun z same => self z same.symm) fun p hp => .other fun root => ?_
            have near := (StackOrder.destsBelow reach mem f top p hp).1
            rw [root] at near
            exact above.off mem top near
          | share o dest n => exact share_ctl_same hss red (own rfl dest List.mem_cons_self)
          | close handle dest n =>
            obtain ⟨z, place⟩ := Hold.closed_own reach running res
            refine close_ctl_same hss red (.other fun root => self z ?_)
            rw [← root, place]
            rfl
          | create kind w v dest n =>
            exact create_ctl_same hss (by cases kind <;> exact fun same => (by cases same)) red
              (own rfl dest List.mem_cons_self)
          | input dest n => exact input_ctl_same hss red (own rfl dest List.mem_cons_self)
          | host name args waits d ws n =>
            refine host_ctl_same hss red fun q hq => .other fun root => ?_
            have near := StackOrder.hostPlaces reach running res q hq
            rw [root] at near
            exact above.off mem top near
          | endExecution name args status dest => exact .of_eq (StackOrder.end_store hss)
          | tail entry args rel => exact ControlSame.tail_same hss later
          | overlap => exact (Bool.false_ne_true (admitted_control reach.1 running res)).elim
    · have waitedHome := hjoin.home reach.2.2.1
      have top : g ∈ st.frames := by
        rw [hfr]
        exact List.mem_cons_self
      obtain ⟨fn, j, b, node, hn1, hb, _, ⟨k, hn2, _⟩, results, _⟩ := hjoin
      refine Hold.joining_same hend hs hcomp hexh hp hmode red ?_ ?_ hss
      · intro i hi z hz hzi d hd
        refine .other fun root => ?_
        have hsa : strandAt m.strands i = some z := by
          rw [← hzi]
          exact strand?_of_nodup shapes.1 hz
        rcases results with ⟨_, none_⟩ | ⟨name, i0, w, _, hids, hw, hres⟩
        · have hn := none_ i hi
          rw [hsa] at hn
          simp [hd] at hn
        · obtain rfl : i = i0 := by
            rw [hids] at hi
            exact List.mem_singleton.mp hi
          obtain rfl := Option.some.inj (hsa.symm.trans hw)
          rw [hres] at hd
          rw [← Option.some.inj hd] at root
          exact above.ne mem top name root
      · intro i hi z same
        have first : a.1 = i := congrArg Prod.fst (Root.binding.inj same).1
        exact member (by rw [first]; exact waitedHome i hi)
    · exact .of_eq (StackOrder.atomic_store hend hs hcomp hexh hp hmode hss)
    · obtain ⟨h, below, frames, within⟩ := StackOrder.waitingPlaces reach mem hmode
      refine resume_same hend hs hcomp hexh hp hmode red hss (.other fun root => ?_)
      have near := within dest List.mem_cons_self
      rw [root] at near
      exact above.off mem (by rw [frames]; exact List.mem_cons_self) near

/-- The host's production leaves such a binding what it held. -/
theorem host_same {m' : Machine P} (reach : R.Reached m) (step : stepAt R.code R.env m (.host s) = some m')
    (above : Above R m a) : RootKept.Same (.binding a x) m.store m'.store := by
  obtain ⟨st, k, dest, writes, next, live, hs, mem, id, _, mode, _⟩ := HostCalls.produced_strands step
  have red : st.redirect = [] := ((reached_inv1 reach.1 reach.2.2.1).1.2.2 st mem).redirect
  obtain ⟨h, below, frames, within⟩ := StackOrder.waitingPlaces reach mem mode
  refine production_same step hs mode red fun q hq => .other fun root => ?_
  have near := within q (List.mem_cons_of_mem _ hq)
  rw [root] at near
  exact above.off mem (by rw [frames]; exact List.mem_cons_self) near

/-! ## Along a run -/

/-- The first activations of the run's in-order members hold only references. -/
def Refs (R : SeqRun C P Ty) (m : Machine P) : Prop :=
  ∀ (a : ActId) (x : String) (v : Held), a.2 = 0 → R.order.home a.1 ≠ a.1 →
    m.store.root? (.binding a x) = some v → v.targets.isSome = true

/-- They hold only references at every machine of an agreed run, where each
ranks above the frames of a machine that the machine's own step leaves. -/
theorem refs_along (tops : ∀ (u u' : Machine P) (src : StepSource), R.At u → R.Goes u src u' →
      stepAt R.code R.env u src = some u' → ∀ a : ActId, a.2 = 0 → R.order.home a.1 ≠ a.1 → Above R u a)
    (reach : R.Reached m) (run : R.AgreedRun m) : Refs R m := by
  induction run with
  | start _ _ =>
    intro a x v _ member found
    have root := reach.2.2.1.root
    have live := reach.2.2.1.inv.bound a x (by rw [found]; rfl)
    exact (member (by rw [(Machine.start_acts live).1]; exact root)).elim
  | @step m m' src run goes agree share fits old =>
    have here : R.Reached m := reach.before (reaches_of_agreed run) goes
    have old := old here
    intro a x v zero member found
    have keep : Fewer (.binding a x) m.store m'.store → v.targets.isSome = true :=
      fun fewer => old a x v zero member (fewer v found)
    cases here.2.2.1.steps goes with
    | shift sh =>
      rcases sh.begun with ⟨store, _⟩ | ⟨args, _, refs, _, _, _, store, _⟩ | ⟨_, _, _, store, _⟩
      · exact keep (.of_same (.of_eq store))
      · by_cases begun : a = sh.next
        · subst begun
          rw [store] at found
          rcases bindArgs_roots _ _ _ _ (EntryStart.mem_of_lookup found) with before | ⟨z, w, arg, same⟩
          · have live := here.2.2.1.inv.bound sh.next x (by
              unfold Store.root?
              rw [Option.isSome_map, List.find?_isSome]
              exact ⟨_, before, by simp⟩)
            exact absurd rfl (sh.fresh (here.2.2.1.inv.acts _ live))
          · have value : v = w := congrArg Prod.snd same
            rw [value]
            exact (refs _ arg).reference
        · refine keep (.of_same ?_)
          show m'.store.root? _ = m.store.root? _
          rw [store]
          exact (FrameStep.bindArgs_roots _ _ _).2 _ fun z same => begun (Root.binding.inj same).1
      · refine keep fun w held => ?_
        rw [store] at held
        exact Store.root?_of_dropActivation held
    | honest step =>
      cases src with
      | strand s =>
        have taken : stepBy R.code R.env m s = some m' := step
        obtain ⟨n, e, next, eq⟩ := ConsumeKeeps.stepBy_commit taken
        have after : R.At m' := here.2.2.1.tail goes
        have above := tops m m' _ here.2.2.1 goes step a zero member
        subst eq
        have fewer : Fewer (.binding a x) m.store n.store :=
          step_fewer here run next (fun z mem => after.home (x := z) mem) above zero member
        exact keep fewer
      | host s =>
        exact keep (.of_same (host_same here step (tops m m' _ here.2.2.1 goes step a zero member)))
      | terminate =>
        obtain ⟨_, _, _, _, _, _, store, _⟩ := stepAt_terminate step
        exact keep (.of_same (.of_eq store))

omit [Code C P] [DecidableEq Ty] in
/-- Such an activation's end releases nothing. -/
theorem Refs.quiet (h : Refs R m) (keys : (m.store.roots.map (·.1)).Nodup) (zero : a.2 = 0)
    (member : R.order.home a.1 ≠ a.1) : (m.store.activation a).any Held.releaseWork = false := by
  rw [List.any_eq_false]
  intro v mem
  obtain ⟨⟨r, w⟩, listed, eq⟩ := List.mem_filterMap.mp mem
  cases r with
  | binding b x =>
    dsimp only at eq
    split at eq
    · rename_i same
      obtain rfl := beq_iff_eq.mp same
      obtain rfl := Option.some.inj eq
      have ref := h b x w zero member (Store.root?_of_mem keys listed)
      cases w with
      | owned => cases ref
      | ref | range => exact Bool.false_ne_true
    · cases eq
  | _ => cases eq

end UnnamedRoots
end Kernel
