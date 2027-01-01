module

public import Whitefoot.OwnProofs.HostLands
public import Whitefoot.OwnProofs.Stops
public import Whitefoot.OwnProofs.RowFormedStep
public import Whitefoot.OwnProofs.RecordlessRuns

/-!
# No strand is stuck where a value of the host's goes (part L4)

An input is written to a whole binding of the running frame, whose activation
exists. The places a host call writes and the place of its outcome take their
values where the call's row ends, at every machine while the strand waits and
at its resume (`HostLands.lean`). So no step of the group of the host is stuck,
and the host's production for an outstanding call is defined
(`hostStopsExcluded`) [HOST-2, EXEC-7, OP-12, OWN-17].
-/

@[expose] public section


namespace Kernel
namespace HostStops

open HostSites HostLands RowControl

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : SeqRun C P Ty} {m : Machine P} {s : StrandId}
  {st : Strand P} {f : Frame P} {callers : List (Frame P)} {store : Store} {evs : List RowEvent}
  {ctl : Control P} {why : String}

/-- The control of a completed row is not stuck where a value of the host's
goes. -/
theorem control_excluded (headers : R.HeadersMatchTheirStatements)
    (readOnly : readOnlyStatesKept R.tc R.pr R.prog = true) (reach : R.Reached m)
    (run : R.Running m s st f) (live : st.completed = false) (stack : st.frames = f :: callers)
    (res : R.result m st f = .ok store evs ctl) {accs : List Access} {eff : List Effect}
    (step : applyControl R.env (m.afterRow s store evs) { st with frames := f :: callers, steps := st.steps + 1 } f
      callers ctl accs eff = .stop (.stuck why)) (owner : stuckOwner why = some .ownership) {site : StopSite}
    (hsite : controlSite ctl = some site) : siteGroup site why ≠ .hosts := by
  intro group
  have red : st.redirect = [] :=
    ((reached_inv1 reach.1 reach.2.2.1).1.2.2 st (List.mem_of_find?_eq_some run.2.2.1)).redirect
  have still : ∀ p : Place, ({ st with steps := st.steps + 1, frames := f :: callers } : Strand P).reached p = p :=
    Strand.reached_nil red
  cases ctl
  case input dest n =>
    obtain ⟨x, v, rfl, value⟩ : ∃ x v, dest = Place.binding f.act x ∧
        R.env.inputs.inputValue f.origin (m.counts f.origin).inputs = .owned v := by
      rcases running_cases reach.1 run with ⟨fn, j, point, _⟩ | library
      · obtain ⟨b, node, a, out, at'⟩ := SharesKept.at_of_node reach run res point
        obtain ⟨x, t, last, rfl, _⟩ := controlMatches_input at'.control
        have fit := HostCalls.values_fit reach.1 run live res at'.point at'.body at'.atNode
        simp only [controlValuesFit, last] at fit
        obtain ⟨v, value, _⟩ := HostCalls.ownedFits_owned fit
        exact ⟨x, v, rfl, value⟩
      · obtain ⟨x, own⟩ := library.dests res dest List.mem_cons_self
        have free := library.input _ _ _ _ res
        cases value : R.env.inputs.inputValue f.origin (m.counts f.origin).inputs with
        | owned v => exact ⟨x, v, own, rfl⟩
        | ref p ks =>
          simp [value, Held.targets] at free
        | range base elems ks =>
          simp [value, Held.targets] at free
    have alive : f.act ∈ (m.afterRow s store evs).store.acts := by
      rw [Machine.afterRow_store]
      rw [RowFormedStep.row_acts res]
      exact frames_live reach (List.mem_of_find?_eq_some run.2.2.1) f (by rw [stack]; exact List.mem_cons_self)
    obtain ⟨N, ok⟩ := write_binding (N := m.afterRow s store evs) (s := st.id) (hs := st.writes) (v := v) (x := x) alive
    have ok : lifecycleWrite (m.afterRow s store evs) st.id
        ({ st with steps := st.steps + 1, frames := f :: callers } : Strand P).writes (Place.binding f.act x)
        (.owned v) = .ok N := ok
    simp only [applyControl, still, Machine.afterRow_counts, value, ok] at step
    cases step
  case host name args waits dest writes n =>
    cases waits with
    | true =>
      simp only [applyControl, ↓reduceIte] at step
      split at step
      · cases step
        exact absurd owner (by decide +kernel)
      · cases step
    | false =>
      have run' := allAgree_of_agreeing returnAgrees R m reach
      have id : st.id = s := ExitOthers.strand_id run.2.2.1
      let c := m.counts f.origin
      let k : EvKind := .hostNow name args c.hostCalls (R.env.inputs.hostOutcome f.origin c.hostCalls)
        ((writes.zip (R.env.inputs.hostWrites f.origin c.hostCalls)).map Prod.snd) accs
      let x : Machine P := (m.afterRow s store evs).setCounts f.origin { c with hostCalls := c.hostCalls + 1 }
      have lands : ∃ N₁, writePairs (x.emit st.id [k]) st.id st.writes
            (writes.zip (R.env.inputs.hostWrites f.origin c.hostCalls)) = .ok N₁ ∧
          ∃ N₂, lifecycleWrite N₁ st.id st.writes dest (R.env.inputs.hostOutcome f.origin c.hostCalls) = .ok N₂ :=
        HostPlaces.with_control (Q := fun R m f st store => R.HeadersMatchTheirStatements →
            readOnlyStatesKept R.tc R.pr R.prog = true → st.completed = false → x.store = store →
            (∀ evs, R.result m st f = .ok store evs (.host name args false dest writes n) →
              x.trace = (m.afterRow st.id store evs).trace →
              ∃ N₁, writePairs (x.emit st.id [k]) st.id st.writes
                  (writes.zip (R.env.inputs.hostWrites f.origin (m.counts f.origin).hostCalls)) = .ok N₁ ∧
                ∃ N₂, lifecycleWrite N₁ st.id st.writes dest
                  (R.env.inputs.hostOutcome f.origin (m.counts f.origin).hostCalls) = .ok N₂))
          (fun d stack ctl headers readOnly live stored evs res trace => by
            have same := d.ran.symm.trans res
            injection same with _ events _
            rw [← events, ExitOthers.strand_id d.running.2.2.1] at trace
            exact now_lands (k := k) headers readOnly stack (OpenStates.running_agrees d.history d.running stack).2 live ctl
              trivial stored ((Machine.afterRow_record m s store _).trans (ExitHistory.recording reach)) trace)
          reach run' run stack res headers readOnly live (Machine.afterRow_store m s store evs) evs res
          (congrArg (fun i => (m.afterRow i store evs).trace) id.symm)
      have all : writes.map ({ st with steps := st.steps + 1, frames := f :: callers } : Strand P).reached = writes :=
        (List.map_congr_left fun p _ => still p).trans (List.map_id _)
      obtain ⟨N₁, wrote, N₂, last⟩ := lands
      simp only [applyControl, still, all, Machine.afterRow_counts, Bool.false_eq_true, ↓reduceIte] at step
      split at step
      · rename_i failed
        cases failed.symm.trans wrote
      · rename_i done
        cases done.symm.trans wrote
        split at step
        · cases step
        · rename_i failed
          cases failed.symm.trans last
  all_goals
    simp only [controlSite] at hsite <;> first
      | (cases hsite; done)
      | (cases hsite; simp only [siteGroup] at group <;> first
          | (cases group; done)
          | (split at group <;> cases group))

end HostStops

open HostStops HostLands

theorem SeqRun.hostStopsExcluded : SeqRun.HostStopsExcluded := by
  intro C P Ty _ _ R m s premises headers readOnly
  have reach := SeqRun.reached_of_premises premises
  refine ⟨fun why ⟨step, owner, site, hsite, group⟩ => ?_, fun st k dest writes n live found mode =>
    produce_lands headers readOnly reach live (List.mem_of_find?_eq_some found) mode⟩
  obtain ⟨live, st, found, open_, more⟩ := Stops.stuck_at step
  obtain rfl : st.id = s := ExitOthers.strand_id found
  have mem : st ∈ m.strands := List.mem_of_find?_eq_some found
  simp only [siteAt, found] at hsite
  cases due : st.pending with
  | cons p rest =>
    cases p with
    | release q walk =>
      simp only [due] at hsite
      cases hsite
      simp only [siteGroup] at group
      split at group <;> cases group
    | endOfLife o r =>
      simp only [due] at hsite
      cases hsite
      simp only [siteGroup] at group
      split at group <;> cases group
    | drop a =>
      simp only [due] at hsite
      split at hsite <;> cases hsite <;> cases group
  | nil =>
    have shape := (reached_strands reach.1 reach.2.2.1).2.2 st mem
    rcases shape.mode with mode | ⟨g, _, ids, next, _, mode, _⟩ | ⟨g, _, o, h, seen, next, _, mode, _⟩ |
      ⟨_, _, k, dest, writes, produced, _, mode⟩
    · rw [stepStrand_row live found open_ more due mode] at step
      simp only [due, mode] at hsite
      cases frames : st.frames with
      | nil =>
        simp only [frames] at hsite
        cases hsite
      | cons f callers =>
        simp only [frames] at hsite
        cases ran : execRow st.reach (Code.rowAt R.code f.point f.act) m.store [] with
        | stuck w =>
          simp only [ran] at hsite
          cases hsite
          cases group
        | ok store evs ctl =>
          simp only [ran] at hsite
          have running : R.Running m st.id st f :=
            ⟨⟨reach.2.2.1, reach.2.2.1.busy_row ran, reach.2.2.1.calm more⟩, live, found, due, mode, callers, frames⟩
          have reach_ : ({ st with steps := st.steps + 1 } : Strand P).reach = st.reach := rfl
          unfold rowStep at step
          rw [reach_] at step
          simp only [frames, ran] at step
          replace step := reach.plain running frames step
          exact control_excluded headers readOnly reach running open_ frames ran step owner hsite group
    · simp only [due, mode, List.isEmpty_nil, ↓reduceIte] at hsite
      cases hsite
      cases group
    · simp only [due, mode] at hsite
      cases hsite
      cases group
    · cases st with
      | mk =>
        dsimp only at due mode open_
        subst due mode open_
        simp only [stepStrand, live, found, more, Bool.false_eq_true, ↓reduceIte] at step
        cases produced with
        | none => cases step
        | some v =>
          obtain ⟨N, ok⟩ := resume_lands headers readOnly reach live mem rfl
          simp only at step
          split at step
          · cases step
          · rename_i failed
            cases failed.symm.trans ok

end Kernel
