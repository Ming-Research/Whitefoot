import Whitefoot.StopStatements
import Whitefoot.OwnProofs.ObjectWalks
import Whitefoot.OwnProofs.WalkOrder
import Whitefoot.OwnProofs.ExitHistory

/-!
# The groups of chapter 7's stuck reasons, and their composition (part L4)

Every stuck step whose reason is chapter 7's has a site (`site_of_stop`), so
the six statements of `StopStatements.lean` give `OwnershipStepsProgress`
(`ownershipStepsProgress_of`). Two of them are proved here. The machine
group's reasons never arise in an execution of any code: an owed end of life
is of an object that is recorded, live and has a walk. The unadmitted ones
never arise in a realized run: `controlMatches` admits no close and no tail
control, and no step owes an end of life to a receiver or reduces a cell.
`HandleStops.lean` proves the handles and takes the composition from the rows
and the releases alone.
-/

namespace Kernel
namespace Stops

variable {C P : Type} [Code C P] {c : C} {env : Env} {m : Machine P} {s : StrandId} {why : String}

/-- A stuck strand's execution goes on, and the strand has not completed. -/
theorem stuck_at (h : stepStrand c env m s = .stop (.stuck why)) :
    m.ended = none ∧ ∃ st, m.strand? s = some st ∧ st.completed = false ∧ m.exhausted env = false := by
  unfold stepStrand at h
  cases live : m.ended with
  | some v => simp [live] at h
  | none =>
    cases hs : m.strand? s with
    | none => simp [live, hs] at h
    | some st =>
      cases hc : st.completed with
      | true => simp [live, hs, hc] at h
      | false =>
        cases hx : m.exhausted env with
        | true => simp [live, hs, hc, hx] at h
        | false => exact ⟨rfl, st, rfl, hc, rfl⟩

omit [Code C P] in
/-- A reason of another part is none of chapter 7's. -/
theorem other {o : StopOwner} (ho : stuckOwner why = some .ownership) (h : stuckOwner why = some o)
    (ne : o ≠ .ownership) : False := by
  rw [ho] at h
  exact ne (Option.some.inj h).symm

omit [Code C P] in
theorem begin_reason {x : ObjId} (h : beginStatement m s x = .error why) : stuckOwner why = some .contexts := by
  unfold beginStatement at h
  split at h
  · split at h
    · cases h
    · cases h; decide +kernel
  · cases h; decide +kernel

omit [Code C P] in
/-- A control stuck for a reason of chapter 7's has a site. -/
theorem site_of_control {st : Strand P} {f : Frame P} {callers : List (Frame P)} {ctl : Control P}
    {accs : List Access} {eff : List Effect}
    (h : applyControl env m st f callers ctl accs eff = .stop (.stuck why))
    (ho : stuckOwner why = some .ownership) : ∃ site, controlSite ctl = some site := by
  cases ctl
  case goto => simp [applyControl] at h
  case call => simp [applyControl] at h
  case start => simp [applyControl] at h
  case join => simp [applyControl] at h
  case joinOne =>
    simp only [applyControl] at h
    split at h
    · cases h
    · cases h
      exact (other (o := .contexts) ho (by decide +kernel) (by decide)).elim
  case overlap =>
    simp only [applyControl] at h
    split at h <;> cases h
  case atomicBegin =>
    simp only [applyControl] at h
    split at h
    · cases h
      exact (other (o := .contexts) ho (by decide +kernel) (by decide)).elim
    · split at h
      · cases h
      · rename_i e he
        cases h
        exact (other ho (begin_reason he) (by decide)).elim
  case endExecution =>
    simp only [applyControl] at h
    split at h
    · cases h
      exact (other (o := .contexts) ho (by decide +kernel) (by decide)).elim
    · cases h
  all_goals exact ⟨_, rfl⟩

/-- Every stuck step whose reason is chapter 7's has a site. -/
theorem site_of_stop (h : stepStrand c env m s = .stop (.stuck why)) (ho : stuckOwner why = some .ownership) :
    ∃ site, siteAt c m s = some site := by
  obtain ⟨live, st, hs, hc, hx⟩ := stuck_at h
  simp only [stepStrand, live, hs, hc, hx, Bool.false_eq_true, ↓reduceIte] at h
  simp only [siteAt, hs]
  cases hp : st.pending with
  | cons p rest =>
    cases p with
    | release => exact ⟨_, rfl⟩
    | endOfLife => exact ⟨_, rfl⟩
    | drop => dsimp only; split <;> exact ⟨_, rfl⟩
  | nil =>
    simp only [hp] at h
    cases hm : st.mode with
    | joining => dsimp only; split <;> exact ⟨_, rfl⟩
    | host => exact ⟨_, rfl⟩
    | atomic => exact ⟨_, rfl⟩
    | run =>
      simp only [hm, rowStep] at h
      cases hf : st.frames with
      | nil =>
        simp only [hf] at h
        cases h
        exact (other (o := .contexts) ho (by decide +kernel) (by decide)).elim
      | cons f callers =>
        simp only [hf] at h
        cases hr : execRow st.reach (Code.rowAt c f.point f.act) m.store [] with
        | stuck w =>
          refine ⟨.row, ?_⟩
          simp only [hr]
        | ok store evs ctl =>
          have row := hr
          simp only [Strand.reach] at h row
          simp only [row] at h
          obtain ⟨site, at_⟩ := site_of_control h ho
          refine ⟨site, ?_⟩
          simp only [hr]
          exact at_

/-! ## What the machine keeps -/

omit [Code C P] in
/-- No control is an end of life. -/
theorem controlSite_life {ctl : Control P} : controlSite ctl ≠ some .endOfLife := by
  cases ctl <;> simp [controlSite]

/-- A strand at an end of life owes it first. -/
theorem life_pending {st : Strand P} (hs : m.strand? s = some st) (h : siteAt c m s = some .endOfLife) :
    ∃ o r rest, st.pending = .endOfLife o r :: rest := by
  simp only [siteAt, hs] at h
  cases hp : st.pending with
  | cons p rest =>
    cases p with
    | release => simp [hp] at h
    | endOfLife o r => exact ⟨o, r, rest, rfl⟩
    | drop => simp only [hp] at h; split at h <;> simp at h
  | nil =>
    simp only [hp] at h
    cases hm : st.mode with
    | joining => simp only [hm] at h; split at h <;> simp at h
    | host => simp [hm] at h
    | atomic => simp [hm] at h
    | run =>
      simp only [hm] at h
      split at h
      · cases h
      · split at h
        · simp at h
        · exact (controlSite_life h).elim

omit [Code C P] in
/-- The machine's reasons are given at an end of life alone. -/
theorem machine_site {site : StopSite} (h : siteGroup site why = .machine) :
    site = .endOfLife ∧ why ∈ machineReasons := by
  cases site <;> simp only [siteGroup] at h <;> (try cases h) <;> split at h <;> first | (cases h; done) | skip
  rename_i mem
  exact ⟨rfl, mem⟩

omit [Code C P] in
theorem walk_setObj_emit (x y : ObjId) (v : Obj) (ks : List EvKind) :
    ((m.setObj x v).emit s ks).walk? y = m.walk? y := by
  unfold Machine.walk?
  rw [show ((m.setObj x v).emit s ks).walks = m.walks from WalkOrder.emit_walks _ _ _]

omit [Code C P] in
/-- An end of life of a recorded, live object with a walk gives none of the
machine's reasons. -/
theorem life_reason {o : ObjId} {r : Option Place} {v : Obj} {w : Owned → List ObjId}
    (ho : m.obj? o = some v) (live : v.live = true) (hw : m.walk? o = some w)
    (h : endOfLife m s o r = .error why) : why ∉ machineReasons := by
  simp only [endOfLife, ho, live, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
  cases r with
  | none =>
    simp only [walk_setObj_emit, hw] at h
    cases h
  | some r =>
    simp only at h
    repeat' split at h
    all_goals first
      | (cases h; done)
      | (cases h; decide +kernel)

omit [Code C P] in
/-- What the pending step of an end of life is stuck for is its own reason. -/
theorem life_stuck {st : Strand P} {o : ObjId} {r : Option Place}
    (h : pendingStep m st (.endOfLife o r) = .stop (.stuck why)) :
    endOfLife m st.id o r = .error why := by
  simp only [pendingStep] at h
  split at h
  · cases h
  · rename_i e he
    cases h
    exact he

end Stops

open Stops

theorem machineStopsExcluded : MachineStopsExcluded := by
  intro C P _ c env m s why path ⟨step, _, site, hsite, hgroup⟩
  obtain ⟨rfl, mem⟩ := machine_site hgroup
  obtain ⟨live, st, hs, hc, hx⟩ := stuck_at step
  obtain ⟨o, r, rest, hp⟩ := life_pending hs hsite
  have found : st ∈ m.strands := List.mem_of_find?_eq_some hs
  obtain ⟨v, hv, _, alive⟩ := (reachableWellFormed C P c env m path).2.2.2.2.2.2 st found o r
    (by rw [hp]; exact List.mem_cons_self)
  obtain ⟨w, hw⟩ := (ObjectWalks.reached path).walk? hv
  simp only [stepStrand, live, hs, hc, hx, hp, Bool.false_eq_true, ↓reduceIte] at step
  exact life_reason hv alive hw (life_stuck step) mem

namespace Stops

section
variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : Realized C P Ty} {m : Machine P} {s : StrandId}
  {st : Strand P} {why : String}

/-- The control of a realized row is one the relation admits. -/
theorem row_control (reach : R.Reached m) (live : m.ended = none) (hs : m.strand? s = some st)
    (hp : st.pending = []) (hm : st.mode = .run) {f : Frame P} {callers : List (Frame P)}
    (hf : st.frames = f :: callers) {store : Store} {evs : List RowEvent} {ctl : Control P}
    (hr : execRow st.reach (Code.rowAt R.code f.point f.act) m.store [] = .ok store evs ctl) :
    (ctl.realizable || ctl.concurrent) = true := by
  have run : RunningFrame R.code R.env m s st f := ⟨reach.2.2.1, live, hs, hp, hm, callers, hf⟩
  obtain ⟨_, _, _, hz⟩ := realizes_at reach.1 run
  rw [hr] at hz
  exact stepRealizes_controls hz

omit [Code C P] [DecidableEq Ty] in
/-- The controls the relation admits have no site of the unadmitted group. -/
theorem control_admitted {ctl : Control P} (h : (ctl.realizable || ctl.concurrent) = true) {site : StopSite}
    (hsite : controlSite ctl = some site) : siteGroup site why ≠ .unadmitted := by
  cases ctl <;> simp [Control.realizable, Control.concurrent] at h <;> simp only [controlSite] at hsite <;>
    first
      | (cases hsite; done)
      | (cases hsite; simp only [siteGroup]; first | (intro e; cases e; done) | (split <;> (intro e; cases e)))

end

end Stops

theorem unadmittedStopsExcluded : UnadmittedStopsExcluded := by
  intro C P Ty _ _ R m s why premises ⟨step, _, site, hsite, hgroup⟩
  have reach := Realized.reached_of_premises premises
  obtain ⟨live, st, hs, hc, hx⟩ := stuck_at step
  have found : st ∈ m.strands := List.mem_of_find?_eq_some hs
  have shape := (reached_strands reach.1 reach.2.2.1).2.2 st found
  simp only [siteAt, hs] at hsite
  cases hp : st.pending with
  | cons p rest =>
    have head := pendingHeadOrigin C P Ty R m s st p rest reach live hs hp
    simp only [hp] at hsite
    cases p with
    | release =>
      cases hsite
      simp only [siteGroup] at hgroup
      split at hgroup <;> cases hgroup
    | drop a =>
      have none : st.frames = [] := head.1
      simp only [none, List.isEmpty_nil, ↓reduceIte] at hsite
      cases hsite
      simp [siteGroup] at hgroup
    | endOfLife o r =>
      cases hsite
      have quiet : r = none := head
      subst quiet
      simp only [stepStrand, live, hs, hc, hx, hp, Bool.false_eq_true, ↓reduceIte] at step
      have err := life_stuck step
      simp only [siteGroup] at hgroup
      split at hgroup
      · cases hgroup
      · rename_i out
        apply out
        simp only [endOfLife] at err
        repeat' split at err
        all_goals first
          | (cases err; done)
          | (cases err; decide +kernel)
  | nil =>
    simp only [hp] at hsite
    rcases shape.mode with hm | ⟨g, _, ids, next, _, hm, _⟩ | ⟨g, _, o, h, seen, next, _, hm, _⟩ | waits
    · simp only [hm] at hsite
      cases hf : st.frames with
      | nil => simp [hf] at hsite
      | cons f callers =>
        simp only [hf] at hsite
        cases hr : execRow st.reach (Code.rowAt R.code f.point f.act) m.store [] with
        | stuck w =>
          simp only [hr] at hsite
          cases hsite
          cases hgroup
        | ok store evs ctl =>
          simp only [hr] at hsite
          exact control_admitted (row_control reach live hs hp hm hf hr) hsite hgroup
    · simp only [hm, List.isEmpty_nil, ↓reduceIte] at hsite
      cases hsite
      cases hgroup
    · simp only [hm] at hsite
      cases hsite
      cases hgroup
    · obtain ⟨_, _, _, _, _, _, _, hm⟩ := waits
      simp only [hm] at hsite
      cases hsite
      cases hgroup

/-- Chapter 7 excludes its reasons once the rows, the handles, the releases and
the host's values exclude theirs. `ownershipStepsProgress_of_open`
(`HandleStops.lean`) gives it the handles and the host's values. -/
theorem ownershipStepsProgress_of (rows : RowStopsExcluded) (handles : HandleStopsExcluded)
    (releases : ReleaseStopsExcluded) (hosts : HostStopsExcluded) : OwnershipStepsProgress := by
  intro C P Ty _ _ R real holds consts free attempt headers transfers named states results keep quiet walks
    starts edges owners
    m s why path step owned
  have reach : R.Reached m := ⟨real, holds, path, consts⟩
  have premises : R.premises m := ⟨real, holds, path, ExitHistory.recording reach, free m path, consts⟩
  obtain ⟨site, hsite⟩ := site_of_stop step owned
  have stop : ∀ g, siteGroup site why = g → StopsAt R.code R.env m s why g := fun g hg =>
    ⟨step, owned, site, hsite, hg⟩
  cases hg : siteGroup site why with
  | rows => exact rows C P Ty R m s why premises attempt headers transfers named states (stop _ hg)
  | handles => exact handles C P Ty R m s why premises keep quiet walks starts (stop _ hg)
  | releases =>
    exact releases C P Ty R m s why premises attempt headers states results keep quiet walks starts edges owners
      (stop _ hg)
  | machine => exact machineStopsExcluded C P R.code R.env m s why path (stop _ hg)
  | hosts => exact (hosts C P Ty R m s premises headers states).1 why (stop _ hg)
  | unadmitted => exact unadmittedStopsExcluded C P Ty R m s why premises (stop _ hg)

end Kernel
