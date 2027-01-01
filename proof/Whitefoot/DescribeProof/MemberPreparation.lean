module

public import Whitefoot.DescribeProof.MemberHomes
public import Whitefoot.DescribeProof.RunLaunches
public import Whitefoot.DescribeProof.Since

/-!
# Reading references before an ordered launch

Preparation changes the caller tag but preserves the member of the
preparing frame. Thus the entire store has the same source reading, even
at entry places and bindings the row did not read.
-/

@[expose] public section


namespace Kernel.DescribeProof.MemberStacks

variable {m u : Machine SourcePt} {s : StrandId} {g : Frame SourcePt} {x : Strand SourcePt}

private theorem replaceTop (nd : (m.strands.map (·.id)).Nodup) (found : m.strand? s = some x)
    {fs : Frames} (frames : x.frames = g :: fs) {next : SourcePt} (inside : next.inside = g.point.inside)
    {y : Strand SourcePt} (id : y.id = x.id) (top : y.frames = {g with point := next} :: fs)
    (same : u.strands = (m.setStrand y).strands) : u.running = m.running := by
  have sid := StepWalk.found_id found
  unfold Machine.running
  rw [same]
  simp only [Machine.setStrand, List.flatMap_def, List.map_map]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro z hz
  by_cases eq : z.id = y.id
  · have here := strand?_of_nodup nd hz
    rw [eq, id, sid, found] at here
    have zx := Option.some.inj here
    subst z
    simp only [Function.comp_apply, id, beq_self_eq_true, ↓reduceIte, top, frames, runningMembers, inside]
  · simp only [Function.comp_apply, beq_eq_false_iff_ne.mpr eq, Bool.false_eq_true, ↓reduceIte]

variable {b : Started SiteCode} {env : Env} {site : SourceSite} {fn : SourceFn}

theorem Located.topHome {c : SiteCode} {fs : Frames} (h : Located c m)
    (mem : x ∈ m.strands) (head : x.frames = g :: fs) :
    ∀ n, viewNames m.running (.binding (homeIn g.point.inside g.act n) n) =
      .binding (reaching g.point.inside g.act) n := by
  intro n
  cases inside : g.point.inside with
  | none => exact h.fixed mem head inside n
  | some w =>
    obtain ⟨xs, ys, split, apart⟩ := h.running mem head inside
    have place := MemberSelections.home split apart n
    simp only [MemberAt.place, Place.binding, ↓reduceIte] at place
    exact congrArg Place.root place

theorem preparation (h : Located b.code m)
    (ready : Ready m s g) (found : m.strand? s = some x)
    (at_ : b.code.siteAt g.point = some site) (form : site.form = .run)
    (fn_ : b.code.base.source.fn? site.fn = some fn) (reads : site.ready fn g.point = false)
    (step : stepBy b env m s = some u) :
    u.store = m.store ∧ u.running = m.running ∧
    ∃ refs y fs, u.strand? s = some y ∧
      y.frames = {g with point := {g.point with caller := some (.launch none refs g.point.inside)}} :: fs ∧
      refs.map Prod.fst = usedRefs fn site.positions ∧
      MemberInputs.SavedRefs u.store (homeIn g.point.inside g.act) refs := by
  obtain ⟨live, z, hz, going, pending, mode, fs, frames⟩ := ready
  have zx := Option.some.inj (found.symm.trans hz)
  subst z
  obtain ⟨n, eff, raw, rfl⟩ := ConsumeKeeps.stepBy_commit step
  obtain ⟨_, _, room⟩ := stepStrand_next_shape raw
  rw [stepStrand_row live found going room pending mode] at raw
  unfold rowStep at raw
  rw [show ({ x with steps := x.steps + 1 } : Strand SourcePt).reach = x.reach from rfl] at raw
  simp only [frames] at raw
  split at raw
  · cases raw
  rename_i store events ctl ran
  have row : (Code.rowAt b g.point g.act : Row SourcePt) =
      siteRow b.code.base.params b.code.base.source site g.point g.act := RunLaunches.rowAt_site at_ g.act
  rw [row] at ran
  simp only [siteRow, fn_, form, reads, Bool.false_eq_true, ↓reduceIte] at ran
  obtain ⟨rfl, refs, rfl, names, values⟩ := Loop.prepared
    (k := fun rs => {g.point with caller := some (.launch none rs g.point.inside)}) ran
  simp only [applyControl] at raw
  injection raw with raw _
  subst raw
  let next : SourcePt := {g.point with caller := some (.launch none refs g.point.inside)}
  let y : Strand SourcePt := {x with steps := x.steps + 1, frames := {g with point := next} :: fs}
  have sid := StepWalk.found_id found
  have kept := Machine.afterRow_store m x.id m.store events
  refine ⟨kept, replaceTop h.inv.nd found frames (next := next) rfl
    (y := y) rfl rfl ?_, refs, y, fs, ?_, rfl, names, ?_⟩
  · change ((m.afterRow x.id m.store events).setStrand y).strands = _
    simp only [Machine.setStrand, Machine.afterRow_strands]
  · change ((m.afterRow x.id m.store events).setStrand y).strand? s = _
    apply FrameStep.strand?_setStrand_self _ (y := x) (show y.id = s from sid)
    unfold Machine.strand?
    rw [Machine.afterRow_strands]
    exact found
  · intro a ha
    have plain := h.straight x (List.mem_of_find?_eq_some found)
    change (m.afterRow x.id m.store events).store.root? _ = _
    rw [kept]
    rcases values a ha with empty | hit
    · cases empty
    rw [plain] at hit
    exact hit

theorem preparationReads {R : Reader} {src : SourceProgram} {before : List (Machine SourcePt)}
    (h : Located b.code m)
    (ready : Ready m s g) (found : m.strand? s = some x)
    (at_ : b.code.siteAt g.point = some site) (form : site.form = .run)
    (fn_ : b.code.base.source.fn? site.fn = some fn) (reads : site.ready fn g.point = false)
    (step : stepBy b env m s = some u) (f : Frame SourcePt) :
    let c := R.code src
    let v := u.asStatements c
    let v₀ := m.asStatements c
    let selected := R.ReadsRoot src v₀ (before.map (Machine.asStatements c)) s f
    (∀ r, selected r → v.store.root? r = v₀.store.root? r) ∧
      (∀ a n, selected (.binding a n) → (a ∈ v.store.acts ↔ a ∈ v₀.store.acts)) := by
  obtain ⟨store, running, _⟩ := preparation h ready found at_ form fn_ reads step
  have eq : (u.asStatements (R.code src)).store = (m.asStatements (R.code src)).store := by
    unfold Machine.asStatements
    split
    · exact store
    · simp only [Machine.asSource, store, running]
  dsimp only
  rw [eq]
  exact ⟨fun _ _ => rfl, fun _ _ _ => Iff.rfl⟩

#print axioms preparation
#print axioms preparationReads

end Kernel.DescribeProof.MemberStacks
