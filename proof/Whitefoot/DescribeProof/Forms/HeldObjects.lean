module

public import Whitefoot.DescribeProof.EndedStates
public import Whitefoot.DescribeProof.KnownReferents.AtomicSyntax

/-!
# The objects a strand holds are those its statement names (part L8, #2123)

Where an atomic statement is open, the strand holds the objects it last began the
statement on. The reading places the root of each name at the state of one of them,
and each of them is the object of some name (`held_named`). Two names may have one
object [SHARE-2].
-/

@[expose] public section


namespace Kernel

open ReadyArrivalsProof

namespace FormsProof

open DescribeProof DescribeProof.AtomicPoints DescribeProof.Began DescribeProof.EndedStates

/-- Names each placed at the state of an object, with those objects. -/
private theorem with_objects {α : Type} {name : α → String} {place : String → Option Place} {held : List ObjId} :
    ∀ ts : List α, (∀ z ∈ ts, ∃ i ∈ held, place (name z) = some ⟨.state i, []⟩) →
      ∃ bs : List (String × ObjId), bs.map (·.1) = ts.map name ∧
        ∀ c ∈ bs, c.2 ∈ held ∧ place c.1 = some ⟨.state c.2, []⟩
  | [], _ => ⟨[], rfl, fun _ mem => absurd mem List.not_mem_nil⟩
  | z :: ts, each => by
    obtain ⟨i, inside, at_⟩ := each z List.mem_cons_self
    obtain ⟨bs, names, all⟩ := with_objects ts fun y mem => each y (List.mem_cons_of_mem _ mem)
    refine ⟨(name z, i) :: bs, by rw [List.map_cons, List.map_cons, names], fun c mem => ?_⟩
    rcases List.mem_cons.1 mem with rfl | mem
    · exact ⟨inside, at_⟩
    · exact all c mem

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}

/-- Where the atomic statement at `b` is open, its roots are placed at the states of
just the objects the strand holds. -/
theorem held_named {w : Witness R} {permits : HostPermits} (h : DescribePremises w permits src env start received)
    (covered : StepStaysCovered) (free : RaceFreeRuns (R.started src start received) env) {m : Machine SourcePt}
    {prior : List (Machine SourcePt)} (so : DescribedSoFar (R := R) src env start received m prior) {s : StrandId}
    {f : Frame SourcePt} (ready : Ready m s f) {strand : Strand SourcePt} (at_ : m.strand? s = some strand)
    {fn : SourceFn} (fn_ : (R.source src).fn? f.point.fn = some fn) (mem : fn ∈ (R.source src).fns)
    (named : f.point.fn = fn.name) {b : SPos} {t : Tree}
    (opened : DescribeProof.AtomicPoints.Open fn.body b f.point.pos f.point.phase)
    (stands : stmtAt fn.body b = some t) (kind : t.stmt.prod = "atomic_stmt")
    (inside : AtomicInside.Inside b (f.point.pos, f.point.phase)) :
    ∃ bs : List (String × ObjId), bs ≠ [] ∧
      bs.map (·.1) = (atomicTargets t.stmt).map (fun z => referentName (binderName z.1 (b ++ [0]))) ∧
      (∀ c ∈ bs, ∃ x, c.1 = referentName (binderName x (b ++ [0]))) ∧
      (∀ i, i ∈ strand.holding ↔ i ∈ bs.map (·.2)) ∧
      ∀ c ∈ bs, (R.reading src m prior s f).place c.1 = some ⟨.state c.2, []⟩ := by
  obtain ⟨_, strand', look, _, _, mode, callers, frames⟩ := id ready
  obtain rfl := Option.some.inj (at_.symm.trans look)
  have tops := (keeps covered prior m (h.runsAt free (newest_reached so.execution)).toLandsAt so strand (List.mem_of_find?_eq_some look)).tops
  rw [frames, mode, targets_run] at tops
  have began : LastBegan (R.code src) prior f.act b strand.holding :=
    (tops.held _ List.mem_cons_self b ⟨fn, fn_, opened⟩).1
  have each : ∀ z ∈ atomicTargets t.stmt, ∃ i ∈ strand.holding,
      (R.reading src m prior s f).place (referentName (binderName z.1 (b ++ [0]))) = some ⟨.state i, []⟩ := by
    rintro ⟨x, target⟩ hz
    obtain ⟨i, place, os, store, last, held, _⟩ := placed_inside (h.runsAt free (newest_reached so.execution)).toLandsAt covered so ready fn_ stands kind hz inside
    have same : strand.holding = os := began.one ⟨store, last⟩
    exact ⟨i, same ▸ held, place⟩
  obtain ⟨bs, names, all⟩ := with_objects _ each
  have name_of : ∀ c ∈ bs, ∃ x, c.1 = referentName (binderName x (b ++ [0])) := by
    intro c inside
    have there : c.1 ∈ bs.map (·.1) := List.mem_map_of_mem inside
    rw [names] at there
    obtain ⟨z, _, eq⟩ := List.mem_map.1 there
    exact ⟨z.1, eq.symm⟩
  refine ⟨bs, ?_, names, name_of, fun i => ⟨fun held => ?_, fun there => ?_⟩, fun c mem => (all c mem).2⟩
  · rintro rfl
    exact KnownReferents.handle_named h.reads mem stands kind (List.map_eq_nil_iff.1 names.symm)
  · obtain ⟨x, target, store, targets, latest, bound⟩ :=
      target_for (h.runsAt free (newest_reached so.execution)) covered so ready began held mem named stands kind
    obtain ⟨i', place, _, _, last, _, get⟩ := placed_inside (h.runsAt free (newest_reached so.execution)).toLandsAt covered so ready fn_ stands kind targets inside
    have same : i = i' := by
      obtain rfl := (latest.one last).1
      cases bound.symm.trans get
      rfl
    have there : referentName (binderName x (b ++ [0])) ∈ bs.map (·.1) := by
      rw [names]
      exact List.mem_map.2 ⟨(x, target), targets, rfl⟩
    obtain ⟨c, inside, eq⟩ := List.mem_map.1 there
    have at_ := (all c inside).2
    rw [eq] at at_
    have both := at_.symm.trans place
    rw [same]
    refine List.mem_map.2 ⟨c, inside, ?_⟩
    simpa using both
  · obtain ⟨c, inside, rfl⟩ := List.mem_map.1 there
    exact (all c inside).1

end FormsProof

end Kernel
