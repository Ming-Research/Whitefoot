module

public import Whitefoot.DescribeProof.Forms.Start
public import Whitefoot.DescribeProof.StartedCalls
public import Whitefoot.StateProof.MeasuresBack

/-!
# An activation comes to its end by an edge that leaves the function (part L8, #2124)

Such an edge goes to no point of the rows. The symbolic code has an end for it,
whose state the edge's acts give (`exit_end`). So where the acts are taken from
the reading of the machine that executes the row, the run comes to that end
(`ends_at`): it is what `Reader.EndsAt` asks, once the arrival after the acts
holds what the machine holds after the row at what the reference parameters
refer to, counts their references as the machine does, and has the returned
value at the name the edge gives it.
-/

@[expose] public section


namespace Kernel

namespace FormsProof

open DescribeProof

variable {R : Reader} {src : SourceProgram} {m : Machine SourcePt} {prior : List (Machine SourcePt)} {s : StrandId}
  {f : Frame SourcePt} {strand : Strand SourcePt} {fn : SourceFn} {s0 : Tree} {st0 : State (R.setting src)}
  {inputs : SValuation → Prop}

/-- A point given a tag and none again is itself, where it had none. -/
theorem untagged {p : SPt} (none_ : p.tag = "") (tag : String) : { { p with tag } with tag := "" } = p := by
  obtain ⟨_, _, _, _⟩ := p
  dsimp only at none_
  subst none_
  rfl

/-- An edge that ends the activation where it stands gives the code an end,
which names the value the edge returns and has the state the edge's acts
make. -/
theorem exit_end (h : Here R src m prior s f strand fn s0 st0 inputs) (accepts : R.Accepts src) (reads : R.Reads src)
    {e : SymEdge (R.setting src)}
    {x : SymExit} (mem : e ∈ symEdgesOf (R.params src) (R.stateParams src) (R.source src) fn f.point)
    (leaves : e.exit = some x) (noCall : e.call = none) :
    ∃ y ∈ (R.symbolic src).exits, { y.point with tag := "" } = SPt.of f.point ∧ y.value = x.value ∧
      SymCode.into (R.symbolic src) y.point = .step (SPt.of f.point) e.acts := by
  obtain ⟨g, hg, named, t0, stands, edge⟩ := Formed.point_edge accepts reads h.caller h.state
  have same : g = fn := Formed.same_of_nodup_map reads.functionKeys g hg fn h.mem (named.symm.trans h.named)
  subst same
  have same : t0 = s0 := Option.some.inj (stands.symm.trans h.stands)
  subst same
  obtain ⟨e0, he0, at_⟩ := edge
  have from_ : e.src = f.point := ((Formed.symEdges_fine _ _ _).2.1 e mem).1
  have reached : (reachable (entryOf g)
        (fnEdges (R.params src) (R.stateParams src) (R.source src) g).2).contains e0.src = true ∧
      e0 ∈ (Formed.fnPoints g).flatMap (symEdgesOf (R.params src) (R.stateParams src) (R.source src) g) := by
    rcases he0 with he | he <;>
      · obtain ⟨mem, there⟩ := List.mem_filter.1 he
        rw [Formed.fnEdges_eq] at mem
        exact ⟨there, (List.mem_filter.1 mem).1⟩
  obtain ⟨pt, point, here⟩ := List.mem_flatMap.1 reached.2
  have point : f.point ∈ Formed.fnPoints g := by
    rw [← at_, show e0.src = pt from ((Formed.symEdges_fine _ _ _).2.1 e0 here).1]
    exact point
  have ending : e ∈ Formed.exitEdges (R.params src) (R.stateParams src) (R.source src) g := by
    refine List.mem_filter.2 ⟨?_, by rw [from_, ← at_]; exact reached.1⟩
    rw [Formed.fnEdges_eq]
    exact List.mem_filter.2 ⟨List.mem_flatMap.2 ⟨f.point, point, mem⟩, by rw [leaves]; rfl⟩
  have made : e.exitPoints = some
      ([({ SPt.of e.src with tag := s!"exit {e.k}" }, .step (SPt.of e.src) e.acts)],
        { point := { SPt.of e.src with tag := s!"exit {e.k}" }, value := x.value, info := x.info,
          arrive := e.arrive none }) := by
    unfold SymEdge.exitPoints
    rw [leaves, noCall]
    rfl
  have free : (SPt.of e.src).tag = "" := congrArg SPt.tag (SPt.of_plain (by rw [from_]; exact h.caller))
  have into : SymCode.into (R.symbolic src) { SPt.of e.src with tag := s!"exit {e.k}" } =
      .step (SPt.of e.src) e.acts := by
    refine Formed.into_entry (Formed.table_nodup R src reads) ?_
    rw [Formed.symbolic_table]
    refine List.mem_flatMap.2 ⟨g, hg, ?_⟩
    show _ ∈ (Formed.partOf R src g).table
    obtain ⟨settled, sig, entry, table, _⟩ := Formed.part_built R src reads g hg
    rw [table, Formed.buildFn_table _ _ _ g settled entry]
    exact List.mem_append_right _
      (List.mem_flatMap.2 ⟨_, List.mem_filterMap.2 ⟨e, ending, made⟩, List.mem_singleton.2 rfl⟩)
  rw [← from_]
  let y : ExitPoint (R.setting src) :=
    { point := { SPt.of e.src with tag := s!"exit {e.k}" }, value := x.value, info := x.info,
      arrive := e.arrive none }
  refine ⟨y, ?_, untagged free s!"exit {e.k}", rfl, into⟩
  rw [Formed.symbolic_exits]
  refine List.mem_flatMap.2 ⟨g, hg, ?_⟩
  show _ ∈ (Formed.partOf R src g).exits
  obtain ⟨settled, exits⟩ := Formed.part_exits R src g
  obtain ⟨sig, entry, _⟩ := reads.entry g hg
  rw [exits]
  unfold buildFn
  rw [entry]
  exact List.mem_map.2 ⟨_, List.mem_filterMap.2 ⟨e, ending, made⟩, rfl⟩

/-- The activation is at the end `y` once the acts of its edge are taken from
the reading, and reads there what the machine `atEnd` holds.

- `kept`: the acts place no parameter anew, and where one was given a reference
  the arrival has at each place of it what the machine holds, and counts it as
  valid where the machine does.
- `value`: the name the end gives the returned value has it in the state the
  acts make. The end's own state adds the measures its relations read
  (`State.readMeasures`), which changes no value. -/
theorem ends_at (h : Here R src m prior s f strand fn s0 st0 inputs) (laws : StateLaws (R.setting src))
    (accepts : R.Accepts src) (reads : R.Reads src) {y : ExitPoint (R.setting src)}
    (there : y ∈ (R.symbolic src).exits) (at_ : { y.point with tag := "" } = SPt.of f.point)
    {acts : List (Act (R.setting src))}
    (into : SymCode.into (R.symbolic src) y.point = .step (SPt.of f.point) acts)
    {a : ArrivalAt (R.setting src)} {out : SValuation → Prop}
    (taken : ActsTaken (R.setting src) st0 acts (R.reading src m prior s f) a inputs out)
    (formed : st0.actsFormed acts = true) {rs : List Owned} {atEnd : Machine SourcePt}
    (kept : ∀ start sig, SymCode.into (R.symbolic src) start = .entry sig → start.fn = f.point.fn →
      ∀ x ∈ sig.params.map (·.1), (∀ act ∈ acts, placed act ≠ some x) ∧
        ∀ p held, a.place x = some p → a.entry.get? p = some held → (∀ w, held ≠ .owned w) →
          (∀ q ∈ heldPlaces held, a.store.get? q = atEnd.store.get? q) ∧
            (R.setting src).refValid a.history (.binding f.act (entryName x)) =
              (R.setting src).refValid (R.history src atEnd.trace) (.binding f.act (entryName x)))
    (value : ∀ v, out v → CoversUnder (R.setting src) (st0.applyAll acts) a v →
      contentIn (evalAll (R.setting src) v (st0.applyAll acts)) ((st0.applyAll acts).canon y.value) =
        some (.owned (packResults rs))) :
    R.EndsAt src m prior s f rs atEnd := by
  obtain ⟨entry, _, place⟩ := acts_keep laws taken h.wellFormed formed h.admits
  have step : SymStep (R.symbolic src) (R.derives src) (SPt.of f.point) (R.reading src m prior s f) inputs y.point a
      out := .step _ _ acts st0 _ _ _ _ into h.state taken
  have run : R.Run src y.point a out := SymRun.step _ _ acts st0 _ _ _ _ into h.state (traced_run h.walked.traced) taken.edge
  refine ⟨y, there, at_, a, out, .inl (.along _ _ _ _ _ _ _ h.walked.traced step run),
    ⟨entry, fun start sig begins same x param => ?_⟩, fun st state v holds covers => ?_⟩
  · obtain ⟨off, rest⟩ := kept start sig begins same x param
    exact ⟨place x off, rest⟩
  · have made := state_made (Formed.ordered R src accepts reads) state
    rw [into] at made
    have made : ((R.stateAt src (SPt.of f.point)).map (·.applyAll acts)).map State.readMeasures = some st := made
    rw [h.state] at made
    obtain rfl : (st0.applyAll acts).readMeasures = st := Option.some.inj made
    have formed := (StateProof.Identities.acts_ok laws acts st0 h.wellFormed formed).2
    exact (Grows.measures laws formed).holds (fun _ _ => rfl)
      (value v holds (StateProof.Extend.measured_covers laws formed covers))

end FormsProof

end Kernel
