module

public import Whitefoot.DescribeProof.Expressions.TargetReads
public import Whitefoot.DescribeProof.KnownReferents.Proved
public import Whitefoot.RowActsStatements.Common
public import Whitefoot.DescribeProof.RootTypes.Proved

/-!
# A range parameter's version lists its elements wherever an edge is taken up to

`FormsProof.RunsListed` is what a read through a range parameter takes of the
state (`FoundReads.lean`, `LaterReads.lean`). The root a projection names is a
parameter's referent, its entry says that the parameter is a range, and
every later version of the root keeps the entry's type (`sourceRootsTyped`). So
it follows from the reading of the entries alone (`StateReading.listed`).
-/

@[expose] public section


namespace Kernel

open DescribeProof DescribeProof.KnownReferents StateProof

section Listed

variable {σ : StateSetting} {source : Source} {prm : RowParams} {sp : SourceStateParams σ}
  {bound : List (String × Owned)} {f : SourceFn} {sig : EntrySig σ} {st : State σ}

/-- Where the state knows the parameters' referents as the entry does, and its roots have
the source's types, the version of an ordinary range parameter's referent lists the elements
the parameter captured. -/
theorem runs_listed_of (reads : StateReading source prm sp bound) (hf : f ∈ source.fns) (entry : sp.entry f = some sig)
    (formed : sig.formed = true) (wf : StateProof.Extend.WF st)
    (good : KnownReferents.Good (sourceFixes sp f) st) {pos : SPos} {phase : Nat}
    (typed : RootTypes.Typed (RootTypes.Want prm sp source f pos phase) st) : FormsProof.RunsListed σ st := by
  obtain ⟨sig', entry', _, names, _⟩ := reads.entry f hf
  cases entry.symm.trans entry'
  obtain ⟨rootTy, pageTy, pages, given⟩ := reads.types.expressions f hf
  have typed := RootTypes.roots_typed reads hf ⟨pages, given⟩ wf typed
  intro root ref ver ty project current type
  obtain ⟨d, formal, mode, _⟩ := projection_formal project
  rw [formal_known wf, good.known] at formal
  have known := mem_of_lookup _ formal
  rw [(source_entry reads hf entry).known, (entryRoots_shape formed).known] at known
  obtain ⟨⟨x, t, isRef⟩, listed, eq⟩ := List.mem_map.1 known
  obtain ⟨mem, isTrue⟩ := List.mem_filter.1 listed
  obtain rfl : isRef = true := isTrue
  cases eq
  have param := List.mem_reverse.1 mem
  have binding : x ∈ bindingRoots f := by
    unfold bindingRoots
    apply List.mem_append_left
    rw [← names]
    exact List.mem_map.2 ⟨_, param, rfl⟩
  have referent := typed.referents x binding _ (.inl rfl) ver current
  rw [type, given.parameter entry param] at referent
  exact reads.listed f hf sig entry formed x t ty param mode referent.symm

end Listed

/-- At every place an edge of the code is taken up to, from the point or after a
call in it, the version of an ordinary range parameter's referent lists the elements
the parameter captured. -/
theorem transfer_runs {R : Reader} {src : SourceProgram} {frame : Frame SourcePt}
    {initial : State (R.setting src)} {all done rest : List (Act (R.setting src))} {f : SourceFn}
    (accepts : R.Accepts src) (reads : R.Reads src) (laws : StateLaws (R.setting src))
    (fn : (R.source src).fn? frame.point.fn = some f)
    (transfer : (SPt.of frame.point, some initial, all) ∈ (R.symbolic src).transfers (R.derives src))
    (split : all = done ++ rest) :
    FormsProof.RunsListed (R.setting src) (initial.applyAll done) := by
  have hf : f ∈ (R.source src).fns := List.mem_of_find?_eq_some fn
  have nameEq : (SPt.of frame.point).fn = f.name := (RootTypes.named_fn fn).symm
  obtain ⟨wf, good⟩ := good_along (G := sourceFixes (R.stateParams src)) accepts reads laws
    (source_sound accepts reads laws) (source_walks R src accepts reads laws) hf _ initial _ done _ transfer nameEq split
  obtain ⟨_, sig, entry, _, placed, _⟩ := RootTypes.part_placed R src accepts reads laws hf
  obtain ⟨_, typed⟩ := (RootTypes.coded R src accepts reads laws hf).along _ initial _ done _ transfer nameEq split
  exact runs_listed_of reads hf entry (RootTypes.entry_formed placed entry) wf good typed

theorem OnEdge.runs_listed {R : Reader} {src : SourceProgram} {m : Machine SourcePt}
    {prior : List (Machine SourcePt)} {s : StrandId} {frame : Frame SourcePt}
    {st : State (R.setting src)} {a : ArrivalAt (R.setting src)} {inputs : SValuation → Prop}
    {acts : List (Act (R.setting src))} {f : SourceFn}
    (edge : OnEdge R src m prior s frame acts st a inputs)
    (accepts : R.Accepts src) (reads : R.Reads src) (laws : StateLaws (R.setting src))
    (fn : (R.source src).fn? frame.point.fn = some f) :
    FormsProof.RunsListed (R.setting src) st := by
  obtain ⟨_, _, done, rest, _, transfer, rfl, _, _⟩ := edge
  exact transfer_runs accepts reads laws fn transfer (List.append_assoc done acts rest)

end Kernel
