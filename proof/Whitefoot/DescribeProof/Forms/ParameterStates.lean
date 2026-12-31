module

public import Whitefoot.DescribeProof.Forms.ParameterTransfers
public import Whitefoot.DescribeProof.KnownReferents.Proved
public import Whitefoot.DescribeProof.LedEntries

/-!
# Parameter observations at the source point (part L8, #2123)

Follow the same source walks as the known-referent proof. The extra
invariant also covers parameters passed by value, whose versions need
not be the versions at function entry.
-/

@[expose] public section


namespace Kernel.FormsProof.ParameterRoots

open StateProof StateProof.Extend DescribeProof DescribeProof.KnownReferents DescribeProof.Formed

variable {σ : StateSetting} {F : DescribeProof.KnownReferents.Fixes}

private theorem measured (laws : StateLaws σ) (sound : F.Sound) {s t : State σ}
    (before : HoldsAt F s) (m : RootTypes.Measured s t) : HoldsAt F t := by
  refine m (HoldsAt F) (fun a ha => ?_) before
  obtain ⟨w, g, inputs⟩ := ha
  obtain ⟨wf, good⟩ := good_measures laws sound w g
  exact ⟨wf, good, inputs.quiet w wf (readMeasures_more laws w).quiet⟩

theorem at_point {R : Reader} {src : SourceProgram} (accepts : R.Accepts src) (reads : R.Reads src)
    (laws : StateLaws (R.setting src)) {p : SPt} {st : State (R.setting src)}
    (state : R.stateAt src p = some st) {fn : SourceFn} (mem : fn ∈ (R.source src).fns)
    (named : p.fn = fn.name) : ParameterRoots st := by
  let G := sourceFixes ((R.params src).storage (R.source src)) (R.stateParams src)
  have all : ∀ f ∈ (R.source src).fns, p.fn = f.name → HoldsAt (G f) st := by
    refine (RootTypes.code_induction (acceptedCodeFormed R src accepts reads)
      (fun q s => ∀ f ∈ (R.source src).fns, q.fn = f.name → HoldsAt (G f) s)
      (fun q _ s h came f hf name => ?_) p st state).2.2
    have sound := source_sound accepts reads laws f hf
    obtain ⟨_, _, entry, _, placed, _⟩ := RootTypes.part_placed R src accepts reads laws hf
    have stay : ParamsStay (G f) := by
      rintro ⟨r, d⟩ known x param
      have same := LedAlike.descriptor_params reads hf entry (RootTypes.entry_formed placed entry)
        (root := r) (d := d) known
      exact (show x ∈ f.params from same ▸ (show x ∈ d.params from param))
    obtain ⟨i, listed⟩ := stated_entry reads h
    have I := (part_walks R src (source_walks R src accepts reads laws f hf) entry).1 _
      (in_part reads hf listed name)
    rw [into_entry (table_nodup R src reads) listed] at came
    cases i with
    | entry sig =>
      obtain ⟨w, g⟩ := good_entry laws came.1 I
      exact measured laws sound ⟨w, g, entry_parameters laws came.1⟩ came.2
    | step pos acts =>
      obtain ⟨_, _, ih, formed, m⟩ := came
      exact measured laws sound (steps laws sound stay I.2 (ih f hf I.1) formed) m
    | join j fk ins =>
      obtain ⟨fs, sts, formed, each, m⟩ := came
      refine measured laws sound (at_join laws sound formed fun t ht => ?_) m
      obtain ⟨x, hx, _, _, ih, ok, rfl⟩ := each t ht
      exact steps laws sound stay (I x hx).2 (ih f hf (I x hx).1) ok
    | header pos acts hd =>
      obtain ⟨_, _, _, ih, formed, headerOk, m⟩ := came
      have pre := steps laws sound stay I.1.2 (ih f hf I.1.1) formed
      exact measured laws sound (at_header laws sound (R.derives src) pre I.2 headerOk) m
    | continuation pos before info after =>
      obtain ⟨_, _, ih, h1, h2, h3, m⟩ := came
      have pre := steps laws sound stay I.2.1 (ih f hf I.1) h1
      exact measured laws sound (steps laws sound stay I.2.2 (at_call laws sound pre h2) h3) m
    | invariant pos acts inv site =>
      obtain ⟨_, _, ih, formed, m⟩ := came
      obtain ⟨w, g, inputs⟩ := steps laws sound stay I.2 (ih f hf I.1) formed
      obtain ⟨wf, good⟩ := good_invariant laws sound (R.derives src) w g inv site
      have quiet := RootTypes.invariant_quiet laws (R.derives src) w inv site
      exact measured laws sound ⟨wf, good, inputs.quiet w wf quiet.1⟩ m
  exact (all fn mem named).2.2

end Kernel.FormsProof.ParameterRoots
