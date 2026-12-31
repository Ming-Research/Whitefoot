module

public import Whitefoot.DescribeProof.KnownReferents.Statements

/-!
# A binding with a known referent keeps its version (part L8, #2193)

The walks expose the declaration and version to other proofs, including
the agreement of root keys. The state invariant also holds at prefixes
ending between the formation of a reference and its declaration.
-/

@[expose] public section


namespace Kernel
namespace DescribeProof.KnownReferents

theorem source_walks (R : Reader) (src : SourceProgram) (accepts : R.Accepts src)
    (reads : R.Reads src) (laws : StateLaws (R.setting src)) :
    ∀ f ∈ (R.source src).fns,
      FnWalks (sourceFixes ((R.params src).storage (R.source src)) (R.stateParams src) f) (R.params src) (R.stateParams src) (R.source src) f := by
  intro f hf
  obtain ⟨_, _, entry, _, placed, _⟩ := RootTypes.part_placed R src accepts reads laws hf
  have formed := RootTypes.entry_formed placed entry
  exact fn_walks reads hf (known_param reads hf entry formed) (statement_walks reads hf entry formed)

end DescribeProof.KnownReferents

open DescribeProof.KnownReferents in
theorem referentsKnown : ReferentsKnown := by
  intro R src accepts reads laws f hf p st acts pre post mem fn eq r root ver refer found
  have S := source_sound accepts reads laws
  obtain ⟨w, g⟩ := good_along (G := sourceFixes ((R.params src).storage (R.source src)) (R.stateParams src)) accepts reads laws S
    (source_walks R src accepts reads laws) hf p st acts pre post mem fn eq
  exact Good.whole (S f hf) w g (r := r) (R := root) ⟨p.pos, refer⟩ found

end Kernel
