import Whitefoot.DescribeProof.Forms.ObjectGoes
import Whitefoot.DescribeProof.Forms.RootsApart

/-!
# The first object of a returned list (part L8, #2123)

The slot for the first result is separate from all named roots at the
return statement. Its key has no position suffix and starts with a
character no parameter can use.
-/

namespace Kernel.FormsProof

open DescribeProof DescribeProof.RootTypes

theorem first_slot_reserved : ¬ OpenName "#list0" := by decide +kernel

private theorem first_key (name : String) (pos : SPos) : binderName name pos ≠ "#list0" := by
  intro eq
  have mem : '@' ∈ (binderName name pos).toList := by
    rw [binder_chars]
    exact List.mem_append_right _ List.mem_cons_self
  rw [eq] at mem
  exact absurd mem (by decide +kernel)

theorem first_slot_apart {R : Reader} {src : SourceProgram} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    {s : StrandId} {f : Frame SourcePt} {strand : Strand SourcePt} {fn : SourceFn} {s0 : Tree}
    {st0 : State (R.setting src)} {inputs : SValuation → Prop} (h : Here R src m prior s f strand fn s0 st0 inputs)
    (accepts : R.Accepts src) (reads : R.Reads src) (laws : StateLaws (R.setting src)) :
    ∀ r ∈ st0.roots, r.1 ≠ "#list0" := by
  intro r mem
  obtain ⟨wf, typed⟩ := (coded R src accepts reads laws h.mem).rows f.point h.named st0 h.state h.caller
  obtain ⟨ver, found⟩ := Option.isSome_iff_exists.1 (ExitProof.lookup_isSome_of_mem (b := r.2) mem)
  obtain ⟨ty, there⟩ := StateProof.Writes.version_typed wf found
  have want := typed r.1 ty (rootTyOf_some found there)
  by_cases slot : Slot r.1
  · obtain ⟨_, _, eq⟩ := slot
    rw [eq]
    exact first_key _ _
  rcases want.kind slot with bind | ⟨y, eq⟩ | ⟨_, _, _, eq⟩
  · rcases binding_root reads h.mem bind with param | ⟨_, _, eq, _⟩
    · intro same
      apply param_char reads h.mem param (c := '#') (by decide)
      rw [same]
      decide +kernel
    · rw [eq]
      exact first_key _ _
  · have mem : '^' ∈ (referentName y).toList := by
      rw [referentName, String.toList_append]
      exact List.mem_append_right _ (by decide +kernel)
    intro same
    rw [← eq, same] at mem
    exact absurd mem (by decide +kernel)
  · rw [eq]
    exact first_key _ _

end Kernel.FormsProof
