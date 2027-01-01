module

public import Whitefoot.ReadProgram.Remaining
public import Whitefoot.ReadProgram.AcceptedBindings
public import Whitefoot.SourceCopies

@[expose] public section


namespace Kernel.ReadProgram
attribute [local irreducible] project
variable {g : Given} {std : Modules.DirId} {p : SourceProgram}

theorem plain_target (ok : (reader g std).Accepts p)
    {caller : String} {off : Nat} {t : CallTarget}
    (found : ((reader g std).params p).target caller off = some t) :
    ∀ q ∈ t.params, PlainName q.1 := by
  intro q mem
  have clean := List.all_eq_true.mp (target_names ok found).2 q.1 (List.mem_map_of_mem mem)
  simp only [plainParam,Bool.and_eq_true,Bool.not_eq_true'] at clean
  apply Bool.eq_false_iff.mpr
  intro h
  have percent : q.1.startsWith "%" = true :=
    String.startsWith_string_iff.mpr (List.IsPrefix.trans (by decide) (String.startsWith_string_iff.mp h))
  simpa [machineName,percent] using clean.2

theorem reader_names (ok : (reader g std).Accepts p)
    (source : ∀ f ∈ ((reader g std).source p).fns, FnNames f)
    (names : namesFormed (project g p).calls.points.bodies.prog = true) :
    ReaderNames ((reader g std).params p) ((reader g std).source p) :=
  ⟨source,fun _ _ _ hit => plain_target ok hit,release ok,
    fun _ _ _ _ _ hit => remaining ok names hit⟩

end Kernel.ReadProgram
