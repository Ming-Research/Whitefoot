import Whitefoot.TypeProof.Instances

/-! # Written cycles in one module (L3, part 13a)

A use can read arguments in a binding's record or a member in its
interface. Each change of scope follows a module dependency. Only the
two ends of a written arc need to belong to the bound unit.
-/

namespace Kernel
namespace L3.WrittenCycles

open Modules (ModId DeclRef DeclView FileId Site Params Reaches DependsOn)

variable {p : Modules.Program} {m n k : ModId} {pr : Params} {f : FileId}
  {dom : Modules.Domain} {name : String} {d : DeclView} {q : Modules.Path}
  {sc : NameScope} {pt : Point} {s : Site}

/-! ## From TYPE-6 and MOD-5 to a module's row -/

private theorem alias_decl {a : Modules.AliasView}
    (h : Modules.aliasTarget p m f a = .target (.decl (.decl n name) d)) :
    p.mayName m n = true := by
  simp only [Modules.aliasTarget] at h
  repeat' split at h
  all_goals cases h
  all_goals grind only

private theorem resolve_name_decl {x : String}
    (h : Modules.resolveName pr p m f dom x = some (.decl (.decl n name) d)) :
    p.mayName m n = true := by
  unfold Modules.resolveName at h
  split at h
  · split at h
    · rename_i t ht
      split at h <;> cases h
      exact alias_decl ht
    · contradiction
  · split at h
    · cases h
      simp [Modules.Program.mayName]
    · split at h <;> contradiction

private theorem resolve_path_decl
    (h : Modules.resolvePath pr p m f dom q = some (.decl (.decl n name) d)) :
    p.mayName m n = true := by
  unfold Modules.resolvePath at h
  split at h
  · exact resolve_name_decl h
  · split at h
    · split at h
      · obtain ⟨_, _, e⟩ := Option.map_eq_some_iff.mp h
        cases e
        assumption
      · contradiction
    · contradiction

private theorem lookup_decl (res : LookupExtendsResolve) {u : NameUse} {c : DeclClass}
    (h : lookup sc u = .ok (.target (.decl (.decl n name) d) c)) :
    sc.p.mayName sc.m n = true := by
  have hr := res sc u _ _ h
  split at hr
  · obtain ⟨_, _, hp⟩ := hr
    exact resolve_path_decl hp
  · rcases hr with ⟨_, _, hn⟩ | extra
    · exact resolve_name_decl hn
    · grind only

end L3.WrittenCycles
end Kernel
