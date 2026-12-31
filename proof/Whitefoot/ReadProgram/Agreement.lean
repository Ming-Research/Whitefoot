module

public import Whitefoot.ReadProgram.HostWrites
public import Whitefoot.SuppliedConditions

@[expose] public section


namespace Kernel.ReadProgram
attribute [local irreducible] project
variable {g : Given} {std : Modules.DirId} {p : SourceProgram}

/-- Assemble both lookups at the same source offset. The outstanding
conditions concern formation and range kinds, the scope of invariants
after a close, and the contents of standard host interfaces. -/
theorem declaration_agreement (ok : (reader g std).Accepts p)
    {caller : String} {off : Nat} {t : CallTarget}
    {sig : EntrySig ((reader g std).setting p)} {ty : ((reader g std).setting p).Ty}
    {written : List ((reader g std).setting p).Ty}
    {d : DeclaredFn ((reader g std).setting p)}
    (found : ((reader g std).params p).target caller off = some t)
    (read : (reader g std).declaration p t.name = some (sig,ty,written))
    (decl : ((reader g std).stateParams p).declared t.name = some d)
    (formed : sig.formed = true)
    (ranges : ∀ q ∈ t.params, (sig.ranges.lookup q.1).isSome = (q.2 == .rangeRef))
    (close : t.closes = true → ∀ i state, ((reader g std).setting p).payloadField ty "Some" "value" = some (i,state) →
      carriedUnformed ((reader g std).setting p) state = [] ∧
      ∀ c ∈ ((reader g std).setting p).carries state,
        let clause := ((reader g std).setting p).carriedClause c
        RelSubst.StatedOver (fun y => y = clause.1 ∨ y ≠ "closed state" ∧ y ≠ sig.contract.result) clause.2)
    (host : ∀ fn writes ends, t.kind = .host fn writes ends →
      (∀ w ∈ ((reader g std).setting p).rowWrites t.name, w.2 = { path := [] }) ∧
      ∀ e ∈ sig.contract.ensures, ∀ u ∈ (e.atResult sig.contract.result).1.readUses, u.selection = none) :
    DeclarationAgrees (reader g std) p t sig ty written d := by
  obtain ⟨name,types,result,ctx⟩ := declaration_types ok found read decl
  obtain ⟨_,supplied,one,_⟩ := declaration_supplied ok read
  obtain ⟨_,hit,_,contract⟩ := selected_contract ok found read
  rw [decl] at hit
  cases hit
  refine ⟨formed,declaration_plain ok found,name,declaration_params ok found read decl,
    (selected_modes ok found read).2,declaration_referents ok read,ranges,
    ⟨result,Or.inl (ctx ▸ one)⟩,types,?_,ctx ▸ supplied,contract,
    fun h i s hs => (close h i s hs).2,fun h i s hs => (close h i s hs).1,
    fun _ k => supplied_entry ok found k,declaration_rows ok found read,?_⟩
  · rw [ctx]
    exact fun _ => Iff.rfl
  · intro fn writes ends kind
    obtain ⟨_,_,_,_,_,same,no,_⟩ := host_lookup ok found kind
    exact ⟨same,no,host_writes ok found kind,host _ _ _ kind⟩

end Kernel.ReadProgram
