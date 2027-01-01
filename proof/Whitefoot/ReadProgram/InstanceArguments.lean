module

public import Whitefoot.ReadProgram.InstancesProof
public import Whitefoot.ReadProgram.LinkCapacity

/-! # The arguments of every instance of a program

The reader links the calls of each function of the bound unit without
generic parameters, selected as an entry or not. The modules' verdict covers
the same functions, so their instances need no entry either. -/

@[expose] public section

namespace Kernel.ReadProgram
open L3 L3.ViewProof L3.LinkCapacity

variable {g : Given} {p : Modules.Program} {sel : Modules.Select} {u : Modules.BoundUnit}

/-- An instance of the walk, decoded: its calls are requests of chapter 6,
and no constant in its arguments keeps a name. -/
def Decoded (g : Given) (p : Modules.Program) (i : Modules.Inst) : Prop :=
  ∃ j : L3.Instance, L3.ViewProof.Walked g.modules g.types p j ∧ L3.LinkCapacity.Plain j.args ∧ i = encoding.pack j

private theorem root_decoded (passed : ModulesPass g.modules g.types sel p u) {r : Modules.DeclRef}
    {f : Modules.FileId} {d : Modules.DeclView}
    (mem : (r, f, d) ∈ unitFunctions (p.typed g.modules g.types)) (empty : d.generic = false) :
    Decoded g p ⟨r, [], []⟩ := by
  unfold unitFunctions at mem
  rw [passed.raw.bound] at mem
  obtain ⟨m, hm, mem⟩ := List.mem_flatMap.mp mem
  obtain ⟨f', hf, mem⟩ := List.mem_flatMap.mp mem
  obtain ⟨d', hd, eq⟩ := List.mem_map.mp mem
  simp only [Prod.mk.injEq] at eq
  obtain ⟨rfl, rfl, rfl⟩ := eq
  obtain ⟨hd, test⟩ := List.mem_filter.mp hd
  obtain ⟨func, body⟩ := Bool.and_eq_true_iff.mp test
  have home := typed_unit passed.raw.bound passed.source hm
  obtain ⟨w, hw, name, kind, has, header⟩ := typed_source home (List.mem_filter.mp hf).1 hd
  have none : w.header.generics = [] := by
    rw [header]
    simpa [Modules.DeclView.generic] using empty
  refine ⟨L3.root (.decl m w.name), L3.ViewProof.Walked.root passed home hf hw
    (kind.trans (GeneratedProof.func_of_beq func)) (has.trans body) none,
    fun _ h => (List.not_mem_nil h).elim, ?_⟩
  rw [name]
  exact (encoding_faithful.1 _).symm

/-- Every instance the reader walks to is one the module checks cover. -/
theorem instances_decoded (passed : ModulesPass g.modules g.types sel p u) :
    ∀ i ∈ instancesOf g (p.typed g.modules g.types), Decoded g p i := by
  refine instances_all ?_ ?_
  · intro i h
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ((mem_dedup _ _).mp h)
    rcases List.mem_append.mp hr with entry | rest
    · have chosen : entryOf g (p.typed g.modules g.types) = some r := Option.mem_toList.mp entry
      obtain ⟨⟨s, f, d⟩, mem, test⟩ := List.any_eq_true.mp (Option.filter_eq_some_iff.mp chosen).2
      obtain ⟨same, empty⟩ := Bool.and_eq_true_iff.mp test
      obtain rfl : s = r := eq_of_beq same
      exact root_decoded passed mem (by simpa using empty)
    · obtain ⟨⟨s, f, d⟩, mem, rfl⟩ := List.mem_map.mp rest
      obtain ⟨mem, empty⟩ := List.mem_filter.mp mem
      exact root_decoded passed mem (by simpa using empty)
  · rintro _ ⟨i, walked, plain, rfl⟩ j hj
    obtain ⟨site, call⟩ := mem_succsOf.mp hj
    obtain ⟨k, request, rfl⟩ := (walked.calls passed j site).mp call
    refine ⟨k, walked.step passed request, ?_, rfl⟩
    obtain ⟨sc, a, defined, written, sub⟩ := request
    intro x hx v part
    exact substitutedPlain passed (walked.covered.scope defined) plain
      (.inl ⟨site, .inl written⟩) sub (.function _ _ _ _ hx part)

/-- Typing a declaration leaves its scope as it was. -/
theorem typeDecl_scope {pr : Modules.Params} {l3 : L3Params} {p : Modules.Program} {m : Modules.ModId}
    {f : Modules.FileId} {d : Modules.DeclView} {inv : Inventory} :
    (typeDecl (NameScope.of pr l3 p m f d) inv).2.sc = NameScope.of pr l3 p m f d := by
  obtain ⟨_, _, eq, _⟩ := (RootInstances.body (sc := NameScope.of pr l3 p m f d) (inv := inv) rfl).run
    ((headerFaults (TCtx.of (NameScope.of pr l3 p m f d) inv)).run {}).2
  exact congrArg TCtx.sc eq

#print axioms instances_decoded

end Kernel.ReadProgram
