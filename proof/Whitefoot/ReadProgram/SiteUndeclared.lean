module

public import Whitefoot.ReadProgram.OperationSpellings
public import Whitefoot.ReadProgram.Released
public import Whitefoot.ReadProgram.SourceProof
public import Whitefoot.SecondCaseState

/-!
# A scalar row names no function of the site's own reading [OP-17, HOST-1]

A callee that names a function of the source is that function and no row. A
site reads the contracts of the source's own declarations, each of which the
source lists as a function, and of one host function, whose path is no row's
spelling. So a row a callee resolves to is none of them (`siteUndeclared`).
-/

@[expose] public section


namespace Kernel.ReadProgram.Laws

private theorem exit_apart : OpFamily.ofSpelling? "std::process::exit_status" = none := by decide +kernel

theorem calleeUndeclared {hosts : List String} {src : Source} {path : List String} {row : String}
    (listed : ∀ d ∈ src.decls, d.prod = "fn_decl" → readFn d ∈ src.fns)
    (h : calleeAt hosts src path = .operation row) {o : Op} (family : OpFamily.ofSpelling? row = some (.op o)) :
    secondCaseDeclared src row = none := by
  have absent : src.fn? row = none := by
    unfold calleeAt at h
    repeat' first | contradiction | split at h
    cases h
    exact Option.not_isSome_iff_eq_none.mp (by assumption)
  have apart : row ≠ "std::process::exit_status" := by
    intro same
    rw [same, exit_apart] at family
    cases family
  have none_ : secondCaseDecl src row = none := by
    unfold secondCaseDecl
    refine List.find?_eq_none.2 fun d hd found => ?_
    obtain ⟨is, name⟩ := Bool.and_eq_true_iff.1 found
    exact List.find?_eq_none.1 absent _ (listed d hd (eq_of_beq is)) name
  have contract : secondCaseContract src row = none := by
    unfold secondCaseContract
    rw [none_]
    rfl
  unfold secondCaseDeclared
  rw [ite_eq_right (by simpa using apart), contract]
  rfl

/-- The built source lists each function it declares. -/
theorem source_listed {g : Given} {program : SourceProgram} :
    ∀ d ∈ (sourceOf g program).decls, d.prod = "fn_decl" → readFn d ∈ (sourceOf g program).fns := by
  intro d hd is
  unfold sourceOf at hd ⊢
  rw [assemble_fns]
  exact List.mem_map.2 ⟨d, List.mem_filter.2 ⟨hd, by simp [is]⟩, rfl⟩

private theorem inputsUndeclared (b : Built) (o : Outer) (sel : Selected) {path : List String} {row : String}
    (listed : ∀ d ∈ b.source.decls, d.prod = "fn_decl" → readFn d ∈ b.source.fns)
    (h : (rowInputs b o sel).callee b.source path = .operation row) {op : Op}
    (family : OpFamily.ofSpelling? row = some (.op op)) : secondCaseDeclared b.source row = none :=
  calleeUndeclared (hosts := (b.callables.filter (fun c : Callable => !c.bodied)).map Callable.name) listed h family

/-- **A row a callee of a read program resolves to is the name of no function a site declares.** -/
theorem siteUndeclared {g : Given} {program : SourceProgram} {r : Parallel}
    (read : readParallel g program = .ok r) :
    ∀ path row, r.code.base.params.callee r.built.source path = .operation row →
      ∀ o, OpFamily.ofSpelling? row = some (.op o) → secondCaseDeclared r.built.source row = none := by
  intro path row h o family
  obtain ⟨_, released⟩ := releases read
  rw [released] at h
  refine inputsUndeclared r.built r.outer (selectedOf r.built) ?_ h family
  rw [(parallelSource read).1]
  exact source_listed

#print axioms siteUndeclared

end Kernel.ReadProgram.Laws
