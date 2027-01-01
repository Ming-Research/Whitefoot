module

public import Whitefoot.Modules.GraphFacts
public import Whitefoot.TypeProof.CallArguments
public import Whitefoot.TypeProof.EntryViews
public import Whitefoot.ReadProgram.CallRecords

/-! # The definition files of the instances in the program walk -/

@[expose] public section

namespace Kernel.ReadProgram

open Modules (Program BoundUnit FunctionDeclared Inst)

private theorem unit_declared {p : Program} {u : BoundUnit} (bound : Modules.boundUnit p = .ok u)
    {x : Modules.DeclRef × Modules.FileId × Modules.DeclView} (mem : x ∈ unitFunctions p) :
    FunctionDeclared p u.modules x.1 := by
  unfold unitFunctions at mem
  rw [bound] at mem
  obtain ⟨m, hm, files⟩ := List.mem_flatMap.mp mem
  obtain ⟨f, hf, decls⟩ := List.mem_flatMap.mp files
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp decls
  obtain ⟨inside, body⟩ := List.mem_filter.mp hd
  have kind := L3.GeneratedProof.func_of_beq (Bool.and_eq_true_iff.mp body).1
  have listed : (f,d) ∈ moduleDecls p m :=
    List.mem_flatMap.mpr ⟨f, (List.mem_filter.mp hf).1, List.mem_map.mpr ⟨d, inside, rfl⟩⟩
  refine ⟨hm, ?_⟩
  let headers := (moduleDecls p m).filter fun y =>
    Modules.isInterface y.1 && !p.isBundleModule m && y.2.kind == .func
  cases found : headers.any (·.2.name == d.name) with
  | false =>
    refine ⟨(f,d), List.mem_filter.mpr ⟨listed, ?_⟩, kind, rfl⟩
    unfold headers at found
    simp [found]
  | true =>
    obtain ⟨y, hy, same⟩ := List.any_eq_true.mp found
    obtain ⟨all, test⟩ := List.mem_filter.mp hy
    obtain ⟨pair, fn⟩ := Bool.and_eq_true_iff.mp test
    exact ⟨y, List.mem_filter.mpr ⟨all, by simp [(Bool.and_eq_true_iff.mp pair).1]⟩,
      L3.GeneratedProof.func_of_beq fn, eq_of_beq same⟩

private theorem root_declared {g : Given} {p : Program} {u : BoundUnit}
    (bound : Modules.boundUnit p = .ok u) (i : Inst) (mem : i ∈ roots g p) :
    i.fns = [] ∧ FunctionDeclared p u.modules i.fn := by
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ((L3.mem_dedup _ _).mp mem)
  refine ⟨rfl, ?_⟩
  rcases List.mem_append.mp hr with entry | other
  · have chosen : entryOf g p = some r := Option.mem_toList.mp entry
    unfold entryOf at chosen
    obtain ⟨⟨b,f,d⟩, hb, good⟩ := List.any_eq_true.mp (Option.filter_eq_some_iff.mp chosen).2
    have eq : b = r := eq_of_beq (Bool.and_eq_true_iff.mp good).1
    subst b
    exact unit_declared bound hb
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp other
    exact unit_declared bound (List.mem_filter.mp hx).1

theorem instance_declared {g : Given} {src : SourceProgram} {u : BoundUnit} {sel : Modules.Select}
    (passed : L3.ModulesPass g.modules g.types sel (ReadRecords.readProgram src) u)
    {i : Inst} (mem : i ∈ (partsOf g src).instances) :
    FunctionDeclared (typedProgram g src) u.modules i.fn := by
  change i ∈ (walk g (typedProgram g src)).1.map Prod.fst at mem
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp mem
  exact Modules.closure_declared (pr := g.modules) (fuel := g.fuel)
    (qs := List.range (roots g (typedProgram g src)).length) passed.raw.bound (L3.CallArguments.typed_calls passed)
    (root_declared (g := g) passed.raw.bound) hx

private theorem callable_instance {g : Given} {src : SourceProgram} {name : String} {c : Callable}
    (found : (builtOf g src).callable? name = some c) : c.inst ∈ (partsOf g src).instances := by
  have mem : c ∈ (builtOf g src).callables := List.mem_of_find?_eq_some found
  unfold builtOf at mem
  dsimp only at mem
  obtain ⟨i, hi, made⟩ := List.mem_filterMap.mp mem
  obtain ⟨⟨m,f,d⟩, _, made⟩ := Option.bind_eq_some_iff.mp made
  dsimp only at made
  unfold callableAt at made
  split at made
  · cases made
    exact hi
  · cases made

/-- The record body and the walk use the same caller instance. Its file
belongs to the implementation records of that instance's module. -/
theorem RecordBody.caller_file {g : Given} {src : SourceProgram} {f : SourceFn} {r : RecordBody}
    (record : recordBody (builtOf g src) f = some r) :
    r.caller.inst ∈ (partsOf g src).instances ∧
    r.scope.f ∈ (ReadRecords.readProgram src).recordsOf r.scope.m ∧
    ∃ name, r.caller.inst.fn = .decl r.scope.m name := by
  unfold recordBody at record
  obtain ⟨caller, found, record⟩ := Option.bind_eq_some_iff.mp record
  obtain ⟨⟨m,file,d⟩, defn, record⟩ := Option.bind_eq_some_iff.mp record
  obtain ⟨_, _, record⟩ := Option.bind_eq_some_iff.mp record
  cases record
  refine ⟨callable_instance found, ?_⟩
  change file ∈ (ReadRecords.readProgram src).recordsOf m ∧ ∃ name, caller.inst.fn = .decl m name
  cases h : caller.inst.fn with
  | prel => rw [h] at defn; contradiction
  | decl n name =>
    rw [h] at defn
    obtain ⟨rfl, hf, _⟩ := L3.definitionRecord defn
    exact ⟨(List.mem_filter.mp hf).1, name, rfl⟩

theorem RecordBody.typed_selected {g : Given} {src : SourceProgram} {f : SourceFn} {r : RecordBody}
    {u : BoundUnit} {sel : Modules.Select}
    (passed : L3.ModulesPass g.modules g.types sel (ReadRecords.readProgram src) u)
    (record : recordBody (builtOf g src) f = some r) : r.scope.m ∈ u.modules := by
  obtain ⟨mem, _, name, fn⟩ := caller_file record
  have declared := instance_declared passed mem
  rw [fn] at declared
  exact declared.1

/-- For graph builds, typing preserves the bound unit, so this covers
linked host and supplied calls as well as ordinary instance calls. -/
theorem RecordBody.graph_clean {g : Given} {src : SourceProgram} {f : SourceFn} {r : RecordBody}
    {u : BoundUnit} {sel : Modules.Select} {root : Modules.DirId}
    (passed : L3.ModulesPass g.modules g.types sel (ReadRecords.readProgram src) u)
    (graph : (ReadRecords.readProgram src).main = .graph root)
    (record : recordBody (builtOf g src) f = some r)
    (clean : ReadRecords.unreadProgram src = []) : Declarations.FileClean src r.scope.f := by
  have bound := passed.raw.bound
  rw [EntryChange.typedUnitEq _ _ _ graph] at bound
  exact Declarations.selected_clean bound (Modules.GraphFacts.record_mem bound
    (typed_selected passed record) (caller_file record).2.1) clean

/-- A successful instance lookup uses a typed call in the caller's
definition. Such a call can only have been filled in a source module,
even if typing the bundle selected additional library modules. -/
theorem RecordBody.direct_clean {g : Given} {src : SourceProgram} {f : SourceFn} {r : RecordBody}
    {site : Modules.Site} {target : Inst}
    (record : recordBody (builtOf g src) f = some r)
    (called : ReadRecords.calledInstance g.modules (typedProgram g src) r.caller.inst site = some target)
    (clean : ReadRecords.unreadProgram src = []) : Declarations.FileClean src r.scope.f := by
  obtain ⟨_, file, name, fn⟩ := caller_file record
  unfold ReadRecords.calledInstance Modules.callsOf at called
  rw [fn] at called
  cases defn : Modules.definitionOf (typedProgram g src) (.decl r.scope.m name) with
  | none => rw [defn] at called; cases called
  | some triple =>
    obtain ⟨m, file', d⟩ := triple
    rw [defn] at called
    obtain ⟨same, hf, hd, _⟩ := L3.definitionRecord defn
    subst m
    have existsCall := congrArg Option.isSome called
    obtain ⟨step, hs, _⟩ := List.findSome?_isSome_iff.mp existsCall
    obtain ⟨c, hc, _⟩ := List.mem_filterMap.mp hs
    have selected := (L3.ViewProof.typed_call (pr := g.modules) (l3 := g.types)
      (m := r.scope.m) (f := file') (d := d) (ReadRecords.readProgram_format src)
      (List.mem_filter.mp hf).1 hd hc).1
    unfold Modules.Program.unitModules at selected
    cases bound : Modules.boundUnit (ReadRecords.readProgram src) with
    | ok u =>
      rw [bound] at selected
      exact Declarations.selected_clean bound (Modules.GraphFacts.record_mem bound selected file) clean
    | reject | input => rw [bound] at selected; contradiction

private theorem callee_path {sc : NameScope} {nt i : Nat} {call : Modules.CallW}
    {q : Modules.Path} {ts fs} (hit : calleeView sc nt i call = some (.func q ts fs)) :
    call.callee = q := by
  have direct (h : functionView sc nt i call = some (.func q ts fs)) : call.callee = q := by
    unfold functionView at h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    rfl
  unfold calleeView at hit
  repeat' first | exact direct hit | contradiction | split at hit
  all_goals try solve | cases hit
  all_goals
    obtain ⟨_, _, bad⟩ := Option.map_eq_some_iff.mp hit
    cases bad

/-- A filled call template mentions only its written callee path.
The argument paths and the other declaration paths survive erasure. -/
private theorem written_references {pr : Modules.Params} {l3 : L3Params}
    {p : Program} (source : L3.SourceFormat p) (m : Modules.ModId) (f : Modules.FileId)
    (file : f ∈ p.recordsOf m) :
    ((p.typed pr l3).view f).references m ⊆ (p.view f).references m := by
  have erased : ((p.typed pr l3).view f).untyped = p.view f := by
    rw [← ReportModules.view, L3.roundTrip pr l3 p source]
  intro a ha
  rcases List.mem_append.mp ha with used | decl
  · obtain ⟨u, hu, path⟩ := List.mem_filterMap.mp used
    change u.kind.path? = some a at path
    rw [← erased]
    exact List.mem_append_left _ (List.mem_filterMap.mpr
      ⟨u, List.mem_filter.mpr ⟨hu, by change u.kind.path?.isSome = true; rw [path]; rfl⟩, path⟩)
  obtain ⟨d, hd, path⟩ := List.mem_flatMap.mp decl
  apply List.mem_append_right
  rcases List.mem_append.mp path with typed | written
  · obtain ⟨c, hc, hq⟩ := List.mem_flatMap.mp typed
    obtain ⟨_, w, hw, _, k, call, mem, found⟩ :=
      L3.ViewProof.typed_call (pr := pr) (l3 := l3) (m := m) (f := f) (d := d) source file hd hc
    cases e : c.callee with
    | formal | op => rw [e] at hq; cases hq
    | func q ts fs =>
      rw [e] at hq found
      have same : a = q := List.mem_singleton.mp hq
      refine List.mem_flatMap.mpr ⟨w, hw, List.mem_append_right _ ?_⟩
      unfold Modules.DeclView.paths
      repeat' apply List.mem_append_left
      exact List.mem_map.mpr ⟨(k,call), mem, (callee_path found).trans same.symm⟩
  · rw [← erased, ReportModules.decls]
    exact List.mem_flatMap.mpr ⟨d.untyped, List.mem_map.mpr ⟨d, hd, rfl⟩,
      List.mem_append_right _ written⟩

/-- In a program read from bytes, even a bundle's typed walk selects
only modules that were already checked for unread source forms. -/
theorem RecordBody.caller_clean {g : Given} {src : SourceProgram} {f : SourceFn} {r : RecordBody}
    {u : BoundUnit} {sel : Modules.Select}
    (passed : L3.ModulesPass g.modules g.types sel (ReadRecords.readProgram src) u)
    (record : recordBody (builtOf g src) f = some r)
    (clean : ReadRecords.unreadProgram src = []) : Declarations.FileClean src r.scope.f := by
  obtain ⟨v, raw⟩ := L3.typedUnitOk passed.raw.bound
  have round := L3.roundTrip g.modules g.types _ passed.source
  have sub : u.modules ⊆ v.modules := by
    apply ReportModules.selected_of_references passed.raw.bound
    · rw [round]; exact raw
    · rw [round]
      exact written_references passed.source
  exact Declarations.selected_clean raw (Modules.GraphFacts.record_mem raw
    (sub (typed_selected passed record)) (caller_file record).2.1) clean

/-- Discharge the report checks for the original return expression.
The truth application alternative has no ordinary callee child. -/
theorem StatementReader.ReturnArguments.clean {g : Given} {src : SourceProgram}
    {s : StatementReader} {use : CallUse} {j prior item : Nat} {site : CallSite}
    {c : Modules.CallW} {callee : Boundary Ty RelClause} {u : BoundUnit} {sel : Modules.Select}
    (args : s.ReturnArguments src use j prior site item c callee)
    (passed : L3.ModulesPass g.modules g.types sel (ReadRecords.readProgram src) u)
    (record : recordBody (builtOf g src) s.reader.f = some s.reader.r)
    (quiet : ReadRecords.unreadProgram src = []) :
    ∃ w n e, s.reader.r.ReturnTree src s.stmt w n e ∧ ReadRecords.Good n ∧ n.prod = "return_stmt" ∧
      (ReadRecords.children n "expr")[item]? = some e ∧ (ReadRecords.readExpr w e).1 = some (.call c) ∧
      ((∃ ck, ReadRecords.child? e "call" = some (.node "call" ck) ∧
        ReadRecords.Good (.node "call" ck) ∧ (ReadRecords.readCall w (.node "call" ck)).1 = some c ∧
        (ReadRecords.readCall w (.node "call" ck)).2.unread = [] ∧
        c.site = ReadRecords.nodeSpan w.file (.node "call" ck) ∧
        (callArgs ck).length = callee.params.length ∧
        s.WrittenGroups use j prior callee c site w ck ∧
        (functionNamesAt ck (some (callee.params.map (·.name))) = some [] ↔
          (callArgs ck).map Prod.fst = (callee.params.map (·.name)).map some)) ∨
       (ReadRecords.child? e "call" = none ∧ ∃ t, ReadRecords.child? e "truth_apply" = some t ∧
         (ReadRecords.readTruth w t).1 = some c)) := by
  obtain ⟨w, n, e, tree, good, prod, index, expr, reports, origin⟩ := args
  refine ⟨w, n, e, tree, good, prod, index, expr, ?_⟩
  rcases origin with ⟨ck, child, valid, read, span, count, _, clean, groups, names⟩ | truth
  · exact .inl ⟨ck, child, valid, read, clean (reports (RecordBody.caller_clean passed record quiet)),
      span, count, groups, names⟩
  · exact .inr truth

end Kernel.ReadProgram
