module

public import Whitefoot.Modules.CompositionProof
public import Whitefoot.ReadProgram.Parallel
public import Whitefoot.ReadProgram.SignatureLaws

@[expose] public section


namespace Kernel.ReadProgram.Declarations

theorem callFunctions {b : Built} {o : Outer} {sites : List SourceSite} {c : CallReading}
    (read : readCallsChecked b o sites = .ok c) :
    c.functions = functionsOf b o (fun name => (c.readings.lookup name).map FunctionReading.view) ∧
    c.cells = (chapterInput b o c.points.code.base.params).cells := by
  unfold readCallsChecked at read
  cases ps : readPointsChecked b o sites with
  | error e => rw [ps] at read; cases read
  | ok pts =>
    rw [ps] at read
    simp only [bind, Except.bind] at read
    split at read <;> cases read
    exact ⟨rfl,rfl⟩

theorem parallelOrigin {g : Given} {p : SourceProgram} {r : Parallel}
    (read : readParallel g p = .ok r) :
    r.built = builtOf g p ∧ r.outer = outerOf r.built ∧
    readCallsChecked r.built r.outer (programSites r.built r.outer) = .ok r.calls ∧
    r.code.base.source = r.built.source ∧ (r.unread = [] → unreadData g p = []) := by
  unfold readParallel at read
  dsimp only at read
  cases result : readCallsChecked (builtOf g p) (outerOf (builtOf g p))
      (programSites (builtOf g p) (outerOf (builtOf g p))) with
  | error e => rw [result] at read; cases read
  | ok calls =>
    rw [result] at read
    cases read
    refine ⟨rfl,rfl,result,(callsAtSites result).1,fun clear => ?_⟩
    exact (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp clear).1).1

theorem tyOf (r : Parallel) (t : Ty) (w : Owned) :
    r.input.chapterSetting.typed w (MT.owned t) = fitsTy r.input.cells t w := rfl

theorem stateEntry (r : Parallel) (f : SourceFn) :
    r.params.entry f = (r.built.callable? f.name).bind (signatureOf r.built r.outer r.input.chapterSetting some) := rfl

theorem stateDeclared (r : Parallel) (x : String) :
    r.params.declared x = match r.built.callable? x with
      | some c => declaredOf r.built r.outer r.input.chapterSetting some c
      | none => (r.outer.app? x).bind fun (a,s) => suppliedOf r.input.chapterSetting some a s := rfl

theorem stateRows (r : Parallel) (f x : String) :
    r.input.chapterSetting.rowWrites f = rowRegions r.built r.outer .writes f ∧
    r.input.chapterSetting.rowPaths f x = (rowRegions r.built r.outer .reads f).filterMap
      (fun (y,region) => if y == x then some region else none) := ⟨rfl,rfl⟩


-- The body reader supplies release information to the row parameters.
-- Keep that same setting on both sides of each signature equation.
theorem parallelDeclared {g : Given} {p : SourceProgram} {r : Parallel}
    (read : readParallel g p = .ok r) (f : SourceFn) (hf : f ∈ r.built.source.fns)
    {d : DeclaredFn r.input.chapterSetting} (hd : r.params.declared f.name = some d) :
    ∃ sig, r.params.entry f = some sig ∧ d.params = f.params ∧ d.contract = sig.contract ∧
      d.ctx.params = sig.params.map (fun (x, ty, _) => (x, ty)) ∧ d.ctx.results.map (·.2) = [d.resultTy] := by
  have same := (parallelOrigin read).1
  rw [same] at hf
  obtain ⟨t,ht,fn,rfl⟩ := functions g p f hf
  obtain ⟨c,hc,_⟩ := callable ht fn
  have equal := names (g := g) (p := p) t ht fn c hc
  rw [← same] at hc
  exact declaredCore (f := readFn t) (o := r.outer) (prm := r.code.base.params) (J := r.input) hc equal.1 hd

theorem parallelContract {g : Given} {p : SourceProgram} {r : Parallel}
    (read : readParallel g p = .ok r) (clear : r.unread = []) (t : Tree) (ht : t ∈ r.built.source.decls)
    (fn : t.prod = "fn_decl") (len : (readFn t).results.length = 1) :
    (r.params.entry (readFn t)).map (·.contract) = readContract r.params t ∧
      (writtenContract t).isSome = true ∧ (r.params.declared (readFn t).name).isSome = true := by
  obtain ⟨same,_,_,_,ok⟩ := parallelOrigin read
  rw [same] at ht
  obtain ⟨c,hc,_,tree,_⟩ := callable ht fn
  obtain ⟨ps,rs⟩ := names (g := g) (p := p) t ht fn c hc
  obtain ⟨block,found⟩ := blockRead (ok clear) hc tree
  rw [← same] at hc
  exact contractCore (o := r.outer) (prm := r.code.base.params) (J := r.input) hc tree ps rs found len

open Modules (ModId FileId DeclView DeclRef)

private theorem recordLookup {p : Modules.Program} {m : ModId} {files : List FileId}
    {f : FileId} {d : DeclView} (file : f ∈ files) (decl : d ∈ (p.view f).decls)
    (test : DeclView → Bool) (hit : test d = true) :
    ∃ a, files.findSome? (fun k =>
      ((p.view k).decls.find? test).map fun v => (m, k, v)) = some a := by
  cases found : files.findSome? (fun k =>
      ((p.view k).decls.find? test).map fun v => (m, k, v)) with
  | some a => exact ⟨a, rfl⟩
  | none =>
    have miss := List.findSome?_eq_none_iff.mp found f file
    cases atFile : (p.view f).decls.find? test with
    | none => exact absurd hit (List.find?_eq_none.mp atFile d decl)
    | some v => simp [atFile] at miss

/-- A selected body witnesses both searches. The declaration search may
stop earlier, at the interface of the same module. -/
theorem selected_records {g : Given} {p : Modules.Program} {r : DeclRef}
    (selected : entryOf g p = some r) :
    (∃ a, Modules.definitionOf p r = some a) ∧
    (∃ a, Modules.entryDeclaration p r = some a) := by
  unfold entryOf at selected
  obtain ⟨⟨s, f, d⟩, mem, good⟩ := List.any_eq_true.mp (Option.filter_eq_some_iff.mp selected).2
  have eq : s = r := Modules.declRef_eq_of_beq (Bool.and_eq_true_iff.mp good).1
  subst s
  unfold unitFunctions at mem
  split at mem
  · obtain ⟨m, _, files⟩ := List.mem_flatMap.mp mem
    obtain ⟨k, file, items⟩ := List.mem_flatMap.mp files
    obtain ⟨v, keep, pair⟩ := List.mem_map.mp items
    change (DeclRef.decl m v.name, k, v) = (r, f, d) at pair
    have refEq := (Prod.mk.inj pair).1
    subst r
    obtain ⟨decl, kind⟩ := List.mem_filter.mp keep
    constructor
    · unfold Modules.definitionOf
      exact recordLookup (p := p) (m := m) file decl
        (fun a => a.name == v.name && a.kind == .func && a.body)
        (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
          ⟨by simp, (Bool.and_eq_true_iff.mp kind).1⟩, (Bool.and_eq_true_iff.mp kind).2⟩)
    · have listed : k ∈ (if p.isBundleModule m then p.implRecords m else
          m.interfaceFile :: p.implRecords m) := by split <;> simp [file]
      unfold Modules.entryDeclaration
      exact recordLookup (p := p) (m := m) listed decl
        (fun a => a.name == v.name && a.kind == .func)
        (Bool.and_eq_true_iff.mpr ⟨by simp, (Bool.and_eq_true_iff.mp kind).1⟩)
  · simp at mem

theorem selected_process {α : Type} {g : Given} {p : Modules.Program} {r : DeclRef}
    {sel : Modules.Select} {others : List Modules.ModuleJudgment}
    {checks : Modules.InstanceChecks α} {supplied : DeclRef → Bool}
    (selects : Modules.SelectsByContent sel)
    (checked : Modules.check g.modules g.fuel sel others checks supplied p g.entry = .accept)
    (selected : entryOf g p = some r) :
    ∃ m f d, Modules.entryDeclaration p r = some (m, f, d) ∧
      Modules.processSignature g.modules p m f d = true := by
  obtain ⟨⟨m, f, d⟩, found⟩ := (selected_records selected).2
  exact ⟨m, f, d, found, Modules.check_processSignature selects checked
    (entryOf_candidate selected) found⟩

end Kernel.ReadProgram.Declarations
