module

public import Whitefoot.Modules.CompositionProof
public import Whitefoot.EntryBindings
public import Whitefoot.ViewsProof.Program
public import Whitefoot.ReadRecords.ProgramProof
public import Whitefoot.TypeProof.ModuleReports
public import Whitefoot.TypeProof.BoundaryConsts
public import Whitefoot.TypeProof.BoundaryNames
public import Whitefoot.TypeProof.FullTypes
public import Whitefoot.TypeProof.InputInventory
public import Whitefoot.TypeProof.Instances
public import Whitefoot.ReadProgram.Parallel
public import Whitefoot.ReadProgram.SignatureLaws
public import Whitefoot.ReadProgram.ParameterExits
public import Whitefoot.ReadProgram.AcceptedSignatures
public import Whitefoot.ReadProgram.Composition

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
    (∃ a, Modules.entryDeclaration p r = some a) ∧
    (∃ m name, m ∈ p.unitModules ∧ r = .decl m name) := by
  unfold entryOf at selected
  obtain ⟨⟨s, f, d⟩, mem, good⟩ := List.any_eq_true.mp (Option.filter_eq_some_iff.mp selected).2
  have eq : s = r := Modules.declRef_eq_of_beq (Bool.and_eq_true_iff.mp good).1
  subst s
  unfold unitFunctions at mem
  split at mem
  · rename_i u bound
    obtain ⟨m, member, files⟩ := List.mem_flatMap.mp mem
    obtain ⟨k, file, items⟩ := List.mem_flatMap.mp files
    obtain ⟨v, keep, pair⟩ := List.mem_map.mp items
    change (DeclRef.decl m v.name, k, v) = (r, f, d) at pair
    have refEq := (Prod.mk.inj pair).1
    subst r
    obtain ⟨decl, kind⟩ := List.mem_filter.mp keep
    refine ⟨?_, ?_, m, v.name, ?_, rfl⟩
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
    · simpa only [Modules.Program.unitModules, bound] using member
  · simp at mem

theorem selected_process {α : Type} {g : Given} {p : Modules.Program} {r : DeclRef}
    {sel : Modules.Select} {others : List Modules.ModuleJudgment}
    {checks : Modules.InstanceChecks α} {supplied : DeclRef → Bool}
    (selects : Modules.SelectsByContent sel)
    (checked : Modules.check g.modules g.fuel sel others checks supplied p g.entry = .accept)
    (selected : entryOf g p = some r) :
    ∃ m f d, Modules.entryDeclaration p r = some (m, f, d) ∧
      Modules.processSignature g.modules p m f d = true := by
  obtain ⟨⟨m, f, d⟩, found⟩ := (selected_records selected).2.1
  exact ⟨m, f, d, found, Modules.check_processSignature selects checked
    (entryOf_candidate selected) found⟩

/-- Typing changes the call records of a declaration, preserving both
search orders and the entire written header. This also covers a private
selection without a named entry's closure. -/
private theorem erasedLookup (p : Modules.Program) (m : ModId) (files : List FileId)
    (test : DeclView → Bool) (same : ∀ d, test d.untyped = test d) :
    (files.findSome? fun f =>
      ((p.untyped.view f).decls.find? test).map fun d => (m, f, d)) =
    (files.findSome? fun f =>
      ((p.view f).decls.find? test).map fun d => (m, f, d)).map
        (fun x => (x.1, x.2.1, x.2.2.untyped)) := by
  induction files with
  | nil => rfl
  | cons f fs ih =>
    have eq : test ∘ DeclView.untyped = test := funext same
    rw [List.findSome?_cons, List.findSome?_cons, ReportModules.view, ReportModules.decls,
      List.find?_map, eq]
    cases (p.view f).decls.find? test with
    | none => exact ih
    | some => rfl

private theorem erasedDefinition (p : Modules.Program) (r : DeclRef) :
    Modules.definitionOf p.untyped r = (Modules.definitionOf p r).map
      (fun x => (x.1, x.2.1, x.2.2.untyped)) := by
  cases r with
  | prel => rfl
  | decl m name =>
    exact erasedLookup p m (p.implRecords m)
      (fun d => d.name == name && d.kind == .func && d.body) (fun _ => rfl)

private theorem erasedDeclaration (p : Modules.Program) (r : DeclRef) :
    Modules.entryDeclaration p.untyped r = (Modules.entryDeclaration p r).map
      (fun x => (x.1, x.2.1, x.2.2.untyped)) := by
  cases r with
  | prel => rfl
  | decl m name =>
    exact erasedLookup p m (if p.isBundleModule m then p.implRecords m else m.interfaceFile :: p.implRecords m)
      (fun d => d.name == name && d.kind == .func) (fun _ => rfl)

private theorem erasedValue (pr : Modules.Params) (p : Modules.Program) (m : ModId) (f : FileId)
    (x : Modules.Param) (name : String) :
    Modules.processValue pr p.untyped m f x name = Modules.processValue pr p m f x name := by
  unfold Modules.processValue
  congr 1
  split
  · rename_i q _
    rw [ReportModules.resolvedPath]
    cases Modules.resolvePath pr p m f .typeName q with
    | none => rfl
    | some t => cases t <;> rfl
  · rfl

private theorem erasedSignature (pr : Modules.Params) (p : Modules.Program) (m : ModId) (f : FileId)
    (d : DeclView) :
    Modules.processSignature pr p.untyped m f d.untyped = Modules.processSignature pr p m f d := by
  have eq : Modules.processValue pr p.untyped m f = Modules.processValue pr p m f :=
    funext fun x => funext fun name => erasedValue pr p m f x name
  simp only [Modules.processSignature, eq, Modules.DeclView.untyped, Modules.DeclView.generic]

/-- Return the actual callable definition and the checked declaration in
the raw records read by callableAt. Each search retains its own file. -/
theorem selected_raw {α : Type} {g : Given} {src : SourceProgram} {r : DeclRef}
    {sel : Modules.Select} {others : List Modules.ModuleJudgment}
    {checks : Modules.InstanceChecks α} {supplied : DeclRef → Bool}
    (selects : Modules.SelectsByContent sel)
    (checked : Modules.check g.modules g.fuel sel others checks supplied (typedProgram g src) g.entry = .accept)
    (selected : entryOf g (typedProgram g src) = some r) :
    let raw := (partsOf g src).raw
    (∃ m f d, Modules.definitionOf raw r = some (m, f, d) ∧ declarationOf raw r = some (m, f, d)) ∧
    ∃ m f d, Modules.entryDeclaration raw r = some (m, f, d) ∧
      Modules.processSignature g.modules raw m f d = true := by
  have back : (typedProgram g src).untyped = (partsOf g src).raw :=
    L3.roundTrip g.modules g.types _ (ReadRecords.readProgram_format src)
  dsimp only
  rw [← back]
  obtain ⟨⟨m, f, d⟩, defn⟩ := (selected_records selected).1
  obtain ⟨n, k, h, found, fit⟩ := selected_process selects checked selected
  refine ⟨⟨m, f, d.untyped, ?_, ?_⟩, n, k, h.untyped, ?_, ?_⟩
  · rw [erasedDefinition, defn] <;> rfl
  · rw [declarationOf.eq_def, erasedDefinition, defn] <;> rfl
  · rw [erasedDeclaration, found] <;> rfl
  · rw [erasedSignature]; exact fit

/-- MOD-7 ensures that a function in an implementation record has a
body. Asking for that body therefore leaves the lookup unchanged. -/
private theorem implementationLookup {p : Modules.Program} {m : ModId}
    (forms : Modules.mod7 p m = []) (name : String) :
    ((p.implRecords m).findSome? fun f =>
      ((p.view f).decls.find? fun d => d.name == name && d.kind == .func).map fun d => (m, f, d)) =
      Modules.definitionOf p (.decl m name) := by
  unfold Modules.definitionOf
  apply L3.InputInventory.findSome?_congr'
  intro f file
  obtain ⟨listed, impl⟩ := List.mem_filter.mp file
  have side : p.isInterfaceOf m f = false := by
    unfold Modules.Program.isInterfaceOf
    cases h : Modules.isInterface f <;> cases b : p.isBundleModule m <;> simp [h, b] at impl ⊢
  apply congrArg (Option.map fun d => (m, f, d))
  apply L3.InputInventory.find?_congr'
  intro d mem
  cases kind : d.kind == .func with
  | false => simp
  | true =>
    have quiet := List.filterMap_eq_nil_iff.mp (List.flatMap_eq_nil_iff.mp forms f listed) d
      (List.mem_filter.mpr ⟨mem, kind⟩)
    cases body : d.body <;> simp [side, body] at quiet ⊢

private theorem checkedHeader {p : Modules.Program} {pr : Modules.Params} {m n : ModId}
    {name : String} {f : FileId} {d : DeclView}
    (forms : Modules.mod7 p m = []) (clean : Modules.mod15 pr p m = [])
    (found : Modules.definitionOf p (.decl m name) = some (n, f, d)) :
    ∃ k h, Modules.entryDeclaration p (.decl m name) = some (m, k, h) ∧
      Modules.normalize (Modules.identity pr p m k) h.header =
        Modules.normalize (Modules.identity pr p m f) d.header := by
  have same := (L3.definitionRecord found).1
  subst n
  have direct := (implementationLookup forms name).trans found
  simp only [Modules.entryDeclaration]
  cases graph : p.isBundleModule m with
  | true => exact ⟨f, d, direct, rfl⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, List.findSome?_cons]
    cases face : (p.view m.interfaceFile).decls.find? (fun d => d.name == name && d.kind == .func) with
    | none => exact ⟨f, d, direct, rfl⟩
    | some h =>
      have props := List.find?_some face
      simp only [Bool.and_eq_true] at props
      obtain ⟨named, func⟩ := props
      have kind : h.kind = .func := by
        cases e : h.kind <;> rw [e] at func <;> first | rfl | cases func
      refine ⟨m.interfaceFile, h, rfl, L3.definitionHeader (n := m) graph clean
        (List.mem_of_find?_eq_some face) kind ?_⟩
      rw [beq_iff_eq.mp named]
      exact found

/-- Composition checks the selected module even if the graph has no
named entry. The two headers use their own scopes for aliases. -/
theorem selected_headers {α : Type} {g : Given} {src : SourceProgram} {r : DeclRef}
    {sel : Modules.Select} {u : Modules.BoundUnit}
    {checks : Modules.InstanceChecks α} {supplied : DeclRef → Bool}
    (pass : L3.ModulesPass g.modules g.types sel (ReadRecords.readProgram src) u)
    (checked : Modules.check g.modules g.fuel sel (chapter6Judgments g.modules g.types)
      checks supplied (typedProgram g src) g.entry = .accept)
    (selected : entryOf g (typedProgram g src) = some r) :
    let raw := ReadRecords.readProgram src
    ∃ m f d k h, declarationOf raw r = some (m, f, d) ∧
      Modules.entryDeclaration raw r = some (m, k, h) ∧
      L3.Side g.modules g.types raw m f d ∧
      Modules.processSignature g.modules raw m k h = true ∧
      Modules.normalize (Modules.identity g.modules raw m k) h.header =
        Modules.normalize (Modules.identity g.modules raw m f) d.header := by
  obtain ⟨m, name, member, eq⟩ := (selected_records selected).2.2
  subst r
  have bound : Modules.boundUnit (typedProgram g src) = .ok u := pass.raw.bound
  have typedMember := member
  simp only [Modules.Program.unitModules, bound] at member
  have all := L3.cleanJudgments (u := u) pass.raw.selects pass.raw.verdict m member
  have forms : Modules.mod7 (typedProgram g src) m = [] :=
    all Modules.mod7Judgment (List.mem_append_left _ (by simp [Modules.chapter5Judgments]))
  have clean : Modules.mod15 g.modules (typedProgram g src) m = [] :=
    all (Modules.mod15Judgment g.modules) (List.mem_append_left _ (by simp [Modules.chapter5Judgments]))
  have back : (typedProgram g src).untyped = ReadRecords.readProgram src :=
    L3.roundTrip _ _ _ pass.source
  rw [← ReportModules.mod7, back] at forms
  rw [← ReportModules.mod15, back] at clean
  obtain ⟨⟨n, f, d, found, call⟩, a, b, c, decl, fit⟩ := selected_raw pass.raw.selects checked selected
  have same := (L3.definitionRecord found).1
  subst n
  obtain ⟨k, h, atDecl, headers⟩ := checkedHeader forms clean found
  have rawMember : m ∈ (ReadRecords.readProgram src).unitModules := by
    obtain ⟨v, rawBound⟩ := L3.typedUnitOk pass.raw.bound
    rw [← back] at rawBound ⊢
    apply ReportModules.entryModule rawBound typedMember
    intro files main
    unfold entryOf at selected
    have chosen := (Option.filter_eq_some_iff.mp selected).1
    rw [main] at chosen
    exact (DeclRef.decl.inj (Option.some.inj chosen)).1.symm
  obtain ⟨_, file, inFile, _, func, _⟩ := L3.definitionRecord found
  have listed : (f, d) ∈ moduleDecls (ReadRecords.readProgram src) m :=
    List.mem_flatMap.mpr ⟨f, (List.mem_filter.mp file).1, List.mem_map.mpr ⟨d, inFile, rfl⟩⟩
  have pair := Option.some.inj (decl.symm.trans atDecl)
  simp only [Prod.mk.injEq] at pair
  obtain ⟨rfl, rfl, rfl⟩ := pair
  exact ⟨_, _, _, _, _, call, atDecl, L3.side_of pass rawMember listed func, fit, headers⟩

private theorem normalizedValue {pr : Modules.Params} {p : Modules.Program} {m : ModId}
    {k : FileId} {x : Modules.Param} {name : String}
    (fit : Modules.processValue pr p m k x name = true) :
    x.kind = "" ∧ (x.ty.toks []).map (Modules.ntok (Modules.identity pr p m k) ⟨[], [], []⟩) =
      [.ident (Modules.declarationKey ⟨p.stdRoot, ["process"]⟩ name)] := by
  unfold Modules.processValue at fit
  obtain ⟨mode, ty⟩ := Bool.and_eq_true_iff.mp fit
  refine ⟨beq_iff_eq.mp mode, ?_⟩
  split at ty <;> try contradiction
  rename_i q written
  split at ty <;> try contradiction
  rename_i r d resolved
  have same := beq_iff_eq.mp ty
  subst r
  have tok : Modules.nameTok [] q 0 = .path q := by
    unfold Modules.nameTok
    cases q.single? <;> rfl
  rw [written]
  simp [Modules.TyW.toks, tok, Modules.ntok, Modules.identity,
    resolved, Modules.Target.text, Modules.DeclRef.text]

/-- Transfer the complete value lists to the definition before packing results.
The two records need not spell the path to the process module alike. -/
theorem definition_process {pr : Modules.Params} {p : Modules.Program} {m : ModId}
    {k f : FileId} {h d : DeclView}
    (fit : Modules.processSignature pr p m k h = true)
    (headers : Modules.normalize (Modules.identity pr p m k) h.header =
      Modules.normalize (Modules.identity pr p m f) d.header) :
    let s := Modules.normalize (Modules.identity pr p m f) d.header
    s.generics = [] ∧
      (s.params = [] ∨ ∃ x, s.params = [⟨x, "", [.ident
        (Modules.declarationKey ⟨p.stdRoot, ["process"]⟩ "Inputs")]⟩]) ∧
      ∃ y, s.results = [⟨y, "", [.ident
        (Modules.declarationKey ⟨p.stdRoot, ["process"]⟩ "ExitStatus")]⟩] := by
  rw [← headers]
  simp only [Modules.processSignature, Bool.and_eq_true] at fit
  obtain ⟨⟨plain, inputs⟩, status⟩ := fit
  have nongeneric : h.header.generics = [] := by
    cases e : h.header.generics <;> simp [Modules.DeclView.generic, e] at plain ⊢
  refine ⟨by simp [Modules.normalize, nongeneric], ?_, ?_⟩
  · split at inputs
    · rename_i args
      left
      simp [Modules.normalize, args]
    · rename_i x args
      obtain ⟨mode, ty⟩ := normalizedValue inputs
      exact Or.inr ⟨x.name, by simp [Modules.normalize, nongeneric, args, mode, ty]⟩
    · contradiction
  · split at status <;> try contradiction
    rename_i y results
    have ty := (normalizedValue status).2
    exact ⟨y.name, by simp [Modules.normalize, nongeneric, results, ty]⟩

/-- Decode a normalized nominal in the implementation's own scope.
Successful elaboration supplies the lookup. The normalized identity
determines its target, including when the source used an alias. -/
theorem declared_process_name {pr : Modules.Params} {l3 : L3Params} {p : Modules.Program}
    {m n : ModId} {f : FileId} {d : DeclView} {q : Modules.Path} {name : String} {t : Ty}
    (side : L3.Side pr l3 p m f d) (plain : d.header.generics = [])
    (path : L3.SourceRecord.typePath q = true)
    (image : L3.typeStream (Modules.identity pr p m f) d.header [.name q 0] =
      [.ident (Modules.declarationKey n name)])
    (read : declaredTy (NameScope.of pr l3 p m f d) [.name q 0] = some t) :
    t = .named (DeclId.ofRef p.stdRoot (.decl n name)) [] [] [] := by
  unfold declaredTy at read
  split at read <;> try contradiction
  rename_i ty full
  cases read
  obtain ⟨found, args, get, shape⟩ := L3.elabTy_name full
  have token := side.typeImage (pt := none) (q := q) ⟨path, .inr ⟨_, _, get⟩⟩ 0
  change [Modules.ntok (Modules.identity pr p m f) (L3.typeStreamNames d.header)
    (Modules.nameTok (L3.typeGens d.header) q 0)] = _ at image
  rw [(List.cons.inj image).1] at token
  obtain ⟨e, free, res, _⟩ := L3.TypeImage.of_decl side token
  cases found with
  | «local» l =>
    obtain ⟨_, _, mem, _, dom, _⟩ := L3.lookup_local (u := typeNameUse q none default) rfl get
    have listed : l ∈ localsOf d := mem
    have kind : l.cls = .genericType := by
      obtain ⟨y, _, rfl⟩ := List.mem_map.mp listed
      have cls := L3.decl_cls y
      rw [cls] at dom ⊢
      change (localClass y.sort).domain = .nominal at dom
      revert dom
      cases y.sort <;> decide
    obtain ⟨v, tag, _⟩ := L3.binder_of_local listed (.inl kind)
    simp [plain, L3.headerTags] at tag
  | target dst cls =>
    obtain ⟨target, classes, admits⟩ := side.nominal_target (u := typeNameUse q none default) rfl get
    have same := Option.some.inj (target.symm.trans res)
    subst dst
    have classes' : cls ∈ kindClasses e.kind := classes
    have admits' : cls = .genericType ∨ cls = .nominalType := by
      simpa [typeNameUse] using admits
    have group := side.groupTarget_decl free res none default
    have ordinary : L3.declGroup (.decl n name) e = none := by
      unfold L3.declGroup
      cases k : e.kind <;> rw [k] at classes' <;>
        rcases admits' with rfl | rfl <;> first | rfl | exact absurd classes' (by decide)
    rw [ordinary] at group
    simp only [namedTy] at shape
    have actual := L3.elab_nominal (items := []) group (by rfl) shape (.nil _ _ _)
    exact Except.ok.inj (full.symm.trans actual)

#print axioms declared_process_name

/-- The identity used by chapter 6 for a declaration of std::process. -/
def processType (p : Modules.Program) (name : String) : Ty :=
  .named (DeclId.ofRef p.stdRoot (.decl ⟨p.stdRoot, ["process"]⟩ name)) [] [] []

private theorem processSlot {pr : Modules.Params} {l3 : L3Params} {p : Modules.Program}
    {m : ModId} {f : FileId} {d : DeclView} {x : Modules.Param} {name : String}
    (side : L3.Side pr l3 p m f d) (plain : d.header.generics = [])
    (valid : x.kind = "" ∧ L3.SourceRecord.typeTokens x.ty = true)
    (image : L3.typeStream (Modules.identity pr p m f) d.header x.ty =
      [.ident (Modules.declarationKey ⟨p.stdRoot, ["process"]⟩ name)])
    (σ : List Ty) (ρ : List CArg) (φ : List FnTy) :
    let t := (paramMT (NameScope.of pr l3 p m f d) x).subst σ ρ φ
    t = .owned (processType p name) ∨ t = .unread false := by
  obtain ⟨mode, tokens⟩ := valid
  obtain ⟨q, written, path⟩ : ∃ q, x.ty = [.name q 0] ∧ L3.SourceRecord.typePath q = true := by
    cases eq : x.ty with
    | nil => rw [eq] at tokens; contradiction
    | cons a rest =>
      rw [eq] at tokens image
      cases a with
      | const | fnArg | run => contradiction
      | prim => cases image
      | name q k =>
        obtain ⟨path, args⟩ := Bool.and_eq_true_iff.mp tokens
        cases k with
        | zero =>
          simp only [L3.SourceRecord.arguments, List.isEmpty_iff] at args
          subst rest
          exact ⟨q, rfl, path⟩
        | succ => exact absurd (List.cons.inj image).2 (List.cons_ne_nil _ _)
  rw [written] at image
  unfold paramMT
  rw [written, mode]
  cases read : declaredTy (NameScope.of pr l3 p m f d) [.name q 0] with
  | none => exact Or.inr rfl
  | some t =>
    rw [declared_process_name side plain path image read]
    exact Or.inl rfl

/-- Recover both nominal types from the callable before result packing.
The source format supplies the mode of a result, which normalization
does not retain. -/
theorem callable_exact {b : Parts} {i : Modules.Inst} {m : ModId} {k f : FileId}
    {h d : DeclView} {bodied : Bool} {tree : Option Tree} {c : Callable}
    (side : L3.Side b.given.modules b.given.types b.raw m f d)
    (fit : Modules.processSignature b.given.modules b.raw m k h = true)
    (headers : Modules.normalize (Modules.identity b.given.modules b.raw m k) h.header =
      Modules.normalize (Modules.identity b.given.modules b.raw m f) d.header)
    (made : callableAt b i m f d bodied tree = some c) :
    (c.params = [] ∨ ∃ x t, c.params = [(x, t)] ∧
      (t = .owned (processType b.raw "Inputs") ∨ t = .unread false)) ∧
    ∃ y u, c.results = [(y, u)] ∧
      (u = .owned (processType b.raw "ExitStatus") ∨ u = .unread false) := by
  obtain ⟨gens, args, y, result⟩ := definition_process fit headers
  have plain : d.header.generics = [] := List.map_eq_nil_iff.mp gens
  have source := side.shape
  simp only [L3.SourceRecord.shape, Bool.and_eq_true, and_assoc] at source
  have sig := source.2.1
  obtain ⟨pars, results⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp sig).2
  obtain ⟨out, single, output⟩ := List.map_eq_singleton_iff.mp result
  unfold callableAt at made
  split at made <;> try contradiction
  cases made
  constructor
  · rcases args with empty | ⟨x, one⟩
    · have none := List.map_eq_nil_iff.mp empty
      left
      simp only [none, List.map_nil]
    · obtain ⟨a, params, eq⟩ := List.map_eq_singleton_iff.mp one
      have mode : a.kind = "" := congrArg Modules.NParam.kind eq
      have valid := List.all_eq_true.mp pars a (by simp [params])
      have tokens : L3.SourceRecord.typeTokens a.ty = true := by
        unfold L3.SourceRecord.parameter at valid
        split at valid
        · simp [mode] at valid
        · exact (Bool.and_eq_true_iff.mp valid).2
      right
      simp only [params, List.map_cons, List.map_nil]
      exact ⟨_, _, rfl, processSlot (x := a) side plain ⟨mode, tokens⟩
        (congrArg Modules.NParam.ty eq) _ _ _⟩
  · have valid := List.all_eq_true.mp results out (by simp [single])
    simp only [Bool.and_eq_true, beq_iff_eq] at valid
    simp only [single, List.map_cons, List.map_nil]
    exact ⟨_, _, rfl, processSlot (x := out) side plain valid
      (congrArg Modules.NParam.ty output) _ _ _⟩

#print axioms callable_exact

theorem exact_boundary {b : Parts} {i : Modules.Inst} {m : ModId} {k f : FileId}
    {h d : DeclView} {bodied : Bool} {tree : Option Tree} {c : Callable}
    {σ : RelSetting} {toTy : MT → Option σ.Ty} {constants : List String} {bd : Boundary Ty RelClause}
    (side : L3.Side b.given.modules b.given.types b.raw m f d)
    (fit : Modules.processSignature b.given.modules b.raw m k h = true)
    (headers : Modules.normalize (Modules.identity b.given.modules b.raw m k) h.header =
      Modules.normalize (Modules.identity b.given.modules b.raw m f) d.header)
    (made : callableAt b i m f d bodied tree = some c)
    (boundary : c.boundary σ toTy constants = some bd) :
    (bd.params = [] ∨ ∃ x, bd.params = [⟨x, .owned, processType b.raw "Inputs"⟩]) ∧
    ∃ y, c.results = [(y, .owned (processType b.raw "ExitStatus"))] ∧
      bd.results = [processType b.raw "ExitStatus"] := by
  obtain ⟨args, y, u, single, result⟩ := callable_exact side fit headers made
  unfold Callable.boundary at boundary
  obtain ⟨ps, params, boundary⟩ := Option.bind_eq_some_iff.mp boundary
  obtain ⟨rs, results, boundary⟩ := Option.bind_eq_some_iff.mp boundary
  obtain ⟨_, _, boundary⟩ := Option.bind_eq_some_iff.mp boundary
  obtain ⟨_, _, boundary⟩ := Option.bind_eq_some_iff.mp boundary
  cases boundary
  constructor
  · rcases args with empty | ⟨x, t, one, mode⟩
    · rw [empty] at params
      have eq : [] = ps := Option.some.inj params
      exact Or.inl eq.symm
    · rw [one] at params
      rcases mode with rfl | rfl
      · have eq : [⟨x, .owned, processType b.raw "Inputs"⟩] = ps := Option.some.inj params
        exact Or.inr ⟨x, eq.symm⟩
      · cases params
  · rw [single] at results
    rcases result with rfl | rfl
    · have eq : [processType b.raw "ExitStatus"] = rs := Option.some.inj results
      exact ⟨y, single, eq.symm⟩
    · cases results

#print axioms exact_boundary

/-- The internal name selects exactly the instance with empty actual
lists. Recover its definition from the callable table, then use the
module verdict for that same selection and both record scopes. -/
theorem selected_boundary {α : Type} {g : Given} {src : SourceProgram} {r : DeclRef}
    {sel : Modules.Select} {u : Modules.BoundUnit}
    {checks : Modules.InstanceChecks α} {supplied : DeclRef → Bool}
    {c : Callable} {bd : Boundary Ty RelClause}
    (pass : L3.ModulesPass g.modules g.types sel (ReadRecords.readProgram src) u)
    (checked : Modules.check g.modules g.fuel sel (chapter6Judgments g.modules g.types)
      checks supplied (typedProgram g src) g.entry = .accept)
    (selected : entryOf g (typedProgram g src) = some r)
    (found : (builtOf g src).callable? "main" = some c)
    (boundary : (builtOf g src).boundary? c = some bd) :
    let raw := ReadRecords.readProgram src
    c.inst = ⟨r, [], []⟩ ∧
    (bd.params = [] ∨ ∃ x, bd.params = [⟨x, .owned, processType raw "Inputs"⟩]) ∧
    ∃ y, c.results = [(y, .owned (processType raw "ExitStatus"))] ∧
      bd.results = [processType raw "ExitStatus"] := by
  have name : c.name = "main" := by simpa using List.find?_some found
  have mem := List.mem_of_find?_eq_some found
  rcases named_origin mem with ⟨i, m, f, d, _, _, decl, made⟩ | ⟨x, formal⟩
  case inr =>
    have chars := congrArg String.toList (formal.symm.trans name)
    rw [x.name_chars] at chars
    cases chars
  have key := keyOf made
  have named : (partsOf g src).name i = "main" := key.1.symm.trans name
  change (match entryOf g (typedProgram g src) with
    | some q => ReadRecords.unitName ⟨q, [], []⟩ i
    | none => ReadRecords.instanceName i) = "main" at named
  rw [selected] at named
  have same : i = ⟨r, [], []⟩ := ReadRecords.unitName_main.mp named
  subst i
  obtain ⟨n, file, defn, k, h, call, _, side, fit, headers⟩ := selected_headers pass checked selected
  change declarationOf (ReadRecords.readProgram src) r = some (m, f, d) at decl
  have pair := Option.some.inj (call.symm.trans decl)
  simp only [Prod.mk.injEq] at pair
  obtain ⟨rfl, rfl, rfl⟩ := pair
  unfold Built.boundary? at boundary
  exact ⟨key.2.2.2.1, exact_boundary (b := partsOf g src) side fit headers made boundary⟩

#print axioms selected_boundary

local instance selectedTyEq : DecidableEq Ty := Ty.decEq

/-- A bodied first callable contributes the first function. The
two view checks then locate ownership body zero and transfer the full
parameter and result lists, without assuming a lookup in that body list. -/
theorem selected_body {α : Type} {g : Given} {src : SourceProgram} {r : DeclRef}
    {sel : Modules.Select} {u : Modules.BoundUnit}
    {checks : Modules.InstanceChecks α} {supplied : DeclRef → Bool}
    {c : Callable} {cs : List Callable} {bd : Boundary Ty RelClause}
    {o : Outer} {sites : List SourceSite} {calls : CallReading} {vm : ViewMap}
    (pass : L3.ModulesPass g.modules g.types sel (ReadRecords.readProgram src) u)
    (checked : Modules.check g.modules g.fuel sel (chapter6Judgments g.modules g.types)
      checks supplied (typedProgram g src) g.entry = .accept)
    (selected : entryOf g (typedProgram g src) = some r)
    (head : (builtOf g src).callables = c :: cs) (name : c.name = "main")
    (defined : c.bodied = true) (boundary : (builtOf g src).boundary? c = some bd)
    (read : readCallsChecked (builtOf g src) o sites = .ok calls)
    (index : vm.name 0 = "main")
    (functions : functionsAgree calls.points.bodies.prog calls.functions vm = true)
    (signatures : signaturesAgree calls.points.bodies.prog calls.functions vm = true) :
    let raw := ReadRecords.readProgram src
    c.inst = ⟨r, [], []⟩ ∧
    ∃ fn b, calls.functions.fn? (vm.name 0) = some fn ∧ fn.boundary = bd ∧
      calls.points.bodies.prog[0]? = some b ∧
      EntryBindings.processParams (processType raw "Inputs") b.params ∧
      b.results = [processType raw "ExitStatus"] := by
  have found : (builtOf g src).callable? "main" = some c := by
    apply builtOf_own
    rw [head, List.find?_cons]
    simp [name]
  obtain ⟨inst, args, _, _, result⟩ := selected_boundary pass checked selected found boundary
  have first : ∃ fn, calls.functions.fn? (vm.name 0) = some fn ∧ fn.boundary = bd := by
    rw [(callFunctions read).1]
    simp only [functionsOf, head, List.filterMap_cons, defined, ite_true, boundary,
      Option.map_some, List.cons_append, Prog.fn?, List.find?_cons, name, index]
    exact ⟨_, rfl, rfl⟩
  obtain ⟨fn, get, eq⟩ := first
  have all := (Bool.and_eq_true_iff.mp functions).2
  obtain ⟨k, inside, _⟩ := List.any_eq_true.mp
    (List.all_eq_true.mp all fn (ViewsProof.fn_name get).1)
  have positive := Nat.zero_lt_of_lt (List.mem_range.mp inside)
  let b := calls.points.bodies.prog[0]
  have atZero : calls.points.bodies.prog[0]? = some b := List.getElem?_eq_getElem positive
  have sig := ViewsProof.functionsAll_at signatures atZero get
  try dsimp only at sig
  have params : b.params = fn.boundary.bodyParams :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp sig).1).2
  have results : fn.boundary.results = b.results :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp sig).2
  rw [eq] at params results
  refine ⟨inst, fn, b, get, eq, atZero, ?_, results.symm.trans result⟩
  rw [params]
  rcases args with empty | ⟨x, one⟩
  · left
    simp [Boundary.bodyParams, empty]
  · right
    exact ⟨x, by simp [Boundary.bodyParams, one]⟩

#print axioms selected_body

end Kernel.ReadProgram.Declarations

namespace Kernel.ReadProgram
attribute [local irreducible] project
variable {g : Given} {std : Modules.DirId} {p : SourceProgram}

/-- Signature closure judges the declaration selected by this build. -/
theorem acceptedSelection (ok : (reader g std).Accepts p) :
    ∃ r m f d, entryOf g (typedProgram g p) = some r ∧
      Modules.entryDeclaration (typedProgram g p) r = some (m, f, d) ∧
      Modules.processSignature g.modules (typedProgram g p) m f d = true := by
  obtain ⟨r, selected⟩ := Option.isSome_iff_exists.mp (selected_entry ok)
  have checked : Modules.check g.modules g.fuel selectReport (chapter6Judgments g.modules g.types)
      (checks g) (suppliedByBuild std) (typedProgram g p) g.entry = .accept := ok.modules
  obtain ⟨m, f, d, found, fit⟩ := Declarations.selected_process selects checked selected
  exact ⟨r, m, f, d, selected, found, fit⟩

local instance acceptedTyEq : DecidableEq Ty := Ty.decEq

/-- The selected definition, call boundary and ownership body are from
one reading. The entry signature supplies the source lookup only. -/
theorem acceptedProcessBody (ok : (reader g std).Accepts p)
    {sig : EntrySig ((reader g std).setting p)} (named : (reader g std).entrySig p = some sig) :
    let raw := ReadRecords.readProgram p
    ∃ r c cs b, entryOf g (typedProgram g p) = some r ∧
      (builtOf g p).callables = c :: cs ∧ c.inst = ⟨r, [], []⟩ ∧ c.name = "main" ∧
      (project g p).mapping.name 0 = "main" ∧ ((reader g std).bodies p)[0]? = some b ∧
      EntryBindings.processParams (Declarations.processType raw "Inputs") b.params ∧
      b.results = [Declarations.processType raw "ExitStatus"] ∧
      EntryBindings.sameModes sig.params b.params := by
  unfold Reader.entrySig at named
  obtain ⟨f, found, entry⟩ := Option.bind_eq_some_iff.mp named
  have main : f.name = "main" := by simpa using List.find?_some found
  have index := entry_index ok (by simp [found])
  obtain ⟨c, cs, bd, head, name, defined, boundary⟩ := entry_callable ok (by simp [found])
  have read := calls_read ok
  dsimp only at read
  rw [(parallelSource (projected ok).1).1] at read head boundary
  obtain ⟨r, _, _, _, selected, _, _⟩ := acceptedSelection ok
  obtain ⟨_, pass, _⟩ := composition ok
  have checked : Modules.check g.modules g.fuel selectReport (chapter6Judgments g.modules g.types)
      (checks g) (suppliedByBuild std) (typedProgram g p) g.entry = .accept := ok.modules
  obtain ⟨inst, _, b, _, _, first, shape, result⟩ :=
    Declarations.selected_body (vm := (project g p).mapping) pass checked selected head name
      defined boundary read index (functions_agree ok) (signatures_agree ok)
  exact ⟨r, c, cs, b, selected, head, inst, name, index, first, shape, result,
    (source_modes ok entry first (index.trans main.symm)).symm⟩

#print axioms acceptedSelection
#print axioms acceptedProcessBody

end Kernel.ReadProgram
