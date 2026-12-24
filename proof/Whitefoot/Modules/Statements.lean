import Whitefoot.Modules.Composition

/-!
# The statements of part L13

The sentences of chapter 5 that state a consequence rather than a
definition, each written as a closed `Prop`. `theorems.txt` lists each with
its part and whether it is proved.
-/

namespace Kernel.Modules

/-- A relation's transitive closure. -/
inductive Reaches {α : Type} (r : α → α → Prop) : α → α → Prop
  | step {a b : α} : r a b → Reaches r a b
  | trans {a b c : α} : r a b → Reaches r b c → Reaches r a c

/-- MOD-8, line 1, over the scope the owner's answer to `module-verdict-scope`
fixes: a module's source verdict, for every list of the other chapters'
judgments that read only the interfaces reachable along its rows and every
conforming choice of DIAG-4, is the same in two programs that agree on the
graph, the module's own records and the interfaces reachable from it; no
other module's implementation record takes part. -/
def ModuleVerdictReadsOnlyInterfaces : Prop :=
  ∀ (pr : Params) (sel : Select) (others : List ModuleJudgment),
    SelectsByContent sel → (∀ j ∈ others, ReadsOnly closureScope j) →
    ∀ (p p' : Program) (m : ModId),
      ScopeView.of closureScope p m = ScopeView.of closureScope p' m →
      moduleVerdict pr sel others p m = moduleVerdict pr sel others p' m

-- spec MOD-8 fb116de2629b2955
/-- MOD-8, line 1, over its literal scope for this chapter's own judgments:
each reads only the module's records, the graph, the prelude and the
interfaces of the modules the module may name. -/
def Ch5JudgmentsReadNamedInterfaces : Prop :=
  ∀ pr : Params, ∀ j ∈ chapter5Judgments pr, ReadsOnly namedScope j

/-- What of a program is the standard library's: its root, its graph, the
host's entries below its root and its records. -/
structure StdPart where
  root : DirId
  graph : Option GraphRecord
  dirs : List DirId
  files : List FileId
  links : List (DirId × DirId)
  records : List (FileId × RecordView)

def stdPart (p : Program) : StdPart :=
  let below (d : DirId) : Bool := p.stdRoot.isPrefixOf d
  { root := p.stdRoot, graph := p.graphs.lookup p.stdRoot,
    dirs := p.host.dirs.filter below,
    files := p.host.files.filter (fun f => below f.1),
    links := p.host.links.filter (fun l => below l.1),
    records := (p.records.filter (fun r => below r.1.1)).map fun (f, r) =>
      (f, r.forModule ⟨p.stdRoot, f.1.drop p.stdRoot.length⟩) }

/-- A judgment of a standard library module reads only the standard
library, in a program whose own root is another directory. -/
def ReadsOnlyStd (j : ModuleJudgment) : Prop :=
  ∀ (p p' : Program) (m : ModId), m.pkg = p.stdRoot → p.stdRoot ≠ p.ownRoot → p'.stdRoot ≠ p'.ownRoot →
    stdPart p = stdPart p' → List.Perm (j.judge p m) (j.judge p' m)

-- spec MOD-10 382c86c3775ac21e
/-- MOD-10, line 6: a standard library module's verdict depends only on the
standard library's records and graph and the prelude, never on the program
that selects it. -/
def StdVerdictIndependentOfProgram : Prop :=
  ∀ (pr : Params) (sel : Select) (others : List ModuleJudgment),
    SelectsByContent sel → (∀ j ∈ others, ReadsOnlyStd j) →
    ∀ (p p' : Program) (m : ModId), m.pkg = p.stdRoot → p.stdRoot ≠ p.ownRoot →
      p'.stdRoot ≠ p'.ownRoot → (p.graphAt p.stdRoot).bindings = [] → stdPart p = stdPart p' →
      moduleVerdict pr sel others p m = moduleVerdict pr sel others p' m

/-- MOD-10, line 5: a program record's ordinal does not depend on which
packages or standard library modules the program selects. -/
def ProgramOrdinalsStable : Prop :=
  ∀ (p p' : Program) (u u' : BoundUnit) (r : DirId),
    p.main = .graph r → p'.main = .graph r → boundUnit p = .ok u → boundUnit p' = .ok u' →
    (p.graphAt r).rows = (p'.graphAt r).rows → p.host.files = p'.host.files →
    ∀ (m : ModId) (f : FileId), m ∈ u.modules → m.pkg = r → f ∈ p.recordsOf m → u.ordinal f = u'.ordinal f

/-- A module lists another in its row. -/
def DependsOn (p : Program) (m n : ModId) : Prop := n ∈ p.deps m

/-- MOD-1, line 4: no graph module of the bound unit reaches itself
along the rows. The unit includes the selected library after its graph
has formed. A source bundle's own module has no graph row. -/
def AcceptedGraphAcyclic : Prop :=
  ∀ (p : Program) (u : BoundUnit), boundUnit p = .ok u →
    ∀ m ∈ u.modules, p.isBundleModule m = false → ¬ Reaches (DependsOn p) m m

/-- MOD-11, line 4: the package order reaches each package once. -/
def PackageOrderNoRepeat : Prop :=
  ∀ (p : Program) (r : DirId) (w : Walk), graphFormation p r = .ok w → w.order.Pairwise (· ≠ ·)

/-- MOD-11, line 7: no two bound packages take one label. -/
def LabelsDistinct : Prop :=
  ∀ (p : Program) (r : DirId) (w : Walk), graphFormation p r = .ok w →
    ((labels w).map (·.2)).Pairwise (· ≠ ·)

-- spec MOD-11 e77f7d3ce9b419e2
/-- MOD-11, line 3: bindings whose locations reach one directory, from
whichever graphs, bind one package, whose modules are the same whichever
name each binding gives it. -/
def OneDirectoryOnePackage : Prop :=
  ∀ (p : Program) (d₁ d₂ : DirId) (n₁ n₂ : String) (comps : List String),
    p.boundPackage d₁ n₁ = p.boundPackage d₂ n₂ →
    p.pathModule d₁ ⟨.ident n₁, comps⟩ = p.pathModule d₂ ⟨.ident n₂, comps⟩

theorem oneDirectoryOnePackage : OneDirectoryOnePackage := by
  intro p d₁ d₂ n₁ n₂ comps h
  simp [Program.pathModule, Program.rootPackage, h]

/-- A declaration that `name` names in module `n` in a domain, seen from
record `f` of module `m`. -/
def Declares (p : Program) (m : ModId) (f : FileId) (n : ModId) (name : String) (dom : Domain)
    (d : DeclView) : Prop :=
  d ∈ (if n == m then visibleDecls p m f else (p.view n.interfaceFile).decls) ∧
    d.name = name ∧ d.kind.domain = dom

/-- A module's inventory declares each spelling once in each domain, TYPE-6's
judgment (part L3). -/
def InventoryOnce (p : Program) (n : ModId) : Prop :=
  ∀ x ∈ inventory p n, ∀ y ∈ inventory p n, x.2.name = y.2.name → x.2.kind.domain = y.2.kind.domain → x = y

/-- MOD-5, line 4: when a module's inventory declares each spelling once in
each domain, a final name that a record of the bound unit writes for a
module it may name resolves in it to at most one declaration. The unit's
formation reads each module's records [BUILD-1], so another module's
interface record, which the lookup reads, is a record of that module and
its declarations are in the inventory. -/
def ResolutionAtMostOne : Prop :=
  ∀ (p : Program) (u : BoundUnit) (m : ModId) (f : FileId) (n : ModId) (name : String) (dom : Domain)
    (d₁ d₂ : DeclView),
    boundUnit p = .ok u → m ∈ u.modules → n ∈ u.modules → f ∈ p.recordsOf m → p.mayName m n = true →
    InventoryOnce p n → Declares p m f n name dom d₁ → Declares p m f n name dom d₂ → d₁ = d₂

/-- MOD-14: when a module's public signatures pass MOD-14, every path they
write that resolves names a prelude declaration or a public declaration of
the module or of a module its row lists. The signatures are those of public
functions and consts and the types of public fields. -/
def PublicSignatureVisibleToClients : Prop :=
  ∀ (pr : Params) (p : Program) (m : ModId), mod14 pr p m = [] →
    ∀ d ∈ (p.view m.interfaceFile).decls, d.isPublic = true →
      ∀ uf ∈ d.clientNames, uf.2.all (fun n => (d.fields.find? (·.name == n)).any (·.isPublic)) = true →
      ∀ (dom : Domain) (q : Path) (t : Target),
        uf.1.kind = .path dom q → resolvePath pr p m m.interfaceFile dom q = some t →
        p.isBundleModule m = false → clientTarget p m t = true

/-- MOD-15: correspondence between a declaration and a definition is an
equivalence. -/
def CorrespondenceEquivalence : Prop := Equivalence Corresponds

theorem correspondenceEquivalence : CorrespondenceEquivalence := by
  unfold CorrespondenceEquivalence
  exact ⟨fun _ => rfl, fun h => Eq.symm h, fun h₁ h₂ => Eq.trans h₁ h₂⟩

/-- Both single-entry composition and the whole-program check go through
this completion test before accepting the selected entries. -/
theorem composeEntries_accept {α : Type} {pr : Params} {fuel : Nat} {sel : Select}
    {others : List ModuleJudgment} {checks : InstanceChecks α} {supplied : DeclRef → Bool}
    {p : Program} {u : BoundUnit} {es : List EntryDecl}
    (accepted : composeEntries pr fuel sel others checks supplied p u es = .accept) :
    unitVerdicts pr sel others p u.modules [] = none ∧
      ∀ e ∈ es, entryWalksEnd pr fuel checks p e = true := by
  simp only [composeEntries] at accepted
  split at accepted <;> try contradiction
  rename_i passed
  split at accepted
  · rename_i ended
    exact ⟨passed, fun e he =>
      List.all_eq_true.mp ended (walkEntry pr fuel checks p e) (List.mem_map_of_mem he)⟩
  · contradiction

/-- A function that a module of the unit declares, or a prelude function. -/
def FunctionDeclared (p : Program) (ms : List ModId) : DeclRef → Prop
  | .prel _ => True
  | .decl n name => n ∈ ms ∧ ∃ x ∈ inventory p n, x.2.kind = .func ∧ x.2.name = name

mutual
/-- The functions that a function-kind argument names, at every depth. -/
def FnArg.refs : FnArg → List DeclRef
  | .formal _ => []
  | .ref r _ fns => r :: FnArg.refsList fns

def FnArg.refsList : List FnArg → List DeclRef
  | [] => []
  | a :: as => FnArg.refs a ++ FnArg.refsList as
end

/-- Every function-kind argument that a call in the unit writes names a
function the unit declares. Typing resolves such an argument where it is
written (FN-2, FN-3, part L3) and the view keeps only its identity.
`CallArgumentsTyped` proves this of an accepted program. -/
def CallArgumentsDeclared (p : Program) (ms : List ModId) : Prop :=
  ∀ m ∈ ms, ∀ f ∈ p.recordsOf m, ∀ d ∈ (p.view f).decls, ∀ c ∈ (d.typingIn m).calls,
    ∀ q tys fns, c.callee = .func q tys fns → ∀ r ∈ FnArg.refsList fns, FunctionDeclared p ms r

/-- MOD-8, line 4: an entry that composes has a definition, or one the build
supplies, for every function of its execution closure. The entry names a
declared function: MOD-9's resolution check gives it for a module program,
and part L3's invocation of `main` for a source bundle. Function-kind
arguments name declared functions, which part L3 gives. An accepted entry's
walk of its closure has ended (`composeEntries_accept`). -/
def ComposedClosureDefined : Prop :=
  ∀ (α : Type) (pr : Params) (fuel : Nat) (sel : Select) (others : List ModuleJudgment)
    (instanceCheck : InstanceChecks α) (supplied : DeclRef → Bool)
    (p : Program) (u : BoundUnit) (e : EntryDecl),
    SelectsByContent sel → boundUnit p = .ok u →
    FunctionDeclared p u.modules (entryFunction p.ownRoot e) → CallArgumentsDeclared p u.modules →
    composes pr fuel sel others instanceCheck supplied p u e = .accept →
    ∀ x ∈ closure pr fuel p (entryFunction p.ownRoot e),
      (definitionOf p x.1.fn).isSome = true ∨ supplied x.1.fn = true ∨ ∃ n, x.1.fn = .prel n

/-- MOD-17: an entry that states the no-heap requirement and composes has no
function in its execution closure that uses the heap on its own. An accepted
entry's walks have ended, so each function's use of the heap is decided. -/
def NoHeapClosureSound : Prop :=
  ∀ (α : Type) (pr : Params) (fuel : Nat) (sel : Select) (others : List ModuleJudgment)
    (instanceCheck : InstanceChecks α) (supplied : DeclRef → Bool)
    (p : Program) (u : BoundUnit) (e : EntryDecl),
    SelectsByContent sel → boundUnit p = .ok u → e.noHeap = true →
    composes pr fuel sel others instanceCheck supplied p u e = .accept →
    ∀ x ∈ closure pr fuel p (entryFunction p.ownRoot e), usesHeapOnOwn pr fuel p x.1 = some false

/-- MOD-17, its Rejection line: the function a no-heap rejection names is in
the entry's closure and uses the heap on its own. -/
def NoHeapReportUsesHeap : Prop :=
  ∀ (pr : Params) (fuel : Nat) (p : Program) (e : DeclRef) (r : Rejection),
    noHeapReport pr fuel p e = some r →
    ∃ x ∈ closure pr fuel p e, usesHeapOnOwn pr fuel p x.1 = some true ∧ r.site = declSite p x.1.fn

/-- Replace the entries of the program's own graph [MOD-9]. A source
bundle has no graph of its own and starts at `main` [PROG-3]. -/
def withEntries (p : Program) (es : List EntryDecl) : Program :=
  match p.main with
  | .bundle _ => p
  | .graph r =>
    { p with graphs := p.graphs.map fun x => if x.1 == r then (x.1, { x.2 with entries := es }) else x }

/-- Each program supplies its own instance checks. Composition reads the
reports of the two runs, while the supplying chapter can compare visits
without requiring equality of the programs stored in their scopes. -/
def EntryInputsAgree {α : Type} (pr : Params) (fuel : Nat) (others : List ModuleJudgment)
    (left right : InstanceChecks α) (p q : Program) (e : EntryDecl) : Prop :=
  (∀ j ∈ others, ∀ m, j.judge q m = j.judge p m) ∧
  (runEntry pr fuel left p (entryFunction p.ownRoot e)).reports =
    (runEntry pr fuel right q (entryFunction q.ownRoot e)).reports ∧
  scheduleEnds pr fuel left p e = scheduleEnds pr fuel right q e

-- spec MOD-9 0845ba02273d2bbb
/-- MOD-9, line 3. Changing the other entries preserves this entry's
conditions and composition when the other chapters supply equal inputs. -/
def EntriesIndependent : Prop :=
  ∀ (α : Type) (pr : Params) (fuel : Nat) (sel : Select) (others : List ModuleJudgment)
    (left right : InstanceChecks α) (supplied : DeclRef → Bool)
    (p : Program) (u : BoundUnit) (e : EntryDecl) (es : List EntryDecl),
    let q := withEntries p es
    EntryInputsAgree pr fuel others left right p q e →
    entryWalksEnd pr fuel left p e = entryWalksEnd pr fuel right q e ∧
    entryConditions pr fuel left supplied p u e = entryConditions pr fuel right supplied q u e ∧
    composes pr fuel sel others left supplied p u e = composes pr fuel sel others right supplied q u e

/-- The home module of a resolved target, including a variant's enum. -/
def Target.inUnit (ms : List ModId) : Target → Prop
  | .module m | .decl (.decl m _) _ | .variant (.decl m _) _ _ => m ∈ ms
  | _ => True

-- spec PROG-1 22906eca39a893e7
/-- A declaration use resolves in the bound unit. A name alone can use
any alias of the record. An alias header is judged as an alias: the
complete path of a module alias can also spell a call in another role. -/
def ClosedWorld : Prop :=
  ∀ (pr : Params) (p : Program) (u : BoundUnit) (m : ModId) (f : FileId),
    boundUnit p = .ok u → m ∈ u.modules → f ∈ p.recordsOf m →
    (∀ a ∈ (p.view f).aliases, ∀ t, aliasTarget p m f a = .target t → t.inUnit u.modules) ∧
    (∀ dom (q : Path) (t : Target), (q.root = Root.here ∨ q ∈ (p.view f).references m) →
      resolvePath pr p m f dom q = some t → t.inUnit u.modules)

/-- Two graph records alike but for the order of each row's dependencies. -/
def SameUpToDepOrder (g g' : GraphRecord) : Prop :=
  g.bindings = g'.bindings ∧ g.entries = g'.entries ∧ g.rows.length = g'.rows.length ∧
    ∀ (i : Nat) (r r' : Row), g.rows[i]? = some r → g'.rows[i]? = some r' →
      r.path = r'.path ∧ r.site = r'.site ∧ List.Perm r.deps r'.deps

-- spec MOD-1 55ebc0059ae93c01
/-- MOD-1, line 6: the meaning of a graph does not depend on the written
order of a row's dependencies: two programs whose graphs differ only in it
read the same packages, and each module lists the same modules. -/
def GraphMeaningOrderFree : Prop :=
  ∀ (p p' : Program) (w w' : Walk) (r : DirId),
    p.host = p'.host → p.stdRoot = p'.stdRoot → p.main = p'.main → p.records = p'.records →
    p.graphs.map (·.1) = p'.graphs.map (·.1) →
    (∀ (d : DirId) (g g' : GraphRecord), p.graphs.lookup d = some g → p'.graphs.lookup d = some g' →
      SameUpToDepOrder g g') →
    graphFormation p r = .ok w → graphFormation p' r = .ok w' →
    w = w' ∧ ∀ m : ModId, List.Perm (p.deps m) (p'.deps m)

end Kernel.Modules
