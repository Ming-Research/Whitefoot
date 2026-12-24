import Whitefoot.TypeProof.Execution

/-!
# The statements of chapter 6's rules

The consequences chapter 6 of the draft states of its name resolution,
declarations, generics, typing and assignment, and the agreement of each
computed judgment with its definition, each written as a closed `Prop`.
`theorems.txt` lists each with its part, L3, and whether it is proved;
`lake exe theorems` checks the list against this library.
-/

namespace Kernel

open Modules (Program ModId FileId DeclView Site PlaceW DeclRef ConstW)

/-! ## TYPE-6 -/

/-- TYPE-6: a lookup of a name written alone, other than a label, that
succeeds finds the one visible candidate of its spelling of an admitted
class. -/
def LookupUnique : Prop :=
  ∀ (sc : NameScope) (u : NameUse) (x : Found), u.domain ≠ .label → u.path.single?.isSome = true →
    lookup sc u = .ok x → sc.candidates u = [x]

/-- TYPE-6: what a lookup finds depends on the use only through its
spelling, the domain and the classes its syntactic role selects, and its
point: the role's name, the rule that states the lookup and the site take no
part. -/
def LookupByRoleOnly : Prop :=
  ∀ (sc : NameScope) (u v : NameUse), u.path = v.path → u.domain = v.domain → u.admits = v.admits →
    u.point = v.point → lookup sc u = lookup sc v

/-- TYPE-6 over part L13's resolution: a qualified path's lookup finds what
`resolvePath` finds in one of the module domains of its domain, and a name
written alone that finds a module-level declaration finds one that
`resolveName` finds, or a constructor or built-in bound of the prelude. -/
def LookupExtendsResolve : Prop :=
  ∀ (sc : NameScope) (u : NameUse) (t : Modules.Target) (c : DeclClass), lookup sc u = .ok (.target t c) →
    match u.path.single? with
    | none => ∃ md ∈ u.domain.moduleDomains, Modules.resolvePath sc.pr sc.p sc.m sc.f md u.path = some t
    | some name =>
      (∃ md ∈ u.domain.moduleDomains, Modules.resolveName sc.pr sc.p sc.m sc.f md name = some t) ∨
        (name, c) ∈ sc.l3.prelExtra ∧ t = .prelude name .typeName

/-- TYPE-6's inventory conditions give part L13's premise: a module whose
inventory passes conditions 1 to 5 declares each spelling once in each
domain of part L13 [MOD-5]. -/
def InventoryConditionsGiveOnce : Prop :=
  ∀ (pr : Modules.Params) (l3 : L3Params) (p : Program) (m : ModId),
    type6Inventory pr l3 p m = [] → Modules.InventoryOnce p m

/-- TYPE-6: a module's top-level declarations are visible whatever the item
order, so reordering a record's declarations changes no inventory
condition's verdict. -/
def InventoryOrderFree : Prop :=
  ∀ (pr : Modules.Params) (l3 : L3Params) (p : Program) (m : ModId) (f : FileId) (r : Modules.RecordView)
    (items : List Modules.ItemView), p.records.lookup f = some r → items.Perm r.items →
    (type6Inventory pr l3 { p with records := p.records.map fun (g, x) =>
        if g = f then (g, { x with items }) else (g, x) } m).isEmpty = (type6Inventory pr l3 p m).isEmpty

/-! ## TYPE-2, TYPE-8 and FN-2 -/

/-- TYPE-2: a declaration whose modifier removes copy has no copy, and one
whose modifier is `nodrop` has no drop either, at its own instance. -/
def ModifierRemovesCapability : Prop :=
  ∀ (inv : Inventory) (m : ModId) (n : String) (decl : Decl),
    inv.find? (.program m n) = some decl →
    let t := ownInstance (.program m n) decl
    (decl.modifier ≠ .none → ¬ HasCopy inv [] t) ∧
      (decl.modifier = .nodrop → ¬ HasDrop inv [] t)

/-- TYPE-8: a declaration that typing accepts stores no reference: no field
or payload field it declares is of a reference kind at any depth. -/
def NoReferenceStored : Prop :=
  ∀ (sc : NameScope) (inv : Inventory), (typeDecl sc inv).1 = [] →
    ∀ fl ∈ sc.d.fields, ∀ ty, elabTy sc none fl.site fl.ty = .ok ty →
      ∀ x ∈ ty.withArgs, ∀ (paged : Bool) (e : Ty), ¬ x.beq (.run paged e) = true

/-- TYPE-2's condition 4 decides its definition: the walk finds a layout
cycle exactly when the type has one. -/
def LayoutCycleDecides : Prop :=
  ∀ (inv : Inventory) (t : Ty), L3.Regular inv → L3.Applied inv t →
    ((decideLayoutCycle inv t).isSome = true ↔ LayoutCycle inv t) ∧
    ∀ path, decideLayoutCycle inv t = some path → ∃ n, path ∈ layoutCycles inv t n [] t

/-- A closed reset can take an open instance to a cycle strictly below it.
The witness starts at the instance that returns to itself. -/
def LayoutCyclesBelow : Prop :=
  ∀ pr l3 p unit, Modules.boundUnit p = .ok unit → L3.PassesFN6 pr l3 p →
    let inv := Inventory.ofProgram pr l3 p
    L3.Declarations inv →
    (∀ m ∈ p.unitModules, type6Inventory pr l3 p m = []) →
    (∀ m file d, (m, file, d) ∈ p.nominals → ∀ decl, inv.find? (.program m d.name) = some decl →
      let t := ownInstance (.program m d.name) decl
      L3.CyclicBelow inv t → L3.ReportedBelow pr l3 p unit m t ∨
        (¬ L3.Regular inv ∧ ∃ b, L3.LayoutSearch.search inv .belowRoot t = .blocked b ∧
          L3.LayoutObstruction inv t b)) ∧
    ∀ m ∈ p.unitModules, ∀ r ∈ layoutCycleFaults pr l3 p inv p.nominals p.unitOrdinal m,
      ∃ file d decl owner, (m, file, d) ∈ p.nominals ∧ inv.find? (.program m d.name) = some decl ∧
        L3.CycleReport pr l3 p unit owner (ownInstance (.program m d.name) decl) r

/-- On a regular inventory a reachable layout cycle always yields a report
in the checking module, even when its site belongs to a dependency. -/
theorem layoutReportOfRegular (below : LayoutCyclesBelow)
    (pr : Modules.Params) (l3 : L3Params) (p : Program) (unit : Modules.BoundUnit)
    (bound : Modules.boundUnit p = .ok unit) (fn6 : L3.PassesFN6 pr l3 p)
    (regular : L3.Regular (Inventory.ofProgram pr l3 p))
    (clean : ∀ m ∈ p.unitModules, type6Inventory pr l3 p m = [])
    (m : ModId) (file : FileId) (d : DeclView) (hn : (m, file, d) ∈ p.nominals)
    (decl : Decl) (get : (Inventory.ofProgram pr l3 p).find? (.program m d.name) = some decl)
    (cyc : L3.CyclicBelow (Inventory.ofProgram pr l3 p) (ownInstance (.program m d.name) decl)) :
    L3.ReportedBelow pr l3 p unit m (ownInstance (.program m d.name) decl) :=
  ((below pr l3 p unit bound fn6 regular.1 clean).1 m file d hn decl get cyc).resolve_right
    (fun blocked => blocked.1 regular)

/-- TYPE-2 and OP-9 give a ceiling for a concrete storage demand when
neither the demand nor a type it expands lies on a layout cycle. -/
def LayoutAcyclicWellFormed : Prop :=
  ∀ inv t, L3.Regular inv → L3.Stored inv t → ¬ L3.CyclicBelow inv t →
    (layoutOf inv t).isSome = true

/-- FN-2: a bound that admits an argument grants the capability it names. -/
def BoundGrantsCapability : Prop :=
  ∀ (inv : Inventory) (ctx : List Bound) (nc : Nat) (t : Ty),
    L3.Declarations inv → L3.ArgumentType inv ctx nc t →
    (Bound.admits inv ctx .copy t = true → HasCopy inv ctx t) ∧
      (Bound.admits inv ctx .drop t = true → HasDrop inv ctx t) ∧
      (Bound.admits inv ctx .eq t = true → IsEqType inv ctx t)

/-- FN-2: an instantiation whose arguments every bound admits forms a type
whose arguments are each admitted, at any depth. -/
def InstantiationPreservesWellFormed : Prop :=
  ∀ (inv : Inventory) (ctx : List Bound) (nc : Nat) (site : Site) (t : Ty),
    L3.Declarations inv → L3.ArgumentType inv ctx nc t → instantiationFaults inv ctx site t = [] →
    ∀ x ∈ t.withArgs, ∀ (d : DeclId) (ts : List Ty) (cs : List CArg) (fs : List FnTy) (decl : Decl), x.beq (.named d ts cs fs) = true →
      inv.find? d = some decl → ∀ (k : Nat) (b : Bound) (a : Ty), decl.tparams[k]? = some b → ts[k]? = some a →
        Bound.admits inv ctx b a = true

/-! ## FN-6 -/

/-- MOD-10 and PROG-2 select every function named by a use in a unit
declaration or by the type of a constant it reads. -/
def AllCallTargetsSelected : Prop :=
  ∀ pr l3 p, L3.CallTargetsSelected pr l3 p

/-- Finiteness in the FN-6 domain. No restriction on expansion cost
occurs in the reachability relation or in this statement. The module
judgments supply the bound unit; an entry and a definition are found
without it, and the selection of the modules a record names is MOD-10's. -/
def InstancesFinite : Prop :=
  ∀ pr l3 p, L3.Formed pr l3 p → L3.PassesFN6 pr l3 p →
    (∃ u, Modules.boundUnit (p.typed pr l3) = .ok u) →
    L3.FiniteInstances pr l3 p ∧
    ∀ enc, L3.EncodingFaithful enc → L3.ViewOf enc pr l3 p →
      ∀ r, L3.Entry pr l3 p r → L3.Successors enc pr l3 p r

/-! ### The parts of `InstancesFinite` and `PartTypesFinite`

Each part's proof takes the others' statements only as premises. A
cycle of calls through a function argument may cross modules, so the
statements bound the written arcs: a growing argument is always written. -/

/-- FN-6 and MOD-10: a cycle of written arcs stays in one module, whose
own judgment sees it, since a module names only itself and its rows'
dependencies and an accepted graph has no cycle. -/
def WrittenCyclesStayInModule : Prop :=
  ∀ pr l3 p u, L3.Formed pr l3 p → Modules.boundUnit p = .ok u →
    ∀ x y, L3.WrittenArc pr l3 p x y → L3.Walk (L3.WrittenArc pr l3 p) y x →
      ∃ m, L3.Arc pr l3 p m x y ∧ L3.Walk (L3.Arc pr l3 p m) y x

/-- The unit's declarations, the uses each writes and the constant types
each reads are finitely many, and a function's signature is read from what
it writes. -/
def WrittenUsesFinite : Prop :=
  ∀ pr l3 p, L3.Formed pr l3 p →
    (∃ scopes : List (DeclRef × NameScope), ∀ r sc, L3.ScopeOf pr l3 p r sc → (r, sc) ∈ scopes) ∧
    ∀ r sc, L3.ScopeOf pr l3 p r sc →
      L3.FiniteSet (fun x : Site × L3.Argument => L3.Use sc x.1 x.2) ∧
      L3.FiniteSet (L3.ConstantItem sc) ∧
      ∀ a, L3.SignatureItem sc a → ∃ s, L3.Use sc s a

/-- FN-6: the terms the unit generates and those its nominals generate
through their fields are finitely many. -/
def GeneratedFinite : Prop :=
  ∀ pr l3 p, L3.Formed pr l3 p → L3.PassesFN6 pr l3 p →
    L3.FiniteSet (L3.FieldGenerated pr l3 p) ∧
    L3.FiniteSet (L3.Generated pr l3 p)

/-- Every instance an entry reaches is generated, and every call it makes
is a dependency of the unit, a call through a function argument included. -/
def CallsCovered : Prop :=
  ∀ pr l3 p u, L3.Formed pr l3 p → Modules.boundUnit p = .ok u →
    ∀ r, L3.Entry pr l3 p r →
      (∀ i, L3.Reachable pr l3 p r i → L3.Generated pr l3 p (.function i.fn i.args)) ∧
      ∀ i j s, L3.Reachable pr l3 p r i → L3.Requests pr l3 p i j s →
        ∀ sc, L3.Defined pr l3 p j.fn sc →
          ∃ e, L3.DependencyOf pr l3 p e ∧ e.src = i.fn ∧ e.dst = j.fn ∧ e.site = s

/-- An applied type's owned parts are finitely many once the terms the
nominals generate through their fields are. -/
def PartTypesFromFields : Prop :=
  ∀ pr l3 p, L3.Formed pr l3 p → L3.FiniteSet (L3.FieldGenerated pr l3 p) →
    ∀ t, L3.Applied (Inventory.ofProgram pr l3 p) t →
      L3.FiniteSet (OwnedPart (Inventory.ofProgram pr l3 p) t)

/-- The same schedule gives MOD-9 independence and covers every reachable
instance, including rejected instances. With no entries L13 checks only
the unit's own modules and asks for no closure. Completed walks of a
program that passes module checks give coverage at every fuel. With L3's
rows, some fuel ends them all. An accepting check read only walks
that ended. This last implication needs no evidence that the input records
came from syntax. -/
def AcceptedClosureEnds : Prop :=
  ∃ visit : L3.NominalVisits,
    (∀ pr fuel l3 p, L3.EntryChecksIndependent visit pr fuel l3 p) ∧
    ∀ pr l3 sel supplied p,
      (∀ u, L3.ModulesPass pr l3 sel p u →
        (L3.UsesRows pr (Inventory.ofProgram pr l3 p) →
          ∃ n, ∀ fuel, n ≤ fuel → ∀ e, L3.Selected pr l3 p e →
            Modules.entryWalksEnd pr fuel (L3.entryChecks visit pr l3 p) (p.typed pr l3) e = true) ∧
        ∀ fuel, L3.EntryCoverage visit pr fuel l3 supplied p u) ∧
      (∀ fuel, Modules.SelectsByContent sel →
        Modules.check pr fuel sel (chapter6Judgments pr l3) (L3.entryChecks visit pr l3 p)
          supplied (p.typed pr l3) = .accept →
        ∀ e ∈ Modules.namedEntries (p.typed pr l3),
          (∃ u, L3.RawModulesPass pr l3 sel p u) ∧
          Modules.entryWalksEnd pr fuel (L3.entryChecks visit pr l3 p) (p.typed pr l3) e = true)

/-! ## CONST-1 -/

/-- CONST-1: a const argument admitted where it is written, whose value its
written terms fix, each named const at the value CONST-2 gives it, has a
value in `u64` that lies in its parameter's type. -/
def ConstArgInRange : Prop :=
  ∀ (sc : NameScope) (c : ConstW) (ty : Ty) (pt : Point) (site : Site) (a : CArg)
    (r : Except ConstFault Nat),
    (c.left :: (c.op.map (·.2.2)).toList).any (ctermSymbolic sc pt site) = false →
    const1Faults sc c (some ty) pt site = [] → elabConst sc pt site c = .ok a →
      a.value (constNameInt sc pt site) = some r →
        ∃ v, r = .ok v ∧ ∀ bits signed, ty.intRange? = some (bits, signed) → inRange bits signed v = true

/-- CONST-1: a symbolic const argument is identified by its operation and its
ordered terms, as part L13's instances hold it: two arguments that one
instance cannot tell apart are one argument. -/
def ConstArgSymbolicIdentity : Prop :=
  ∀ (nt : Nat) (a b : CArg), CArg.toTyRef nt a = CArg.toTyRef nt b → a = b

/-! ## TYPE-5 and SET-1 -/

/-- TYPE-5: typing gives each binder one mode and type, the one its
initializer gives. -/
def BinderTypeFunctional : Prop :=
  ∀ (sc : NameScope) (inv : Inventory) (x : String × Point × ScopeKey) (a b : LocalTy),
    L3.CheckedScope sc inv → (typeDecl sc inv).1 = [] →
    (x, a) ∈ (typeDecl sc inv).2.locals → (x, b) ∈ (typeDecl sc inv).2.locals → a = b

/-- SET-1: an assignment evaluates its right side first and stores once, last. -/
def AssignStoresOnce : Prop :=
  ∀ (t : PlaceW), (assignSteps t).count .store = 1 ∧ (assignSteps t).head? = some .rhs ∧
    (assignSteps t).getLast? = some .store

/-- Typing fills part L13's view: each call of a typed function's view is a
call its body writes, at that call's site. -/
def TypingFillsView : Prop :=
  ∀ (pr : Modules.Params) (l3 : L3Params) (inv : Inventory) (p : Program) (m : ModId) (f : FileId) (d : DeclView),
    d.kind = .func →
    let sc := NameScope.of pr l3 p m f d
    (typedDecl pr l3 inv p m f d).calls = d.writtenCalls.filterMap fun (i, c) =>
      (calleeView sc (typeBinders d.header.generics).length i c).map fun ce =>
        ({ callee := ce, site := c.site } : Modules.CallView)

/-- FN-2, FN-3: every function that an argument of an accepted program's call
names, at any depth, is one the unit declares. This is the premise that part
L13's `ComposedClosureDefined` takes of a typed program. -/
def CallArgumentsTyped : Prop :=
  ∀ pr l3 sel p u, L3.ModulesPass pr l3 sel p u →
    Modules.CallArgumentsDeclared (p.typed pr l3) u.modules

/-- MOD-8, line 4, for an accepted program: every function of a composed
entry's execution closure has a definition, one the build supplies, or is the
prelude's. No premise about the entry or the calls remains. -/
def AcceptedClosureDefined : Prop :=
  ∀ (α : Type) (pr : Modules.Params) (fuel : Nat) (l3 : L3Params) (sel : Modules.Select)
    (others : List Modules.ModuleJudgment) (checks : Modules.InstanceChecks α) (supplied : DeclRef → Bool)
    (p : Program) (u : Modules.BoundUnit) (e : Modules.EntryDecl),
    L3.ModulesPass pr l3 sel p u → L3.Selected pr l3 p e →
    Modules.composes pr fuel sel others checks supplied (p.typed pr l3) u e = .accept →
    ∀ x ∈ Modules.closure pr fuel (p.typed pr l3) (Modules.entryFunction (p.typed pr l3).ownRoot e),
      (Modules.definitionOf (p.typed pr l3) x.1.fn).isSome = true ∨ supplied x.1.fn = true ∨
        ∃ n, x.1.fn = .prel n

/-! ## What a module's verdict reads -/

/-- MOD-8 for chapter 6: each of its judgments reads of a module only its own
records, the graph, the prelude and the interfaces reachable along its rows,
another module's const included, whose value is its interface's. This is the
premise part L13's `ModuleVerdictReadsOnlyInterfaces` takes of the other
chapters' judgments. MOD-9 additionally preserves each judgment when
the graph's entry list changes. -/
def Chapter6ReadsOnlyInterfaces : Prop :=
  ∀ (pr : Modules.Params) (l3 : L3Params),
    (∀ j ∈ chapter6Judgments pr l3, Modules.ReadsOnly Modules.closureScope j) ∧
    ∀ p, L3.EntryJudgmentsIndependent pr l3 p

end Kernel
