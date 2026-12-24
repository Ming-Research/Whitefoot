import Whitefoot.TypeProof.NominalOrigins

/-! # Written dependencies and calls of concrete instances

A function actual is an FN-6 dependency at the point of supply. Only
a written call, possibly through that actual, is an execution step.
-/

namespace Kernel
namespace L3
open Modules (DeclRef Site Program Params)

def ScopeOf (pr : Params) (l3 : L3Params) (p : Program) (r : DeclRef) (sc : NameScope) : Prop :=
  ∃ m ∈ p.unitModules, ∃ f d, (f, d) ∈ moduleDecls p m ∧
    (d.kind = .func ∨ d.kind = .struct ∨ d.kind = .enum) ∧
    r = .decl m d.name ∧ sc = NameScope.of pr l3 p m f d

/-- The same name may have both a signature record and a definition. -/
def Defined (pr : Params) (l3 : L3Params) (p : Program) (r : DeclRef) (sc : NameScope) : Prop :=
  ∃ m f d, Modules.definitionOf p r = some (m, f, d) ∧ sc = NameScope.of pr l3 p m f d

/-- Resolve the target, retaining the uninstantiated ordered actuals.
A formal includes a member of an expanded introduction. -/
def TargetOf (sc : NameScope) (i : Nat) (c : Modules.CallW) (target : Argument) : Prop :=
  let cx := TCtx.of sc (Inventory.ofProgram sc.pr sc.l3 sc.p)
  match (Id.run ((resolveCallee cx (some i) c).run {})).1 with
  | some (.formal g) =>
    ∃ k : Nat, (fnBinders sc)[k]? = some g.name ∧ target = .fnParam k
  | some (.member r iface name) =>
    ∃ gi g, memberApp sc r c = .ok (gi, g) ∧
      ∃ j k : Nat, ∃ mem, iface.members[j]? = some mem ∧ mem.name = name ∧
        (fnBinders sc)[k]? = some s!"#{gi}.{j} {mem.name}" ∧ target = .fnParam k
  | some (.source m _ d) =>
    ∃ args, Expands sc (some i) c.site c.targs args ∧ target = .function (.decl m d.name) args
  | some (.prelude n) =>
    (sc.l3.exchange n = true ∨ sc.l3.opKind n = none) ∧
    ∃ args, Expands sc (some i) c.site c.targs args ∧ target = .function (.prel n) args
  | _ => False

def Call (sc : NameScope) (site : Site) (target : Argument) : Prop :=
  ∃ i c, (i, c) ∈ sc.d.writtenCalls ∧ site = c.site ∧ TargetOf sc i c target

def ItemAt (sc : NameScope) (pt : Point) (s : Site) (w : Modules.TyW) (a : Argument) : Prop :=
  ∃ xs, Expands sc pt s (referentItems sc pt s w) xs ∧ a ∈ xs

theorem ItemAt.entryIntact {sc pt s a} {e : Modules.BindEntry}
    (h : ItemAt sc pt s (entryItem e) a) : EntryIntact e := by
  obtain ⟨xs, read, _⟩ := h
  by_cases ok : EntryIntact e
  · exact ok
  · simp only [entryItem, ok, ↓reduceIte] at read
    exact False.elim (read.noEmptyItem (List.mem_cons_self ..))

def WrittenItem (sc : NameScope) (pt : Point) (s : Site) (w : Modules.TyW) : Prop :=
  (pt, w, s) ∈ expansionItems sc.d ∨
    (pt = none ∧ ∃ entry ∈ sc.d.entries, s = entry.site ∧ w = entryItem entry)

/-- Read a member in its interface and rename the interface parameters
into the introducing header, including earlier groups' offsets. -/
def MemberUse (sc : NameScope) (s : Site) (a : Argument) : Prop :=
  s = sc.d.site ∧ ∃ gi : Nat, ∃ g, sc.d.header.generics[gi]? = some g ∧
    ∃ r isc, groupScope sc g = some (r, isc) ∧ ∃ mem ∈ isc.d.members,
      ∃ w b, w ∈ signatureTypes mem.sig ∧ ItemAt isc none mem.site w b ∧
        substitute (forwards sc gi g) b = some a

def Construction (sc : NameScope) (s : Site) (id : DeclId) (xs : List Argument) : Prop :=
  let cx := TCtx.of sc (Inventory.ofProgram sc.pr sc.l3 sc.p)
  ∃ pt c, ((∃ i, pt = some i ∧ (i, c) ∈ sc.d.writtenCalls) ∨
      (pt = none ∧ c ∈ sc.d.initializerCalls)) ∧ s = c.site ∧
    (∃ variant, (Id.run ((resolveCallee cx pt c).run {})).1 = some (.construct id variant)) ∧
    Expands sc pt s c.bare xs

def ArgumentUse (sc : NameScope) (s : Site) (a : Argument) : Prop :=
  MemberUse sc s a ∨
  (∃ pt w, WrittenItem sc pt s w ∧ ItemAt sc pt s w a) ∨
  ∃ id xs, Construction sc s id xs ∧ a = .nominal id xs

def Use (sc : NameScope) (s : Site) (a : Argument) : Prop :=
  Call sc s a ∨ ArgumentUse sc s a

/-- The argument's own prefix determines its arity. A sibling in the
surrounding type or call cannot supply a missing argument. -/
def RawFunction (sc : NameScope) (pt : Point) (s qualifierSite : Site) (q : Modules.Path)
    (qualifier items : List Modules.TyW) : Prop :=
  ∃ ordinal k a rest tail, (rawTokens sc.d)[ordinal]? = some (pt, s, q, k, a, rest) ∧
    qualifierSite = (sc.d.rawQualifierSites.lookup ordinal).getD s ∧
    fnArgumentItems k a rest = some (qualifier, items, tail)

/-- FN-3 condition 6 concerns a generic actual's complete list. Condition 9
reads the written items of a callable with no further parameters, before
group expansion. Both name the raw argument's own site. -/
def RawChecks (sc : NameScope) (errors : List Staged) : Prop :=
  ∀ pt s qualifierSite q qualifier items, RawFunction sc pt s qualifierSite q qualifier items →
    let partialArg := ∃ payload, (Modules.Stage.semantic, condRej "FN-3" 6 s (q.text :: payload)) ∈ errors
    match fnArgTarget sc q pt s qualifier with
    | .error miss =>
      if q.single?.isSome && sc.l3.opNames.contains ((q.comps.getLast?).getD "") then partialArg
      else ∀ r ∈ fnArgNameFaults sc q pt s qualifierSite qualifier miss, r ∈ errors
    | .ok target =>
      (target.takesArguments sc = false → items ≠ [] →
        (Modules.Stage.semantic, condRej "FN-3" 9 s
          (qualifiedCalleeSpelling q (qualifier.map argumentSpelling) :: items.map argumentSpelling)) ∈ errors) ∧
      (target.takesArguments sc = true →
        (∃ r xs ks, target.ordinaryRef = some r ∧ Expands sc pt s items xs ∧
          functionHeader sc r = some ks ∧ xs.map Argument.kind ≠ ks) → partialArg)

/-- A binding contributes a fixed argument list. Inspect each written
use before expansion, since an applied binding has no Expands derivation.
The binding declaration's own head names its interface. -/
def BindingUses (sc : NameScope) (errors : List Staged) : Prop :=
  ∀ (root j : Nat) pt w parent q n r b,
    sc.d.constRoots[root]? = some (pt, w, parent) → 0 < j →
    w[j]? = some (Modules.WTok.name q n) →
    groupTarget sc pt parent q = some (.binding r b) →
      (ArgumentsPass sc.pr sc.l3 sc.p → n = 0) ∧
      (n ≠ 0 → Cites errors (sc.d.sitesAt root j parent).argument "FN-3" 3)

/-- A binding writes its selected instantiation at the entry. Its own
FN-3 table and FN-4 refinement checks stay at the declaration, even if
no client ever expands the binding. -/
def BindingEntries (sc : NameScope) (errors : List Staged) : Prop :=
  (∀ e ∈ sc.d.entries,
    match fnArgTarget sc e.fn none e.site e.qualifier with
    | .error miss =>
      ∀ r ∈ fnArgNameFaults sc e.fn none e.site (e.qualifierSite.getD e.site) e.qualifier miss, r ∈ errors
    | .ok target =>
      (target.takesArguments sc = false → e.targs ≠ [] →
        (Modules.Stage.semantic, condRej "FN-3" 9 e.site
          (qualifiedCalleeSpelling e.fn (e.qualifier.map argumentSpelling) :: e.targs.map argumentSpelling)) ∈ errors) ∧
      (target.takesArguments sc = true →
        ∀ r xs ks, target.ordinaryRef = some r →
          Expands sc none e.site e.targs xs →
          functionHeader sc r = some ks → xs.map Argument.kind ≠ ks → Cites errors e.site "FN-2" 1)) ∧
  ∀ bad ∈ entryFaults sc sc.d, bad ∈ errors ∧ ∃ e ∈ sc.d.entries, bad.2.site = e.site

def DirectChecks (sc : NameScope) (errors : List Staged) : Prop :=
  let cx := TCtx.of sc (Inventory.ofProgram sc.pr sc.l3 sc.p)
  ∀ i c, (i, c) ∈ sc.d.writtenCalls →
    let callee := (Id.run ((resolveCallee cx (some i) c).run {})).1
    let generics := match callee with
      | some (.source _ _ d) => some d.header.generics
      | some (.prelude n) => if sc.l3.exchange n then none else (sc.l3.prelSig n).map (·.generics)
      | _ => none
    (∀ n, callee = some (.prelude n) → sc.l3.exchange n = true → c.targs ≠ [] →
      (Modules.Stage.semantic, {
        rule := "OP-10", site := c.site,
        payload := n :: (c.targs.map argumentSpelling ++ ["no written arguments"]),
        repair := some "remove the written generic arguments" }) ∈ errors) ∧
    (generics = some [] → c.targs ≠ [] →
      (Modules.Stage.semantic, condRej "FN-2" 4 (boundCalleeSite sc.d (some i) c)
        (c.callee.text :: c.targs.map argumentSpelling)) ∈ errors) ∧
    ∀ r xs ks, TargetOf sc i c (.function r xs) → directHeader sc r = some ks →
      xs.map Argument.kind ≠ ks → generics ≠ some [] →
        match r with
        | .prel n =>
          if Prelude.implicitHeader n then
            ∃ bad, (Modules.Stage.semantic, bad) ∈ errors ∧ bad.rule = "OP-10" ∧ bad.site = c.site
          else Cites errors c.site "FN-2" 1
        | _ => Cites errors c.site "FN-2" 1

/-- A written slice starts at a particular token of one root. -/
def SliceAt (o : ArgumentPosition) (w : Modules.TyW) : Prop :=
  ∃ pre tail : Modules.TyW, pre.length = o.tok ∧
    o.sc.d.constRoots[o.root]? = some (o.pt, pre ++ w ++ tail, o.parent)

def bodyStart (o : ArgumentPosition) (w : Modules.TyW) : ArgumentPosition :=
  o.atToken (o.tok + (w.length - (referentItems o.sc o.pt o.parent w).flatten.length))

/-- The exact position to trace, fixed before asking for a supplier.
For a member, keep its introduction, member and signature ordinals
and the renaming from the interface into the receiver. -/
structure Selection where
  start : ArgumentPosition
  items : List Modules.TyW
  index : Nat
  path : List Nat
  original : Argument
  via : Option (Nat × Nat × Nat × List Argument) := none

/-- A call or construction enters its written argument list below the
callee. A member begins at its own signature, before substitution. -/
inductive SelectedUse (sc : NameScope) (s : Site) (a : Argument) (id : DeclId) (xs : List Argument) :
    Selection → Prop where
  | written (o : ArgumentPosition) (w ys j path) :
      o.sc = sc → o.parent = s → WrittenItem sc o.pt s w → SliceAt o w →
      (o.tok ≠ 0 ∨ (sc.d.isTypeRoot o.root = true ∧ (o.root ≠ 0 ∨ sc.d.bindsTo = none)) ∨
        ∃ i e, sc.d.entries[i]? = some e ∧ o.root = entryRoot sc.d i ∧ w = entryItem e) →
      Expands sc o.pt s (referentItems sc o.pt s w) ys → ys[j]? = some a →
      ChildPath a path (.nominal id xs) →
      SelectedUse sc s a id xs ⟨bodyStart o w, referentItems sc o.pt s w, j, path, a, none⟩
  | member (gi : Nat) (g r) (src : NameScope) (mi pi : Nat) (mem : Modules.MemberView)
      (w ys j b path) :
      s = sc.d.site → sc.d.header.generics[gi]? = some g → groupScope sc g = some (r, src) →
      src.d.members[mi]? = some mem → (signatureTypes mem.sig)[pi]? = some w →
      Expands src none mem.site (referentItems src none mem.site w) ys → ys[j]? = some b →
      substitute (forwards sc gi g) b = some a → ChildPath a path (.nominal id xs) →
      SelectedUse sc s a id xs
        ⟨bodyStart ⟨src, none, mem.site, memberRoot src.d mi pi, 0⟩ w,
          referentItems src none mem.site w, j, path, b, some (gi, mi, pi, forwards sc gi g)⟩
  | call (i) (c : Modules.CallW) (r ys root j b path) :
      (i, c) ∈ sc.d.writtenCalls → s = c.site → TargetOf sc i c a → a = .function r ys →
      sc.d.constRoots[root]? = some (appRoot (some i) s (fun n => Modules.WTok.fnArg c.callee n) c.targs) →
      Expands sc (some i) s c.targs ys → ys[j]? = some b → ChildPath b path (.nominal id xs) →
      SelectedUse sc s a id xs ⟨⟨sc, some i, s, root, 1⟩, c.targs, j, path, b, none⟩
  | construct (pt) (c : Modules.CallW) (d ys v root j b path) :
      ((∃ i, pt = some i ∧ (i, c) ∈ sc.d.writtenCalls) ∨
        (pt = none ∧ c ∈ sc.d.initializerCalls)) → s = c.site →
      (Id.run ((resolveCallee (TCtx.of sc (Inventory.ofProgram sc.pr sc.l3 sc.p)) pt c).run {})).1 =
        some (.construct d v) → a = .nominal d ys →
      sc.d.constRoots[root]? = some (appRoot pt s (Modules.WTok.name c.callee) c.bare) →
      Expands sc pt s c.bare ys → ys[j]? = some b → ChildPath b path (.nominal id xs) →
      SelectedUse sc s a id xs ⟨⟨sc, pt, s, root, 1⟩, c.bare, j, path, b, none⟩

theorem SelectedUse.use {sc s a id xs sel} (h : SelectedUse sc s a id xs sel) :
    Use sc s a ∧ Subterm a (.nominal id xs) := by
  cases h with
  | written o w ys j path _ _ item _ _ ex hit sub =>
    exact ⟨.inr (.inr (.inl ⟨_, _, item, ys, ex, List.mem_of_getElem? hit⟩)), sub.subterm⟩
  | member gi g r src mi pi mem w ys j b path site gen group member param ex hit eq sub =>
    exact ⟨.inr (.inl ⟨site, gi, g, gen, r, src, group, mem, List.mem_of_getElem? member,
      w, b, List.mem_of_getElem? param, ⟨ys, ex, List.mem_of_getElem? hit⟩, eq⟩), sub.subterm⟩
  | call i c r ys root j b path mem site target eq _ _ hit sub =>
    refine ⟨.inl ⟨i, c, mem, site, target⟩, ?_⟩
    rw [eq]
    exact .function _ _ _ _ (List.mem_of_getElem? hit) sub.subterm
  | construct pt c d ys v root j b path mem site target eq _ ex hit sub =>
    refine ⟨.inr (.inr (.inr ⟨d, ys, ⟨pt, c, mem, site, ⟨v, target⟩, ex⟩, eq⟩)), ?_⟩
    rw [eq]
    exact .nominal _ _ _ _ (List.mem_of_getElem? hit) sub.subterm

def Selection.report (sel : Selection) (id : DeclId) (ks : List Kind) (xs : List Argument) : Prop :=
  ∃ out before,
    ChildPath sel.original sel.path (.nominal id before) ∧
    (match sel.via with
     | none => before = xs
     | some (_, _, _, actuals) => substitute actuals (.nominal id before) = some (.nominal id xs)) ∧
    SuppliesNominal out sel.start sel.start.parent sel.items sel.index sel.path ∧
    NominalReport (argumentFaults out.sc) out id ks before

/-- Check the occurrence itself even inside an incomplete parent. At a
use, cover every mismatch and account for every choice of occurrence.
Only the outer construction is judged by TYPE-5. -/
structure NominalReports (sc : NameScope) : Prop where
  localReport : ∀ (o : ArgumentPosition) q items id xs ks, o.sc = sc → NominalToken o q items id xs →
    nominalHeader sc id = some ks → fitsNominal sc id xs = false →
    NominalReport (argumentFaults sc) o id ks xs
  coverage : ∀ s a, Use sc s a → ∀ id xs, Subterm a (.nominal id xs) →
    (nominalHeader sc id).isSome = true → fitsNominal sc id xs = false →
    (Construction sc s id xs ∧ a = .nominal id xs ∧ Cites (argumentFaults sc) s "TYPE-5" 6) ∨
      ∃ sel, SelectedUse sc s a id xs sel
  origins : ∀ s a id xs sel ks, SelectedUse sc s a id xs sel →
    nominalHeader sc id = some ks → fitsNominal sc id xs = false → sel.report id ks xs

/-- The program's modules' interface records are listed and its records
have the source shape, which splits each function argument as the raw
FN-3 check reads it and gives its bindings no parameters, and a forwarded
member's receiver introduces the group whose binders it forwards. -/
structure UseBindings (sc : NameScope) (s : Site) (a : Argument) : Prop where
  interfaces : InterfacesRecorded sc.p
  records : CompleteRecords sc.p
  member : s = sc.d.site → ∀ (gi : Nat) g r (src : NameScope), sc.d.header.generics[gi]? = some g →
    groupScope sc g = some (r, src) → ∀ mem ∈ src.d.members, ∀ w ∈ signatureTypes mem.sig,
    ∀ b, ItemAt src none mem.site w b → substitute (forwards sc gi g) b = some a →
    g.kind = "interface"

theorem SourceFormat.useBindings {sc : NameScope} (source : SourceFormat sc.p)
    (valid : ∀ g ∈ sc.d.header.generics, SourceRecord.genericParam g = true) (s : Site)
    (a : Argument) : UseBindings sc s a :=
  ⟨source.interfacesRecorded, source.shape, fun _ _ g _ _ hg group _ _ _ _ _ _ _ =>
    introduction_kind (valid g (List.mem_of_getElem? hg)) group⟩

/-- No binding a use can enter declares a parameter. -/
theorem UseBindings.headers {sc : NameScope} {s : Site} {a : Argument} (u : UseBindings sc s a) :
    BindingHeadersEmpty sc.p :=
  u.records.bindingHeaders

/-- Projection to a field needs the scope of every parameter and the
kind list of every nominal. Function nodes contribute their children. -/
def Projectable (sc : NameScope) (a : Argument) : Prop :=
  ∀ b, Subterm a b → match b with
    | .nominal id xs => fitsNominal sc id xs = true
    | .function .. => True
    | x => fullArgument sc (header sc) x = true

def FunctionHeaders (sc : NameScope) (a : Argument) : Prop :=
  ∀ r xs, Subterm a (.function r xs) → (functionHeader sc r).isSome = true

def ListHeaders (sc : NameScope) (xs : List Argument) : Prop :=
  ∀ a ∈ xs, FunctionHeaders sc a

def BindingResult (sc : NameScope) (q : Modules.Path) (items : List Modules.TyW)
    (dst : NameScope) (xs : List Argument) : Prop :=
  BindingTarget sc q dst ∧ Expands sc none (sc.d.sitesAt 0 0 sc.d.site).argument items xs

def InitializerResult (sc : NameScope) (c : Modules.CallW) (id : DeclId) (xs : List Argument) : Prop :=
  let cx := TCtx.of sc (Inventory.ofProgram sc.pr sc.l3 sc.p)
  (∃ v, (Id.run ((resolveCallee cx none c).run {})).1 = some (.construct id v)) ∧
    Expands sc none c.site c.bare xs

def BindingRefusal (sc : NameScope) (errors : List Staged) : Prop :=
  ∀ q items, sc.d.bindsTo = some (q, items) →
    ∀ dst xs, BindingResult sc q items dst xs → xs.map Argument.kind ≠ header dst →
      Cites errors (sc.d.sitesAt 0 0 sc.d.site).argument "FN-3" 3

def InitializerRefusal (sc : NameScope) (errors : List Staged) : Prop :=
  let cx := TCtx.of sc (Inventory.ofProgram sc.pr sc.l3 sc.p)
  ∀ c ∈ sc.d.initializerCalls,
    (∀ bad ∈ (Id.run ((resolveCallee cx none c).run {})).2.staged, bad ∈ errors) ∧
    ∀ id xs ks, InitializerResult sc c id xs →
      nominalHeader sc id = some ks → xs.map Argument.kind ≠ ks → Cites errors c.site "TYPE-5" 6

/-- Inspect the token even if no expansion of the containing item exists.
The head of a binding is the interface being implemented. -/
def IntroductionReports (sc : NameScope) : Prop :=
  ∀ (root : Nat) pt parent (pre : Modules.TyW) q k rest,
    sc.d.constRoots[root]? = some (pt, pre ++ (.name q k :: rest), parent) →
    (root ≠ 0 ∨ pre ≠ [] ∨ sc.d.bindsTo = none) →
    ∀ r d, groupTarget sc pt parent q = some (.iface r d) →
    ∀ items tail, takeItems (rest.length + 1) k rest = some (items, tail) →
    introductionOf sc r items = none →
    let site := (sc.d.sitesAt root pre.length parent).argument
    let bad := (Modules.Stage.semantic, condRej "FN-3" 3 site
      [q.text, "the application names no introduction in scope"])
    introductionFault sc site r q k rest = some bad ∧
      bad ∈ applicationFaults sc sc.d ∧ bad ∈ argumentFaults sc

/-- No successful parent expansion or source format is required for
an independently readable report. -/
structure ApplicationReports (sc : NameScope) : Prop where
  introductions : IntroductionReports sc
  direct : DirectChecks sc (argumentFaults sc)
  raw : RawChecks sc (argumentFaults sc)
  binding : BindingRefusal sc (argumentFaults sc)
  uses : BindingUses sc (argumentFaults sc)
  entries : BindingEntries sc (argumentFaults sc)
  initializer : InitializerRefusal sc (argumentFaults sc)
  staged : ∀ bad ∈ argumentFaults sc, bad ∈ moduleStaged sc.pr sc.l3 sc.p sc.m
  nominal : NominalReports sc

namespace ApplicationReports

/-- Two scopes of one program under the same parameters. -/
abbrev SameProgram (a b : NameScope) : Prop :=
  a.pr = b.pr ∧ a.l3 = b.l3 ∧ a.p = b.p

theorem SameProgram.trans {a b c : NameScope} (h : SameProgram a b) (k : SameProgram b c) :
    SameProgram a c :=
  ⟨h.1.trans k.1, h.2.1.trans k.2.1, h.2.2.trans k.2.2⟩

theorem SameProgram.scope {x y : NameScope} {r : DeclRef} {b : Modules.DeclView}
    (h : scopeOf x r b = some y) : SameProgram y x := by
  obtain ⟨⟨_, _⟩, _, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨rfl, rfl, rfl⟩

theorem SameProgram.group {x y : NameScope} {r : DeclRef} {g : Modules.Generic}
    (h : groupScope x g = some (r, y)) : SameProgram y x := by
  unfold groupScope at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  obtain ⟨dst, scope, eq⟩ := Option.map_eq_some_iff.mp h
  cases eq
  exact SameProgram.scope scope

end ApplicationReports

namespace ArgumentExpansion
open Modules (TyW WTok)

/-- The recursive proof for one argument list keeps a path from an
output of that list to a callback with the given trailing arguments. -/
def Callback (sc : NameScope) (pt : Point) (site : Site) (ws : List TyW)
    (xs : List Argument) (start : Nat) (r : DeclRef) (args : List Argument) : Prop :=
  ∃ i tok w k x path, Picks sc pt site start ws i tok w k ∧ xs[i]? = some x ∧
    ChildPath x path (.function r args)

/-- Each callback that has actuals gives the same list after the qualifier
at the raw occurrence and in the function node of its enclosing expansion. -/
def Tracks (sc : NameScope) (pt : Point) (s : Site) (ws : List TyW) (xs : List Argument) : Prop :=
  ∀ (pre : TyW) q k a rest, ws.flatten = pre ++ WTok.fnArg q k a :: rest →
    ∀ (suffix : TyW) qualifier items tail, fnArgumentItems k a (rest ++ suffix) = some (qualifier, items, tail) →
    items ≠ [] → ∀ start, ∃ r args, Expands sc pt s items args ∧ Callback sc pt s ws xs start r args

end ArgumentExpansion

/-- Recover the entire source list. The paged wrapper projects just
one type, so identify the argument that supplied that element. Keep
the callback paths proved for each source row. An entry's synthetic
callee is outside the raw token stream. -/
def WrittenExpansions (sc : NameScope) : Prop :=
  ∀ pt s w, WrittenItem sc pt s w →
    ∃ xs, Expands sc pt s (referentItems sc pt s w) xs ∧
      (∀ u, elabTy sc pt s w = .ok (.run true u) → ∃ a, xs = [a] ∧ typePart a = some u) ∧
      ((pt, w, s) ∈ expansionItems sc.d →
        ArgumentExpansion.Tracks sc pt s (referentItems sc pt s w) xs)

/-- Each producer returns its entire ordered list. -/
structure ExpansionWitnesses (sc : NameScope) : Prop where
  written : WrittenExpansions sc
  binding : ∀ q items, sc.d.bindsTo = some (q, items) → ∃ dst xs, BindingResult sc q items dst xs
  initializer : ∀ c ∈ sc.d.initializerCalls, ∃ id xs, InitializerResult sc c id xs
  /-- A call consumes whole arguments. In particular its type positions
  do not strip a reference wrapper as a signature can. -/
  call : ∀ i c, (i, c) ∈ sc.d.writtenCalls →
    (∃ xs, Expands sc (some i) c.site c.targs xs) ∧
    (∃ ys, Expands sc (some i) c.site c.bare ys)

def ListScope (sc : NameScope) (xs : List Argument) : Prop :=
  InterfacesRecorded sc.p → CompleteRecords sc.p → ListHeaders sc xs →
    fullList sc (header sc) xs = true

/-- Existing applications are compared before asking about the scope
of the parameters in them. A missing callable signature supplies no
evidence of an empty generic list. A nominal's header is its module's
inventory's, which holds a type another module's interface declares once
that interface record is listed. A function argument's kinds are judged
by FN-3 at its raw token, which the record's shape relates to its
expansion. -/
structure UseChecks (sc : NameScope) : Prop where
  nominalKinds : InterfacesRecorded sc.p → ∀ s a, Use sc s a → ∀ id xs, Subterm a (.nominal id xs) →
    fitsNominal sc id xs = true
  directKinds : ∀ s r xs ks, Call sc s (.function r xs) → directHeader sc r = some ks →
    xs.map Argument.kind = ks
  argumentKinds : CompleteRecords sc.p → ∀ s a, ArgumentUse sc s a → ∀ r xs ks,
    Subterm a (.function r xs) → functionHeader sc r = some ks → xs.map Argument.kind = ks
  call : ∀ s a, Call sc s a → UseBindings sc s a → FunctionHeaders sc a → fullCall sc a = true
  argument : ∀ s a, ArgumentUse sc s a → UseBindings sc s a → FunctionHeaders sc a →
    fullArgument sc (header sc) a = true
  projection : ∀ s a, ArgumentUse sc s a → UseBindings sc s a → Projectable sc a
  projectedType : ∀ s a, Use sc s a → UseBindings sc s a →
    ∀ b, Subterm a b → ∀ t, typePart b = some t →
      ArgumentType (Inventory.ofProgram sc.pr sc.l3 sc.p) (boundsOf sc sc.d)
        ((header sc).count .const) t

structure KindChecks (sc : NameScope) : Prop where
  binding : ∀ q items, sc.d.bindsTo = some (q, items) →
    ∀ dst xs, BindingResult sc q items dst xs → xs.map Argument.kind = header dst ∧
      ListScope sc xs
  initializer : ∀ c ∈ sc.d.initializerCalls, ∀ id xs, InitializerResult sc c id xs →
    (InterfacesRecorded sc.p → nominalHeader sc id = some (xs.map Argument.kind)) ∧ ListScope sc xs
  uses : UseChecks sc

def BindingApplication (sc : NameScope) : Prop :=
  ∀ q items, sc.d.bindsTo = some (q, items) → ∃ dst xs, BindingResult sc q items dst xs ∧
    xs.map Argument.kind = header dst ∧ ListScope sc xs

def InitializerChecks (sc : NameScope) : Prop :=
  ∀ c ∈ sc.d.initializerCalls, ∃ id xs, InitializerResult sc c id xs ∧
    (InterfacesRecorded sc.p → nominalHeader sc id = some (xs.map Argument.kind)) ∧ ListScope sc xs

structure ApplicationChecks (sc : NameScope) : Prop where
  reports : ApplicationReports sc
  kinds : ArgumentsPass sc.pr sc.l3 sc.p → KindChecks sc
  complete : ArgumentsPass sc.pr sc.l3 sc.p → CompleteRecords sc.p →
    WrittenExpansions sc ∧ BindingApplication sc ∧ InitializerChecks sc

/-- The application checks of one program: those of every declaration a
module of the unit reads. `ExpandedArguments` states them of every program. -/
def UnitApplications (pr : Params) (l3 : L3Params) (p : Program) : Prop :=
  ∀ m ∈ p.unitModules, ∀ f d, (f, d) ∈ moduleDecls p m →
    ApplicationChecks (NameScope.of pr l3 p m f d)

def Written (sc : NameScope) (s : Site) (dst : DeclRef) (args : List Argument) : Prop :=
  ∃ a, Use sc s a ∧ (Subterm a (.function dst args) ∨
    ∃ m n, dst = .decl m n ∧ Subterm a (.nominal (.program m n) args))

/-- A nominal head in a particular written root. The enclosing site alone
does not distinguish parameters of a signature, or siblings in a type. -/
def TypeAtRoot (sc : NameScope) (root : Nat) (s : Site) (a : Argument) (o : Site) : Prop :=
  ∃ pt tok q items id xs,
    let pos : ArgumentPosition := ⟨sc, pt, s, root, tok⟩
    pos.site = o ∧ NominalToken pos q items id xs ∧ a = .nominal id xs

/-- Read member positions in the original signature. Only the argument
is renamed into the scope of the introduction. -/
def MemberTypeAt (sc : NameScope) (s : Site) (a : Argument) (o : Site) : Prop :=
  s = sc.d.site ∧ ∃ gi : Nat, ∃ g, sc.d.header.generics[gi]? = some g ∧
    ∃ r src, groupScope sc g = some (r, src) ∧
    ∃ mi : Nat, ∃ mem, src.d.members[mi]? = some mem ∧
    ∃ pi : Nat, ∃ w, (signatureTypes mem.sig)[pi]? = some w ∧
    ∃ parent b, TypeAtRoot src (memberRoot src.d mi pi) parent b o ∧
      substitute (forwards sc gi g) b = some a

def ApplicationSite (sc : NameScope) (s : Site) (a : Argument) (o : Site) : Prop :=
  (∃ root, TypeAtRoot sc root s a o) ∨ MemberTypeAt sc s a o ∨
  (o = s ∧ (Call sc s a ∨ ∃ id xs, Construction sc s id xs ∧ a = .nominal id xs))

/-- A function argument inherits its supplying call or type. Crossing
a nominal child starts another supplying type at its own span. -/
def SuppliedHere (sc : NameScope) (s : Site) (a : Argument) (o : Site) : Prop :=
  ∃ top, ApplicationSite sc s top o ∧
    Walk (fun x y : Argument => y ∈ x.children ∧ y.kind = .fn) top a

/-- An expanded item without its own written application in this scope
retains the use site. A separate occurrence always takes precedence. -/
def OriginFor (sc : NameScope) (s : Site) (a : Argument) (o : Site) : Prop :=
  SuppliedHere sc s a o ∨ (o = s ∧ ¬ ∃ t, SuppliedHere sc s a t)

def WrittenAt (sc : NameScope) (s o : Site) (dst : DeclRef) (args : List Argument) : Prop :=
  ∃ a, Use sc s a ∧
    ((Subterm a (.function dst args) ∧ OriginFor sc s (.function dst args) o) ∨
      ∃ m n, dst = .decl m n ∧ Subterm a (.nominal (.program m n) args) ∧
        OriginFor sc s (.nominal (.program m n) args) o)

theorem written_iff_located {sc s dst args} :
    Written sc s dst args ↔ ∃ o, WrittenAt sc s o dst args := by
  have locate (a : Argument) : ∃ o, OriginFor sc s a o := by
    by_cases h : ∃ o, SuppliedHere sc s a o
    · obtain ⟨o, ho⟩ := h
      exact ⟨o, .inl ho⟩
    · exact ⟨s, .inr ⟨rfl, h⟩⟩
  constructor
  · rintro ⟨a, use, h | ⟨m, n, rfl, h⟩⟩
    · obtain ⟨o, ho⟩ := locate (.function dst args)
      exact ⟨o, a, use, .inl ⟨h, ho⟩⟩
    · obtain ⟨o, ho⟩ := locate (.nominal (.program m n) args)
      exact ⟨o, a, use, .inr ⟨m, n, rfl, h, ho⟩⟩
  · rintro ⟨_, a, use, ⟨h, _⟩ | ⟨m, n, eq, h, _⟩⟩
    · exact ⟨a, use, .inl h⟩
    · exact ⟨a, use, .inr ⟨m, n, eq, h⟩⟩

theorem Call.writtenAt {sc s dst args} (h : Call sc s (.function dst args)) :
    WrittenAt sc s s dst args :=
  ⟨_, .inl h, .inl ⟨.self _, .inl ⟨_, .inr (.inr ⟨rfl, .inl h⟩), .refl _⟩⟩⟩

/-- Resolve forwarding by a finite derivation over supplies. Keep the
supplier's scope for the variables in the term it wrote. -/
inductive Supplies (pr : Params) (l3 : L3Params) (p : Program) (ms : List Modules.ModId) :
    DeclRef → Nat → NameScope → Site → Argument → Prop where
  | binds (r sc site dst xs j f ys) :
      ScopeOf pr l3 p r sc → sc.m ∈ ms → (∃ parent, WrittenAt sc parent site dst xs) →
      actual xs .fn j = some (.function f ys) → Supplies pr l3 p ms dst j sc site (.function f ys)
  | forward (r sc site dst xs j k owner origin a) :
      ScopeOf pr l3 p r sc → sc.m ∈ ms → Written sc site dst xs →
      actual xs .fn j = some (.fnParam k) → Supplies pr l3 p ms r k owner origin a →
      Supplies pr l3 p ms dst j owner origin a

def DependencyIn (pr : Params) (l3 : L3Params) (p : Program) (ms : List Modules.ModId)
    (e : Dependency) : Prop :=
  ∃ src, ScopeOf pr l3 p e.src src ∧ ScopeOf pr l3 p e.dst e.receiver ∧
    src.m ∈ ms ∧ e.receiver.m ∈ ms ∧
    ((e.scope = src ∧ WrittenAt src e.site e.origin e.dst e.args) ∨
      ∃ j, Call src e.site (.fnParam j) ∧
        Supplies pr l3 p ms e.src j e.scope e.origin (.function e.dst e.args))

/-- Composition resolves calls across the unit. For a module judgment
Written already gives a direct edge to each function supplied to a
foreign call, including each expanded member. No foreign call through
a formal can affect that judgment. -/
def DependencyOf (pr : Params) (l3 : L3Params) (p : Program) (e : Dependency) : Prop :=
  DependencyIn pr l3 p p.unitModules e

def Arc (pr : Params) (l3 : L3Params) (p : Program) (m : Modules.ModId) (x y : DeclRef) : Prop :=
  ∃ e, DependencyIn pr l3 p [m] e ∧ e.src = x ∧ e.dst = y

/-- A written arc of the unit: a declaration of a unit module whose written
use names another declaration of a unit module. -/
def WrittenArc (pr : Params) (l3 : L3Params) (p : Program) (x y : DeclRef) : Prop :=
  ∃ sc s args, ScopeOf pr l3 p x sc ∧ Written sc s y args ∧ ∃ sc', ScopeOf pr l3 p y sc'

def Invalid (pr : Params) (l3 : L3Params) (p : Program) (e : Dependency) (k : Nat) : Prop :=
  DependencyIn pr l3 p [e.scope.m] e ∧ Walk (Arc pr l3 p e.scope.m) e.dst e.src ∧
  ∃ a, e.args[k]? = some a ∧ admitted (header e.scope) (header e.receiver) k a = false

/-- Checkable evidence for the path back from the receiving template. -/
def Route (arc : DeclRef → DeclRef → Prop) (last : DeclRef) : DeclRef → List DeclRef → Prop
  | x, [] => x = last
  | x, y :: ys => arc x y ∧ Route arc last y ys

/-- FN-3 condition 7 has a nonempty witness even for a single binding.
Neither direction assumes successful expansion or passing FN-6. -/
def BindingChecks (pr : Params) (l3 : L3Params) (p : Program) (m : Modules.ModId) : Prop :=
  let step := BindingStep pr l3 p
  let faults := bindingCycleFaults pr l3 p m
  (∀ f d, (f, d) ∈ moduleDecls p m → d.kind = .binding →
    ∀ y, step (.decl m d.name) y → Walk step y (.decl m d.name) → Cites faults d.site "FN-3" 7) ∧
  ∀ bad ∈ faults, bad ∈ moduleStaged pr l3 p m ∧
    ∃ f d, (f, d) ∈ moduleDecls p m ∧ d.kind = .binding ∧
      ∃ y path, step (.decl m d.name) y ∧ Route step (.decl m d.name) y path ∧
        bad = (Modules.Stage.semantic, condRej "FN-3" 7 d.site ((y :: path).map Modules.DeclRef.name))

def ReportsChange (pr : Params) (l3 : L3Params) (p : Program) (e : Dependency)
    (k : Nat) (r : Modules.Rejection) : Prop :=
  r.rule = "FN-6" ∧ r.site = e.origin ∧ r.repair.isSome = true ∧
  ∃ path a, Route (Arc pr l3 p e.scope.m) e.src e.dst path ∧ e.args[k]? = some a ∧
    r.payload = (e.src :: e.dst :: path).map Modules.DeclRef.text ++ [ArgumentTable.render a]

/-- The decision takes the finite written graph alone. The equality
below connects its result to the module that reports the error. -/
structure GraphOps where
  build : Params → L3Params → Program → List Modules.ModId → List Dependency
  faults : List Dependency → Modules.ModId → List Staged

def GraphDecides (op : GraphOps) (pr : Params) (l3 : L3Params) (p : Program) : Prop :=
  (∀ e, e ∈ op.build pr l3 p p.unitModules ↔ DependencyOf pr l3 p e) ∧
  ∀ m ∈ p.unitModules,
    let es := op.build pr l3 p [m]
    let faults := op.faults es m
    (∀ e, e ∈ es ↔ DependencyIn pr l3 p [m] e) ∧
    faults = (moduleStaged pr l3 p m).filter (fun x => x.2.rule == "FN-6") ∧
    (∀ e k, Invalid pr l3 p e k → e.scope.m = m →
      ∃ r, (Modules.Stage.semantic, r) ∈ faults ∧ ReportsChange pr l3 p e k r) ∧
    ∀ x ∈ faults, x.1 = .semantic ∧ ∃ e : Dependency, ∃ k, e.scope.m = m ∧
      Invalid pr l3 p e k ∧ ReportsChange pr l3 p e k x.2

/-- This relation reads only written calls at the resolved definition.
It has no queue, fuel, or hypothesis about expansion cost. -/
def Requests (pr : Params) (l3 : L3Params) (p : Program) (i j : Instance) (s : Site) : Prop :=
  ∃ sc a, Defined pr l3 p i.fn sc ∧ Call sc s a ∧
    substitute i.args a = some (.function j.fn j.args)

def Calls (pr : Params) (l3 : L3Params) (p : Program) (i j : Instance) : Prop :=
  ∃ s, Requests pr l3 p i j s

def Reachable (pr : Params) (l3 : L3Params) (p : Program) (r : DeclRef) : Instance → Prop :=
  Walk (Calls pr l3 p) (root r)

/-- PROG-3 supplies an ordinary invocation. The root key carries no
generic arguments. Check the actual header even in a bundle, for which
MOD-9 has no entry declaration to judge. -/
def emptyEntryHeader (d : Modules.DeclView) : Bool :=
  d.kind == .func && d.header.generics.isEmpty

def Invocation (p : Program) (r : DeclRef) : Prop :=
  match r with
  | .prel _ => False
  | .decl m n =>
    match p.main with
    | .bundle _ => ∃ f d, Modules.definitionOf p r = some (m, f, d) ∧ emptyEntryHeader d = true
    | .graph _ => ∃ d ∈ (p.view m.interfaceFile).decls,
        d.name = n ∧ d.isPublic = true ∧ emptyEntryHeader d = true

def Selected (pr : Params) (l3 : L3Params) (p : Program) (e : Modules.EntryDecl) : Prop :=
  let typed := p.typed pr l3
  e ∈ Modules.namedEntries typed ∧ Modules.entryFunctionFailure typed e = none ∧
    Invocation p (Modules.entryFunction typed.ownRoot e)

def Entry (pr : Params) (l3 : L3Params) (p : Program) (r : DeclRef) : Prop :=
  ∃ e, Selected pr l3 p e ∧ r = Modules.entryFunction (p.typed pr l3).ownRoot e ∧
    ∀ m ∈ p.unitModules, Modules.mod15 pr p m = []

/-- A request carries evidence for a diagnostic. Only its term, the
declaration and full ordered arguments, identifies a nominal instance. -/
structure NominalDemand where
  scope : NameScope
  args : List Argument
  request : Site

def NominalDemand.term (d : NominalDemand) : Argument :=
  .nominal (.program d.scope.m d.scope.d.name) d.args

def Demands (pr : Params) (l3 : L3Params) (p : Program) (a : Argument) (d : NominalDemand) : Prop :=
  (d.scope.m, d.scope.f, d.scope.d) ∈ p.nominals ∧
  d.scope = NameScope.of pr l3 p d.scope.m d.scope.f d.scope.d ∧
  Subterm a d.term

/-- Keep the read site in the caller, but resolve the type in the
constant's own record. A local of the same spelling supplies no item. -/
def constantSources (sc : NameScope) : List (Site × NameScope) :=
  (Modules.indexed sc.d.stmts).flatMap fun (i, st) =>
    let atoms := st.exprs.flatMap Modules.ExprW.atoms
    let places := atoms.filterMap fun
      | .read pl | .move pl | .borrow pl => some pl
      | _ => none
    let roots := match st.kind with
      | .letDestr _ _ _ _ src _ => src :: places
      | _ => places
    roots.filterMap fun pl =>
      match lookup sc (placeBaseUse pl (some i)) with
      | .ok (.target (.decl (.decl m n) _) .namedConst) =>
        (constantScope sc m n).map fun source => (pl.site, source)
      | _ => none

/-- The applications in the type of a constant a declaration reads,
expanded in the constant's own record. -/
def ConstantItem (sc : NameScope) (a : Argument) : Prop :=
  ∃ s source, (s, source) ∈ constantSources sc ∧ ItemAt source none source.d.site source.d.constTy a

/-- The applications in a function's signature, read at its declaration:
its members' and its parameters', results' and function parameters'
types. -/
def SignatureItem (sc : NameScope) (a : Argument) : Prop :=
  MemberUse sc sc.d.site a ∨
    ∃ w ∈ (sc.d.header.params ++ sc.d.header.results).map (·.ty) ++ formalTypes sc.d,
      ItemAt sc none sc.d.site w a

/-- A bundle selects the standard library modules its records name
[MOD-10, PROG-2]. Every function that a written use of a unit
declaration names, by a call, a function argument at any depth or a
binding's entry, or that the type of a constant it reads names, is
declared in a selected module. -/
def CallTargetsSelected (pr : Params) (l3 : L3Params) (p : Program) : Prop :=
  ∀ r sc, ScopeOf pr l3 p r sc → ∀ a n name xs, ((∃ s, Use sc s a) ∨ ConstantItem sc a) →
    Subterm a (.function (.decl n name) xs) → n ∈ p.unitModules

/-- Types supplied by other records. Expand the written term before
projecting any Ty. A constant's scope has no parameters, so its instance
is the empty substitution, which evaluates its const operations, whereas
a function boundary uses the callee's entire actual vector, including
function bindings. -/
inductive Inferred (pr : Params) (l3 : L3Params) (p : Program) (i : Instance) :
    Site → Argument → Prop where
  | constant (sc s source a b) : Defined pr l3 p i.fn sc → (s, source) ∈ constantSources sc →
      ItemAt source none source.d.site source.d.constTy a → substitute [] a = some b →
      Inferred pr l3 p i s b
  | signature (sc a b) : boundaryScope pr l3 p i.fn = some sc →
      (MemberUse sc sc.d.site a ∨
        ∃ w ∈ (sc.d.header.params ++ sc.d.header.results).map (·.ty) ++ formalTypes sc.d,
          ItemAt sc none sc.d.site w a) →
      substitute i.args a = some b → Inferred pr l3 p i sc.d.site b

/-- Only the type applications in a supplied callback's arguments are
included here. Its body is reached separately by Requests. -/
inductive Requested (pr : Params) (l3 : L3Params) (p : Program) (i : Instance) :
    NominalDemand → Prop where
  | argument (sc d) : boundaryScope pr l3 p i.fn = some sc →
      Demands pr l3 p (.function i.fn i.args) d → d.request = sc.d.site → Requested pr l3 p i d
  | inferred (s a d) : Inferred pr l3 p i s a → Demands pr l3 p a d →
      d.request = s → Requested pr l3 p i d
  | written (sc s a b d) : Defined pr l3 p i.fn sc → Use sc s a →
      substitute i.args a = some b → Demands pr l3 p b d → d.request = s → Requested pr l3 p i d
  | nested (parent s a b d) : Requested pr l3 p i parent → Use parent.scope s a →
      substitute parent.args a = some b → Demands pr l3 p b d →
      d.request = parent.request → Requested pr l3 p i d

/-- All requests in one execution closure contribute to a single set.
In particular a callee's result can supply a type inferred by its caller. -/
def Needed (pr : Params) (l3 : L3Params) (p : Program) (r : DeclRef) (key : Argument) : Prop :=
  ∃ i d, Reachable pr l3 p r i ∧ Requested pr l3 p i d ∧ d.term = key

def FiniteSet {α : Type} (mem : α → Prop) : Prop :=
  ∃ xs : List α, xs.Nodup ∧ ∀ x, x ∈ xs ↔ mem x

/-- Also count instantiated nominal uses, nested actuals and the terms
generated in fields of a nominal instance. -/
inductive Generated (pr : Params) (l3 : L3Params) (p : Program) : Argument → Prop where
  | seed (r sc) : ScopeOf pr l3 p r sc → sc.d.kind = .func →
      Generated pr l3 p (.function r ((positions (header sc)).map fun x => .formal x.kind x.index))
  | nominal (m n sc) : ScopeOf pr l3 p (.decl m n) sc → (sc.d.kind = .struct ∨ sc.d.kind = .enum) →
      Generated pr l3 p (.nominal (.program m n) ((positions (header sc)).map fun x => .formal x.kind x.index))
  | use (r sc xs s a b) : ScopeOf pr l3 p r sc → Generated pr l3 p (.function r xs) →
      Use sc s a → substitute xs a = some b → Generated pr l3 p b
  | inferred (i : Instance) (s a) : Generated pr l3 p (.function i.fn i.args) →
      Inferred pr l3 p i s a → Generated pr l3 p a
  | field (m n sc xs s a b) : ScopeOf pr l3 p (.decl m n) sc →
      Generated pr l3 p (.nominal (.program m n) xs) →
      Use sc s a → substitute xs a = some b → Generated pr l3 p b
  | part (a b) : Generated pr l3 p a → Subterm a b → Generated pr l3 p b

/-- The terms the nominals of the unit generate through their fields
alone: `Generated`'s nominal, field and part rules. -/
inductive FieldGenerated (pr : Params) (l3 : L3Params) (p : Program) : Argument → Prop where
  | nominal (m n sc) : ScopeOf pr l3 p (.decl m n) sc → (sc.d.kind = .struct ∨ sc.d.kind = .enum) →
      FieldGenerated pr l3 p (.nominal (.program m n) ((positions (header sc)).map fun x => .formal x.kind x.index))
  | field (m n sc xs s a b) : ScopeOf pr l3 p (.decl m n) sc →
      FieldGenerated pr l3 p (.nominal (.program m n) xs) →
      Use sc s a → substitute xs a = some b → FieldGenerated pr l3 p b
  | part (a b) : FieldGenerated pr l3 p a → Subterm a b → FieldGenerated pr l3 p b

def FiniteInstances (pr : Params) (l3 : L3Params) (p : Program) : Prop :=
  FiniteSet (Generated pr l3 p) ∧ ∀ r, Entry pr l3 p r → FiniteSet (Reachable pr l3 p r) ∧
    FiniteSet (fun a => ∃ i s, Reachable pr l3 p r i ∧ Inferred pr l3 p i s a) ∧
    (∀ i s a, Reachable pr l3 p r i → Inferred pr l3 p i s a → Generated pr l3 p a) ∧
    FiniteSet (Needed pr l3 p r) ∧
    (∀ key, Needed pr l3 p r key → Generated pr l3 p key) ∧
    ∀ i j s, Reachable pr l3 p r i → Requests pr l3 p i j s →
      Generated pr l3 p (.function j.fn j.args) ∧
      (∀ sc, Defined pr l3 p j.fn sc →
        ∃ e, DependencyOf pr l3 p e ∧ e.src = i.fn ∧ e.dst = j.fn ∧ e.site = s)

/-- Each construction of the declaration names an identity with a header. -/
def ConstructionKnown (sc : NameScope) : Prop :=
  ∀ s id xs, Construction sc s id xs → (nominalHeader sc id).isSome = true

theorem walkEnd {α : Type} {step : α → α → Prop} {x y z : α} (h : Walk step x y) (s : step y z) :
    Walk step x z :=
  GeneratedProof.joinWalk h (.next y z z s (.refl z))

end L3

/-- Quantify over the declarations of the module being checked.
A referring module can still read a binding in another module. -/
def OnArgumentScopes (P : NameScope → Prop) : Prop :=
  ∀ pr l3 p m, m ∈ Modules.Program.unitModules p → type6Inventory pr l3 p m = [] →
    ∀ file d, (file, d) ∈ moduleDecls p m → P (NameScope.of pr l3 p m file d)

def BindingCycleChecks : Prop :=
  ∀ pr l3 p m, m ∈ Modules.Program.unitModules p → type6Inventory pr l3 p m = [] →
    L3.BindingChecks pr l3 p m

def ApplicationReportChecks : Prop := OnArgumentScopes L3.ApplicationReports

def ArgumentExpansionExists : Prop :=
  OnArgumentScopes fun sc =>
    L3.ArgumentsPass sc.pr sc.l3 sc.p → L3.CompleteRecords sc.p → L3.ExpansionWitnesses sc

def ArgumentKindsAndScope : Prop :=
  OnArgumentScopes fun sc => L3.ArgumentsPass sc.pr sc.l3 sc.p → L3.KindChecks sc

/-- Under the argument checks, every construction names an identity with
a header (`L3.ConstructionKnown`): TYPE-5's condition 8 rejects one that
writes a variant no source enum declares. A lookup reads the interface
record of a registered module, while the inventory reads the module's own
records, so the interface records are among them. -/
def ConstructionHeaders : Prop :=
  OnArgumentScopes fun sc =>
    L3.ArgumentsPass sc.pr sc.l3 sc.p → L3.InterfacesRecorded sc.p → L3.ConstructionKnown sc

def ArgumentNumbering : Prop :=
  (∀ ks, L3.Numbering ks)

def ParameterOrigins : Prop :=
  (∀ sc, (L3.parameters sc).map Prod.fst = L3.positions (L3.header sc) ∧
    (L3.parameters sc).map Prod.snd = L3.origins sc)

def ArgumentSubstitution : Prop :=
  (∀ xs a b, L3.substitute xs a = some b →
    b.kind = a.kind ∧
    (L3.typePart b = (L3.typePart a).map (Ty.subst (L3.typeParts xs) (L3.constants xs) (L3.fnParts xs))))

def InstantiationArity : Prop :=
  (∀ inv ctx site d ts cs fs decl, Inventory.find? inv d = some decl →
    instantiationFaults inv ctx site (.named d ts cs fs) = [] →
    ts.length = decl.tparams.length ∧ (cs.length = decl.cparams ∨ (cs = [] ∧ L3.RuntimeForm d)) ∧
      fs.length = decl.fparams)

def ArgumentEncoding : Prop :=
  ∃ enc, L3.EncodingFaithful enc

def ExpandedArguments : Prop :=
  (∀ pr l3 p m, m ∈ Modules.Program.unitModules p →
    type6Inventory pr l3 p m = [] →
    L3.BindingChecks pr l3 p m ∧
    ∀ file d, (file, d) ∈ moduleDecls p m →
      L3.ApplicationChecks (NameScope.of pr l3 p m file d)) ∧
  ArgumentNumbering ∧ ParameterOrigins ∧ ArgumentSubstitution ∧ InstantiationArity ∧ ArgumentEncoding

/-- FN-6 is decided on the written graph, even for growth cycles for
which computing the execution closure would not terminate. -/
def WrittenEdges : Prop :=
  ∃ op, ∀ pr l3 p, L3.Formed pr l3 p →
    L3.GraphDecides op pr l3 p ∧
    (L3.PassesFN6 pr l3 p ↔ ∀ e k, ¬ L3.Invalid pr l3 p e k)

/-- An applied type has finitely many owned parts, even before the
instance checks establish concrete capacities. -/
def PartTypesFinite : Prop :=
  ∀ inv t, L3.Regular inv → L3.Applied inv t → L3.FiniteSet (OwnedPart inv t)

theorem L3.declKind_eq {a b : Modules.DeclKind} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

end Kernel
