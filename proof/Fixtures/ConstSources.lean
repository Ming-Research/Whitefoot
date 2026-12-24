import Fixtures.Chapter6
import Fixtures.KernelRfl
import Fixtures.VerdictInputs
import Whitefoot.OpTable
import Whitefoot.TypeProof.ArgumentChecks
import Whitefoot.TypeProof.ArgumentComposition
import Whitefoot.TypeProof.ConstPositions
import Whitefoot.TypeProof.ConstReceivers
import Whitefoot.TypeProof.EntryRequests
import Whitefoot.TypeProof.FullArguments
import Whitefoot.TypeProof.ModuleResolution
import Whitefoot.TypeProof.Subst

/-!
# Programs at the edge of where const arguments come from

The coverage claim of `ConstArgumentSources` ranges over arbitrary record
views, including views the parser never forms. Several examples satisfy
the sufficient conditions for `L3.ArgumentsPass` below, and others
distinguish slot collection from them. Separate controls check the kind
of a const formal's type argument, the fixed prelude classes and the two
lookups of a binding's interface without that premise (#1261, #1270).
-/

namespace Kernel.Modules.Fixtures.ConstSources

open Kernel.Modules
open Kernel.Modules.Fixtures

-- Even a partial record locates the application that produced a slot.
example (sc : Kernel.NameScope) (slot : Kernel.ConstSlot) (mem : slot ∈ sc.d.constSlots sc) :
    ∃ pt s dom q items, Kernel.L3.ConstApplication sc slot.root slot.head pt s dom q items :=
  Kernel.L3.constApplication_of_mem mem

-- The declaration evidence comes from the same program as the verdict.
example (sources : Kernel.ConstApplicationSources) {pr : Params} {l3 : Kernel.L3Params}
    {sel : Select} {p : Program} {u : BoundUnit} (passed : Kernel.L3.ModulesPass pr l3 sel p u)
    {m : ModId} (hm : m ∈ p.unitModules) {f : FileId} {d : DeclView}
    (hd : (f, d) ∈ Kernel.moduleDecls p m) :
    Kernel.L3.ConstApplicationFacts (Kernel.NameScope.of pr l3 p m f d) :=
  sources pr l3 sel p u passed m hm f d hd

private def noQualifiedMiss : Except Kernel.Miss Kernel.Found → Bool
  | .error .qualified => false
  | _ => true

private def hasInterface (sc : Kernel.NameScope) (q : Path) : Bool :=
  match Kernel.groupTarget sc none (sc.d.sitesAt 0 0 sc.d.site).argument q with
  | some (.iface r i) => (Kernel.scopeOf sc r i).isSome
  | _ => false

private theorem hasInterface_target (sc : Kernel.NameScope) (q : Path) (h : hasInterface sc q = true) :
    ∃ dst, Kernel.L3.BindingTarget sc q dst := by
  unfold hasInterface at h
  split at h
  · rename_i r i found
    obtain ⟨dst, scope⟩ := Option.isSome_iff_exists.mp h
    exact ⟨dst, r, i, found, scope⟩
  · cases h

/-- No initializers or raw function arguments. Check binding targets and
the qualified-name premise at every type name and entry. -/
private def simpleNames (sc : Kernel.NameScope) : Bool :=
  sc.d.initializerCalls.isEmpty && (sc.d.bindsTo.all fun b => hasInterface sc b.1) &&
  (Kernel.L3.rawTokens sc.d).isEmpty &&
  (sc.d.entries.all fun e => noQualifiedMiss (Kernel.lookup sc (Kernel.fnArgNameUse e.fn none e.site))) &&
  sc.d.constRoots.all fun (pt, w, s) => w.all fun
    | .name q _ => noQualifiedMiss (Kernel.lookup sc (Kernel.typeNameUse q pt s))
    | _ => true

private def argumentsPass (pr : Params) (l3 : Kernel.L3Params) (p : Program) : Bool :=
  p.unitModules.all fun m =>
    (Kernel.type6Inventory pr l3 p m).isEmpty &&
    (Kernel.L3.bindingCycleFaults pr l3 p m).isEmpty &&
    (Kernel.moduleDecls p m).all fun (f, d) =>
      let sc := Kernel.NameScope.of pr l3 p m f d
      simpleNames sc && (Kernel.L3.argumentFaults sc).isEmpty

private theorem simpleNames_resolved (sc : Kernel.NameScope) (h : simpleNames sc = true) :
    Kernel.L3.InitializersResolved sc ∧ Kernel.L3.ArgumentNamesResolved sc := by
  simp only [simpleNames, Bool.and_eq_true, List.isEmpty_iff] at h
  obtain ⟨⟨⟨⟨init, binds⟩, raw⟩, entries⟩, roots⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [Kernel.L3.InitializersResolved, init]
  · intro q items eq
    rw [eq] at binds
    exact hasInterface_target sc q binds
  · intro root j pt w s q k hw ht _ _ miss
    have names := List.all_eq_true.mp roots (pt, w, s) (List.mem_of_getElem? hw)
    have ok := List.all_eq_true.mp names (.name q k) (List.mem_of_getElem? ht)
    change noQualifiedMiss (Kernel.lookup sc (Kernel.typeNameUse q pt s)) = true at ok
    rw [miss] at ok
    change false = true at ok
    cases ok
  · simp [raw]
  · intro e he miss
    have ok := List.all_eq_true.mp entries e he
    change noQualifiedMiss (Kernel.lookup sc (Kernel.fnArgNameUse e.fn none e.site)) = true at ok
    rw [miss] at ok
    change false = true at ok
    cases ok

private theorem argumentsPass_sound (pr : Params) (l3 : Kernel.L3Params) (p : Program)
    (h : argumentsPass pr l3 p = true) :
    Kernel.L3.ArgumentsPass pr l3 p := by
  intro m hm
  have checks := List.all_eq_true.mp h m hm
  simp only [Bool.and_eq_true, List.isEmpty_iff] at checks
  obtain ⟨⟨inv, cycles⟩, decls⟩ := checks
  refine ⟨inv, cycles, ?_⟩
  intro f d hd
  have checked := List.all_eq_true.mp decls (f, d) hd
  simp only [Bool.and_eq_true, List.isEmpty_iff] at checked
  obtain ⟨names, faults⟩ := checked
  obtain ⟨init, args⟩ := simpleNames_resolved (Kernel.NameScope.of pr l3 p m f d) names
  exact ⟨init, args, faults⟩

/-- A declaration of the unit in a program that passes the checks above. -/
def kindReady (sc : Kernel.NameScope) : Bool :=
  decide (sc.m ∈ sc.p.unitModules) &&
    (Kernel.moduleDecls sc.p sc.m).any (fun x => decide (x = (sc.f, sc.d))) &&
    argumentsPass sc.pr sc.l3 sc.p

/-- Such a declaration's arguments have the kinds and scope
`kindChecks_of_scope` gives (#1415). -/
theorem kindChecks_ready {pr : Params} {l3 : Kernel.L3Params} {p : Program} {m : ModId}
    {f : FileId} {d : DeclView} (ok : kindReady (Kernel.NameScope.of pr l3 p m f d) = true) :
    Kernel.L3.KindChecks (Kernel.NameScope.of pr l3 p m f d) := by
  simp only [kindReady, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at ok
  obtain ⟨⟨hm, x, hd, same⟩, pass⟩ := ok
  rw [same] at hd
  exact Kernel.L3.kindChecks_of_scope (Kernel.L3.ApplicationReports.inRecord hm hd)
    (argumentsPass_sound _ _ _ pass)

namespace BindingScope
open Kernel.L3
open Kernel.Modules.Fixtures.VerdictInputs (boxedBinding mvFile vsite boxProgram boxBinding)

namespace EntryBoundary

-- Flattening loses the item boundary after the first element. An empty
-- first item and a second item with trailing tokens are not two types.
private def splitEntry (whole : Bool) : BindEntry :=
  { member := "run", fn := here "helper", site := cat 30 35,
    targs := if whole then [tyP "u8", tyP "u8"] else [[], tyP "u8" ++ tyP "u8"] }

private def splitScope (whole : Bool) : NameScope :=
  let d := bindingView "B" "I" [] [splitEntry whole] (cat 20 38)
  let i := ifaceView "I" [{ name := "run", sig := unitSigW, site := cat 4 8 }] (cat 2 9)
  let p := constructed [.decl i, .decl (unitFnAt "helper" 10 [{ name := "A" }]), .decl d]
  NameScope.of fixtureParams l3Fixture p bundleModule constructedFile d

#guard [true, false].all fun whole =>
  let sc := splitScope whole
  let e := splitEntry whole
  let bad : List Kernel.Staged := [(.semantic, condRej "FN-2" 1 e.site
    ["helper", s!"{["type"]}", s!"{["type", "type"]}"])]
  sc.p.unitModules.contains bundleModule && (type6Inventory sc.pr sc.l3 sc.p sc.m).isEmpty &&
    entryStream e == entryStream (splitEntry true) && decide (EntryIntact e) == whole &&
    functionHeader sc (.decl bundleModule "helper") == some [.ty] &&
    (match fnArgTarget sc e.fn none e.site e.qualifier with
     | .ok target => target.takesArguments sc && target.ordinaryRef == some (.decl bundleModule "helper")
     | _ => false) &&
    (expandArgs sc none e.site e.targs).1.isSome == whole &&
    (argumentFaults sc).filter (fun x => x.2.rule == "FN-2") == (if whole then bad else [])

private def splitReady : Bool :=
  let sc := splitScope false
  decide (sc.m ∈ sc.p.unitModules) && argumentsPass sc.pr sc.l3 sc.p

#guard !SourceRecord.shape (splitScope false).d && splitReady

-- Neither a whole group nor member selection may recover a function
-- from argument positions that the stored entry cannot supply.
private def readsHelper (sc : NameScope) (ws : List TyW) (whole : Bool) : Bool :=
  let site := (splitEntry whole).site
  match FullArguments.read sc none site ws, (resolveFns sc none site ws).run' [] with
  | some [.function r [.int 8 false, .int 8 false]], some [.entry f [.ty t, .ty u] _] =>
    whole && r == .decl bundleModule "helper" && f == r && t == Ty.u8 && u == Ty.u8
  | none, none => !whole
  | _, _ => false

private def groupUseItems : List TyW := [tyN "B"]
private def memberUseItems : List TyW := [[.fnArg ⟨.here, ["B", "run"]⟩ 0]]

#guard readsHelper (splitScope true) [entryItem (splitEntry true)] true &&
  readsHelper (splitScope true) groupUseItems true &&
  readsHelper (splitScope true) memberUseItems true
#guard readsHelper (splitScope false) [entryItem (splitEntry false)] false
#guard readsHelper (splitScope false) groupUseItems false
#guard readsHelper (splitScope false) memberUseItems false

-- The qualifier selects the second introduction. It stays attached to
-- the member when the member is itself the argument of another entry.
#guard
  let work := ifaceView "Work" [{ name := "run", sig := unitSigW, site := cat 5 8 }]
    (cat 2 9) [{ name := "X" }]
  let introOf (x : String) : Generic :=
    { name := "Work", kind := "interface", group := some (here "Work"), binders := [x] }
  let d := fnView "caller" { generics := [introOf "T", introOf "U"] } [] (cat 20 50)
  let helper := unitFnAt "helper" 10 [{ name := "f", kind := "fn", fnSig := some unitSigW }]
  let p := constructed [.decl work, .decl helper, .decl d]
  let sc := NameScope.of fixtureParams l3Fixture p bundleModule constructedFile d
  let e : BindEntry :=
    { member := "run", fn := ⟨.here, ["Work", "run"]⟩, qualifier := [tyN "U"], site := cat 30 35 }
  let nested := { splitEntry true with targs := [entryItem e] }
  let read (item : BindEntry) := FullArguments.read sc none e.site [entryItem item]
  let resolve (item : BindEntry) := (resolveFns sc none e.site [entryItem item]).run' []
  decide (EntryIntact e) && decide (EntryIntact nested) &&
    match read e, resolve e, read nested, resolve nested with
    | some [.fnParam 1], some [.formal 1], some [.function r [.fnParam 1]], some [.entry t [.formal 1] none] =>
      r == .decl bundleModule "helper" && t == r
    | _, _, _, _ => false

-- The same stream can cross the qualifier boundary too. Keep the
-- qualifier separate even if a member cannot take further arguments.
#guard
  let e := { splitEntry true with qualifier := [tyN "T"], targs := [tyN "Box" [tyP "u8"]] }
  let crossed := { e with qualifier := [[]], targs := [(e.qualifier ++ e.targs).flatten] }
  entryStream e == entryStream crossed && entryItem e == entryStream e &&
    decide (EntryIntact e) && !decide (EntryIntact crossed) && (entryItem crossed).isEmpty

-- A missing item fails a read. An empty list supplies zero positions.
#guard
  let sc := splitScope false
  let s := sc.d.site
  readsHelper sc [[]] false &&
    match FullArguments.read sc none s [], (resolveFns sc none s []).run' [] with
    | some [], some [] => true
    | _, _ => false

-- The second child still has its own nominal judgment at the original
-- token, even though no argument can be read from the first item.
#guard
  let tag : DeclView :=
    { kind := .struct, name := "Tag", site := cat 40 45, header := { generics := [{ name := "T" }] } }
  let e := { splitEntry false with targs := [[], tyN "Tag"] }
  let d := { (splitScope false).d with
    entries := [e], argumentSites := [((1, 1), { argument := cat 31 34 })] }
  let i := ifaceView "I" [{ name := "run", sig := unitSigW, site := cat 4 8 }] (cat 2 9)
  let p := constructed [.decl i, .decl (unitFnAt "helper" 10 [{ name := "A" }]), .decl d, .decl tag]
  let sc := NameScope.of fixtureParams l3Fixture p bundleModule constructedFile d
  let bad := nominalRejection (cat 31 34) (.program bundleModule "Tag") [.ty] []
  (expandArgs sc none e.site e.targs).1.isNone &&
    applicationFaults sc d == [bad] && (argumentFaults sc).contains bad &&
    (moduleReports sc.pr sc.l3 p sc.m).contains bad

-- The two streams are indistinguishable after flattening. The
-- malformed one can pass the independent checks, but no use of the
-- binding or of its member can reconstruct the helper from it.
example (ok : splitReady = true) :
    let sc := splitScope false
    ArgumentsPass sc.pr sc.l3 sc.p := by
  exact argumentsPass_sound _ _ _ (Bool.and_eq_true_iff.mp ok).2

example (a : Argument) :
    ¬ ItemAt (splitScope false) none (cat 30 35) (entryItem (splitEntry false)) a := by
  intro h
  exact (by decide : ¬ EntryIntact (splitEntry false)) h.entryIntact

private theorem noRead {ws : List TyW} (h : readsHelper (splitScope false) ws false = true) :
    ¬ ∃ xs, Expands (splitScope false) none (splitEntry false).site ws xs := by
  apply FullArguments.absent.mp
  unfold readsHelper at h
  dsimp only at h
  split at h <;> first | assumption | simp at h

example (bad : readsHelper (splitScope false) groupUseItems false = true) :
    ¬ ∃ xs, Expands (splitScope false) none (cat 30 35) groupUseItems xs :=
  noRead bad

example (bad : readsHelper (splitScope false) memberUseItems false = true) :
    ¬ ∃ xs, Expands (splitScope false) none (cat 30 35) memberUseItems xs :=
  noRead bad

-- Failure must not compact the later entry into the earlier ordinal.
#guard
  let es := [splitEntry false, splitEntry true]
  let items := es.map entryItem
  items == [[], entryStream (splitEntry true)] &&
    readsHelper (splitScope false) items false

-- The malformed binding still has the kinds and scope of its arguments:
-- no use reads the helper from the flattened stream.
#guard kindReady (splitScope false)

example (ok : kindReady (splitScope false) = true) : KindChecks (splitScope false) :=
  kindChecks_ready ok

end EntryBoundary

namespace MemberEntry

-- With `generic`, B declares a type parameter, which no record the
-- grammar forms does, and its entry passes T to helper; otherwise the
-- entry passes u8. C's entry forwards B::run, so C reads B's entry
-- through the member's name alone, with no name token of B (O5168).
-- The scope premise excludes the first program as a whole.
private def inner (generic : Bool) : BindEntry :=
  { member := "run", fn := here "helper", site := cat 30 35,
    targs := [if generic then tyN "T" else tyP "u8"] }
private def relay : BindEntry :=
  { member := "run", fn := ⟨.here, ["B", "run"]⟩, site := cat 50 55 }
private def iface := ifaceView "I" [{ name := "run", sig := unitSigW, site := cat 4 8 }] (cat 2 9)
private def bound (generic : Bool) : DeclView :=
  { bindingView "B" "I" [] [inner generic] (cat 20 38) with
    header := { generics := if generic then [{ name := "T" }] else [] } }
private def outer := bindingView "C" "I" [] [relay] (cat 40 58)
private def prog (generic : Bool) := constructed
  [.decl iface, .decl (unitFnAt "helper" 10 [{ name := "A" }]), .decl (bound generic), .decl outer]
private def scope (generic : Bool) (d : DeclView) : NameScope :=
  NameScope.of fixtureParams l3Fixture (prog generic) bundleModule constructedFile d
private def helperRef : DeclRef := .decl bundleModule "helper"
private def items (generic : Bool) : List TyW :=
  referentItems (scope generic outer) none relay.site (entryItem relay)
private def held (generic : Bool) : Argument :=
  .function helperRef [if generic then .typeParam 0 else .int 8 false]

-- Both programs pass the checks, and C's entry reads the member's
-- arguments. Only the generic one names a parameter C does not have.
private def reads (generic : Bool) : Bool :=
  decide (bundleModule ∈ (prog generic).unitModules) &&
    argumentsPass fixtureParams l3Fixture (prog generic) &&
    decide (EntryIntact relay) && items generic == [[.fnArg ⟨.here, ["B", "run"]⟩ 0]] &&
    (match FullArguments.read (scope generic outer) none relay.site (items generic) with
     | some [.function r [.typeParam 0]] => r == helperRef && generic
     | some [.function r [.int 8 false]] => r == helperRef && !generic
     | _ => false) &&
    functionHeader (scope generic outer) helperRef == some [.ty] &&
    header (scope generic outer) == [] &&
    fullArgument (scope generic outer) (header (scope generic outer)) (held generic) == !generic

#guard reads true && reads false

-- The generic program reaches a use whose argument names a parameter
-- C lacks. The local premise this replaced held at C's entry, since no
-- name token selects B there (proof run 50748309390).
example (ok : reads true = true) :
    ArgumentsPass (scope true outer).pr (scope true outer).l3 (scope true outer).p ∧
      ArgumentUse (scope true outer) relay.site (held true) ∧
      fullArgument (scope true outer) (header (scope true outer)) (held true) = false := by
  simp only [reads, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨_, pass⟩, _⟩, _⟩, read⟩, _⟩, _⟩, full⟩ := ok
  refine ⟨argumentsPass_sound _ _ _ pass, ?_, by simpa using full⟩
  refine .inr (.inl ⟨none, entryItem relay,
    .inr ⟨rfl, relay, List.mem_cons_self .., rfl, rfl⟩, ?_⟩)
  split at read <;> try contradiction
  · rename_i r eq
    simp only [Bool.and_true] at read
    have same : r = helperRef := beq_iff_eq.mp read
    subst same
    exact ⟨[held true], FullArguments.reads.1 _ _ _ _ _ eq, List.mem_singleton_self _⟩
  · simp at read

-- The premise fails for the generic program: B, which C's member name
-- selects, declares T.
set_option maxRecDepth 4096 in
example : ¬ BindingHeadersEmpty (prog true) := by
  intro headers
  have empty := BindingHeadersEmpty.target (sc := scope true outer) (pt := none)
    (s := relay.site) (q := here "B") (r := .decl bundleModule "B") (b := bound true)
    (src := scope true (bound true)) headers rfl rfl
  change [({ name := "T" } : Generic)] = [] at empty
  cases empty

-- The legal control reads u8 through C's member name and keeps the kinds
-- and scope of its arguments.
#guard kindReady (scope false outer) && kindReady (scope false (bound false))

example (ok : kindReady (scope false outer) = true) : KindChecks (scope false outer) :=
  kindChecks_ready ok

end MemberEntry

-- groupScope can find I even when the record declares a type parameter
-- X. Only an interface introduction binds T in the receiving header.
namespace Forwarding

private def member : MemberView :=
  { name := "get", site := vsite 10 18, sig := { params := [{ name := "x", ty := tyN "T" }] } }
private def iface := ifaceView "I" [member] (vsite 1 9) [{ name := "T" }]
private def param (valid : Bool) : Generic :=
  { name := if valid then "I" else "X", kind := if valid then "interface" else "",
    group := some (here "I"), binders := ["T"] }
private def caller (valid : Bool) :=
  fnView "f" { generics := [param valid] } [] (vsite 20 30)
private def program (valid : Bool) :=
  bundleProgram mvFile { items := [.decl iface, .decl (caller valid)] }
private def context (valid : Bool) (d : DeclView) :=
  Kernel.NameScope.of fixtureParams l3Fixture (program valid) Kernel.bundleModule mvFile d

#guard [false, true].all fun valid =>
  let sc := context valid (caller valid)
  argumentsPass fixtureParams l3Fixture (program valid) &&
    SourceRecord.genericParam (param valid) == valid &&
    match substitute (forwards sc 0 (param valid)) (.typeParam 0) with
    | some (.typeParam j) => j == (if valid then 0 else 1) &&
        fullArgument sc (header sc) (.typeParam j) == valid
    | _ => false

private theorem paramRead {sc : Kernel.NameScope} {s : Site}
    (plain : Kernel.groupTarget sc none s (here "T") = none)
    (typed : Kernel.shapeTy sc none s (tyN "T") = .ok (.param 0)) :
    Expands sc none s [tyN "T"] [.typeParam 0] :=
  .atom _ _ _ (tyN "T") (.param 0) (.typeParam 0)
    (by intro q k rest eq; cases eq; exact plain) typed (by intro _ _ _ _ h; cases h) rfl

set_option maxRecDepth 4096 in
private theorem written (valid : Bool) :
    ItemAt (context valid iface) none member.site (tyN "T") (.typeParam 0) :=
  ⟨[.typeParam 0], paramRead (by kernel_rfl) (by kernel_rfl), List.mem_cons_self ..⟩

set_option maxRecDepth 4096 in
example : MemberUse (context false (caller false)) (caller false).site (.typeParam 1) :=
  ⟨rfl, 0, param false, rfl, .decl Kernel.bundleModule "I", context false iface, rfl,
    member, List.mem_cons_self .., tyN "T", .typeParam 0, List.mem_cons_self .., written false, rfl⟩

set_option maxRecDepth 4096 in
example : ¬ UseBindings (context false (caller false)) (caller false).site (.typeParam 1) := by
  intro h
  have valid := (h.member rfl 0 (param false) (.decl Kernel.bundleModule "I") (context false iface)
    rfl rfl member (List.mem_cons_self ..) (tyN "T") (List.mem_cons_self ..)
    (.typeParam 0) (written false) rfl)
  exact (by decide : (param false).kind ≠ "interface") valid

set_option maxRecDepth 4096 in
example : (param true).kind = "interface" ∧
    MemberUse (context true (caller true)) (caller true).site (.typeParam 0) :=
  ⟨rfl, rfl, 0, param true, rfl, .decl Kernel.bundleModule "I", context true iface, rfl,
    member, List.mem_cons_self .., tyN "T", .typeParam 0, List.mem_cons_self .., written true, rfl⟩

end Forwarding

private def receiver (g : Bool) (d : DeclView) :=
  Kernel.NameScope.of fixtureParams l3Fixture (boxedBinding g) Kernel.bundleModule mvFile d

-- The kind at Box's first position agrees in both records. Only the
-- handwritten binding introduces T, which escapes its declaring scope.
#guard [true, false].all fun g =>
  let p := boxedBinding g
  argumentsPass fixtureParams l3Fixture p &&
    (p.view mvFile).decls.any fun d =>
      let sc := receiver g d
      d.name == "Holder" && (header sc).isEmpty && d.fields.any fun f =>
        match FullArguments.read sc none f.site [f.ty] with
        | some [a@(.nominal (.prelude "Box") [x])] =>
          fitsNominal sc (.prelude "Box") [x] && fullArgument sc (header sc) a == !g &&
            match x with
            | .typeParam 0 => g
            | .int 8 false => !g
            | _ => false
        | _ => false

example (g : Bool) (d : DeclView) (f : FieldView) (a : Argument)
    (ok : argumentsPass fixtureParams l3Fixture (boxedBinding g) = true)
    (read : FullArguments.read (receiver g d) none f.site [f.ty] = some [a]) :
    ArgumentsPass fixtureParams l3Fixture (boxedBinding g) ∧
      Expands (receiver g d) none f.site [f.ty] [a] :=
  ⟨argumentsPass_sound _ _ _ ok, FullArguments.reads.1 _ _ _ _ _ read⟩

example : ¬ Scoped 0 0 (.named (.prelude "Box") [.param 0] [] []) := by
  intro h
  exact Nat.lt_irrefl 0 (h.1 0 (List.mem_cons_self ..))

example : Scoped 0 0 (.named (.prelude "Box") [.int 8 false] [] []) := by
  rw [scoped_named]
  simp [Scoped, Ty.paramsIn, Ty.withArgs, Ty.fnArgs]

private def boxDecl (generic : Bool) (i : Nat) : DeclView :=
  ((boxedBinding generic).view mvFile).decls.getD i default

private def boxScope (generic : Bool) := receiver generic (boxDecl generic 2)

-- B, which the receiver's field type names, declares T.
set_option maxRecDepth 4096 in
example : ¬ BindingHeadersEmpty (boxScope true).p := by
  intro headers
  have empty := BindingHeadersEmpty.target (sc := boxScope true) (pt := none)
    (s := vsite 56 70) (q := here "B") (r := .decl Kernel.bundleModule "B") (b := boxDecl true 1)
    (src := receiver true (boxDecl true 1)) headers rfl rfl
  change [({ name := "T" } : Generic)] = [] at empty
  cases empty

-- The scope premise reads only the binding headers, even in the
-- presence of a generic interface and the fixture's process file.
set_option maxRecDepth 4096 in
example : BindingHeadersEmpty (boxScope false).p := by
  intro f d hd kind
  let valid (x : DeclView) := if x.kind = .binding then x.header.generics.isEmpty else true
  have ok : ((boxedBinding false).view f).decls.all valid = true := by
    unfold Program.view
    rw [show (boxedBinding false).records =
      [(mvFile, (boxedBinding false).view mvFile), (processFile, processInterface)] from rfl,
      List.lookup_cons]
    split
    · rfl
    · rw [List.lookup_cons]
      split <;> rfl
  have good := List.all_eq_true.mp ok d hd
  simpa only [valid, kind, ite_true, List.isEmpty_iff] using good

-- B : Box has an interface head at (0, 0). Read as a type in isolation
-- it would expand, although Box requires one argument. Only FN-3 applies.
private def headScope := Kernel.NameScope.of fixtureParams l3Fixture boxProgram rootMod rootMain boxBinding

set_option maxRecDepth 4096 in
example : Expands headScope none boxBinding.site [tyN "Box"] [.nominal (.prelude "Box") []] := by
  exact .nominal _ _ _ (here "Box") 0 [] [] (.prelude "Box") [] [] [] [] rfl rfl rfl (.nil ..)

example : ¬ NominalAt headScope boxBinding.site boxBinding.site (.prelude "Box") [] := by
  rintro ⟨pt, root, tok, q, items, _, pre, rest, tail, stream, len, role, _⟩
  change ([(none, tyN "Box", boxBinding.site)] : List Kernel.ConstRoot)[root]? =
    some (pt, pre ++ (.name q items.length :: rest), boxBinding.site) at stream
  cases root with
  | succ n => simp at stream
  | zero =>
    have e := congrArg (fun x : Kernel.ConstRoot => x.2.1.length) (Option.some.inj stream)
    change 1 = (pre ++ (.name q items.length :: rest)).length at e
    simp only [List.length_append, List.length_cons] at e
    change pre.length = tok at len
    have ht : tok = 0 := by omega
    rcases role with ne | ⟨_, ne | empty⟩
    · exact ne ht
    · exact ne rfl
    · cases empty

#guard
  let sc := headScope
  sc.d.constRoots == [(none, tyN "Box", boxBinding.site)] &&
    (Kernel.groupTarget sc none boxBinding.site (here "Box")).isNone &&
    (Kernel.applicationFaults sc sc.d).isEmpty &&
    (argumentFaults sc).map (·.2.rule) == ["FN-3"] &&
    match FullArguments.read sc none boxBinding.site [tyN "Box"] with
    | some [.nominal (.prelude "Box") []] => !fitsNominal sc (.prelude "Box") []
    | _ => false

-- Both branches supply the very same term. Their reports belong to
-- different arguments at token 1 of two different binding records.
private def branch (name : String) (n : Nat) : DeclView :=
  { bindingView name "I" [tyN "Box"] [] (vsite n (n+12)) with
    argumentSites := [((0, 1), { argument := vsite (n+6) (n+9) })] }

private def left := branch "Left" 30
private def right := branch "Right" 50
private def both := bindingView "Both" "J" [tyN "Left", tyN "Right"] [] (vsite 70 90)
-- The extra field is possible in a raw binding record. Its use of
-- Left has a supplier but contributes no dependency of Use.
private def fieldSite := vsite 98 102
private def user := { bindingView "Use" "J" [tyN "Both"] [] (vsite 91 110) with
  fields := [{ name := "x", ty := tyN "Left", site := fieldSite }] }
private def single := ifaceView "I" [] (vsite 0 10) [{ name := "X" }]
private def pair := ifaceView "J" [] (vsite 11 28) [{ name := "X" }, { name := "Y" }]
private def branches := bundleProgram mvFile { items :=
  [.decl single, .decl pair, .decl left, .decl right, .decl both, .decl user] }
private def scope (d : DeclView) :=
  Kernel.NameScope.of fixtureParams l3Fixture branches Kernel.bundleModule mvFile d

#guard
  Kernel.bindingDeps (scope user) user == [.decl Kernel.bundleModule "Both"] &&
    Kernel.bindingDeps (scope both) both ==
      [.decl Kernel.bundleModule "Left", .decl Kernel.bundleModule "Right"] &&
    match FullArguments.read (scope user) none user.site [tyN "Both"] with
    | some [.nominal (.prelude "Box") [], .nominal (.prelude "Box") []] => true
    | _ => false

#guard [(left, vsite 36 39), (right, vsite 56 59)].all fun (d, site) =>
  let bad := (Stage.semantic, Kernel.condRej "FN-2" 1 site
    [(DeclId.prelude "Box").text, s!"{["type"]}", s!"{([] : List String)}"])
  Kernel.applicationFaults (scope d) d == [bad] && (argumentFaults (scope d)).contains bad

private def pos (d : DeclView) (tok : Nat := 1) : ArgumentPosition :=
  ⟨scope d, none, d.site, 0, tok⟩

private def box := Argument.nominal (.prelude "Box") []
private def siblings := [tyN "Left", tyN "Right"]
private def fieldPos : ArgumentPosition := ⟨scope user, none, fieldSite, 1, 0⟩

#guard (Kernel.type6Inventory fixtureParams l3Fixture branches Kernel.bundleModule).isEmpty &&
  user.constRoots[1]? == some (none, tyN "Left", fieldSite) &&
  match FullArguments.read (scope user) none fieldSite [tyN "Left"] with
  | some [.nominal (.prelude "Box") []] => true
  | _ => false

set_option maxRecDepth 4096 in
private theorem fieldHop : BindingHop fieldPos (here "Left") (.decl bundleModule "Left") left (scope left) :=
  ⟨rfl, rfl, fun _ role => False.elim (Nat.lt_irrefl 0 role.1)⟩

set_option maxRecDepth 4096 in
private theorem boxRead (d : DeclView) (s : Site)
    (plain : Kernel.groupTarget (scope d) none s (here "Box") = none)
    (typed : Kernel.shapeTy (scope d) none s (tyN "Box") = .ok (.named (.prelude "Box") [] [] [])) :
    Expands (scope d) none s [tyN "Box"] [box] :=
  .nominal _ _ _ (here "Box") 0 [] [] (.prelude "Box") [] [] [] [] plain rfl typed (.nil ..)

set_option maxRecDepth 4096 in
private theorem leftRead : Expands (scope both) none both.site [tyN "Left"] [box] :=
  .binding _ _ _ (here "Left") (.decl bundleModule "Left") left (scope left)
    (here "I") [tyN "Box"] (scope single) [box] [] rfl rfl rfl
    ⟨.decl bundleModule "I", single, rfl, rfl⟩ (boxRead left left.site rfl rfl) rfl rfl (.nil ..)

set_option maxRecDepth 4096 in
private theorem rightRead : Expands (scope both) none both.site [tyN "Right"] [box] :=
  .binding _ _ _ (here "Right") (.decl bundleModule "Right") right (scope right)
    (here "I") [tyN "Box"] (scope single) [box] [] rfl rfl rfl
    ⟨.decl bundleModule "I", single, rfl, rfl⟩ (boxRead right right.site rfl rfl) rfl rfl (.nil ..)

private theorem siblingsRead : Expands (scope both) none both.site siblings [box, box] :=
  .append _ _ _ _ _ [box] [box] leftRead rightRead

set_option maxRecDepth 4096 in
private theorem bothRead : Expands (scope user) none user.site [tyN "Both"] [box, box] :=
  .binding _ _ _ (here "Both") (.decl bundleModule "Both") both (scope both)
    (here "J") siblings (scope pair) [box, box] [] rfl rfl rfl
    ⟨.decl bundleModule "J", pair, rfl, rfl⟩ siblingsRead rfl rfl (.nil ..)

private def supplies (j : Nat) (out : ArgumentPosition) :=
  SuppliesNominal out (pos user) user.site [tyN "Both"] j []

set_option maxRecDepth 4096 in
private theorem inUnit : bundleModule ∈ branches.unitModules := List.mem_cons_self ..

-- Invert the same two steps used to construct the trace. Neither
-- inversion uses the report list to decide which occurrence to take.
set_option maxRecDepth 4096 in
private theorem branchTrace (j tok : Nat) (d : DeclView) (lt : j < 2)
    (choice : Picks (scope both) none both.site 1 siblings j tok (tyN d.name) 0)
    (hop : BindingHop (pos both tok) (here d.name) (.decl bundleModule d.name) d (scope d))
    (head : d.bindsTo = some (here "I", [tyN "Box"]))
    (iface : BindingTarget (scope d) (here "I") (scope single))
    (span : (d.sitesAt 0 0 d.site).argument = d.site)
    (plain : Kernel.groupTarget (scope d) none d.site (here "Box") = none)
    (read : Expands (scope d) none d.site [tyN "Box"] [box]) (out : ArgumentPosition) :
    supplies j out ↔ out = pos d := by
  have first : Picks (scope user) none user.site 1 [tyN "Both"] j 1 (tyN "Both") j :=
    .first _ _ _ _ _ bothRead lt
  have start : BindingHop (pos user) (here "Both") (.decl bundleModule "Both") both (scope both) := by
    refine ⟨rfl, rfl, fun _ _ => ⟨rfl, inUnit, ?_, rfl, tyN "Both",
      .inl ⟨rfl, here "J", [tyN "Both"], rfl, List.mem_cons_self ..⟩, List.mem_cons_self ..⟩⟩
    change (mvFile, user) ∈ [(mvFile, single), (mvFile, pair), (mvFile, left), (mvFile, right),
      (mvFile, both), (mvFile, user)]
    simp
  have binding : both.bindsTo = some (here "J", siblings) := rfl
  have dst : BindingTarget (scope both) (here "J") (scope pair) :=
    ⟨.decl bundleModule "J", pair, rfl, rfl⟩
  have ex : Expands (scope d) none (d.sitesAt 0 0 d.site).argument [tyN "Box"] [box] :=
    by rw [span]; exact read
  have last : Picks (scope d) none (d.sitesAt 0 0 d.site).argument 1 [tyN "Box"] 0 1 (tyN "Box") 0 :=
    .first _ _ _ _ _ ex (by decide)
  constructor
  · intro h
    have inner := SuppliesNominal.in_args h first start binding siblingsRead lt
    have leaf := inner.in_args choice hop head ex (by decide)
    exact leaf.written_eq last plain
  · rintro rfl
    exact SuppliesNominal.binding _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ first start binding dst siblingsRead lt
      (.binding _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ choice hop head iface ex (by decide)
        (.written _ _ _ _ _ _ _ _ last plain rfl))

private theorem toBranch (tok : Nat) (d : DeclView) (mem : tyN d.name ∈ siblings)
    (target : Kernel.groupTarget (scope both) none both.site (here d.name) =
      some (.binding (.decl bundleModule d.name) d))
    (src : Kernel.scopeOf (scope both) (.decl bundleModule d.name) d = some (scope d)) :
    BindingHop (pos both tok) (here d.name) (.decl bundleModule d.name) d (scope d) := by
  refine ⟨target, src, fun _ _ => ⟨rfl, inUnit, ?_, rfl, tyN d.name,
    .inl ⟨rfl, here "J", siblings, rfl, mem⟩, List.mem_cons_self ..⟩⟩
  change (mvFile, both) ∈ [(mvFile, single), (mvFile, pair), (mvFile, left), (mvFile, right),
    (mvFile, both), (mvFile, user)]
  simp

set_option maxRecDepth 4096 in
example : BindingStep fixtureParams l3Fixture branches
    (.decl bundleModule "Both") (.decl bundleModule "Left") :=
  (toBranch 1 left (List.mem_cons_self ..) rfl rfl).step rfl ⟨by decide, .inl ⟨rfl, rfl⟩⟩

set_option maxRecDepth 4096 in
example : supplies 0 (pos left) ∧ supplies 1 (pos right) ∧
    ¬ supplies 0 (pos right) ∧ ¬ supplies 1 (pos left) := by
  have l := branchTrace 0 1 left (by decide) (.first _ _ _ _ _ leftRead (by decide))
    (toBranch 1 left (List.mem_cons_self ..) rfl rfl) rfl
    ⟨.decl bundleModule "I", single, rfl, rfl⟩ rfl rfl (boxRead left left.site rfl rfl)
  have r := branchTrace 1 2 right (by decide)
    (.later 1 _ _ [box] 0 _ _ _ leftRead (.first _ _ _ _ _ rightRead (by decide)))
    (toBranch 2 right (List.mem_cons_of_mem _ (List.mem_cons_self ..)) rfl rfl) rfl
    ⟨.decl bundleModule "I", single, rfl, rfl⟩ rfl rfl (boxRead right right.site rfl rfl)
  have ne : pos left ≠ pos right := by
    intro eq
    exact (by decide : vsite 36 39 ≠ vsite 56 59) (congrArg ArgumentPosition.site eq)
  exact ⟨(l _).mpr rfl, (r _).mpr rfl, fun h => ne ((l _).mp h).symm, fun h => ne ((r _).mp h)⟩

-- Compute the two lookups once, independently of the token and its span.
set_option maxRecDepth 4096 in
private theorem branchFault (name : String) (n : Nat) (s : Site) :
    Kernel.typeApplicationFault (scope (branch name n)) none s (here "Box") [] =
      some (nominalRejection s (.prelude "Box") [.ty] []) := by
  have found : Kernel.lookup (scope (branch name n)) (Kernel.typeNameUse (here "Box") none s) =
      .ok (.target (.prelude "Box" .typeName) .nominalType) := by kernel_rfl
  have params : Kernel.nominalParams (scope (branch name n)) (here "Box") none =
      [.ty "" .none] := by kernel_rfl
  simp only [Kernel.typeApplicationFault, found, params] <;> rfl

set_option maxRecDepth 4096 in
private theorem branchReport (name : String) (n : Nat) :
    NominalReport (argumentFaults (scope (branch name n))) (pos (branch name n))
      (.prelude "Box") [.ty] [] := by
  have plain (s : Site) : Kernel.groupTarget (scope (branch name n)) none s (here "Box") = none := by
    kernel_rfl
  have read := boxRead (branch name n) (pos (branch name n)).site (plain _) (by kernel_rfl)
  exact NominalReport.of_fault (o := pos (branch name n)) (q := here "Box") (items := []) (by kernel_rfl)
    ⟨[.name (here "I") 1], [], [], rfl, rfl, .inl (by decide : (1 : Nat) ≠ 0), plain _, rfl, read⟩
    (branchFault name n _)

example : ∀ d ∈ [left, right],
    NominalReport (argumentFaults (scope d)) (pos d) (.prelude "Box") [.ty] [] := by
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl
  · exact branchReport "Left" 30
  · exact branchReport "Right" 50

-- The field has a selected occurrence and a report at Left, although
-- Use's only graph successor is Both.
private def fieldSelection : Selection := ⟨fieldPos, [tyN "Left"], 0, [], box, none⟩

set_option maxRecDepth 4096 in
example : SelectedUse (scope user) fieldSite box (.prelude "Box") [] fieldSelection ∧
    fieldSelection.report (.prelude "Box") [.ty] [] := by
  have dst : BindingTarget (scope left) (here "I") (scope single) :=
    ⟨.decl bundleModule "I", single, rfl, rfl⟩
  have leaf := boxRead left left.site rfl rfl
  have read : Expands (scope user) none fieldSite [tyN "Left"] [box] :=
    .binding _ _ _ (here "Left") (.decl bundleModule "Left") left (scope left)
      (here "I") [tyN "Box"] (scope single) [box] [] fieldHop.target fieldHop.scope rfl dst leaf
      rfl rfl (.nil ..)
  refine ⟨.written fieldPos (tyN "Left") [box] 0 [] rfl rfl (.inl (List.mem_cons_self ..))
    ⟨[], [], rfl, rfl⟩ (.inr (.inl ⟨DeclView.isTypeRoot_of_header (by decide), .inl (by decide)⟩)) read rfl (.self _),
    pos left, [], .self _, rfl, ?_, branchReport "Left" 30⟩
  exact .binding fieldPos fieldSite [tyN "Left"] 0 0 (here "Left") 0
    (.decl bundleModule "Left") left (scope left) (here "I") [tyN "Box"] (scope single) [box] []
    (.first _ _ _ _ _ read (by decide)) fieldHop rfl dst leaf (by decide)
    (.written _ _ _ _ 1 (here "Box") 0 [] (.first _ _ _ _ _ leaf (by decide)) rfl rfl)

-- The second item starts after one written token and two outputs.
example : Picks (scope user) none user.site 1 [tyN "Both", tyN "Both"] 3 2 (tyN "Both") 1 :=
  .later 1 _ _ [box, box] 1 _ _ _ bothRead (.first _ _ _ _ _ bothRead (by decide))

end BindingScope

/-- The const slots of the declaration `name`, each read in its own scope. -/
def slotsOf (pr : Params) (l3 : Kernel.L3Params) (p : Program) (name : String) : List Kernel.ConstSlot :=
  p.unitModules.flatMap fun m => (Kernel.moduleDecls p m).flatMap fun (f, d) =>
    if d.name == name then d.constSlots (Kernel.NameScope.of pr l3 p m f d) else []

/-- The const tokens of the roots of the declaration `name`, each as its
root and its offset in that root. -/
def constTokensOf (p : Program) (name : String) : List (Nat × Nat) :=
  p.unitModules.flatMap fun m => (Kernel.moduleDecls p m).flatMap fun (_, d) =>
    if d.name == name then
      (indexed d.constRoots).flatMap fun (root, _, w, _) =>
        (indexed w).filterMap fun (i, tok) =>
          match tok with
          | .const _ => some (root, i)
          | _ => none
    else []

def one : ConstW := { left := .num 1 }
def three : ConstW := { left := .num 3 }

/-! ## A const token in no application -/

def holder (ty : TyW) : Program :=
  constructed
    [.decl { kind := .struct, name := "Holder", site := cat 10 40,
             fields := [{ name := "x", ty, site := cat 20 30 }] },
     .decl (mainView [exitWith "0" (cat 60 90)] (cat 50 59))]

-- Slots counts two items and the view holds one. The const at offset 1
-- lies in no complete application. The same holds for a const at the root.
def shortField := holder [.name (here "Slots") 2, .const one]
def bareField := holder [.const one]

#guard argumentsPass fixtureParams l3Fixture shortField
-- A passing argument report alone cannot supply an expansion of this
-- incomplete field. FullArguments.reads is exact for Expands.
#guard shortField.unitModules.any fun m => (Kernel.moduleDecls shortField m).any fun (f, d) =>
  let sc := Kernel.NameScope.of fixtureParams l3Fixture shortField m f d
  d.name == "Holder" && !Kernel.L3.SourceRecord.shape d &&
    (Kernel.L3.rawItems d).any fun (pt, w, s) =>
      w == [.name (here "Slots") 2, .const one] &&
        (Kernel.L3.FullArguments.read sc pt s (Kernel.L3.referentItems sc pt s w)).isNone
#guard constTokensOf shortField "Holder" == [(0, 1)]
#guard (slotsOf fixtureParams l3Fixture shortField "Holder").isEmpty

private def shortScope := Kernel.NameScope.of fixtureParams l3Fixture shortField
  Kernel.bundleModule constructedFile ((shortField.view constructedFile).decls.getD 0 default)

set_option maxRecDepth 4096 in
example : ¬ Kernel.L3.WrittenExpansions shortScope := by
  intro written
  have miss : Kernel.L3.FullArguments.read shortScope none (cat 20 30)
      [[.name (here "Slots") 2, .const one]] = none := rfl
  obtain ⟨xs, exp, _⟩ :=
    written none (cat 20 30) [.name (here "Slots") 2, .const one] (.inl (List.mem_cons_self ..))
  exact (Kernel.L3.FullArguments.absent.mp miss) ⟨xs, exp⟩

#guard argumentsPass fixtureParams l3Fixture bareField
#guard constTokensOf bareField "Holder" == [(0, 0)]
#guard (slotsOf fixtureParams l3Fixture bareField "Holder").isEmpty

/-! ## A const in an application of a nominal that takes a type -/

/-- Keep `fn f<const N: Foo<3>>() -> r: unit pure` fixed and vary only
the parameter that `Foo` declares. -/
private def fooApplication (formal : Generic) : Program :=
  constructed
    [.decl { kind := .struct, name := "Foo", header := { generics := [formal] },
             site := cat 10 20 },
     .decl (fnView "f"
       { generics := [{ name := "n", kind := "const", ty := tyN "Foo" [[.const three]] }],
         results := [{ name := "r", ty := tyP "unit" }], row := [.lit "pure"] }
       [stmt (.ret [.atom (lit "unit" "" (cat 32 36))]) (cat 31 37)] (cat 30 31)),
     .decl (mainView [exitWith "0" (cat 60 90)] (cat 50 59))]

-- FN-2 checks Foo's argument at the outer head of the const formal's
-- type even though no call to f occurs. The slot survives the rejection.
def constOfNominal := fooApplication { name := "T" }

#guard !(argumentsPass fixtureParams l3Fixture constOfNominal)
#guard (Kernel.moduleDecls constOfNominal Kernel.bundleModule).any fun (f, d) =>
  let sc := Kernel.NameScope.of fixtureParams l3Fixture constOfNominal Kernel.bundleModule f d
  d.name == "f" && (Kernel.L3.argumentFaults sc).any fun (stage, r) =>
    stage == .semantic && r.rule == "FN-2" && r.site == cat 30 31 &&
      r.payload == ["condition 1", (Kernel.DeclId.program Kernel.bundleModule "Foo").text, "[type]", "[const]"]
#guard (slotsOf fixtureParams l3Fixture constOfNominal "f").map
  (fun a => (a.root, a.head, a.position, a.token, a.value, a.receiver)) == [(1, 0, 0, 1, three, none)]

private def constOfConst := fooApplication { name := "k", kind := "const", ty := tyP "u64" }

#guard argumentsPass fixtureParams l3Fixture constOfConst
#guard (slotsOf fixtureParams l3Fixture constOfConst "f").map
  (fun a => (a.root, a.head, a.position, a.token, a.value, a.receiver)) ==
    [(1, 0, 0, 1, three, some Kernel.Ty.u64)]

/-! ## A const type argument of an operation family -/

/-- `main`, which binds `v` to `cvt::<u64, u8, 3>(1_u64)`: an operation
family's call with a third, const, type argument. -/
def opWithConst : Program :=
  constructed
    [.decl (mainView
      [stmt (.letE "v" (.call (callW (here "cvt") (cat 30 50) [("", lit "1" "u64" (cat 44 49))]
         [tyP "u64", tyP "u8", [.const three]]))) (cat 29 51),
       exitWith "0" (cat 60 90)] (cat 20 28))]

-- OP-7 rejects the written argument. Its token still has a slot with
-- no receiver because the operation family is not a generic function.
#guard !argumentsPass fixtureParams l3Fixture opWithConst
#guard (slotsOf fixtureParams l3Fixture opWithConst "main").any fun a =>
  a.value == three && a.position == 2 && a.receiver.isNone

/-! ## The fixed prelude and the final receiver -/

-- PRE-1 fixes the nominal and callable names and signatures together.
-- No choice of parameters can add an extra class (#1269, #1278), remove
-- Slots or supply a function header independently of its declaration.
example (pr : Params) (l3 : Kernel.L3Params) (name : String) :
    Kernel.prelClasses pr l3 name = Kernel.prelClasses fixtureParams l3Fixture name ∧
    l3.prelSig name = l3Fixture.prelSig name ∧
    ∀ p m f dom, resolvePath pr p m f dom (here name) =
      resolvePath fixtureParams p m f dom (here name) := by
  exact ⟨rfl, rfl, fun _ _ _ _ => rfl⟩

def slotsField := holder (tyN "Slots" [tyP "u8", [.const three]])
private def missingField := holder (tyN "MissingSlots" [tyP "u8", [.const three]])

#guard argumentsPass fixtureParams l3Fixture slotsField
#guard (slotsOf fixtureParams l3Fixture slotsField "Holder").map
  (fun a => (a.token, a.value, a.receiver)) == [(2, three, some Kernel.Ty.u64)]
#guard !(argumentsPass fixtureParams l3Fixture missingField)
#guard missingField.unitModules.all fun m => (Kernel.moduleDecls missingField m).all fun (f, _) =>
  (resolvePath fixtureParams missingField m f .typeName (here "MissingSlots")).isNone
#guard (slotsOf fixtureParams l3Fixture missingField "Holder").map
  (fun a => (a.token, a.value, a.receiver)) == [(2, three, none)]
#guard (Kernel.moduleDecls missingField Kernel.bundleModule).any fun (f, d) =>
  let sc := Kernel.NameScope.of fixtureParams l3Fixture missingField Kernel.bundleModule f d
  d.name == "Holder" && (Kernel.L3.argumentFaults sc).any (fun (_, r) => r.rule == "TYPE-5")

-- The two source records carry the same header. Only a function makes the
-- const parameter a receiver, even if a value record carries that header.
private def applyCall (k : DeclKind) : Program :=
  constructed [.decl { kind := k, name := "apply", site := cat 3 18,
                        header := { generics := [{ name := "k", kind := "const", ty := tyP "u64" }] } },
    .decl (mainView
      [stmt (.call (callW (here "apply") (cat 30 40) [] [[.const three]])) (cat 29 41),
       exitWith "0" (cat 60 90)] (cat 20 28))]

private def valueCall := applyCall .constDecl
private def functionCall := applyCall .func

#guard !(argumentsPass fixtureParams l3Fixture valueCall)
-- PRE-1 declares no named const (spec/next/kernel-appendix.md:7), so the
-- source value has no prelude class.
#guard (Kernel.prelClasses fixtureParams l3Fixture "apply").isEmpty
#guard match resolvePath fixtureParams valueCall Kernel.bundleModule constructedFile .value (here "apply") with
  | some (.decl _ d) => Kernel.kindClasses d.kind == [.namedConst]
  | _ => false
#guard (resolvePath fixtureParams valueCall Kernel.bundleModule constructedFile .callable (here "apply")).isNone
#guard (slotsOf fixtureParams l3Fixture valueCall "main").map
  (fun a => (a.position, a.value, a.receiver)) == [(0, three, none)]
#guard (Kernel.moduleDecls valueCall Kernel.bundleModule).any fun (f, d) =>
  let sc := Kernel.NameScope.of fixtureParams l3Fixture valueCall Kernel.bundleModule f d
  d.name == "main" && (Kernel.L3.argumentFaults sc).any fun (stage, r) =>
    stage == .resolution && r.rule == "OP-7" && r.site == cat 30 40

-- PRE-1 declares no named const (spec/next/kernel-appendix.md:7), and the
-- fixed inventory advertises no value name. `f::<K>()` with no declaration of
-- `K` therefore fails CONST-1's lookup, condition 1 in the resolution stage,
-- and its slot elaborates to nothing. A class here would let `K` stand for a
-- value that CONST-2 never gives (#1318).
#guard !(Kernel.Prelude.moduleNames.any (·.2 == .value))

private def kCall : Program :=
  constructed
    [.decl (fnView "f"
       { generics := [{ name := "n", kind := "const", ty := tyP "u64" }],
         results := [{ name := "r", ty := tyP "unit" }], row := [.lit "pure"] }
       [stmt (.ret [.atom (lit "unit" "" (cat 32 36))]) (cat 31 37)] (cat 30 31)),
     .decl (mainView
       [stmt (.call (callW (here "f") (cat 70 75) [] [[.const { left := .name "K" }]])) (cat 69 76),
        exitWith "0" (cat 80 90)] (cat 60 68))]

private def kVerdict : Option Rejection :=
  let q := kCall.typed fixtureParams l3Fixture
  match boundUnit q with
  | .ok u => unitVerdicts fixtureParams (selectFor kCall)
      (Kernel.chapter6Judgments fixtureParams l3Fixture) q u.modules []
  | _ => none

#guard (slotsOf fixtureParams l3Fixture kCall "main").map
  (fun a => (Kernel.elabConst a.source a.point a.sites.argument a.value).toOption.isNone) == [true]
#guard (VerdictInputs.atUse fixtureParams l3Fixture kCall (cat 70 75)).contains "CONST-1"
#guard match kVerdict with
  | some r => r.rule == "CONST-1" && r.payload.head? == some "condition 1" && r.site == cat 70 75
  | none => false

#guard argumentsPass fixtureParams l3Fixture functionCall
#guard (slotsOf fixtureParams l3Fixture functionCall "main").map
  (fun a => (a.position, a.value, a.receiver)) == [(0, three, some Kernel.Ty.u64)]
#guard match resolvePath fixtureParams functionCall Kernel.bundleModule constructedFile .callable (here "apply") with
  | some (.decl _ d) => d.kind == .func
  | _ => false

-- Check the same lookup and receiver on an actual PRE-1 signature.
private def slotsCall := constructed [.decl (mainView
    [stmt (.letE "v" (.call (callW (here "slots_new") (cat 30 40) [] [tyP "u8", [.const three]]))) (cat 29 41),
     exitWith "0" (cat 60 90)] (cat 20 28))]
#guard argumentsPass fixtureParams l3Fixture slotsCall
#guard (slotsOf fixtureParams l3Fixture slotsCall "main").map
  (fun a => (a.position, a.value, a.receiver)) == [(1, three, some Kernel.Ty.u64)]
#guard match resolvePath fixtureParams slotsCall Kernel.bundleModule constructedFile .callable (here "slots_new") with
  | some (.prelude "slots_new" .callable) => true
  | _ => false

/-! ## A type parameter and an interface alias at the receiving head -/

namespace AliasHead

open Kernel.L3

private def iface := ifaceView "I" [] (cat 6 9) [{ name := "n", kind := "const", ty := tyP "u8" }]
private def arg : ConstW := { left := .name "m" }
private def items : List TyW := [[.const arg]]
private def owner : DeclView :=
  { kind := .struct, name := "Holder", site := cat 10 40,
    header := { generics := [{ name := "A" },
      { name := "I", kind := "interface", group := some (here "I"), binders := ["m"] }] },
    fields := [{ name := "x", ty := tyN "A" items, site := cat 20 30 }] }

private def program : Program :=
  { host := stdHost, stdRoot := Kernel.Modules.Reader.stdDir, graphs := [], main := .bundle [constructedFile],
    records := [(constructedFile, { items := [pathAlias "A" true ["I"] constructedFile 0 5,
      .decl iface, .decl owner] })] }

private def scope (d : DeclView) :=
  Kernel.NameScope.of fixtureParams l3Fixture program Kernel.bundleModule constructedFile d

-- MOD-4 rejects the alias collision independently of the argument checks.
-- L13 follows A to I. The collector also sees the type parameter A, so
-- it cannot choose a receiver even though the actual expands completely.
#guard argumentsPass fixtureParams l3Fixture program
#guard (mod4 fixtureParams program Kernel.bundleModule).any fun r =>
  r.rule == "MOD-4" && r.site == cat 0 5
-- The reason is the type binder `A` of `Holder`: the record's locals hold a
-- header's generic binder in the type domain, which `aliasCollision` reads.
-- So an uppercase alias of a module-level interface or binding cannot stand
-- beside a type binder of its spelling in one record, and the alias form of
-- that competition is excluded by MOD-4.
#guard (Kernel.Modules.RecordView.locals (program.view constructedFile)).any fun (n, dom) =>
  n == "A" && dom == .typeName
#guard (mod4 fixtureParams program Kernel.bundleModule).all fun r =>
  r.rule == "MOD-4" && r.site == cat 0 5 && r.payload.contains "a local declaration would shadow the alias"
#guard ((scope owner).candidates (constNominalUse (here "A") none)).length == 2
#guard (slotsOf fixtureParams l3Fixture program "Holder").map
  (fun a => (a.root, a.head, a.position, a.token, a.value, a.receiver)) == [(0, 0, 0, 1, arg, none)]

example : ConstApplication (scope owner) 0 0 none (cat 20 30) .typeName (here "A") items :=
  ⟨_, [], items.flatten, [], rfl, rfl, rfl, .inr ⟨rfl, rfl, .inl rfl⟩⟩

example : ConstSourceInputs (scope owner) none (constDeclarations program) items :=
  .ordinary (by intro q k ts eq; cases eq) .nil

example : Expands (scope owner) none (cat 20 30) items [.constant (.param 0)] :=
  .const _ _ _ arg _ rfl

example : ReceivesConst (scope owner) .typeName (here "A") 0 Kernel.Ty.u8 := by
  have resolved : resolvePath (scope owner).pr (scope owner).p (scope owner).m (scope owner).f .typeName (here "A") =
      some (.decl (.decl Kernel.bundleModule "I") iface) := rfl
  unfold ReceivesConst
  rw [resolved]
  exact ⟨scope iface, "n", rfl, rfl⟩

end AliasHead

/-! ## A sibling that elaborates to nothing -/

/-- `struct Holder` whose field's written type is `Slots<[1], 3>`: its type
argument is a run whose element is a const. -/
def runOfConst := holder (tyN "Slots" [[.run, .const one], [.const three]])

-- Chapter 6's argument checks pass and the slot of `3`, at offset 3, receives
-- a `u64`, while its sibling, the run of a const, elaborates to nothing, so no
-- expansion of the application places `3`.
#guard argumentsPass fixtureParams l3Fixture runOfConst
#guard constTokensOf runOfConst "Holder" == [(0, 2), (0, 3)]
#guard (slotsOf fixtureParams l3Fixture runOfConst "Holder").map (fun a => (a.token, a.receiver)) ==
  [(3, some Kernel.Ty.u64)]
#guard runOfConst.unitModules.all fun m => (Kernel.moduleDecls runOfConst m).all fun (f, d) =>
  d.name != "Holder" ||
    (Kernel.elabTy (Kernel.NameScope.of fixtureParams l3Fixture runOfConst m f d) none (cat 20 30)
      [.run, .const one]).toOption.isNone

/-! ## A forwarded const without a const token -/

-- This view spells the const binder m with a name token. The nominal m
-- makes that token resolve when applicationFaults checks it as a type.
-- introductionOf reads either spelling of the binder through itemName.
-- No source record has this view, since a type-name token of a source
-- record is a TYPEID and m is an IDENT. Renaming the struct leaves the
-- binder's token as it is, and that token is what this program tests.
/-- `Holder`, whose field forwards its binder m to G as the item `binder`. -/
private def binderHolder (binder : TyW) : DeclView :=
  { kind := .struct, name := "Holder", site := cat 10 40,
    header := { generics := [{ name := "G", kind := "interface", group := some (here "G"),
                               binders := ["m"] }] },
    fields := [{ name := "x", ty := tyN "Slots" [tyP "u8", tyN "G" [binder]], site := cat 20 30 }] }

def namedBinder : Program :=
  constructed
    [.decl { kind := .struct, name := "m", site := cat 3 5 },
     .decl (ifaceView "G" [] (cat 6 9) [{ name := "n", kind := "const", ty := tyP "u64" }]),
     .decl (binderHolder (tyN "m")),
     .decl (mainView [exitWith "0" (cat 60 90)] (cat 50 59))]

#guard argumentsPass fixtureParams l3Fixture namedBinder
#guard !VerdictInputs.sourceRecords namedBinder
-- The token alone puts Holder outside the source format, whatever the
-- struct m is called: with a const term in its place Holder has the shape.
#guard Kernel.L3.SourceRecord.kindShape (binderHolder (tyN "m")) &&
  !Kernel.L3.SourceRecord.shape (binderHolder (tyN "m"))
#guard Kernel.L3.SourceRecord.shape (binderHolder [.const { left := .name "m" }])
#guard namedBinder.unitModules.any fun modId => (Kernel.moduleDecls namedBinder modId).any fun (f, d) =>
  let sc := Kernel.NameScope.of fixtureParams l3Fixture namedBinder modId f d
  d.name == "Holder" && (d.constSlots sc).isEmpty && match d.constRoots[0]? with
    | some (none, [WTok.name slots 2, WTok.prim "u8", WTok.name q 1, t], site) =>
      slots == here "Slots" && match Kernel.groupTarget sc none site q with
        | some (.iface r _) =>
          (Kernel.introductionOf sc r [[t]]).any fun (gi, g) =>
            match Kernel.L3.forwards sc gi g with
            | [.constant (.param 0)] => true
            | _ => false
        | _ => false
    | _ => false

/-! ## A binding expands but the lookup of its interface parameters fails -/

private def boundFieldWith (header : Sig) : Program :=
  constructed
    [.decl (ifaceView "I" [] (cat 3 8) [{ name := "n", kind := "const", ty := tyP "u16" }]),
     .decl { (bindingView "B" "I" [[.const three]] [] (cat 9 14)) with header },
     .decl { kind := .struct, name := "Tag", site := cat 15 19,
             header := { generics := [{ name := "k", kind := "const", ty := tyP "u8" }] } },
     .decl { kind := .struct, name := "Holder", site := cat 20 40,
             fields := [{ name := "x", ty := tyN "Tag" [tyN "B"], site := cat 25 35 }] },
     .decl (mainView [exitWith "0" (cat 60 90)] (cat 50 59))]

private def boundField := boundFieldWith {}

-- In every case the group lookup selects I and B supplies the literal 3.
-- Count the candidates admitted by the wider lookup and the parameters it reads.
private def bindingWidths (l3 : Kernel.L3Params) (p : Program := boundField) : Option (Nat × Nat) :=
  (Kernel.moduleDecls p Kernel.bundleModule).findSome? fun (f, d) => do
    guard (d.name == "Holder")
    let sc := Kernel.NameScope.of fixtureParams l3 p Kernel.bundleModule f d
    let some (.binding r b) := Kernel.groupTarget sc none (cat 25 35) (here "B") | failure
    let src ← Kernel.scopeOf sc r b
    let (q, _) ← b.bindsTo
    let some (.iface _ i) := Kernel.groupTarget src none (b.sitesAt 0 0 b.site).argument q | failure
    guard (i.name == "I" && i.members.isEmpty && b.entries.isEmpty)
    let (some [Kernel.XArg.c (.lit 3)], []) := Kernel.expandArgs sc none (cat 25 35) [tyN "B"] | failure
    let use := Kernel.typeNameUse q none default
    let candidates := src.candidates { use with admits := .interface :: use.admits }
    return (candidates.length, (Kernel.nominalParams src q none).length)

#guard bindingWidths l3Fixture == some (1, 1)
#guard (slotsOf fixtureParams l3Fixture boundField "Holder").map
  (fun a => (a.position, a.token, a.source.d.name, a.origin, a.value, a.receiver)) ==
  [(0, 1, "B", (0, 1), three, some Kernel.Ty.u8)]
#guard (Kernel.type6Inventory fixtureParams l3Fixture boundField Kernel.bundleModule).isEmpty

-- The same declaration has only one candidate for every choice of
-- toolchain. Its name cannot be inserted into the prelude independently.
example (l3 : Kernel.L3Params) :
    l3.prelExtra = l3Fixture.prelExtra ∧
    Kernel.prelClasses fixtureParams l3 "I" = Kernel.prelClasses fixtureParams l3Fixture "I" :=
  ⟨rfl, rfl⟩
#guard (Kernel.prelClasses fixtureParams l3Fixture "I").isEmpty

-- A local type parameter still competes with the interface. This tests
-- local expansion alone, since the inventory rejects the shadowing.
private def shadowedI := boundFieldWith { generics := [{ name := "I" }] }

#guard bindingWidths l3Fixture shadowedI == some (2, 0)
#guard (slotsOf fixtureParams l3Fixture shadowedI "Holder").isEmpty
#guard (moduleReports fixtureParams l3Fixture shadowedI Kernel.bundleModule).any fun (stage, r) =>
  stage == .inventory && r.rule == "TYPE-6" && r.payload.take 2 == ["condition 5", "I"]

/-! ## Direct, forwarded and repeated bound arguments of one application -/

namespace Complete

open Kernel.L3

private def wide : DeclView :=
  ifaceView "I" [] (cat 2 9) [{ name := "n", kind := "const", ty := tyP "u16" }]

private def large : ConstW := { left := .num 256 }
private def bound := bindingView "B" "I" [[.const large]] [] (cat 10 19)

private def pack : DeclView :=
  { kind := .struct, name := "Pack", site := cat 20 29,
    header := { generics := ["a", "b", "c", "d"].map fun n =>
      { name := n, kind := "const", ty := tyP "u8" } } }

private def introI : Generic :=
  { name := "I", kind := "interface", group := some (here "I"), binders := ["m"] }

private def forwarded : List TyW := [[.const { left := .name "m" }]]
private def items : List TyW := [[.const one], tyN "I" forwarded, tyN "B", tyN "B"]

private def owner : DeclView :=
  { kind := .struct, name := "Owner", site := cat 30 80,
    header := { generics := [introI] },
    fields := [{ name := "x", ty := tyN "Pack" items, site := cat 40 70 }],
    argumentSites := [((0, 3), { argument := cat 50 51 }), ((0, 4), { argument := cat 54 55 }),
                      ((0, 5), { argument := cat 57 58 })] }

private def program : Program :=
  { host := stdHost, stdRoot := Kernel.Modules.Reader.stdDir, graphs := [], main := .bundle [constructedFile],
    records := [(constructedFile, { items := [.decl wide, .decl bound, .decl pack, .decl owner] })] }

private def scope (d : DeclView) :=
  Kernel.NameScope.of fixtureParams l3Fixture program Kernel.bundleModule constructedFile d

private def ref (n : String) : DeclRef := .decl Kernel.bundleModule n

example : ConstApplication (scope owner) 0 0 none (cat 40 70) .typeName (here "Pack") items :=
  ⟨_, [], items.flatten, [], rfl, rfl, rfl, .inr ⟨rfl, rfl, .inl rfl⟩⟩

example : ConstHeadAgrees (scope owner) none (cat 40 70) .typeName (here "Pack") :=
  ⟨.decl (ref "Pack") pack, .nominalType, rfl, rfl⟩

private theorem bindingInput {rest : List TyW}
    (h : ConstSourceInputs (scope owner) none (constDeclarations program) rest) :
    ConstSourceInputs (scope owner) none (constDeclarations program) (tyN "B" :: rest) := by
  exact .binding (r := ref "B") (b := bound) (src := scope bound) (target := here "I")
    (args := [[.const large]])
    rfl rfl rfl ⟨ref "I", wide, .interface, rfl, rfl⟩ (List.mem_iff_getElem?.mpr ⟨1, rfl⟩)
    (.ordinary (by intro q k ts eq; cases eq) .nil) h

private theorem inputs : ConstSourceInputs (scope owner) none (constDeclarations program) items := by
  refine .ordinary (by intro q k ts eq; cases eq) ?_
  refine .forward (q := here "I") (r := ref "I") (iface := wide) (gi := 0)
    (g := introI) (args := forwarded) rfl rfl rfl ?_
    (bindingInput (bindingInput .nil))
  intro n hn _
  have eq : n = "m" := List.mem_singleton.mp hn
  subst n
  exact ⟨(scope owner).locals.headD default, rfl⟩

private theorem bindingExpansion :
    Expands (scope owner) none (cat 40 70) [tyN "B"] [.constant (.lit 256)] :=
  .binding _ _ _ (here "B") (ref "B") bound (scope bound) (here "I") [[.const large]]
    (scope wide) [.constant (.lit 256)] [] rfl rfl rfl ⟨ref "I", wide, rfl, rfl⟩
    (.const _ _ _ large _ rfl) rfl rfl (.nil _ _ _)

private theorem expanded : Expands (scope owner) none (cat 40 70) items
    [.constant (.lit 1), .constant (.param 0), .constant (.lit 256), .constant (.lit 256)] :=
  .append _ _ _ _ _ [.constant (.lit 1)] [.constant (.param 0), .constant (.lit 256), .constant (.lit 256)]
    (.const _ _ _ one _ rfl)
    (.append _ _ _ _ _ [.constant (.param 0)] [.constant (.lit 256), .constant (.lit 256)]
      (.group _ _ _ (here "I") 1 forwarded.flatten forwarded (ref "I") wide 0 introI rfl rfl rfl)
      (.append _ _ _ _ _ [.constant (.lit 256)] [.constant (.lit 256)] bindingExpansion bindingExpansion))

-- Supply the forwarded name after the first literal, deliberately
-- leaving the receiver unknown. Token 3 must occupy expanded position 1.
private def supplied : Kernel.ConstSlot :=
  ⟨0, 0, 1, 3, owner.sitesAt 0 3 (cat 40 70), scope owner, (0, 3), none, { left := .name "m" }, none⟩

example : ∃ c, ([Argument.constant (.lit 1), .constant (.param 0), .constant (.lit 256),
    .constant (.lit 256)])[supplied.position]? = some (.constant c) := by
  have h : SuppliesConst supplied (scope owner) none (cat 40 70) 0 1 items supplied.position supplied.token :=
    .later _ _ _ _ _ _ _ [.constant (.lit 1)] 0 _ (.const _ _ _ one _ rfl)
      (.forward _ _ _ _ _ (here "I") (ref "I") wide 0 introI forwarded 0 _ rfl rfl rfl rfl rfl rfl)
  exact h.position inputs expanded

-- The two uses share the writer and its origin but have different tokens,
-- receiving positions and diagnostic sites. The binding's u16 accepts 256.
#guard (bound.constSlots (scope bound)).map (fun a => (a.receiver, a.faults)) ==
  [(some (Kernel.Ty.int 16 false), [])]
#guard (owner.constSlots (scope owner)).map
    (fun a => (a.position, a.token, a.source.d.name, a.origin, a.receiver)) ==
  [(0, 1, "Owner", (0, 1), some Kernel.Ty.u8), (1, 3, "Owner", (0, 3), some Kernel.Ty.u8),
   (2, 4, "B", (0, 1), some Kernel.Ty.u8), (3, 5, "B", (0, 1), some Kernel.Ty.u8)]
#guard (owner.constSlots (scope owner)).flatMap Kernel.ConstSlot.faults ==
  [(.semantic, Kernel.condRej "CONST-1" 3 (cat 50 51) ["m", "u16", "u8"]),
   (.semantic, Kernel.condRej "CONST-1" 4 (cat 54 55) ["256", "256", "u8"]),
   (.semantic, Kernel.condRej "CONST-1" 4 (cat 57 58) ["256", "256", "u8"])]

end Complete

/-! ## One interface record in two package scopes

The outer package registers child as a module and names the standard
library rooted there. Both read child/module.wfm. Its B names pkg::s::X,
so the second visit to B continues in a different module. -/

namespace SharedRecord

open Kernel.L3

private def outer : ModId := ⟨[], ["child"]⟩
private def inner : ModId := ⟨["child"], []⟩
private def first : ModId := ⟨[], ["s"]⟩
private def lastMod : ModId := ⟨["child"], ["s"]⟩
private def nextX := pkgP ["s", "X"]
private def nextB := stdP ["B"]

private def param (n : String) : Generic := { kind := "const", name := n, ty := tyP "u64" }
private def publicBinding (f : FileId) (name : String) (arg : TyW) : DeclView :=
  { bindingView name "I" [arg] [] ⟨f, 20, 55⟩ with isPublic := true }

private def groupRecord (f : FileId) (name : String) (arg : TyW) (uses : List Modules.Use) : RecordView :=
  { items := [.decl (ifaceView "I" [] ⟨f, 0, 18⟩ [param "k"]),
              .decl (publicBinding f name arg)],
    uses }

private def actuals : List TyW := [tyN "B", [.const { left := .name "n" }]]
private def fieldSite : Site := ⟨outer.interfaceFile, 113, 135⟩
private def owner : DeclView :=
  { kind := .struct, name := "Owner", site := ⟨outer.interfaceFile, 90, 140⟩,
    header := { generics := [param "n"] },
    fields := [{ name := "x", ty := tyN "Pair" actuals, site := fieldSite }] }

private def program : Program :=
  let f := outer.interfaceFile
  let g := first.interfaceFile
  let h := lastMod.interfaceFile
  let shared := groupRecord f "B" [.name nextX 0] [sigUse f nextX 40 49]
  let pair : DeclView :=
    { kind := .struct, name := "Pair", site := ⟨f, 56, 89⟩,
      header := { generics := [param "a", param "b"] } }
  { main := .graph [], stdRoot := ["child"],
    host := { dirs := [[], ["s"], ["child"], ["child", "s"]],
              files := [graphFile, (["child"], "modules.wfg"), f, g, h] },
    graphs := [([], { rows := [row ["s"] [stdP []], row ["child"] [pkgP ["s"]]] }),
               (["child"], { rows := [row ["s"] [], row [] [pkgP ["s"]]] })],
    records := [(f, { shared with items := shared.items ++ [.decl pair, .decl owner] }),
                (g, groupRecord g "X" [.name nextB 0] [sigUse g nextB 40 46]),
                (h, groupRecord h "X" [.const three] [])] }

#guard VerdictInputs.sourceRecords program && program.unitModules.all (SourceRecord.interfaceRecorded program)
#guard VerdictInputs.clean fixtureParams l3Fixture program

private def context (m : ModId) (d : DeclView) :=
  Kernel.NameScope.of fixtureParams l3Fixture program m m.interfaceFile d

-- Insert five links in the shared record. Both modules traverse them,
-- so the path visits fourteen bindings in thirteen written declarations.
private def linked (cycle : Bool) : Program :=
  let f := outer.interfaceFile
  let link := fun name arg => ItemView.decl (publicBinding f name arg)
  let chain := if cycle then [link "B" (tyN "B")] else
    [link "B" (tyN "B1"), link "B1" (tyN "B2"), link "B2" (tyN "B3"),
     link "B3" (tyN "B4"), link "B4" (tyN "B5"), link "B5" [.name nextX 0]]
  let r := program.view f
  { program with records := (f, { r with items := r.items.take 1 ++ chain ++ r.items.drop 2 }) ::
      program.records.drop 1 }

private def linkedSlots (p : Program) :=
  let sc := Kernel.NameScope.of fixtureParams l3Fixture p outer outer.interfaceFile owner
  (owner.constSlots sc).map fun a => (a.position, a.source.m, a.value)

#guard
  let p := linked false
  (p.records.map (·.2.decls.length)).sum == 13 &&
    linkedSlots p == [(0, lastMod, three), (1, outer, { left := .name "n" })]

#guard
  let p := linked true
  linkedSlots p == [(1, outer, { left := .name "n" })] &&
    (bindingCycleReports fixtureParams l3Fixture p outer).any fun bad =>
      bad.2.rule == "FN-3" && bad.2.payload == ["condition 7", "B"]

-- Both positions are closed. Each visit traverses the whole shared
-- chain, and both point back to the literal in the last module.
private def closedPair : Bool :=
  let args := [tyN "B", tyN "B"]
  let d : DeclView :=
    { owner with
      header := {}
      fields := [{ name := "x", ty := tyN "Pair" args, site := fieldSite }] }
  let f := outer.interfaceFile
  let p := linked false
  let record := p.view f
  let updated := { record with items := record.items.dropLast ++ [.decl d] }
  let p := { p with records := (f, updated) :: p.records.drop 1 }
  let sc := Kernel.NameScope.of fixtureParams l3Fixture p outer f d
  (d.constSlots sc).map (fun a => (a.position, a.token, a.source.m, a.origin, a.value)) ==
    [(0, 1, lastMod, (0, 1), three), (1, 2, lastMod, (0, 1), three)] &&
    match FullArguments.read sc none fieldSite args with
    | some [.constant (.lit 3), .constant (.lit 3)] => true
    | _ => false

#guard closedPair

-- Pair<Loop, B> cannot expand, but its second receiver is still u8.
-- The next field ends inside Pair<lost + gone, ...>. It has no slot,
-- yet both operands have independent resolution sites.
private def partialReports (m : ModId) : Bool :=
  let f := outer.interfaceFile
  let atF := fun lo hi => Site.mk f lo hi
  let args := [tyN "Loop", tyN "B"]
  let bad : ConstW := { left := .name "lost", op := some ("+", "", .name "gone") }
  let d : DeclView := { owner with
    site := atF 90 165
    fields := [{ name := "x", ty := tyN "Pair" args, site := fieldSite },
               { name := "y", ty := [.name (here "Pair") 2, .const bad], site := atF 140 162 }]
    argumentSites := [((0, 2), { argument := atF 128 129 }),
                      ((1, 1), { argument := atF 145 156, left := some (atF 145 149),
                                 right := some (atF 152 156) })] }
  let pair : DeclView :=
    { kind := .struct, name := "Pair", site := atF 56 89,
      header := { generics := [param "a", { param "b" with ty := tyP "u8" }] } }
  let loop := { publicBinding f "Loop" (tyN "Loop") with site := atF 166 190 }
  let p := linked false
  let r := p.view f
  -- Split B -> B1 in both modules. The long path now takes 16 visits
  -- in 15 declarations including Loop. The library path takes only 8.
  let items := r.items.take 1 ++ [.decl loop, .decl (publicBinding f "B" (tyN "Extra")),
      .decl (publicBinding f "Extra" (tyN "B1"))] ++ (r.items.drop 2).take 5 ++ [.decl pair, .decl d]
  let h := lastMod.interfaceFile
  let large : ConstW := { left := .num 256 }
  let p := { p with records := [(f, { r with items }), (first.interfaceFile, p.view first.interfaceFile),
                                (h, groupRecord h "X" [.const large] [])] }
  let sc := Kernel.NameScope.of fixtureParams l3Fixture p m f d
  let reports := moduleReports fixtureParams l3Fixture p m
  let missing := fun site name => Kernel.condRej "CONST-1" 1 site
    [name, "const argument", "named const", "const generic"]
  let range := Kernel.condRej "CONST-1" 4 (atF 128 129) ["256", "256", "u8"]
  (p.records.map (·.2.decls.length)).sum == 15 && !SourceRecord.shape d && (FullArguments.read sc none fieldSite args).isNone &&
    reports.contains (.semantic, Kernel.condRej "FN-3" 7 loop.site ["Loop"]) &&
    (reports.filter fun x => x.2.rule == "CONST-1") ==
      [(.resolution, missing (atF 145 149) "lost"), (.resolution, missing (atF 152 156) "gone"),
       (.semantic, range)] &&
    (d.constSlots sc).map (fun a => (a.root, a.position, a.token, a.source.m, a.origin, a.value)) ==
      [(0, 1, 2, lastMod, (0, 1), large)]

#guard partialReports inner
#guard partialReports outer

#guard
  let sc := context outer owner
  (owner.constSlots sc).map (fun a =>
    (a.root, a.head, a.position, a.source.m, (Kernel.elabConst a.source a.point a.sites.argument a.value).toOption)) ==
    [(0, 0, 0, lastMod, some (.lit 3)), (0, 0, 1, outer, some (.param 0))] &&
    match FullArguments.read sc none fieldSite actuals with
    | some [.constant (.lit 3), .constant (.param 0)] => true
    | _ => false

-- Check the two occurrences of B independently of the general proof.
-- Each index selects a key in the whole cover. A key is still in the
-- cover after a removal because its module differs from the removed key's.
private def bDecl := publicBinding outer.interfaceFile "B" [.name nextX 0]
private def xDecl := publicBinding first.interfaceFile "X" [.name nextB 0]
private def leaf := publicBinding lastMod.interfaceFile "X" [.const three]

private theorem kept {ds : List FullArguments.Key} {k k' : FullArguments.Key} (mem : k ∈ ds)
    (other : k.m ≠ k'.m) : k ∈ ds.filter (· ≠ k') :=
  List.mem_filter.mpr ⟨mem, decide_eq_true fun same => other (congrArg FullArguments.Key.m same)⟩

private theorem viaBinding {sc : Kernel.NameScope} {ds : List FullArguments.Key}
    {q : Path} {m : ModId} {b : DeclView} {arg : TyW} {rest : List TyW}
    (chosen : Kernel.groupTarget sc none default q = some (.binding (.decl m b.name) b))
    (read : Kernel.scopeOf sc (.decl m b.name) b = some (context m b))
    (written : b.bindsTo = some (here "I", [arg]))
    (atKey : FullArguments.key (context m b) ∈ ds)
    (agree : ∃ ir iface cls,
      Kernel.groupTarget (context m b) none default (here "I") = some (.iface ir iface) ∧
      Kernel.lookup (context m b) (constNominalUse (here "I") none) = .ok (.target (.decl ir iface) cls))
    (deeper : ConstSourceInputs (context m b) none (ds.filter (· ≠ FullArguments.key (context m b))) [arg])
    (tail : ConstSourceInputs sc none ds rest) :
    ConstSourceInputs sc none ds ([.name q 0] :: rest) :=
  .binding chosen read written agree atKey deeper tail

example : ConstSourceInputs (context outer owner) none (constDeclarations program) actuals := by
  refine viaBinding (q := here "B") (m := outer) (b := bDecl) (arg := [.name nextX 0])
    rfl rfl rfl (List.mem_iff_getElem?.mpr ⟨5, rfl⟩) ⟨.decl outer "I", _, .interface, rfl, rfl⟩ ?_
    (.ordinary (by intro q k ts eq; cases eq) .nil)
  refine viaBinding (m := first) (b := xDecl) (arg := [.name nextB 0])
    rfl rfl rfl (kept (List.mem_iff_getElem?.mpr ⟨15, rfl⟩) (by decide))
    ⟨.decl first "I", _, .interface, rfl, rfl⟩ ?_ .nil
  refine viaBinding (m := inner) (b := bDecl) (arg := [.name nextX 0])
    rfl rfl rfl (kept (kept (List.mem_iff_getElem?.mpr ⟨9, rfl⟩) (by decide)) (by decide))
    ⟨.decl inner "I", _, .interface, rfl, rfl⟩ ?_ .nil
  exact viaBinding (m := lastMod) (b := leaf) (arg := [.const three])
    rfl rfl rfl
    (kept (kept (kept (List.mem_iff_getElem?.mpr ⟨23, rfl⟩) (by decide)) (by decide)) (by decide))
    ⟨.decl lastMod "I", _, .interface, rfl, rfl⟩
    (.ordinary (by intro q k ts eq; cases eq) .nil) .nil

end SharedRecord

/-! ## Symbolic arguments at call heads -/

namespace CallHeads

private def pair : DeclView :=
  { kind := .struct, name := "Pair", site := cat 1 20,
    header := { generics := [{ name := "T" }, { kind := "const", name := "k", ty := tyP "u64" }] } }

private def symbolic : TyW := [.const { left := .name "n" }]

private def makePair (reversed : Bool) : CallW :=
  { callee := here "Pair", site := cat 50 62,
    bare := if reversed then [symbolic, tyP "u8"] else [tyP "u8", symbolic] }

private def convert (extra : Bool) : CallW :=
  callW (here "cvt") (cat 50 75) [("", lit "1" "u8" (cat 70 74))]
    ([tyP "u8", tyP "u64"] ++ if extra then [symbolic] else [])

private def program (c : CallW) (extra : List Generic := []) (decls : List DeclView := [])
    (params : List Param := []) (head : Option Site := none) (arg : Option Site := none)
    (argOffset := 1) (pairDecl := pair) : Program :=
  let fn := fnView "f"
    { generics := [{ kind := "const", name := "n", ty := tyP "u64" }] ++ extra, params,
      results := [{ name := "r", ty := tyP "unit" }], row := [.lit "pure"] }
    [stmt (.letE "x" (.call c)) (cat 42 76),
     stmt (.ret [.atom (lit "unit" "" (cat 85 89))]) (cat 78 90)] (cat 23 41)
  let root := fn.constHeader.length
  let sites : List ((Nat × Nat) × ArgumentSites) :=
    (head.toList.map fun site => ((root, 0), { argument := site })) ++
    (arg.toList.map fun site => ((root, argOffset), { argument := site }))
  { host := stdHost, stdRoot := Kernel.Modules.Reader.stdDir, graphs := [], main := .bundle [constructedFile],
    records := [(constructedFile, { items := (pairDecl :: decls).map ItemView.decl ++
      [.decl { fn with argumentSites := sites }] })] }

private def source (p : Program) : Bool :=
  VerdictInputs.sourceRecords p

private def reportsAt (p : Program) (r : Rejection) : Bool :=
  (VerdictInputs.reports fixtureParams l3Fixture p).any fun rs => rs.contains (.semantic, r)

private def selected (p : Program) : Option Rejection :=
  let q := p.typed fixtureParams l3Fixture
  match boundUnit q with
  | .ok u => unitVerdicts fixtureParams (selectFor p) (Kernel.chapter6Judgments fixtureParams l3Fixture) q u.modules []
  | _ => none

private def constructionReport (site : Site) (r : Rejection) : Bool :=
  r.rule == "TYPE-5" && r.site == site && r.payload.head? == some "condition 6"

private def rejectedConstruction (p : Program) (site : Site) : Bool :=
  match selected p with
  | some r => constructionReport site r && reportsAt p r
  | none => false

-- Check the order in both readers independently of diagnostic rendering.
private def expandedKinds (sc : Kernel.NameScope) (pt : Kernel.Point) (c : CallW)
    (id : Kernel.DeclId) (expected actual : List Kernel.L3.Kind) : Bool :=
  let cx := Kernel.TCtx.of sc (Kernel.Inventory.ofProgram sc.pr sc.l3 sc.p)
  match (Id.run ((Kernel.resolveCallee cx pt c).run {})).1,
      Kernel.expandArgs sc pt c.site c.bare, Kernel.L3.FullArguments.read sc pt c.site c.bare with
  | some (.construct owner _), (some xs, []), some ys =>
    owner == id && Kernel.L3.nominalHeader sc id == some expected &&
      xs.map Kernel.XArg.kindOf == actual && ys.map Kernel.L3.Argument.kind == actual
  | _, _, _ => false

private def hasKinds (p : Program) (s : Site) (id : Kernel.DeclId)
    (expected actual : List Kernel.L3.Kind) : Bool :=
  p.unitModules.any fun m => (Kernel.moduleDecls p m).any fun (f, d) =>
    let sc := Kernel.NameScope.of fixtureParams l3Fixture p m f d
    let matchesCall := fun (pt : Kernel.Point) (c : CallW) =>
      c.site == s && expandedKinds sc pt c id expected actual
    (d.writtenCalls.any fun (i, c) => matchesCall (some i) c) ||
      d.initializerCalls.any (matchesCall none)

private def mismatch (p : Program) (s : Site) (id : Kernel.DeclId)
    (expected actual : List Kernel.L3.Kind) : Bool :=
  hasKinds p s id expected actual && (VerdictInputs.reports fixtureParams l3Fixture p).any fun rs =>
    rs.any fun (stage, r) => stage == .semantic && constructionReport s r

private def positions (p : Program) :=
  (slotsOf fixtureParams l3Fixture p "f").map fun a =>
    (a.position, a.receiver, (Kernel.elabConst a.source a.point a.sites.argument a.value).toOption)

-- leaf::<u8, n> receives n at position 1 whether called directly or
-- passed to take. The outer function adds one token before leaf.
private def leafUse (nested : Bool) : Bool :=
  let leaf := unitFnAt "leaf" 10 pair.header.generics
  let takeFn := unitFnAt "take" 15 [{ kind := "fn", name := "work", fnSig := some unitSigW }]
  let args := [tyP "u8", symbolic]
  let c := if nested then callW (here "take") (cat 50 75) [] [.fnArg (here "leaf") 2 :: args.flatten]
           else callW (here "leaf") (cat 50 75) [] args
  let p := program c [] [leaf, takeFn]
  source p && VerdictInputs.clean fixtureParams l3Fixture p &&
    (slotsOf fixtureParams l3Fixture p "f").map (·.head) == [if nested then 1 else 0] &&
    positions p == [(1, some Kernel.Ty.u64, some (.param 0))]

#guard leafUse false
#guard leafUse true

-- PRE-1 declares slots_new<T, const n: u64>. Every callable of the fixed
-- prelude has its signature, so the call finds the receiver of its const
-- argument, symbolic or closed.
namespace PreludeReceiver

example (pr : Params) (l3 : Kernel.L3Params) {n : String}
    (h : (n, Kernel.Modules.Domain.callable) ∈ pr.prel) : ∃ sig, l3.prelSig n = some sig :=
  Kernel.L3.ConstReceivers.prelude_sig (pr := pr) h

private def site := cat 50 75

private def received (arg : TyW) (value : Kernel.CArg) : Bool :=
  let args := [tyP "u8", arg]
  let p := program (callW (here "slots_new") site [] args)
  source p && VerdictInputs.clean fixtureParams l3Fixture p &&
  (Kernel.moduleDecls p Kernel.bundleModule).any fun (f, d) =>
    let sc := Kernel.NameScope.of fixtureParams l3Fixture p Kernel.bundleModule f d
    d.name == "f" &&
      (match Kernel.L3.FullArguments.read sc (some 0) site args with
       | some [_, .constant c] => c == value
       | _ => false) &&
      (d.constSlots sc).map (fun a => (a.root, a.head, a.position, a.receiver,
        (Kernel.elabConst a.source a.point a.sites.argument a.value).toOption)) ==
        [(d.constHeader.length, 0, 1, some Kernel.Ty.u64, some value)]

#guard received symbolic (.param 0)
#guard received [.const three] (.lit 3)

end PreludeReceiver

-- G<U, m>::pick uses the second const binder of f. The interface
-- receives m as u8. An added n belongs to the separate call list.
private def constQualifier (args : List TyW) : Program :=
  let g := ifaceView "G" [{ name := "pick", sig := unitSigW, site := cat 16 21 }] (cat 12 15)
    [{ name := "T" }, { kind := "const", name := "k", ty := tyP "u8" }]
  let c := callW (here "G") (cat 50 75) [] args (some "pick")
  program { c with bare := [tyN "U", [.const { left := .name "m" }]] }
    [{ kind := "interface", name := "G", group := some (here "G"), binders := ["U", "m"] }] [g]

#guard source (constQualifier []) && VerdictInputs.clean fixtureParams l3Fixture (constQualifier [])
#guard positions (constQualifier []) == [(1, some Kernel.Ty.u8, some (.param 1))]
#guard positions (constQualifier [symbolic]) ==
  [(0, none, some (.param 0)), (1, some Kernel.Ty.u8, some (.param 1))]
#guard reportsAt (constQualifier [symbolic]) (Kernel.condRej "FN-5" 3 (cat 50 75) ["G<U, m>::pick", "n"])

-- The constructor has one type parameter followed by a const [FN-2, CONST-1].
#guard source (program (makePair false))
#guard VerdictInputs.clean fixtureParams l3Fixture (program (makePair false))
#guard positions (program (makePair false)) == [(1, some Kernel.Ty.u64, some (.param 0))]
#guard source (program (makePair true))
#guard positions (program (makePair true)) == [(0, none, some (.param 0))]
#guard !VerdictInputs.clean fixtureParams l3Fixture (program (makePair true))
#guard mismatch (program (makePair true)) (cat 50 62) (.program Kernel.bundleModule "Pair")
  [.ty, .const] [.const, .ty]
#guard rejectedConstruction (program (makePair true)) (cat 50 62)

-- OP-7 admits the source and destination types and no third argument.
#guard source (program (convert false))
#guard VerdictInputs.clean fixtureParams l3Fixture (program (convert false))
#guard Kernel.opRowType (Kernel.Inventory.ofProgram fixtureParams l3Fixture (program (convert true)))
  [] "cvt" [Kernel.Ty.u8, Kernel.Ty.u64] [Kernel.Ty.u8] == some Kernel.Ty.u64
#guard source (program (convert true))
#guard positions (program (convert true)) == [(2, none, some (.param 0))]
#guard Kernel.Modules.resolvePath fixtureParams (program (convert true)) Kernel.bundleModule
  constructedFile .callable (here "cvt") |>.isNone
#guard !VerdictInputs.clean fixtureParams l3Fixture (program (convert true))

private def refusesConversion (p : Program) (s : Site) : Bool :=
  reportsAt p (Kernel.plainRej "OP-7" s ["node", reprStr (Kernel.Payload.resolution "cvt" .writtenArg)])

#guard refusesConversion (program (convert true)) (cat 50 75)
#guard refusesConversion opWithConst (cat 30 50)
#guard refusesConversion (program { (convert false) with targs := [tyP "u8"] }) (cat 50 75)
#guard refusesConversion (program { (convert false) with targs := [tyP "u8", tyP "u64", tyP "u8"] }) (cat 50 75)
#guard refusesConversion (program { (convert false) with targs := [tyP "u8", [.fnArg (here "pick") 0]] }
  [] [unitFnAt "pick" 16]) (cat 50 75)

-- Empty expansion leaves the type pair intact. A failed child has a
-- resolution report, even when the remaining types would fit the row.
private def convertThrough (name : String) : Program :=
  program { (convert false) with targs := [tyP "u8", tyN name, tyP "u64"] } []
    [ifaceView "Empty" [] (cat 10 13), bindingView "B" "Empty" [] [] (cat 14 19)]

#guard VerdictInputs.clean fixtureParams l3Fixture (convertThrough "B")
#guard (VerdictInputs.atUse fixtureParams l3Fixture (convertThrough "Missing") (cat 50 75)).contains "TYPE-5"

private def noCallResult (p : Program) (l3 := l3Fixture) : Bool :=
  (Kernel.moduleDecls p Kernel.bundleModule).any fun (f, d) =>
    let sc := Kernel.NameScope.of fixtureParams l3 p Kernel.bundleModule f d
    let cx := Kernel.TCtx.of sc (Kernel.Inventory.ofProgram sc.pr sc.l3 p)
    d.name == "f" && d.writtenCalls.any fun (i, c) =>
      (Id.run ((Kernel.callTy cx (some i) c).run {})).1.1.isNone

#guard noCallResult (convertThrough "Missing")

-- DIAG-4 must pick the name itself. A second lookup at the enclosing
-- call would start earlier and win even with the precise report present.
private def onlyLookup (p : Program) (condition name : String) (site : Site) : Bool :=
  source p && (selected p).any fun r =>
    r.rule == "TYPE-5" && r.site == site && r.payload.take 2 == [condition, name] &&
      (VerdictInputs.reports fixtureParams l3Fixture p).any fun rs =>
        rs.filter (fun x => x.1 == .resolution) == [(.resolution, r)]

private def missingType : Program :=
  program { (convert false) with targs := [tyP "u8", tyN "Missing"] }
    (arg := some (cat 60 67)) (argOffset := 2)

#guard onlyLookup missingType "condition 1" "Missing" (cat 60 67)
#guard noCallResult missingType { l3Fixture with opResult := fun _ _ _ => some .u8 }

-- The same holds for a source function's and a prelude signature's
-- written list. The valid forms have no resolution report, so each
-- report comes from the missing name.
private def noLookup (p : Program) : Bool :=
  (VerdictInputs.reports fixtureParams l3Fixture p).any fun rs => rs.all (·.1 != .resolution)

private def sourceCall (arg : TyW) : Program :=
  program (callW (here "leaf") (cat 50 75) [] [arg]) [] [unitFnAt "leaf" 10 [{ name := "T" }]]
    (arg := some (cat 56 63))

private def preludeCall (arg : TyW) : Program :=
  program (callW (here "box_new") (cat 50 75) [("value", lit "1" "u8" (cat 70 74))] [arg])
    (arg := some (cat 58 65))

/-- `fn f(x: Wrap<u8>) -> r: unit pure { let Wrap(..) = x; return unit; }`, with `args`
written after `Wrap`. -/
private def destructured (args : List TyW) : Program :=
  let wrap : DeclView :=
    { kind := .struct, name := "Wrap", site := cat 1 20,
      header := { generics := [{ name := "T" }] } }
  let fn := fnView "f"
    { params := [{ name := "x", ty := tyN "Wrap" [tyP "u8"] }],
      results := [{ name := "r", ty := tyP "unit" }], row := [.lit "pure"] }
    [stmt (.letDestr (here "Wrap") args [] true (place "x" (cat 70 71)) false) (cat 42 76),
     stmt (.ret [.atom (lit "unit" "" (cat 85 89))]) (cat 78 90)] (cat 23 41)
  let sites : List ((Nat × Nat) × ArgumentSites) := [((fn.constHeader.length, 1), { argument := cat 51 58 })]
  { host := stdHost, stdRoot := Kernel.Modules.Reader.stdDir, graphs := [], main := .bundle [constructedFile],
    records := [(constructedFile, { items := [.decl wrap, .decl { fn with argumentSites := sites }] })] }

#guard noLookup (sourceCall (tyP "u8")) && noLookup (preludeCall (tyP "u8"))
#guard onlyLookup (sourceCall (tyN "Missing")) "condition 1" "Missing" (cat 56 63)
#guard onlyLookup (preludeCall (tyN "Missing")) "condition 1" "Missing" (cat 58 65)

-- A struct destructuring writes no generic list [OWN-13]. The source
-- record's shape refuses one, so no accepted record reaches its lookup.
#guard source (destructured []) && !source (destructured [tyP "u8"]) &&
  !source (destructured [tyN "Missing"])

-- A call that yields no signature still resolves each operand's place
-- base [TYPE-5 condition 2]: after a failed expansion, a kind mismatch
-- [FN-2], a callee lookup that fails or a prelude function without one.
private def lookups (p : Program) : Option (List (List String × Site)) :=
  (VerdictInputs.reports fixtureParams l3Fixture p).map fun rs =>
    (rs.filter (·.1 == .resolution)).map fun (_, r) => (r.payload.take 2, r.site)

private def lookupsExactly (p : Program) (expected : List (List String × Site)) : Bool :=
  source p && (lookups p).any fun got => got.length == expected.length && expected.all got.contains

private def lost : List (String × AtomW) := [("x", rd "lost" (cat 66 70))]
private def lostAt : List String × Site := (["condition 2", "lost"], cat 66 70)

private def operandCall (callee : String) (targs : List TyW) (arg : Option Site := none) : Program :=
  program (callW (here callee) (cat 50 75) lost targs) [] [unitFnAt "leaf" 10 [{ name := "T" }]] (arg := arg)

#guard lookupsExactly (operandCall "leaf" [tyN "Missing"] (some (cat 56 63)))
  [(["condition 1", "Missing"], cat 56 63), lostAt]
#guard lookupsExactly (operandCall "leaf" [symbolic]) [lostAt]
#guard (lookups (operandCall "absent" [])).any (·.contains lostAt)
#guard (lookups (operandCall "place_back" [])).any (·.contains lostAt)
#guard lookupsExactly
  (program (callW (here "box_new") (cat 50 75) [("value", rd "lost" (cat 66 70))] [tyN "Missing"])
    (arg := some (cat 58 65)))
  [(["condition 1", "Missing"], cat 58 65), lostAt]

-- FN-3 supplies both written types of cvt from one binding. The
-- supplier returns a result only for the complete OP-7 row in order.
private def conversionRow (grouped : Bool) : Bool :=
  let args := [tyP "u8", tyP "u64"]
  let group := ifaceView "Types" [] (cat 3 8) [{ name := "S" }, { name := "D" }]
  let b := bindingView "B" "Types" args [] (cat 10 18)
  let p := program { (convert false) with targs := if grouped then [tyN "B"] else args } [] [group, b]
  let l3 := { l3Fixture with opResult := fun op ts operands =>
    if op == "cvt" && ts == [.u8, .u64] && operands == [.u8] then some .u64 else none }
  source p && VerdictInputs.clean fixtureParams l3 p &&
    (Kernel.moduleDecls p Kernel.bundleModule).any fun (f, d) =>
      let sc := Kernel.NameScope.of fixtureParams l3 p Kernel.bundleModule f d
      let cx := Kernel.TCtx.of sc (Kernel.Inventory.ofProgram sc.pr sc.l3 p)
      d.name == "f" && d.writtenCalls.any fun (i, c) =>
        match (Id.run ((Kernel.callTy cx (some i) c).run {})).1.1 with
        | some [.owned t] => t == Kernel.Ty.u64
        | _ => false

#guard conversionRow false
#guard conversionRow true

-- The supplier premise reads the list callTy passes. A supplier wrong
-- only at the binding's complete list fails it. One wrong only at a list
-- that no call passes, as the failed expansion's surviving `u8`, does not.
private def suppliedAt (wrong : List Kernel.Ty) (p : Program) : Kernel.L3Params :=
  let inv := Kernel.Inventory.ofProgram fixtureParams l3Fixture p
  { l3Fixture with opResult := fun op ts operands =>
      if op == "cvt" && ts == wrong then some .u8 else Kernel.opRowType inv [] op ts operands }

private def groupedConversion : Program :=
  program { (convert false) with targs := [tyN "B"] } []
    [ifaceView "Types" [] (cat 3 8) [{ name := "S" }, { name := "D" }],
     bindingView "B" "Types" [tyP "u8", tyP "u64"] [] (cat 10 18)]

#guard Kernel.L3.externalResults fixtureParams (suppliedAt [.int 16 false] groupedConversion) groupedConversion
#guard !Kernel.L3.externalResults fixtureParams (suppliedAt [.u8, .u64] groupedConversion) groupedConversion
#guard Kernel.L3.externalResults fixtureParams (suppliedAt [.u8] missingType) missingType

-- A bad application has no result, but it still has operands. Their
-- place lookups precede the semantic rejection of the application.
private def missingValue : Program :=
  program { (makePair true) with site := cat 50 75, args := [("value", rd "missing" (cat 66 73))] }
    (pairDecl := { pair with fields := [{ name := "value", ty := tyN "T", site := cat 10 18 }] })

private def missingBorrow : Program :=
  program (callW (here "swap") (cat 50 75)
    [("first", .borrow (place "missing" (cat 60 67))), ("second", .borrow (place "b" (cat 71 73)))]
    [tyP "u8"]) (params := [{ name := "b", ty := tyP "u8" }])

#guard noCallResult missingValue && mismatch missingValue (cat 50 75)
  (.program Kernel.bundleModule "Pair") [.ty, .const] [.const, .ty]
#guard onlyLookup missingValue "condition 2" "missing" (cat 66 73)
#guard noCallResult missingBorrow && reportsAt missingBorrow {
  rule := "OP-10", site := cat 50 75, payload := ["swap", "u8", "no written arguments"],
  repair := some "remove the written generic arguments" }
#guard onlyLookup missingBorrow "condition 2" "missing" (cat 60 67)

-- These calls add arguments after the selected callee. The interface
-- qualifier that selects an introduction is a separate application.
private def formalCall (args : List TyW) : Program :=
  program (callW (here "pick") (cat 50 62) [] args)
    [{ kind := "fn", name := "pick", fnSig := some unitSigW }]

private def memberCall (args : List TyW) : Program :=
  program (callW (here "G") (cat 50 65) [] args (some "pick"))
    [{ kind := "interface", name := "G", group := some (here "G") }]
    [ifaceView "G" [{ name := "pick", sig := unitSigW, site := cat 16 21 }] (cat 12 15)]

private def exchangeCall (args : List TyW) : Program :=
  program (callW (here "swap") (cat 50 75)
    [("first", .borrow (place "a" (cat 64 66))), ("second", .borrow (place "b" (cat 71 73)))] args)
    [] [] [{ name := "a", ty := tyP "u8" }, { name := "b", ty := tyP "u8" }]

private def isolatesArgument (build : List TyW → Program) : Bool :=
  source (build []) && VerdictInputs.clean fixtureParams l3Fixture (build []) &&
  source (build [symbolic]) &&
  positions (build [symbolic]) == [(0, none, some (.param 0))]

#guard isolatesArgument formalCall
#guard !VerdictInputs.clean fixtureParams l3Fixture (formalCall [symbolic])
#guard isolatesArgument memberCall
#guard !VerdictInputs.clean fixtureParams l3Fixture (memberCall [symbolic])
#guard isolatesArgument exchangeCall
#guard !VerdictInputs.clean fixtureParams l3Fixture (exchangeCall [symbolic])
#guard reportsAt (formalCall [symbolic]) (Kernel.condRej "FN-5" 3 (cat 50 62) ["pick", "n"])
#guard reportsAt (memberCall [symbolic]) (Kernel.condRej "FN-5" 3 (cat 50 65) ["G::pick", "n"])

-- The enclosing result and the formal's result precede the call root.
-- The head occupies offset zero. Its argument has a separate location.
private def markedHead (p : Program) (index : Nat) (site : Site) : Bool :=
  (Kernel.moduleDecls p Kernel.bundleModule).any fun (_, d) =>
    d.name == "f" && d.constHeader.length == index &&
      match d.writtenCalls, d.constRoots[index]? with
      | [(0, c)], some (some 0, .fnArg q k :: rest, parent) =>
        q == c.callee && k == c.targs.length && rest == c.targs.flatten && parent == c.site &&
          (d.sitesAt index 0 parent).argument == site
      | _, _ => false

private def markedFormal : Program :=
  program (callW (here "pick") (cat 50 78) [] [tyN "Option" [tyP "u8"], [.const { left := .name "missing" }]])
    [{ kind := "fn", name := "pick", fnSig := some unitSigW }] (head := some (cat 50 54))

#guard markedHead markedFormal 2 (cat 50 54)
#guard reportsAt markedFormal (Kernel.condRej "FN-5" 3 (cat 50 54) ["pick", "Option<u8>", "missing"])
#guard (VerdictInputs.atUse fixtureParams l3Fixture markedFormal (cat 50 78)).contains "CONST-1"

private def qualifiedMember (args : List TyW) : Program :=
  let c := callW (here "G") (cat 50 68) [] args (some "pick")
  program { c with bare := [tyN "U"] }
    [{ kind := "interface", name := "G", group := some (here "G"), binders := ["U"] }]
    [ifaceView "G" [{ name := "pick", sig := unitSigW, site := cat 16 21 }] (cat 12 15) [{ name := "T" }]]

#guard VerdictInputs.clean fixtureParams l3Fixture (qualifiedMember [])
#guard reportsAt (qualifiedMember [symbolic]) (Kernel.condRej "FN-5" 3 (cat 50 68) ["G<U>::pick", "n"])

-- Distinct sites let us check both the staged report and DIAG-4's
-- selection without changing the fixture's ordering function.
private def soleRejection (p : Program) (r : Rejection) : Bool :=
  source p && VerdictInputs.reports fixtureParams l3Fixture p == some [(.semantic, r)] &&
    selected p == some r

private def markedPick (args : List TyW) (useHead := true) : Program :=
  let c := callW (here "pick") (cat 50 62) [] args
  program { c with calleeSite := if useHead then none else some (cat 50 54) }
    [{ kind := "fn", name := "pick", fnSig := some unitSigW }]
    (head := if useHead && !args.isEmpty then some (cat 50 54) else none)
    (arg := if args.isEmpty then none else some (cat 57 58))

#guard VerdictInputs.clean fixtureParams l3Fixture (markedPick [])
#guard markedHead (markedPick [symbolic]) 2 (cat 50 54)
#guard soleRejection (markedPick [symbolic]) (Kernel.condRej "FN-5" 3 (cat 50 54) ["pick", "n"])
#guard soleRejection (markedPick [symbolic] false) (Kernel.condRej "FN-5" 3 (cat 50 54) ["pick", "n"])

private def emptyGroup : List DeclView :=
  [ifaceView "I" [] (cat 3 8), bindingView "B" "I" [] [] (cat 10 15)]

private def memberTest (name : String) (twice : Bool) (bare args : List TyW) : Program :=
  let introG (b : String) : Generic :=
    { kind := "interface", name := "G", group := some (here "G"), binders := [b] }
  let g := ifaceView "G" [{ name := "pick", sig := unitSigW, site := cat 16 21 }]
    (cat 12 15) [{ name := "T" }]
  let head := cat 50 (if bare.isEmpty && name == "pick" then 57 else 60)
  let c := callW (here "G") (cat 50 75) [] args (some name)
  program { c with bare, calleeSite := if args.isEmpty then some head else none }
    ([introG "U"] ++ if twice then [introG "V"] else []) (g :: emptyGroup)
    (head := if args.isEmpty then none else some head)
    (arg := if args.isEmpty then none else some (cat 63 70))

private def missingMember := memberTest "missing" false []
private def ambiguous := memberTest "pick" true []
private def qualified := memberTest "pick" true [tyN "U"]
private def missingReport := Kernel.condRej "FN-5" 1 (cat 50 60) ["G", "missing"]
private def ambiguousReport := Kernel.condRej "FN-5" 2 (cat 50 57) ["G", "2 applications in scope"]

private def noFurtherArguments (p : Program) : Bool :=
  (VerdictInputs.reports fixtureParams l3Fixture p).any fun rs =>
    !(rs.any fun (_, r) => r.rule == "FN-5" && r.payload.head? == some "condition 3")

#guard soleRejection (missingMember []) missingReport
#guard markedHead (missingMember [tyP "u8"]) 1 (cat 50 60)
#guard soleRejection (missingMember [tyP "u8"]) missingReport
#guard noFurtherArguments (missingMember [tyP "u8"])
#guard soleRejection (ambiguous []) ambiguousReport
#guard markedHead (ambiguous [tyP "u8"]) 1 (cat 50 57)
#guard soleRejection (ambiguous [tyP "u8"]) ambiguousReport
#guard noFurtherArguments (ambiguous [tyP "u8"])
#guard VerdictInputs.clean fixtureParams l3Fixture (qualified [])
#guard markedHead (qualified [tyP "u8"]) 1 (cat 50 60)
#guard soleRejection (qualified [tyP "u8"]) (Kernel.condRej "FN-5" 3 (cat 50 60) ["G<U>::pick", "u8"])
#guard soleRejection (qualified [tyN "B"]) (Kernel.condRej "FN-5" 3 (cat 50 60) ["G<U>::pick", "B"])

-- The qualifier selects no introduction. FN-3 still owns that failure.
#guard
  let p := memberTest "pick" true [tyP "u8"] [tyP "u8"]
  reportsAt p (Kernel.condRej "FN-3" 3 (cat 50 75)
    ["G", "the written application names no introduction in scope"]) && noFurtherArguments p

private def independentName (build : List TyW → Program) (failure : Rejection) : Bool :=
  let p := build [tyN "Missing"]
  let s := cat 63 70
  source p && (VerdictInputs.atUse fixtureParams l3Fixture p s).contains "TYPE-5" &&
    (selected p).any (fun r => r.rule == "TYPE-5" && r.site == s) &&
    reportsAt p failure && noFurtherArguments p

#guard independentName missingMember missingReport
#guard independentName ambiguous ambiguousReport

-- The exchange's operands supply its argument, so a written list is
-- OP-10's at the call. A raw function argument uses the explicit header
-- of the one PRE-1 record (TypeInterface.lean).
private def exchangeReports (l3 : Kernel.L3Params) : Bool :=
  (VerdictInputs.reports fixtureParams l3 (exchangeCall [symbolic])).any fun rs =>
    rs.any fun (stage, r) => stage == .semantic && r.rule == "OP-10" && r.site == cat 50 75 &&
      r.payload == ["swap", "n", "no written arguments"] && r.repair.isSome

#guard exchangeReports l3Fixture
#guard (Kernel.Prelude.function? "swap").any fun f => f.header.generics.map (·.name) == ["T"]

-- One written group fills two positions. The introduced const follows
-- n in the caller, while the binding supplies a literal at its own site.
private def groupedPair (forward : Bool) : Program :=
  let iface := ifaceView "G" [] (cat 10 13) pair.header.generics
  let introG : Generic :=
    { kind := "interface", name := "G", group := some (here "G"), binders := ["U", "m"] }
  let bound := bindingView "B" "G" [tyP "u8", [.const { left := .num 1 }]] [] (cat 14 19)
  let item := if forward then tyN "G" [tyN "U", [.const { left := .name "m" }]] else tyN "B"
  program { (makePair false) with bare := [item] } [introG] [iface, bound]

#guard source (groupedPair true)
#guard VerdictInputs.clean fixtureParams l3Fixture (groupedPair true)
#guard positions (groupedPair true) == [(1, some Kernel.Ty.u64, some (.param 1))]
#guard source (groupedPair false)
#guard VerdictInputs.clean fixtureParams l3Fixture (groupedPair false)
#guard positions (groupedPair false) == [(1, some Kernel.Ty.u64, some (.lit 1))]

-- A function precedes a forwarded introduction and a binding. Each
-- group contributes a type, a constant, then its member function.
private def mixedGroups : Program :=
  let iface := ifaceView "G" [{ name := "pick", sig := unitSigW, site := cat 4 6 }]
    (cat 1 8) pair.header.generics
  let introG : Generic :=
    { kind := "interface", name := "G", group := some (here "G"), binders := ["U", "m"] }
  let bound := bindingView "B" "G" [tyP "u8", [.const one]]
    [{ member := "pick", fn := here "leaf", site := cat 12 14 }] (cat 9 15)
  let fn (n : String) : Generic := { kind := "fn", name := n, fnSig := some unitSigW }
  let num (n : String) : Generic := { kind := "const", name := n, ty := tyP "u64" }
  let header : Sig := { generics := [fn "a", { name := "X" }, num "b", fn "c",
    { name := "Y" }, num "d", fn "e", num "k"] }
  let actuals : List TyW := [[.fnArg (here "leaf") 0],
    tyN "G" [tyN "U", [.const { left := .name "m" }]], tyN "B", symbolic]
  program { (makePair false) with bare := actuals } [introG] [iface, bound, unitFnAt "leaf" 16]
    (pairDecl := { pair with header })

#guard source mixedGroups
#guard
  let kinds := [Kernel.L3.Kind.fn, .ty, .const, .fn, .ty, .const, .fn, .const]
  hasKinds mixedGroups (cat 50 62) (.program Kernel.bundleModule "Pair") kinds kinds
#guard positions mixedGroups ==
  [(2, some Kernel.Ty.u64, some (.param 1)), (5, some Kernel.Ty.u64, some (.lit 1)),
   (7, some Kernel.Ty.u64, some (.param 0))]

-- A binding may hide the order even when the written list and both
-- nominal projections are identical. Reverse its interface along with
-- its arguments so the binding remains valid in both programs.
private def pairGroup (rev : Bool) : List DeclView :=
  let ps := pair.header.generics
  let args := [tyP "u8", [.const one]]
  [ifaceView "I" [] (cat 3 8) (if rev then ps.reverse else ps),
   bindingView "B" "I" (if rev then args.reverse else args) [] (cat 10 20)]

private def pairUse (rev : Bool) : Program :=
  program { (makePair false) with bare := [tyN "B"] } [] (pairGroup rev)

private def declarationsPass (decls : List DeclView) : Bool :=
  let p := bundleProgram constructedFile { items := decls.map ItemView.decl }
  source p && VerdictInputs.clean fixtureParams l3Fixture p

private def pairOrder (rev : Bool) : Bool :=
  let p := pairUse rev
  source p && (Kernel.moduleDecls p Kernel.bundleModule).any fun (f, d) =>
    let sc := Kernel.NameScope.of fixtureParams l3Fixture p Kernel.bundleModule f d
    d.name == "f" && d.writtenCalls.any fun (i, c) =>
      c.callee == here "Pair" && c.bare == [tyN "B"] &&
        expandedKinds sc (some i) c (.program Kernel.bundleModule "Pair")
          [.ty, .const] (if rev then [.const, .ty] else [.ty, .const])

#guard declarationsPass (pairGroup false) && declarationsPass (pairGroup true)
#guard pairOrder false && pairOrder true
#guard VerdictInputs.clean fixtureParams l3Fixture (pairUse false)
#guard !VerdictInputs.clean fixtureParams l3Fixture (pairUse true)
#guard rejectedConstruction (pairUse true) (cat 50 62)

-- Projecting to types and consts would drop this extra function and
-- still leave one of each. The actual const occupies position two.
private def insertedFunction : Program :=
  program { (makePair false) with bare := [[.fnArg (here "pick") 0], tyP "u8", symbolic] }
    [] [unitFnAt "pick" 16]

#guard source insertedFunction
#guard positions insertedFunction == [(2, none, some (.param 0))]
#guard !VerdictInputs.clean fixtureParams l3Fixture insertedFunction
#guard mismatch insertedFunction (cat 50 62) (.program Kernel.bundleModule "Pair")
  [.ty, .const] [.fn, .ty, .const]
#guard rejectedConstruction insertedFunction (cat 50 62)

-- The declared function takes a position beside the other arguments.
private def withFunction (supply : Bool) : Program :=
  let tagged : DeclView :=
    { kind := .struct, name := "Tagged", site := cat 12 15,
      header := { generics := [{ kind := "fn", name := "run", fnSig := some unitSigW }] } }
  program { callee := here "Tagged", site := cat 50 62,
            bare := if supply then [[.fnArg (here "pick") 0]] else [] }
    [] [tagged, unitFnAt "pick" 16]

#guard VerdictInputs.clean fixtureParams l3Fixture (withFunction true)
#guard mismatch (withFunction false) (cat 50 62) (.program Kernel.bundleModule "Tagged") [.fn] []

-- TYPE-6 spells the prelude variant alone. In both an expression and
-- a const initializer the one type argument belongs to Option.
private def noneCall (args : List TyW) : CallW :=
  { callee := here "None", bare := args, site := cat 50 60 }

private def noneScope (args : List TyW) : Kernel.NameScope :=
  let d := constItem "absent" (tyN "Option" [tyP "u8"])
    [.construct (here "None") args none []] (cat 1 38)
  let p : Program :=
    { host := stdHost, stdRoot := Kernel.Modules.Reader.stdDir, graphs := [], main := .bundle [constructedFile],
      records := [(constructedFile, { items := [.decl d] })] }
  Kernel.NameScope.of fixtureParams l3Fixture p Kernel.bundleModule constructedFile d

private def noneChecks (args : List TyW) :=
  let sc := noneScope args
  Kernel.initializerArgumentFaults sc (Kernel.Inventory.ofProgram sc.pr sc.l3 sc.p)

#guard VerdictInputs.clean fixtureParams l3Fixture (program (noneCall [tyP "u8"]))
#guard !VerdictInputs.clean fixtureParams l3Fixture (program (noneCall []))
#guard source (noneScope [tyP "u8"]).p && source (noneScope []).p
#guard
  let sc := noneScope [tyP "u8"]
  let cx := Kernel.TCtx.of sc (Kernel.Inventory.ofProgram sc.pr sc.l3 sc.p)
  match sc.d.initializerCalls with
  | [c] =>
    match (Id.run ((Kernel.resolveCallee cx none c).run {})).1 with
    | some (.construct id (some "None")) =>
      id == .prelude "Option" && Kernel.L3.nominalHeader sc id == some [.ty]
    | _ => false
  | _ => false
#guard (noneChecks [tyP "u8"]).isEmpty
#guard (noneChecks []).any fun (stage, r) =>
  stage == .semantic && r.rule == "TYPE-5" && r.site == cat 1 38
#guard mismatch (noneScope []).p (cat 1 38) (.prelude "Option") [.ty] []

-- A file-local alias and the qualified path name the same public struct.
-- Check the selected header and the initializer judgment separately
-- from the module verdict, also when the private field type changes.
private def pairHeader (viaAlias complete : Bool) (privateType := "u8") : Bool :=
  let path := pkgP ["data", "Pair"]
  let q := if viaAlias then here "Imported" else path
  let args : List TyW := [tyP "u8", [.const { left := .num 1 }]]
  let s := mainAt 35 68
  let d := constItem "item" (.name q 2 :: args.flatten)
    [.construct q (if complete then args else [tyP "u8"]) none []] s
  let localDecl : DeclView :=
    { kind := .struct, name := "Local", site := ⟨dataSign, 1, 24⟩,
      fields := [{ name := "item", ty := tyP privateType, site := ⟨dataSign, 10, 18⟩ }] }
  let p := moduleProgram [[], ["data"]] [rootMain, rootIface, graphFile, dataIface, dataSign]
    { rows := [row ["data"] [], row [] [pkgP ["data"]]] }
    [(dataIface, { items := [.decl { pair with isPublic := true, site := ⟨dataIface, 0, 30⟩ }] }),
     (dataSign, { items := [.decl localDecl] }),
     (rootIface, {}), (rootMain, {
       items := [pathAlias "Imported" true ["data", "Pair"] rootMain 0 32, .decl d],
       uses := if viaAlias then [] else [sigUse rootMain path 35 50, sigUse rootMain path 51 66] })]
  let sc := Kernel.NameScope.of fixtureParams l3Fixture p rootMod rootMain d
  let inv := Kernel.Inventory.ofProgram sc.pr sc.l3 p
  let faults := Kernel.initializerArgumentFaults sc inv
  match d.initializerCalls with
  | [c] =>
    match (Id.run ((Kernel.resolveCallee (Kernel.TCtx.of sc inv) none c).run {})).1 with
    | some (.construct id none) =>
      source p && id == .program dataMod "Pair" &&
        (Kernel.L3.constructionHeader sc id).any (·.requiresList) &&
        Kernel.L3.nominalHeader sc id == some [.ty, .const] &&
        (if complete then faults.isEmpty && VerdictInputs.clean sc.pr sc.l3 p
         else rejectedConstruction p s && faults.any fun (stage, r) =>
           stage == .semantic && constructionReport s r)
    | _ => false
  | _ => false

#guard pairHeader false true && pairHeader false false
#guard pairHeader true true && pairHeader true false
#guard [true, false].all fun viaAlias => [true, false].all fun complete =>
  pairHeader viaAlias complete "u64"

-- The resolved owner suffices for MOD-5, including when TYPE-5 cannot
-- form an instance. The field in the public declaration is private.
#guard
  let s := mainAt 50 79
  let c : CallW :=
    { callee := here "Imported", site := s, bare := [[.const one], tyP "u8"],
      args := [("value", lit "9" "u8" (mainAt 73 77))] }
  let fn := fnView "f" { results := [{ name := "r", ty := tyP "unit" }], row := [.lit "pure"] }
    [stmt (.letE "x" (.call c)) (mainAt 42 80),
     stmt (.ret [.atom (lit "unit" "" (mainAt 90 94))]) (mainAt 82 95)] (mainAt 33 41)
  let owner := { pair with
    isPublic := true, site := ⟨dataIface, 0, 30⟩,
    fields := [{ name := "value", ty := tyN "T", site := ⟨dataIface, 18, 27⟩ }] }
  let p := moduleProgram [[], ["data"]] [rootMain, rootIface, graphFile, dataIface, dataSign]
    { rows := [row ["data"] [], row [] [pkgP ["data"]]] }
    [(dataIface, { items := [.decl owner] }), (dataSign, {}), (rootIface, {}),
     (rootMain, { items := [pathAlias "Imported" true ["data", "Pair"] rootMain 0 32, .decl fn] })]
  source p && mismatch p s (.program dataMod "Pair") [.ty, .const] [.const, .ty] &&
    (selected p).any fun r => r.rule == "MOD-5" && r.site == s &&
      (VerdictInputs.reports fixtureParams l3Fixture p).any fun rs => rs.contains (.resolution, r)

-- Check CONST-2 separately from the argument judgment.
#guard
  let sc := noneScope [tyP "u8"]
  match Kernel.cvalueOf sc sc.d.cvalue 2 with
  | some (.construct t (some "None") [] [], []) => t == Kernel.Ty.option Kernel.Ty.u8
  | _ => false

private def evaluated (sc : Kernel.NameScope) (ty : Kernel.Ty) (value : Kernel.Owned) : Bool :=
  let inv := Kernel.Inventory.ofProgram sc.pr sc.l3 sc.p
  let cp := Kernel.constProgramOf sc.pr sc.l3 sc.p inv sc.m []
  (Kernel.judgeConst2 inv cp).accepts &&
    (Kernel.evalConsts inv cp.visible cp.items).contains (sc.d.name, ty, value)

private def initScope (ty : TyW) (ts : List CVTok) (extra : List DeclView := []) : Kernel.NameScope :=
  let item := constItem "item" ty ts (cat 30 90)
  let d := { item with argumentSites := [((1, 0), { argument := cat 50 85 }),
    ((1, 1), { argument := cat 55 74 })] }
  let p := bundleProgram constructedFile { items := (extra ++ [d]).map ItemView.decl }
  Kernel.NameScope.of fixtureParams l3Fixture p Kernel.bundleModule constructedFile d

private def accepted (sc : Kernel.NameScope) (ty : Kernel.Ty) (value : Kernel.Owned) : Bool :=
  source sc.p && VerdictInputs.clean sc.pr sc.l3 sc.p && evaluated sc ty value

-- FN-3 removes both empty bindings. The remaining two positions
-- belong to the enum, even though its variant has no payload.
private def enumUse (rev : Bool) : Program :=
  let e := { pair with kind := .enum, name := "E", variants := ["V"] }
  let a := if rev then symbolic else tyP "u8"
  let b := if rev then tyP "u8" else symbolic
  program { callee := here "E", member := some "V", site := cat 50 69,
            bare := [tyN "B", a, tyN "B", b] } [] emptyGroup (pairDecl := e)

#guard source (enumUse false) && VerdictInputs.clean fixtureParams l3Fixture (enumUse false)
#guard positions (enumUse false) == [(1, some Kernel.Ty.u64, some (.param 0))]
#guard source (enumUse true) && positions (enumUse true) == [(0, none, some (.param 0))]
#guard rejectedConstruction (enumUse true) (cat 50 69)

-- The outer list retains the binding's spelling for FN-5. Only g
-- receives the constant in p::<B, fn g::<n * 2>>().
private def nestedSuffix : Program :=
  let twice : ConstW := { left := .name "n", op := some ("*", "", .num 2) }
  let g := unitFnAt "g" 16 [{ kind := "const", name := "k", ty := tyP "u64" }]
  program (callW (here "p") (cat 50 73) [] [tyN "B", [.fnArg (here "g") 1, .const twice]])
    [{ kind := "fn", name := "p", fnSig := some unitSigW }] (g :: emptyGroup)
    (head := some (cat 50 51)) (arg := some (cat 64 69)) (argOffset := 3)

#guard source nestedSuffix && markedHead nestedSuffix 2 (cat 50 51)
#guard (slotsOf fixtureParams l3Fixture nestedSuffix "f").map
    (fun a => (a.head, a.position, a.token, a.receiver, a.sites.argument)) ==
  [(2, 0, 3, some Kernel.Ty.u64, cat 64 69)]
#guard soleRejection nestedSuffix (Kernel.condRej "FN-5" 3 (cat 50 51) ["p", "B", "fn g::<n * 2>"])

-- TYPE-5 condition 1 locates Lost inside Pair<Option<Lost>, 1>().
-- Both the outer construction and Option start before the use.
private def nestedLookup (initializer missing : Bool) : Program :=
  let args := [tyN "Option" [if missing then tyN "Lost" else tyP "u8"], [.const one]]
  let site := cat 50 (if missing then 73 else 71)
  let name := cat 62 (if missing then 66 else 64)
  if initializer then
    let d := constItem "item" (tyN "Pair" [tyN "Option" [tyP "u8"], [.const one]])
      [.construct (here "Pair") args none []] (cat 21 74)
    bundleProgram constructedFile { items := [.decl pair, .decl { d with argumentSites :=
      [((1, 0), { argument := site }), ((1, 1), { argument := cat 55 (if missing then 67 else 65) }),
       ((1, 2), { argument := name })] }] }
  else
    program { callee := here "Pair", bare := args, site } (arg := some name) (argOffset := 2)

#guard VerdictInputs.clean fixtureParams l3Fixture (nestedLookup false false)
#guard VerdictInputs.clean fixtureParams l3Fixture (nestedLookup true false)
#guard onlyLookup (nestedLookup false true) "condition 1" "Lost" (cat 62 66)
#guard onlyLookup (nestedLookup true true) "condition 1" "Lost" (cat 62 66)

-- DIAG-4 resolves the operand even when FN-5 cannot select a member.
-- Appending a generic argument changes neither judgment.
private def missingOperand (suffix : Bool) : Program :=
  let start := if suffix then 69 else 63
  let c := callW (here "G") (cat 50 (start + 5)) [("x", rd "lost" (cat start (start + 4)))]
    (if suffix then [tyP "u8"] else []) (some "absent")
  program { c with calleeSite := some (cat 50 59) }
    [{ kind := "interface", name := "G", group := some (here "G") }]
    [ifaceView "G" [] (cat 12 15)] (head := if suffix then some (cat 50 59) else none)

#guard [false, true].all fun suffix =>
  let p := missingOperand suffix
  source p && reportsAt p (Kernel.condRej "FN-5" 1 (cat 50 59) ["G", "absent"]) && noFurtherArguments p
#guard onlyLookup (missingOperand false) "condition 2" "lost" (cat 63 67)
#guard onlyLookup (missingOperand true) "condition 2" "lost" (cat 69 73)

-- CONST-1 condition 1 locates lost inside Pair<u8, lost>() in the
-- resolution stage, at the name. The failed expansion adds no second
-- report at the construction [DIAG-4].
private def constLookup (initializer missing : Bool) : Program :=
  let c : ConstW := if missing then { left := .name "lost" } else one
  let args := [tyP "u8", [.const c]]
  let stop := if missing then 63 else 60
  let site := cat 50 (stop + 3)
  let name := cat 59 stop
  if initializer then
    let d := constItem "item" (tyN "Pair" [tyP "u8", [.const one]])
      [.construct (here "Pair") args none []] (cat 21 (stop + 4))
    bundleProgram constructedFile { items := [.decl pair, .decl { d with argumentSites :=
      [((1, 0), { argument := site }), ((1, 1), { argument := cat 55 57 }),
       ((1, 2), { argument := name })] }] }
  else
    program { callee := here "Pair", bare := args, site } (arg := some name) (argOffset := 2)

private def onlyConstLookup (p : Program) (site : Site) : Bool :=
  source p && (selected p).any fun r =>
    r.rule == "CONST-1" && r.site == site && r.payload.take 2 == ["condition 1", "lost"] &&
      (VerdictInputs.reports fixtureParams l3Fixture p).any fun rs =>
        rs.filter (fun x => x.1 == .resolution) == [(.resolution, r)]

#guard VerdictInputs.clean fixtureParams l3Fixture (constLookup false false)
#guard VerdictInputs.clean fixtureParams l3Fixture (constLookup true false)
#guard onlyConstLookup (constLookup false true) (cat 59 63)
#guard onlyConstLookup (constLookup true true) (cat 59 63)

-- S has a written parameter list, even though its only introduction
-- supplies zero parameters. Its declared constant type always writes B.
private def emptyDecls : List DeclView :=
  emptyGroup ++ [
    { kind := .struct, name := "S", site := cat 16 19,
      header := { generics := [{ name := "I", kind := "interface", group := some (here "I") }] } },
    { kind := .struct, name := "Plain", site := cat 20 22 }]

private def emptyCall (name : String) (args : List TyW) : Program :=
  program { callee := here name, bare := args, site := cat 50 62 } [] emptyDecls

private def emptyInit (name : String) (args : List TyW) : Kernel.NameScope :=
  let ty := if name == "S" then tyN "S" [tyN "B"] else tyN "Plain"
  initScope ty [.construct (here name) args none []] emptyDecls

private def emptyActuals (name : String) (args : List TyW) : Bool :=
  let id := Kernel.DeclId.program Kernel.bundleModule name
  let p := emptyCall name args
  let sc := emptyInit name args
  source p && source sc.p && hasKinds p (cat 50 62) id [] [] && hasKinds sc.p (cat 50 85) id [] []

private def emptyInitFaults (sc : Kernel.NameScope) :=
  Kernel.initializerArgumentFaults sc (Kernel.Inventory.ofProgram sc.pr sc.l3 sc.p)

private def emptyPasses (name : String) (args : List TyW) : Bool :=
  let sc := emptyInit name args
  VerdictInputs.clean fixtureParams l3Fixture (emptyCall name args) &&
    (emptyInitFaults sc).isEmpty &&
    accepted sc (.named (.program Kernel.bundleModule name) [] [] []) (.agg false 0 .nil)

#guard declarationsPass emptyDecls
#guard emptyActuals "S" [] && emptyActuals "S" [tyN "B"] && emptyActuals "Plain" []
#guard emptyPasses "S" [tyN "B"]
#guard emptyPasses "Plain" []
#guard rejectedConstruction (emptyCall "S" []) (cat 50 62)
#guard rejectedConstruction (emptyInit "S" []).p (cat 50 85)
#guard match emptyInitFaults (emptyInit "S" []) with
  | [(.semantic, r)] => constructionReport (cat 50 85) r
  | _ => false

-- const2-pos-prelude-enum-consts.wf and the empty variant of Option.
-- A constant `True` is the run-time truth value: PRE-1's Bool takes its
-- truth as its tag, whatever its declaration order.
#guard accepted (noneScope [tyP "u8"]) (.option .u8) (.agg false 0 .nil)
#guard accepted (initScope (tyN "Bool") [.construct (here "True") [] none []])
  .bool (Kernel.Owned.bool true)

private def someScope (label : String) (suffix := "u8") : Kernel.NameScope :=
  initScope (tyN "Option" [tyP "u8"])
    [.construct (here "Some") [tyP "u8"] none [label], .num 9 suffix]

#guard accepted (someScope "value") (.option .u8) (.agg false 1 (.full (.int 8 false 9) .nil))
#guard match VerdictInputs.reports fixtureParams l3Fixture (someScope "wrong").p with
  | some [(.semantic, r)] => r.rule == "CONST-2"
  | _ => false

-- Keep the field name and change only its payload's type. CONST-2
-- checks the value, while an expression reports TYPE-5 at the operand.
#guard match VerdictInputs.reports fixtureParams l3Fixture (someScope "value" "u16").p with
  | some [(.semantic, r)] => r.rule == "CONST-2" && r.site == cat 30 90 && r.payload.head? == some "cvalue"
  | _ => false
#guard reportsAt (program {
    callee := here "Some", bare := [tyP "u8"], site := cat 50 75,
    args := [("value", lit "9" "u16" (cat 66 71))] })
  (Kernel.condRej "TYPE-5" 4 (cat 66 71) ["u8", "u16"])

#guard VerdictInputs.clean fixtureParams l3Fixture (program { callee := here "True", site := cat 50 56 })
#guard VerdictInputs.clean fixtureParams l3Fixture (program {
  callee := here "Some", bare := [tyP "u8"], site := cat 50 75,
  args := [("value", lit "9" "u8" (cat 66 70))] })

-- The outer payload must retain the selected inner enum and tag.
#guard
  let ty := tyN "Option" [tyP "u8"]
  let ts := [CVTok.construct (here "Some") [ty] none ["value"],
    .construct (here "None") [tyP "u8"] none []]
  let sc := initScope (tyN "Option" [ty]) ts
  accepted sc (.option (.option .u8)) (.agg false 1 (.full (.agg false 0 .nil) .nil)) &&
    match Kernel.cvalueOf sc (ts ++ [.unitLit]) 3 with
    | some (.construct t (some "Some") ["value"] [.construct u (some "None") [] []], [.unitLit]) =>
      t == Kernel.Ty.option (Kernel.Ty.option Kernel.Ty.u8) && u == Kernel.Ty.option Kernel.Ty.u8
    | _ => false

-- The selected enum and variant, their value and the entire module
-- agree for both spellings, also under another effect comparison.
private def signal (l3 : Kernel.L3Params) (viaAlias : Bool) : Bool :=
  let sc := VerdictInputs.signalScope l3 viaAlias
  let ty := Kernel.Ty.named (.program rootMod "Signal") [] [] []
  VerdictInputs.constructsReady l3 viaAlias && accepted sc ty (.agg false 0 .nil) &&
    match Kernel.cvalueOf sc sc.d.cvalue 2 with
    | some (.construct t (some "Ready") [] [], []) => t == ty
    | _ => false

#guard signal l3Fixture false && signal VerdictInputs.strictRows false
#guard signal l3Fixture true
#guard signal VerdictInputs.strictRows true

private def chosen (args : List TyW) (generic := false) : Program :=
  let c : CallW := { callee := here "Chosen", bare := args, site := mainAt 70 83 }
  let fn := fnView "f"
    { generics := [{ kind := "const", name := "n", ty := tyP "u64" }],
      results := [{ name := "r", ty := tyP "unit" }], row := [.lit "pure"] }
    [stmt (.letE "x" (.call c)) (mainAt 62 84),
     stmt (.ret [.atom (lit "unit" "" (mainAt 92 96))]) (mainAt 85 97)] (mainAt 51 61)
  moduleProgram [[]] [rootMain, rootIface, graphFile] { rows := [row [] []] }
    [(rootIface, {}), (rootMain, { items := [
      pathAlias "Chosen" true ["Signal", "Ready"] rootMain 0 26,
      .decl {
        kind := .enum, name := "Signal", variants := ["Ready"], site := mainAt 27 49,
        header := { generics := if generic then [{ name := "T" }] else [] } },
      .decl fn] })]

#guard
  let p := chosen []
  source p && VerdictInputs.clean fixtureParams l3Fixture p &&
    (Kernel.moduleDecls p rootMod).any fun (f, d) =>
      let sc := Kernel.NameScope.of fixtureParams l3Fixture p rootMod f d
      match Kernel.L3.Discovery.constructions Kernel.L3.FullArguments.read sc with
      | [(s, .nominal (.program m "Signal") [])] => s == mainAt 70 83 && m == rootMod
      | _ => false
#guard source (chosen [symbolic]) && positions (chosen [symbolic]) == [(0, none, some (.param 0))]
#guard mismatch (chosen [symbolic]) (mainAt 70 83) (.program rootMod "Signal") [] [.const]
#guard (VerdictInputs.reports fixtureParams l3Fixture (chosen [] true)).any fun rs =>
  rs.any fun (stage, r) => stage == .inventory && r.rule == "MOD-4"

-- No unresolved constructor, or constructor whose arguments failed,
-- may disappear with its children when assembling the const program.
private def retainedFailure (sc : Kernel.NameScope) : Bool :=
  let inv := Kernel.Inventory.ofProgram sc.pr sc.l3 sc.p
  let cp := Kernel.constProgramOf sc.pr sc.l3 sc.p inv sc.m []
  source sc.p && !VerdictInputs.clean sc.pr sc.l3 sc.p &&
    (cp.items.any fun i => i.name == sc.d.name && i.value.idents == ["seed"] &&
      (i.value.renameIdents ("local." ++ ·)).idents == ["local.seed"] &&
      match i.value with
      | .unresolved ["value"] [.ident "seed"] => true
      | _ => false) &&
    !(Kernel.judgeConst2 inv cp).accepts && !(Kernel.evalConsts inv cp.visible cp.items).any (·.1 == sc.d.name)

private def failed (name : String) (args : List TyW) : Kernel.NameScope :=
  initScope (tyN "Option" [tyP "u8"])
    [.construct (here name) args none ["value"], .ident "seed"]
    [constItem "seed" (tyP "u8") [.num 9 "u8"] (cat 1 25)]

#guard retainedFailure (failed "Missing" [])
#guard retainedFailure (failed "Some" [tyN "Missing"])

-- Vary the initializer's function, both directly and below a raw function
-- or a nominal argument. The declared type names pick unless given.
private def taggedInit (arg : TyW) (nestedType := false) (declared : TyW := [.fnArg (here "pick") 0]) :
    Kernel.NameScope :=
  let formal : Generic := { kind := "fn", name := "run", fnSig := some unitSigW }
  let tagged : DeclView :=
    { kind := .struct, name := "Tagged", site := cat 10 15,
      header := { generics := [formal] },
      fields := [{ name := "value", ty := tyP "u8", site := cat 11 14 }] }
  let outer := { tagged with
    name := "Outer", site := cat 16 20,
    header := { generics := [{ name := "T" }] },
    fields := [{ name := "value", ty := tyP "u8", site := cat 17 19 }] }
  let name := if nestedType then "Outer" else "Tagged"
  let item := fun a => if nestedType then tyN "Tagged" [a] else a
  initScope (tyN name [item declared])
    [.construct (here name) [item arg] none ["value"], .ident "seed"]
    [constItem "seed" (tyP "u8") [.num 9 "u8"] (cat 1 9), tagged, outer,
     unitFnAt "pick" 21, unitFnAt "relay" 25 [formal], unitFnAt "typed" 92 [{ name := "T" }]]

private def taggedFunction (target : String) (nested := false) : TyW :=
  (if nested then [WTok.fnArg (here "relay") 1] else []) ++ [.fnArg (here target) 0]

private def unresolvedFunction (sc : Kernel.NameScope) : Bool :=
  retainedFailure sc && (selected sc.p).any fun r =>
    r.rule == "FN-3" && r.site == cat 50 85 && r.payload.take 2 == ["condition 1", "missing"] &&
      (VerdictInputs.reports sc.pr sc.l3 sc.p).any fun rs => rs.contains (.resolution, r)

private def acceptedTagged (arg : TyW) (f : Kernel.FnTy) (nestedType := false) : Bool :=
  let ty := Kernel.Ty.named (.program Kernel.bundleModule "Tagged") [] [] [f]
  let expected := if nestedType then Kernel.Ty.named (.program Kernel.bundleModule "Outer") [ty] [] [] else ty
  accepted (taggedInit arg nestedType arg) expected (.agg false 0 (.full (.int 8 false 9) .nil))

private def pickFn : Kernel.FnTy := .fn (.decl Kernel.bundleModule "pick") [] [] []

#guard acceptedTagged (taggedFunction "pick") pickFn
#guard acceptedTagged (taggedFunction "pick" true) (.fn (.decl Kernel.bundleModule "relay") [] [] [pickFn])
#guard acceptedTagged (.fnArg (here "typed") 1 :: tyP "u8")
  (.fn (.decl Kernel.bundleModule "typed") [.int 8 false] [] [])
#guard acceptedTagged (taggedFunction "pick") pickFn true

-- A construction is a value of exactly the type it names [CONST-2], and a
-- type at another function argument is another type [FN-2, FN-3].
private def refusedTagged (arg : TyW) (nestedType := false) : Bool :=
  let sc := taggedInit arg nestedType
  source sc.p && (selected sc.p).any fun r =>
    r.rule == "CONST-2" && r.site == cat 30 90 && r.payload.head? == some "cvalue"

#guard refusedTagged (taggedFunction "pick" true)
#guard refusedTagged (.fnArg (here "typed") 1 :: tyP "u8")
#guard refusedTagged (taggedFunction "pick" true) true
#guard unresolvedFunction (taggedInit (taggedFunction "missing"))
#guard unresolvedFunction (taggedInit (taggedFunction "missing" true))
#guard unresolvedFunction (taggedInit (taggedFunction "missing") true)
#guard retainedFailure (taggedInit (.fnArg (here "typed") 1 :: tyN "Missing"))

#guard
  let path := pkgP ["data", "Hidden"]
  let d := constItem "item" (tyP "unit") [.construct path [] none []] (mainAt 1 45)
  let p := moduleProgram [[], ["data"]] [rootMain, rootIface, graphFile, dataIface, dataSign]
    { rows := [row ["data"] [], row [] [pkgP ["data"]]] }
    [(dataIface, {}), (dataSign, { items := [.decl {
        kind := .struct, name := "Hidden", site := ⟨dataSign, 1, 18⟩ }] }),
     (rootIface, {}), (rootMain, { items := [.decl d], uses := [sigUse rootMain path 20 37] })]
  source p && (VerdictInputs.atUse fixtureParams l3Fixture p (mainAt 20 37)).contains "MOD-5"
#guard
  let sc := failed "Missing" []
  let tok := CVTok.construct (here "Missing") [] none ["value"]
  (Kernel.cvalueOf sc [tok] 2).isNone &&
    match Kernel.cvalueOf sc [tok, .list 1, .ident "seed", .unitLit] 4 with
    | some (v, [.unitLit]) => v.idents == ["seed"]
    | _ => false

-- The raw stream retains the constructor for paths and token numbering.
-- Only the declared type and the initializer's actual are written types.
open Kernel.L3

-- The old reconstructed root has no expansion. The actual type does,
-- and the constructor supplying the outer nominal is Option's None.
example : ¬ ∃ xs, Expands (noneScope [tyP "u8"]) none (cat 1 38)
    [tyN "None" [tyP "u8"]] xs :=
  FullArguments.absent.mp rfl

example : Construction (noneScope [tyP "u8"]) (cat 1 38) (.prelude "Option") [.int 8 false] :=
  ⟨none, { callee := here "None", bare := [tyP "u8"], site := cat 1 38 },
    .inr ⟨rfl, List.mem_cons_self⟩, rfl, ⟨some "None", rfl⟩,
    FullArguments.reads.1 _ _ _ _ _ rfl⟩

private def nestedNone (actual : TyW) : Kernel.NameScope :=
  initScope (tyN "Option" [tyN "Pair" [tyP "u8", [.const one]]])
    [.construct (here "None") [actual] none []] [pair]

private def expandedNone (sc : Kernel.NameScope) : Bool :=
  let read := FullArguments.read
  match sc.d.initializerCalls with
  | [c] =>
    let head := WTok.name c.callee c.bare.length :: c.bare.flatten
    (rawItems sc.d).contains (none, head, c.site) &&
    (read sc none c.site [head]).isNone && (read sc none c.site c.bare).isSome &&
    (Discovery.written read sc).map Prod.fst == [sc.d.site, c.site] &&
    match Discovery.constructions read sc with
    | [(s, .nominal (.prelude "Option") [_])] => s == c.site
    | _ => false
  | _ => false

#guard expandedNone (noneScope [tyP "u8"])
#guard expandedNone (initScope (tyN "Option" [tyN "Option" [tyP "u8"]])
  [.construct (here "None") [tyN "Option" [tyP "u8"]] none []])
#guard
  let sc := nestedNone (tyN "Pair" [tyP "u8", [.const one]])
  expandedNone sc && VerdictInputs.clean sc.pr sc.l3 sc.p
#guard
  let sc := nestedNone (tyN "Pair" [tyP "u8", [.const one]])
  constTokensOf sc.p "item" == [(0, 3), (1, 3)] &&
    (sc.d.constSlots sc).map (fun a => (a.root, a.token, a.position, a.receiver)) ==
      [(0, 3, 1, some Kernel.Ty.u64), (1, 3, 1, some Kernel.Ty.u64)]
#guard
  let sc := nestedNone (tyN "Pair" [tyP "u8"])
  (Kernel.L3.argumentFaults sc).any fun (stage, r) =>
    stage == .semantic && r.rule == "FN-2" && r.site == cat 55 74 && r.payload.head? == some "condition 1"
#guard
  let sc := initScope (tyN "Option" [tyP "u8"]) [.construct (here "None") [tyN "Empty"] none []]
    [ifaceView "Empty" [] (cat 1 12)]
  -- FN-3 judges Empty at token 1. Token 0 belongs to the construction.
  (Kernel.L3.argumentFaults sc).filter (fun x => x.2.rule == "FN-3") ==
    [(.semantic, Kernel.condRej "FN-3" 3 (cat 55 74)
      ["Empty", "the application names no introduction in scope"])]
#guard
  let args : List TyW := [[.fnArg (here "outer") 1, .fnArg (here "inner") 0], [.const one]]
  let d := constItem "item" (tyP "unit") [.construct (here "Missing") args none []] (cat 1 54)
  let marked := { d with rawArgSites := [(0, cat 16 38), (1, cat 26 37)] }
  (rawTokens marked).map (fun (_, s, q, k, _) => (s, q, k)) ==
    [(cat 16 38, here "outer", 1), (cat 26 37, here "inner", 0)] &&
    constTokensOf (bundleProgram constructedFile { items := [.decl marked] }) "item" == [(1, 3)]

-- Both qualified names are unique to the initializer. Losing either
-- use makes its record incomplete, even if the other use remains.
#guard
  let q := pkgP ["data", "Outer"]
  let child := pkgP ["data", "Inner"]
  let d := constItem "item" (tyP "unit") [.construct q [[.name child 0]] none []] (mainAt 1 60)
  let covers := fun us => SourceRecord.paths rootMain { items := [.decl d], uses := us } d
  let outer := sigUse rootMain q 20 35
  let inner := sigUse rootMain child 36 51
  covers [outer, inner] && !covers [inner] && !covers [outer]

-- A prelude function passed as an actual receives its literal capacity.
#guard
  let formal : FnSigW :=
    { results := [{ name := "result", ty := tyN "Slots" [tyP "u8", [.const three]] }], row := [.lit "pure"] }
  let takeFn := unitFnAt "take" 15 [{ kind := "fn", name := "make", fnSig := some formal }]
  let p := program (callW (here "take") (cat 50 75) []
    [.fnArg (here "slots_new") 2 :: [tyP "u8", [.const three]].flatten]) [] [takeFn]
  source p && VerdictInputs.clean fixtureParams l3Fixture p &&
    (slotsOf fixtureParams l3Fixture p "f").map (fun a => (a.head, a.position, a.receiver)) ==
      [(1, 1, some Kernel.Ty.u64)]

-- The construction in a const's initializer and the const's type each
-- pass 3 to the struct's parameter.
#guard
  let marked : DeclView :=
    { kind := .struct, name := "Marked", site := cat 10 15,
      header := { generics := [{ kind := "const", name := "k", ty := tyP "u64" }] },
      fields := [{ name := "value", ty := tyP "u8", site := cat 11 14 }] }
  let sc := initScope (tyN "Marked" [[.const three]])
    [.construct (here "Marked") [[.const three]] none ["value"], .ident "seed"]
    [constItem "seed" (tyP "u8") [.num 9 "u8"] (cat 1 9), marked]
  accepted sc (.named (.program Kernel.bundleModule "Marked") [] [.lit 3] [])
      (.agg false 0 (.full (.int 8 false 9) .nil)) &&
    (slotsOf fixtureParams l3Fixture sc.p "item").map (fun a => (a.head, a.position, a.receiver)) ==
      [(0, 0, some Kernel.Ty.u64), (0, 0, some Kernel.Ty.u64)]

example : Kernel.InventoryConditionsGiveOnce → Kernel.ModuleResolutionSources :=
  Kernel.moduleResolutionSources_of_inventory

end CallHeads

/-! ## Const applications at their written heads (#1383)

`ParameterHeadExpansions` is the premise for a type-name head that
elaborates to a type parameter, whose own expansion reads none of its
items. A run has no expansion as an item, so a list of explicit or
construction arguments that writes one must be refused. -/

namespace Heads

open Kernel.L3

private def symbolic : TyW := [.const { left := .name "n" }]

/-- `struct Holder<T, const n: u64> { x: T<items> }`. -/
private def holderDecl (items : List TyW) : DeclView :=
  { kind := .struct, name := "Holder", site := cat 10 40,
    header := { generics := [{ name := "T" }, { name := "n", kind := "const", ty := tyP "u64" }] },
    fields := [{ name := "x", ty := tyN "T" items, site := cat 20 30 }] }

/-- `fn g() -> r: unit pure` beside the holder. -/
private def paramHead (items : List TyW) : Program :=
  constructed
    [.decl (fnView "g" { results := [{ name := "r", ty := tyP "unit" }], row := [.lit "pure"] }
       [stmt (.ret [.atom (lit "unit" "" (cat 4 8))]) (cat 3 9)] (cat 2 3)),
     .decl (holderDecl items),
     .decl (mainView [exitWith "0" (cat 60 90)] (cat 50 59))]

/-- `T<Run<u8>, n>`. -/
private def runItems : List TyW := [tyN "Run" [tyP "u8"], symbolic]

/-- The same items followed by `g` stored with the qualifier `u8`. GRAM-5
has no place for a qualifier on a bare IDENT, so only a hand-built record
holds this. -/
private def qualifiedItems : List TyW := runItems ++ [[.fnArg (here "g") 0 1, .prim "u8"]]

private def holderScope (p : Program) : Option Kernel.NameScope :=
  (Kernel.moduleDecls p Kernel.bundleModule).findSome? fun (f, d) =>
    if d.name == "Holder" then some (Kernel.NameScope.of fixtureParams l3Fixture p Kernel.bundleModule f d)
    else none

private def unread (p : Program) (items : List TyW) : Bool :=
  (holderScope p).any fun sc => (FullArguments.read sc none (cat 20 30) items).isNone

private def reportsRule (p : Program) (rule : String) : Bool :=
  (VerdictInputs.reports fixtureParams l3Fixture p).any fun rs => rs.any fun (_, r) => r.rule == rule

-- Array<u8, n> and Box<Array<u8, n + 1>> select the same receiver
-- position. The intervening Box shifts both token ordinals by one.
private def arrayItems (nested : Bool) : List TyW :=
  [tyP "u8", if nested then [.const { left := .name "n", op := some ("+", "", .num 1) }] else symbolic]

private def arrayScope (nested : Bool) : Kernel.NameScope :=
  let a := tyN "Array" (arrayItems nested)
  let d := { holderDecl [] with
    fields := [{ name := "x", ty := if nested then tyN "Box" [a] else a, site := cat 20 30 }] }
  let p := constructed [.decl d, .decl (mainView [exitWith "0" (cat 60 90)] (cat 50 59))]
  Kernel.NameScope.of fixtureParams l3Fixture p Kernel.bundleModule constructedFile d

example : ConstApplication (arrayScope false) 0 0 none (cat 20 30) .typeName (here "Array") (arrayItems false) :=
  ⟨_, [], (arrayItems false).flatten, [], rfl, rfl, rfl, .inr ⟨rfl, rfl, .inl rfl⟩⟩

example : ConstApplication (arrayScope true) 0 1 none (cat 20 30) .typeName (here "Array") (arrayItems true) :=
  ⟨_, [.name (here "Box") 1], (arrayItems true).flatten, [], rfl, rfl, rfl, .inr ⟨rfl, rfl, .inr rfl⟩⟩

#guard [false, true].all fun nested =>
  let sc := arrayScope nested
  let head := if nested then 1 else 0
  VerdictInputs.sourceRecords sc.p && VerdictInputs.judgedClean sc.p &&
    (sc.d.constSlots sc).map (fun a => (a.root, a.head, a.token, a.position)) == [(0, head, head + 2, 1)] &&
    match FullArguments.read sc none (cat 20 30) (arrayItems nested) with
    | some [.int 8 false, .constant (.param 0)] => !nested
    | some [.int 8 false, .constant (.op "+" (.param 0) (.lit 1))] => nested
    | _ => false

-- A binding reports at its argument span but stores its root at the
-- declaration. A closed argument must yield the same list at both sites.
private def fourItems : List TyW := [[.const { left := .num 4 }]]
private def bindingScope : Kernel.NameScope :=
  let i := ifaceView "I" [] (cat 1 9) [{ name := "n", kind := "const", ty := tyP "u64" }]
  let d := { bindingView "B" "I" fourItems [] (cat 10 30) with
    argumentSites := [((0, 0), { argument := cat 24 25 })] }
  let p := constructed [.decl i, .decl d, .decl (mainView [exitWith "0" (cat 60 90)] (cat 50 59))]
  Kernel.NameScope.of fixtureParams l3Fixture p Kernel.bundleModule constructedFile d

example : ConstApplication bindingScope 0 0 none (cat 10 30) .typeName (here "I") fourItems :=
  ⟨_, [], fourItems.flatten, [], rfl, rfl, rfl, .inr ⟨rfl, rfl, .inl rfl⟩⟩

#guard VerdictInputs.sourceRecords bindingScope.p && VerdictInputs.judgedClean bindingScope.p
#guard
  let d := bindingScope.d
  let s := (d.sitesAt 0 0 d.site).argument
  s == cat 24 25 && [s, d.site].all fun atSite =>
    match FullArguments.read bindingScope none atSite fourItems with
    | some [.constant (.lit 4)] => true
    | _ => false

-- T<n> has both the atom guard and an independently readable child.
-- In contrast, T<Run<u8>, n> below has an unreadable child.
private def parameterScope := Kernel.NameScope.of fixtureParams l3Fixture (paramHead [symbolic])
  Kernel.bundleModule constructedFile (holderDecl [symbolic])

example : ConstApplication parameterScope 0 0 none (cat 20 30) .typeName (here "T") [symbolic] :=
  ⟨_, [], symbolic, [], rfl, rfl, rfl, .inr ⟨rfl, rfl, .inl rfl⟩⟩

example : ∃ t a, Kernel.shapeTy parameterScope none (cat 20 30) (tyN "T" [symbolic]) = .ok t ∧
    (∀ id ts cs fs, t ≠ .named id ts cs fs) ∧ typePart a = some t := by
  refine ⟨.param 0, .typeParam 0, rfl, ⟨?_, rfl⟩⟩
  intro id ts cs fs eq
  cases eq

example : FullArguments.read parameterScope none (cat 20 30) [symbolic] = some [.constant (.param 0)] :=
  (FullArguments.reads.exactly _ _ _ _ _).mpr (.const _ _ _ { left := .name "n" } _ rfl)

-- The run has no expansion. FN-2 refuses arguments on the type parameter T.
-- Chapter 6 still expands both items, so FN-2 has a list to compare.
#guard VerdictInputs.sourceRecords (paramHead runItems)
#guard (slotsOf fixtureParams l3Fixture (paramHead runItems) "Holder").length == 1
#guard unread (paramHead runItems) runItems
#guard !VerdictInputs.judgedClean (paramHead runItems)
#guard reportsRule (paramHead runItems) "FN-2"

-- The slot of n lies in an application whose items have no expansion:
-- chapter 6's expandArgs fails at g, so FN-2 has no list to compare at T.
-- ModulesPass excludes the record. A bare IDENT takes no qualifier, so the
-- source-record check refuses it, and FN-3 reports the failed lookup of g.
#guard !VerdictInputs.sourceRecords (paramHead qualifiedItems)
#guard SourceRecord.interfaceRecorded (paramHead qualifiedItems) Kernel.bundleModule
#guard !VerdictInputs.judgedClean (paramHead qualifiedItems)
#guard reportsRule (paramHead qualifiedItems) "FN-3"
#guard (slotsOf fixtureParams l3Fixture (paramHead qualifiedItems) "Holder").length == 1
#guard unread (paramHead qualifiedItems) qualifiedItems

example : ConstApplication
    (Kernel.NameScope.of fixtureParams l3Fixture (paramHead qualifiedItems) Kernel.bundleModule
      constructedFile (holderDecl qualifiedItems))
    0 0 none (cat 20 30) .typeName (here "T") qualifiedItems :=
  ⟨_, [], qualifiedItems.flatten, [], rfl, rfl, rfl, .inr ⟨rfl, rfl, .inl rfl⟩⟩

/-- `struct Holder<interface G: G<m>> { x: G<m> }`: an interface application
at the head of a written type, outside any binding. -/
private def groupDecl : DeclView :=
  { kind := .struct, name := "Holder", site := cat 10 40,
    header := { generics := [{ name := "G", kind := "interface", group := some (here "G"), binders := ["m"] }] },
    fields := [{ name := "x", ty := tyN "G" [[.const { left := .name "m" }]], site := cat 20 30 }] }

private def groupHead : Program :=
  constructed
    [.decl (ifaceView "G" [] (cat 6 9) [{ name := "n", kind := "const", ty := tyP "u64" }]),
     .decl groupDecl,
     .decl (mainView [exitWith "0" (cat 60 90)] (cat 50 59))]

#guard VerdictInputs.sourceRecords groupHead
#guard !(slotsOf fixtureParams l3Fixture groupHead "Holder").isEmpty
#guard !VerdictInputs.judgedClean groupHead
#guard (holderScope groupHead).any fun sc =>
  match FullArguments.read sc none (cat 20 30) [[.const { left := .name "m" }]] with
  | some [.constant (.param 0)] => true
  | _ => false

private def interfaceAsType : Rejection :=
  { rule := "TYPE-5", site := cat 20 30,
    payload := ["condition 1", "G", "type name", "generic type", "nominal type", "interface"] }

#guard VerdictInputs.reports fixtureParams l3Fixture groupHead == some [(.resolution, interfaceAsType)]

/-! The same interface application at the head of the other roots a
declaration writes outside a binding. -/

private def gIface := ifaceView "G" [] (cat 6 9) [{ name := "n", kind := "const", ty := tyP "u64" }]
private def intro : Generic := { name := "G", kind := "interface", group := some (here "G"), binders := ["m"] }
private def gm : TyW := tyN "G" [[.const { left := .name "m" }]]
private def unitResult : List Param := [{ name := "r", ty := tyP "unit" }]
private def unitBody : List StmtW := [stmt (.ret [.atom (lit "unit" "" (cat 32 36))]) (cat 31 37)]

private def withFn (header : Sig) (stmts : List StmtW := unitBody) : Program :=
  let fn := fnView "f" header stmts (cat 20 30)
  constructed [.decl gIface, .decl fn, .decl (mainView [exitWith "0" (cat 60 90)] (cat 50 59))]

private def pureSig (generics : List Generic) (params results : List Param) : Sig :=
  { generics, params, results, row := [.lit "pure"] }

-- The only actual of f::<4>() is closed. The call follows main's
-- result type, and f's first generic receives the literal.
private def closedCall : Kernel.NameScope :=
  let sig := pureSig [{ name := "k", kind := "const", ty := tyP "u64" }] [] unitResult
  let f := fnView "f" sig unitBody (cat 20 30)
  let c := callW (here "f") (cat 62 70) [] fourItems
  let d := mainView [stmt (.letE "v" (.call c)) (cat 61 71), exitWith "0" (cat 72 90)] (cat 50 59)
  Kernel.NameScope.of fixtureParams l3Fixture (constructed [.decl f, .decl d])
    Kernel.bundleModule constructedFile d

example : ConstApplication closedCall 1 0 (some 0) (cat 62 70) .callable (here "f") fourItems :=
  ⟨_, [], fourItems.flatten, [], rfl, rfl, rfl, .inl ⟨rfl, rfl⟩⟩

#guard VerdictInputs.sourceRecords closedCall.p && VerdictInputs.judgedClean closedCall.p
#guard (closedCall.d.constSlots closedCall).map (fun a => (a.root, a.head, a.token, a.position)) ==
  [(1, 0, 1, 0)]
#guard match FullArguments.read closedCall (some 0) (cat 62 70) fourItems with
  | some [.constant (.lit 4)] => true
  | _ => false

private def cbSig : FnSigW := { params := [{ name := "x", ty := gm }], results := unitResult, row := [.lit "pure"] }

private def member : MemberView := { name := "run", sig := cbSig, site := cat 12 18 }

private def gCall (method : Option String) : CallW :=
  { callW (here "G") (cat 40 48) (member := method) with bare := [[.const { left := .name "m" }]] }

private def construction : StmtW := stmt (.letE "v" (.call (gCall none))) (cat 39 49)

private def fnFormalDecl : DeclView :=
  fnView "f" (pureSig [intro, { name := "cb", kind := "fn", fnSig := some cbSig }] [] unitResult)
    unitBody (cat 20 30)

private def fnFormal : Program :=
  constructed [.decl gIface, .decl fnFormalDecl, .decl (mainView [exitWith "0" (cat 60 90)] (cat 50 59))]

private def interfaceAsMember : Rejection :=
  { rule := "FN-3", site := cat 10 19, payload := ["condition 8", "H", "G"] }

private def interfaceConstructed : Rejection :=
  { rule := "TYPE-6", site := cat 40 48,
    payload := ["condition 8", "G", "construction type name", "struct constructor", "enum variant"] }

-- A parameter, a result and a const formal are elaborated as types, and
-- TYPE-5 refuses the interface at the declaration.
#guard [withFn (pureSig [intro] [{ name := "x", ty := gm }] unitResult),
    withFn (pureSig [intro] [] [{ name := "r", ty := gm }]),
    withFn (pureSig [intro, { name := "k", kind := "const", ty := gm }] [] unitResult)].all fun p =>
  VerdictInputs.sourceRecords p && VerdictInputs.reports fixtureParams l3Fixture p == some [(.resolution, interfaceAsType)]

-- An interface header holds no group, so no member signature has an
-- introduction to apply. The member's parameter type is refused as a type
-- name at the member.
#guard
  let p := constructed [.decl gIface, .decl (ifaceView "H" [member] (cat 10 19) [intro]),
    .decl (mainView [exitWith "0" (cat 60 90)] (cat 50 59))]
  let rs := (VerdictInputs.reports fixtureParams l3Fixture p).getD []
  VerdictInputs.sourceRecords p && rs.length == 2 && rs.contains (.semantic, interfaceAsMember) &&
    rs.contains (.resolution, { interfaceAsType with site := cat 12 18 })

-- An interface is no construction type name.
#guard
  let p := withFn (pureSig [intro] [] unitResult) (construction :: unitBody)
  VerdictInputs.sourceRecords p && VerdictInputs.reports fixtureParams l3Fixture p == some [(.resolution, interfaceConstructed)]

-- A member call G<m>::run() uses the same bare list as G<m>() but
-- selects a member of the introduced interface.
private def memberRoot : DeclView :=
  let call := stmt (.letE "v" (.call (gCall (some "run")))) (cat 39 49)
  fnView "f" (pureSig [intro] [] unitResult) (call :: unitBody) (cat 20 30)

private def memberProgram : Program :=
  constructed [.decl { gIface with members := [{ member with sig := unitSigW }] },
    .decl memberRoot, .decl (mainView [exitWith "0" (cat 60 90)] (cat 50 59))]

#guard VerdictInputs.sourceRecords memberProgram && VerdictInputs.judgedClean memberProgram
#guard (slotsOf fixtureParams l3Fixture memberProgram "f").map (fun slot =>
  (slot.root, slot.head, slot.token, slot.position)) == [(1, 0, 1, 0)]
#guard
  let sc := Kernel.NameScope.of fixtureParams l3Fixture memberProgram Kernel.bundleModule constructedFile memberRoot
  let c := gCall (some "run")
  match Kernel.groupTarget sc (some 0) c.site c.callee,
      Kernel.typeCallee sc (some 0) c.callee c.member c.site, FullArguments.read sc (some 0) c.site c.bare with
  | some (.iface ..), .ok (some (.member _ _ "run")), some [.constant (.param 0)] => true
  | _, _, _ => false

example : ConstApplication
    (Kernel.NameScope.of fixtureParams l3Fixture memberProgram Kernel.bundleModule constructedFile memberRoot)
    1 0 (some 0) (cat 40 48) .typeName (here "G") [[.const { left := .name "m" }]] :=
  ⟨_, [], [.const { left := .name "m" }], [], rfl, rfl, rfl, .inr ⟨rfl, rfl, .inl rfl⟩⟩

-- The parameter type of a function formal's signature is a type name
-- too, which admits no interface [TYPE-5]. The application's item, the
-- introduction's binder, still expands.
#guard VerdictInputs.sourceRecords fnFormal &&
  VerdictInputs.reports fixtureParams l3Fixture fnFormal == some [(.resolution, interfaceAsType)]
#guard !(slotsOf fixtureParams l3Fixture fnFormal "f").isEmpty
#guard (FullArguments.read
  (Kernel.NameScope.of fixtureParams l3Fixture fnFormal Kernel.bundleModule constructedFile fnFormalDecl)
  none (cat 20 30) [[.const { left := .name "m" }]]).isSome

example : ConstApplication
    (Kernel.NameScope.of fixtureParams l3Fixture fnFormal Kernel.bundleModule constructedFile fnFormalDecl)
    1 0 none (cat 20 30) .typeName (here "G") [[.const { left := .name "m" }]] :=
  ⟨_, [], [.const { left := .name "m" }], [], rfl, rfl, rfl, .inr ⟨rfl, rfl, .inl rfl⟩⟩

/-! Function formal signatures and interface members with an interface,
a binding and an ordinary type at the head of a signature type. -/

private def iIface := ifaceView "I" [] (cat 2 4)
private def bBinding := bindingView "B" "I" [] [] (cat 4 6)
private def pIface := ifaceView "P" [] (cat 6 9) [{ name := "X" }]
private def pIntro : Generic := { name := "P", kind := "interface", group := some (here "P"), binders := ["Y"] }

private def withSig (decls : List DeclView) (generics : List Generic) (sig : FnSigW) : Program :=
  let fn := fnView "f" (pureSig (generics ++ [{ name := "cb", kind := "fn", fnSig := some sig }]) [] unitResult)
    unitBody (cat 20 30)
  constructed (decls.map ItemView.decl ++
    [.decl fn, .decl (mainView [exitWith "0" (cat 60 90)] (cat 50 59))])

private def withHeader (decls : List DeclView) (header : Sig) : Program :=
  let fn := fnView "f" header unitBody (cat 20 30)
  constructed (decls.map ItemView.decl ++
    [.decl fn, .decl (mainView [exitWith "0" (cat 60 90)] (cat 50 59))])

private def withMember (decls : List DeclView) (sig : FnSigW) : Program :=
  constructed (decls.map ItemView.decl ++
    [.decl (ifaceView "H" [{ name := "run", sig, site := cat 12 18 }] (cat 10 19)),
     .decl (mainView [exitWith "0" (cat 60 90)] (cat 50 59))])

private def paramSig (ty : TyW) : FnSigW :=
  { params := [{ name := "x", ty }], results := unitResult, row := [.lit "pure"] }
private def resultSig (ty : TyW) : FnSigW := { results := [{ name := "r", ty }], row := [.lit "pure"] }
private def boxP : TyW := tyN "Box" [tyN "P" [tyN "Y"]]

private def signatureProbes : List (String × Program) :=
  [("formal parameter interface", fnFormal),
   ("formal result interface", withSig [gIface] [intro] (resultSig gm)),
   ("formal parameter binding", withSig [iIface, bBinding] [] (paramSig (tyN "B"))),
   ("formal parameter ordinary", withSig [] [] (paramSig (tyP "u8"))),
   ("formal parameter forwarded", withSig [pIface] [pIntro] (paramSig boxP)),
   ("member parameter binding", withMember [iIface, bBinding] (paramSig (tyN "B"))),
   ("member parameter ordinary", withMember [] (paramSig (tyP "u8"))),
   ("parameter binding", withHeader [iIface, bBinding] (pureSig [] [{ name := "x", ty := tyN "B" }] unitResult)),
   ("parameter forwarded", withHeader [pIface] (pureSig [pIntro] [{ name := "x", ty := boxP }] unitResult))]

private def bindingAsType (site : Site) : Rejection :=
  { rule := "TYPE-5", site, payload := ["condition 1", "B", "type name", "generic type", "nominal type", "binding"] }

-- Each signature type of a function formal or a member is a type name:
-- an interface or a binding at its head is refused at its root's site, as
-- at a parameter of the declaration. An ordinary type, and an interface
-- application written as a type argument, are not.
#guard signatureProbes.all fun (_, p) => VerdictInputs.sourceRecords p
#guard signatureProbes.map (fun (_, p) => VerdictInputs.reports fixtureParams l3Fixture p) ==
  [some [(.resolution, interfaceAsType)], some [(.resolution, interfaceAsType)],
   some [(.resolution, bindingAsType (cat 20 30))], some [], some [],
   some [(.resolution, bindingAsType (cat 12 18))], some [],
   some [(.resolution, bindingAsType (cat 20 30))], some []]

/-- `module.wfm` declares `public interface G<const k: u64> {}` and
`public fn f<declared>(x: declared) -> r: unit pure;`, and `main.wf`
defines `fn f<name>(x: name) -> r: unit pure { body return unit; }`. When
`applied`, both generic lists end in `interface I: G<m>` and both
parameter types are applied to `m`. -/
private def definitionOf (declared name : String) (applied : Bool := false) (body : List StmtW := []) :
    Program × DeclView :=
  let m : TyW := [.const { left := .name "m" }]
  let intro : List Generic := if applied then [{ name := "I", kind := "interface", group := some (here "G"), binders := ["m"] }] else []
  let sig (n : String) : Sig := pureSig ({ name := n } :: intro) [{ name := "x", ty := tyN n (if applied then [m] else []) }] unitResult
  let decl : DeclView := { kind := .func, name := "f", isPublic := true, doc := true, header := sig declared, site := ⟨rootIface, 130, 170⟩ }
  let ret := stmt (.ret [.atom (lit "unit" "" ⟨rootMain, 52, 56⟩)]) ⟨rootMain, 51, 57⟩
  let defn : DeclView := fnDef "f" rootMain 10 30 (body ++ [ret]) (sig name)
  let g : DeclView := { ifaceView "G" [] ⟨rootIface, 116, 128⟩ [{ name := "k", kind := "const", ty := tyP "u64" }] with isPublic := true }
  (moduleProgram [[]] [rootMain, rootIface, graphFile] (mainGraph "main" false)
    [(rootMain, { items := caseAliases ⟨rootMain, 0, 1⟩ ⟨rootMain, 1, 2⟩ ++ [.decl defn, .decl (mainView [exitWith "0" ⟨rootMain, 80, 110⟩] ⟨rootMain, 70, 79⟩)] }),
     (rootIface, { items := (rootInterface rootIface).items ++ [.decl g, .decl decl] })], defn)

private def twoLets : List StmtW :=
  [stmt (.letE "v" (.atom (lit "1" "u8" ⟨rootMain, 36, 40⟩))) ⟨rootMain, 32, 40⟩,
   stmt (.letE "v" (.atom (lit "2" "u8" ⟨rootMain, 45, 49⟩))) ⟨rootMain, 41, 50⟩]

/-- `main.wf` defines `fn h<G, interface I: G<m>>(x: G<m>) -> r: unit pure
{ return unit; }`, which `module.wfm` does not declare, beside
`module.wfm`'s `public interface G<const k: u64> {}`. -/
private def privateShadow : Program × DeclView :=
  let m : TyW := [.const { left := .name "m" }]
  let intro : Generic := { name := "I", kind := "interface", group := some (here "G"), binders := ["m"] }
  let ret := stmt (.ret [.atom (lit "unit" "" ⟨rootMain, 52, 56⟩)]) ⟨rootMain, 51, 57⟩
  let h : DeclView := fnDef "h" rootMain 10 30 [ret]
    (pureSig [{ name := "G" }, intro] [{ name := "x", ty := tyN "G" [m] }] unitResult)
  let g : DeclView := { ifaceView "G" [] ⟨rootIface, 116, 128⟩ [{ name := "k", kind := "const", ty := tyP "u64" }] with isPublic := true }
  (moduleProgram [[]] [rootMain, rootIface, graphFile] (mainGraph "main" false)
    [(rootMain, { items := caseAliases ⟨rootMain, 0, 1⟩ ⟨rootMain, 1, 2⟩ ++ [.decl h, .decl (mainView [exitWith "0" ⟨rootMain, 80, 110⟩] ⟨rootMain, 70, 79⟩)] }),
     (rootIface, { items := (rootInterface rootIface).items ++ [.decl g] })], h)

private def definitionProbes : List (String × Program × DeclView) :=
  [("definition shadows", definitionOf "T" "G"), ("both shadow", definitionOf "G" "G"),
   ("neither", definitionOf "T" "T"), ("definition redeclares", definitionOf "T" "T" false twoLets),
   ("applied, definition shadows", definitionOf "T" "G" true), ("applied, neither", definitionOf "T" "T" true),
   ("private, shadows", privateShadow)]

/-- A report's stage, rule, file, start and condition. -/
private abbrev Shown := String × String × String × Nat × Option String

private def shownReport (x : Stage × Rejection) : Shown :=
  (reprStr x.1, x.2.rule, x.2.site.file.2, x.2.site.start, x.2.payload.head?)

private def row (stage rule file : String) (start : Nat) (cond : String) : Shown :=
  (s!"Kernel.Modules.Stage.{stage}", rule, file, start, some cond)

private def roles (pd : Program × DeclView) : Option String × Bool :=
  let (p, d) := pd
  let sc := Kernel.NameScope.of fixtureParams l3Fixture p rootMod rootMain d
  ((Kernel.lookup sc (Kernel.typeNameUse (here "G") none d.site)).toOption.map Kernel.Found.key,
    (Kernel.groupTarget sc none d.site (here "G")).isSome)

-- In every probe the interface `G` is a group target of the definition's
-- scope. Where the definition's own generic is also spelled `G`, the type
-- name lookup finds that generic.
#guard definitionProbes.all fun (_, pd) => VerdictInputs.sourceRecords pd.1
#guard definitionProbes.map (fun (_, pd) => ((roles pd).1.isSome, (roles pd).2)) ==
  [(true, true), (true, true), (false, true), (false, true), (true, true), (false, true), (true, true)]

-- TYPE-6 judges the locals of a function definition, a declared one's
-- included: a generic that shadows the interface is refused by condition 5
-- in either record, and a second `let v` in one block by condition 4.
private def definitionReports : List (List Shown) :=
  [[row "inventory" "TYPE-6" "main.wf" 10 "condition 5", row "semantic" "FN-3" "main.wf" 10 "condition 3"],
   [row "inventory" "TYPE-6" "module.wfm" 130 "condition 5", row "inventory" "TYPE-6" "main.wf" 10 "condition 5",
    row "semantic" "FN-3" "module.wfm" 130 "condition 3", row "semantic" "FN-3" "main.wf" 10 "condition 3"],
   [],
   [row "inventory" "TYPE-6" "main.wf" 41 "condition 4"],
   [row "interfaceCorrespondence" "MOD-15" "main.wf" 10 "parameter 1",
    row "inventory" "TYPE-6" "main.wf" 10 "condition 5", row "semantic" "FN-2" "module.wfm" 130 "condition 1"],
   [row "semantic" "FN-2" "module.wfm" 130 "condition 1", row "semantic" "FN-2" "main.wf" 10 "condition 1"],
   [row "inventory" "TYPE-6" "main.wf" 10 "condition 5"]]

#eval show IO Unit from do
  let shown := definitionProbes.map fun (name, pd) =>
    (name, ((VerdictInputs.reports fixtureParams l3Fixture pd.1).getD []).map shownReport)
  unless shown.map (·.2) == definitionReports do
    throw (IO.userError (toString shown))

/-- `fn f<T, const k: u64>() -> r: unit pure` called as `f::<Run<u8>, 3>()`,
or `struct Wrap<T, const k: u64> { v: u8 }` constructed as
`Wrap<Run<u8>, 3>(v: 1_u8)`: a run written whole as a type argument. -/
private def runArgument (construct : Bool) : Program :=
  let items := [tyN "Run" [tyP "u8"], [.const three]]
  let call : CallW := if construct then
      { callW (here "Wrap") (cat 62 70) [("v", lit "1" "u8" (cat 66 69))] with bare := items }
    else callW (here "f") (cat 62 70) [] items
  let generics : List Generic := [{ name := "T" }, { name := "k", kind := "const", ty := tyP "u64" }]
  let fn := fnView "f" { generics, results := [{ name := "r", ty := tyP "unit" }], row := [.lit "pure"] }
    [stmt (.ret [.atom (lit "unit" "" (cat 32 36))]) (cat 31 37)] (cat 20 30)
  constructed
    [.decl { kind := .struct, name := "Wrap", site := cat 10 19,
             header := { generics },
             fields := [{ name := "v", ty := tyP "u8", site := cat 14 18 }] },
     .decl fn,
     .decl (mainView [stmt (.letE "v" (.call call)) (cat 61 71), exitWith "0" (cat 72 90)] (cat 50 59))]

#guard [false, true].all fun construct => VerdictInputs.sourceRecords (runArgument construct)
#guard [false, true].all fun construct => !VerdictInputs.judgedClean (runArgument construct)
#guard [false, true].all fun construct =>
  let p := runArgument construct
  (Kernel.moduleDecls p Kernel.bundleModule).any fun (f, d) =>
    let sc := Kernel.NameScope.of fixtureParams l3Fixture p Kernel.bundleModule f d
    d.name == "main" && d.writtenCalls.any fun (i, c) =>
      let items := if construct then c.bare else c.targs
      c.site == cat 62 70 && items == [tyN "Run" [tyP "u8"], [.const three]] &&
        (FullArguments.read sc (some i) c.site items).isNone
#guard [false, true].all fun construct =>
  (VerdictInputs.reports fixtureParams l3Fixture (runArgument construct)).any fun rs =>
    rs.any fun (_, r) => r.rule == "TYPE-8" && r.site == cat 62 70

-- `Slots<Array<u8, 3>>` omits the runtime capacity of `Slots`. The omission
-- leaves the array's length at index 1 of its own list.
#guard
  let p := constructed
    [.decl { holderDecl [] with
       fields := [{ name := "x", ty := tyN "Box" [tyN "Slots" [tyN "Array" [tyP "u8", [.const three]]]],
                    site := cat 20 30 }] },
     .decl (mainView [exitWith "0" (cat 60 90)] (cat 50 59))]
  VerdictInputs.sourceRecords p && VerdictInputs.clean fixtureParams l3Fixture p &&
    (slotsOf fixtureParams l3Fixture p "Holder").map (fun a => (a.head, a.position, a.receiver)) ==
      [(2, 1, some Kernel.Ty.u64)]

-- FN-2 reports a const argument of a type parameter, and of the run a
-- reference names, whose one argument is a type.
#guard VerdictInputs.sourceRecords (paramHead [[.const three]])
#guard reportsRule (paramHead [[.const three]]) "FN-2"
#guard
  let p := withFn (pureSig [] [{ name := "r", kind := "&", ty := tyN "Run" [[.const three]] }] unitResult)
  VerdictInputs.sourceRecords p && reportsRule p "FN-2"

end Heads

/-! ## A member construction of the paged run's name

`let s = Run::v();` names the prelude's `Run`, which has no inventory row
and so no header. TYPE-5's condition 8 rejects it, so a program that passes
the argument checks holds no such construction. -/
namespace RunMember

private def call : CallW := callW (here "Run") (cat 40 50) (member := some "v")

private def body : DeclView :=
  mainCalling [stmt (.letE "s" (.call call)) (cat 40 51)]

private def prog : Program := constructed [.decl body]

private def mainScope : Kernel.NameScope :=
  Kernel.NameScope.of fixtureParams l3Fixture prog Kernel.bundleModule constructedFile body

#guard !argumentsPass fixtureParams l3Fixture prog
#guard (Kernel.L3.nominalHeader mainScope (.prelude "Run")).isNone
#guard match runProbe prog with
  | .reject r => r.rule == "TYPE-5" && r.site == cat 40 50 && r.payload == ["condition 8", "Run", "v"]
  | _ => false

-- With a const argument, `let x = Run<3>::V();` is an application whose
-- head declares no parameter to receive it (#1385). TYPE-5's condition 8
-- rejects it, and that is its one report. The control names a variant of an
-- enum with a const parameter.
private def chosen : DeclView :=
  { kind := .enum, name := "Chosen", site := cat 21 22,
    header := { generics := [{ kind := "const", name := "k", ty := tyP "u64" }] },
    variants := ["V"] }

private def constProg (name : String) (arg : TyW := [.const three]) : Program :=
  CallHeads.program { callW (here name) (cat 50 75) (member := some "V") with bare := [arg] } [] [chosen]

private def constReads (name : String) (arg : TyW) (value : Kernel.CArg) (receiver : Option Kernel.Ty) : Bool :=
  let p := constProg name arg
  (Kernel.moduleDecls p Kernel.bundleModule).any fun (f, d) =>
    let sc := Kernel.NameScope.of fixtureParams l3Fixture p Kernel.bundleModule f d
    d.name == "f" &&
    (match Kernel.L3.FullArguments.read sc (some 0) (cat 50 75) [arg] with
     | some [.constant c] => c == value
     | _ => false) &&
    (d.constSlots sc).map (fun a => (a.head, a.position, a.receiver)) == [(0, 0, receiver)]

private def undeclared (p : Program) : Bool :=
  (VerdictInputs.reports fixtureParams l3Fixture p).any fun rs =>
    rs.map (fun (_, r) => (r.rule, r.payload)) == [("TYPE-5", ["condition 8", "Run", "V"])]

#guard VerdictInputs.sourceRecords (constProg "Chosen")
#guard VerdictInputs.clean fixtureParams l3Fixture (constProg "Chosen")
#guard constReads "Chosen" [.const three] (.lit 3) (some Kernel.Ty.u64)
#guard VerdictInputs.sourceRecords (constProg "Run")
#guard undeclared (constProg "Run")
#guard constReads "Run" [.const three] (.lit 3) none
#guard VerdictInputs.sourceRecords (constProg "Run" CallHeads.symbolic)
#guard undeclared (constProg "Run" CallHeads.symbolic)
#guard constReads "Run" CallHeads.symbolic (.param 0) none

example (d : DeclView) (j : Nat) (ty : Kernel.Ty) :
    ¬ Kernel.L3.ReceivesConst
      (Kernel.NameScope.of fixtureParams l3Fixture (constProg "Run") Kernel.bundleModule constructedFile d)
      .typeName (here "Run") j ty := by
  have target : resolvePath fixtureParams (constProg "Run") Kernel.bundleModule constructedFile
      .typeName (here "Run") = some (.prelude "Run" .typeName) := rfl
  have absent : (Kernel.Prelude.decls.any fun x => x.1 == Kernel.DeclId.prelude "Run") = false := rfl
  unfold Kernel.L3.ReceivesConst
  simp only [Kernel.NameScope.of, target,
    show (Kernel.Modules.Domain.typeName == Kernel.Modules.Domain.typeName) = true from rfl, ↓reduceIte]
  rintro ⟨decl, mem, _⟩
  have found : (Kernel.Prelude.decls.any fun x => x.1 == Kernel.DeclId.prelude "Run") = true :=
    List.any_eq_true.mpr ⟨_, mem, by simp⟩
  rw [absent] at found
  cases found

-- `Run::V::<3>()` writes the argument after the member, where TYPE-5
-- admits none. `Run` has no header, so condition 8 gives its one report,
-- and the list's head, the type name `Run`, is no callable.
private def extraProg (name : String) (arg : TyW := [.const three]) : Program :=
  CallHeads.program (callW (here name) (cat 50 75) [] [arg] (some "V")) [] [chosen]

#guard VerdictInputs.sourceRecords (extraProg "Run")
#guard undeclared (extraProg "Run")
#guard !argumentsPass fixtureParams l3Fixture (extraProg "Run")
#guard (slotsOf fixtureParams l3Fixture (extraProg "Run") "f").map
  (fun a => (a.head, a.position, a.receiver)) == [(0, 0, none)]
#guard !VerdictInputs.clean fixtureParams l3Fixture (extraProg "Chosen")

example (d : DeclView) (pt : Kernel.Point) (s : Site) :
    ¬ Kernel.L3.ConstHeadAgrees
      (Kernel.NameScope.of fixtureParams l3Fixture (extraProg "Run") Kernel.bundleModule constructedFile d)
      pt s .callable (here "Run") := by
  have target : resolvePath fixtureParams (extraProg "Run") Kernel.bundleModule constructedFile
      .callable (here "Run") = none := rfl
  rintro ⟨t, cls, found, _⟩
  simp only [Kernel.NameScope.of, target] at found
  cases found

-- `Picked<3>()` constructs through an alias of a variant. MOD-4 refuses
-- the alias, since the enum has a const parameter.
private def picked : Program :=
  let c : CallW := { callee := here "Picked", bare := [[.const three]], site := mainAt 70 80 }
  let fn := fnView "f" { results := [{ name := "r", ty := tyP "unit" }], row := [.lit "pure"] }
    [letCall "x" c (mainAt 62 81), retAtom (lit "unit" "" (mainAt 90 94)) (mainAt 83 95)] (mainAt 50 61)
  moduleProgram [[]] [rootMain, rootIface, graphFile] { rows := [row [] []] }
    [(rootIface, {}), (rootMain, { items := [
      pathAlias "Picked" true ["Chosen", "V"] rootMain 0 26,
      .decl { chosen with site := mainAt 27 49 }, .decl fn] })]

#guard VerdictInputs.sourceRecords picked
#guard (VerdictInputs.reports fixtureParams l3Fixture picked).any fun rs =>
  rs.any fun (stage, r) => stage == .inventory && r.rule == "MOD-4"

-- A head that names a variant receives no argument.
example (sc : Kernel.NameScope) (q : Path) (r : DeclRef) (e : DeclView) (v : String) (j : Nat) (ty : Kernel.Ty)
    (target : resolvePath sc.pr sc.p sc.m sc.f .typeName q = some (.variant r e v)) :
    ¬ Kernel.L3.ReceivesConst sc .typeName q j ty := by
  simp [Kernel.L3.ReceivesConst, target]

end RunMember

/-! ## A type whose interface record its module does not list

A lookup reads the interface record of a registered module directly, and
the inventory reads the records the module lists. Where the host holds no
file of that name, `Shape(size: 1_u8)` resolves to a struct with no header,
though every argument check passes. `ConstructionHeaders` takes
`InterfacesRecorded` for this reason, which every source program gives. -/
namespace UnlistedInterface

open Kernel.Modules.Fixtures.VerdictInputs (vectorFile vectorMod)

private def call : CallW := callW (here "Shape") (cat 40 60) [("size", lit "1" "u8" (cat 50 54))]

private def body : DeclView :=
  mainCalling [stmt (.letE "s" (.call call)) (cat 40 61)]

private def prog (listed : Bool) : Program :=
  let shape : DeclView :=
    { kind := .struct, name := "Shape", isPublic := true, site := ⟨vectorFile, 0, 30⟩,
      fields := [{ name := "size", ty := tyP "u8", isPublic := true, site := ⟨vectorFile, 15, 23⟩ }] }
  let p := bundleProgram constructedFile
    { items := caseAliases (cat 0 1) (cat 1 2) ++
        [.aliasItem { name := "Shape", upper := true, path := stdP ["collections", "vector", "Shape"], site := cat 2 3 },
         .decl body] }
    [(vectorFile, { items := [.decl shape] })]
  if listed then p
  else { p with host := { p.host with files := p.host.files.filter (· != vectorFile) } }

private def mainScope (listed : Bool) : Kernel.NameScope :=
  Kernel.NameScope.of fixtureParams l3Fixture (prog listed) Kernel.bundleModule constructedFile body

private def shapeId : Kernel.DeclId := .program vectorMod "Shape"

#guard [true, false].all fun listed =>
  argumentsPass fixtureParams l3Fixture (prog listed) &&
    Kernel.L3.SourceRecord.interfaceRecorded (prog listed) vectorMod == listed &&
    (Kernel.L3.nominalHeader (mainScope listed) shapeId).isSome == listed

example : ¬ Kernel.L3.ConstructionKnown (mainScope false) := by
  intro known
  have first : (0, call) ∈ (mainScope false).d.writtenCalls :=
    List.mem_of_getElem? (l := (mainScope false).d.writtenCalls) (i := 0) (a := (0, call)) (by rfl)
  have h := known call.site shapeId []
    ⟨some 0, call, .inl ⟨0, rfl, first⟩, rfl, ⟨none, by rfl⟩, .nil _ _ _⟩
  have noHeader : (Kernel.L3.nominalHeader (mainScope false) shapeId).isSome = false := by rfl
  rw [noHeader] at h
  cases h

end UnlistedInterface

end Kernel.Modules.Fixtures.ConstSources
