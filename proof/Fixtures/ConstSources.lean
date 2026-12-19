import Fixtures.Chapter6
import Fixtures.VerdictInputs
import Whitefoot.TypeProof.ArgumentChecks
import Whitefoot.TypeProof.ConstSources
import Whitefoot.TypeProof.FullArguments
import Whitefoot.TypeProof.Subst

/-!
# Programs at the edge of where const arguments come from

The coverage claim of `ConstArgumentSources` ranges over arbitrary record
views, including views the parser never forms. Several examples satisfy
the sufficient conditions for `L3.ArgumentsPass` below. Separate controls
check the kind of a const formal's type argument, the effect of extra
prelude classes and the two lookups of a binding's interface (#1261, #1270).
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

/-- No initializers, entries or raw function arguments. Check binding
targets and the qualified-name premise at every type name. -/
private def simpleNames (sc : Kernel.NameScope) : Bool :=
  sc.d.initializerCalls.isEmpty && (sc.d.bindsTo.all fun b => hasInterface sc b.1) &&
  (Kernel.L3.rawTokens sc.d).isEmpty && sc.d.entries.isEmpty &&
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
  · simp [entries]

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

namespace BindingScope
open Kernel.L3
open Kernel.Modules.Fixtures.VerdictInputs (boxedBinding mvFile vsite boxProgram boxBinding)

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

set_option maxRecDepth 4096 in
private theorem written (valid : Bool) :
    ItemAt (context valid iface) none member.site (tyN "T") (.typeParam 0) := by
  refine ⟨[.typeParam 0], ?_, List.mem_cons_self ..⟩
  exact .atom _ _ _ (tyN "T") (.param 0) (.typeParam 0)
    (by intro q k rest eq; cases eq; rfl) rfl (by intro _ _ _ h; cases h) rfl

set_option maxRecDepth 4096 in
example : MemberUse (context false (caller false)) (caller false).site (.typeParam 1) :=
  ⟨rfl, 0, param false, rfl, .decl Kernel.bundleModule "I", context false iface, rfl,
    member, List.mem_cons_self .., tyN "T", .typeParam 0, List.mem_cons_self .., written false, rfl⟩

set_option maxRecDepth 4096 in
example : ¬ UseBindings (context false (caller false)) (caller false).site (.typeParam 1) := by
  intro h
  have valid := (h.member rfl 0 (param false) (.decl Kernel.bundleModule "I") (context false iface)
    rfl rfl member (List.mem_cons_self ..) (tyN "T") (List.mem_cons_self ..)
    (.typeParam 0) (written false) rfl).1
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

example : ¬ Scoped 0 0 (.named (.prelude "Box") [.param 0] []) := by
  intro h
  exact Nat.lt_irrefl 0 (h.1 0 (List.mem_cons_self ..))

example : Scoped 0 0 (.named (.prelude "Box") [.int 8 false] []) := by
  rw [scoped_named]
  simp [Scoped, Ty.paramsIn, Ty.withArgs]

private def boxDecl (generic : Bool) (i : Nat) : DeclView :=
  ((boxedBinding generic).view mvFile).decls.getD i default

private def boxScope (generic : Bool) := receiver generic (boxDecl generic 2)
private def boxItems := [tyN "Box" [tyN "B"]]

set_option maxRecDepth 4096 in
example : ¬ ClosedBindings (boxScope true) none (vsite 56 70) boxItems := by
  intro closed
  have selected : SelectsBinding (boxScope true) none (vsite 56 70) boxItems
      (.decl Kernel.bundleModule "B") (boxDecl true 1) (receiver true (boxDecl true 1)) :=
    ⟨_, List.mem_cons_self .., here "B", List.mem_cons_of_mem _ (List.mem_cons_self ..), rfl, rfl⟩
  have empty := closed _ (.here _ _ _ _ _ _ _ selected)
  change [({ name := "T" } : Generic)] = [] at empty
  cases empty

-- The scope premise reads only the binding headers, even in the
-- presence of a generic interface and the fixture's process file.
set_option maxRecDepth 4096 in
example : ClosedBindings (boxScope false) none (vsite 56 70) boxItems := by
  apply closedBindings_of_headers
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
  exact .nominal _ _ _ (here "Box") 0 [] [] (.prelude "Box") [] [] [] rfl rfl rfl (.nil ..)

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
    (typed : Kernel.elabTy (scope d) none s (tyN "Box") = .ok (.named (.prelude "Box") [] [])) :
    Expands (scope d) none s [tyN "Box"] [box] :=
  .nominal _ _ _ (here "Box") 0 [] [] (.prelude "Box") [] [] [] plain rfl typed (.nil ..)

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
      .ok (.target (.prelude "Box" .typeName) .nominalType) := rfl
  have params : Kernel.nominalParams (scope (branch name n)) (here "Box") none =
      [.ty "" .none] := rfl
  simp only [Kernel.typeApplicationFault, found, params, Kernel.expandArgs, Kernel.expandArgsAt,
    List.mapM_nil] <;> rfl

set_option maxRecDepth 4096 in
private theorem branchReport (name : String) (n : Nat) :
    NominalReport (argumentFaults (scope (branch name n))) (pos (branch name n))
      (.prelude "Box") [.ty] [] := by
  refine NominalReport.of_fault (o := pos (branch name n)) (q := here "Box") (items := []) rfl
    ⟨[.name (here "I") 1], [], [], rfl, rfl, .inl (by decide : (1 : Nat) ≠ 0), rfl, rfl,
      boxRead (branch name n) (pos (branch name n)).site rfl rfl⟩ (branchFault name n _)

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
        (Kernel.L3.FullArguments.read sc pt s [Kernel.L3.referentBody sc pt s w]).isNone
#guard constTokensOf shortField "Holder" == [(0, 1)]
#guard (slotsOf fixtureParams l3Fixture shortField "Holder").isEmpty

private def shortScope := Kernel.NameScope.of fixtureParams l3Fixture shortField
  Kernel.bundleModule constructedFile ((shortField.view constructedFile).decls.getD 0 default)

set_option maxRecDepth 4096 in
example : ¬ Kernel.L3.WrittenExpansions shortScope := by
  intro written
  have miss : Kernel.L3.FullArguments.read shortScope none (cat 20 30)
      [[.name (here "Slots") 2, .const one]] = none := rfl
  exact (Kernel.L3.FullArguments.absent.mp miss)
    (written none (cat 20 30) [.name (here "Slots") 2, .const one] (.inl (List.mem_cons_self ..)))

#guard argumentsPass fixtureParams l3Fixture bareField
#guard constTokensOf bareField "Holder" == [(0, 0)]
#guard (slotsOf fixtureParams l3Fixture bareField "Holder").isEmpty

/-! ## A const in an application of a nominal that takes a type -/

/-- Keep `fn f<const N: Foo<3>>() -> r: unit pure` fixed and vary only
the parameter that `Foo` declares. -/
private def fooApplication (formal : Generic) : Program :=
  constructed
    [.decl { kind := .struct, name := "Foo", generic := true, header := { generics := [formal] },
             site := cat 10 20 },
     .decl (fnView "f"
       { generics := [{ name := "N", kind := "const", ty := tyN "Foo" [[.const three]] }],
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

-- Chapter 6's argument checks pass, and the slot of `3` has no receiving
-- const parameter: an operation family is no function a function argument's
-- lookup admits.
#guard argumentsPass fixtureParams l3Fixture opWithConst
#guard (slotsOf fixtureParams l3Fixture opWithConst "main").any fun a =>
  a.value == three && a.position == 2 && a.receiver.isNone

/-! ## Extra prelude classes and the final receiver -/

/-- Parameters whose prelude declares no `Slots`, and part L3's parameters
whose extra prelude names give `Slots` as a nominal type. -/
def prelNoSlots : Params := { fixtureParams with prel := fixtureParams.prel.filter (·.1 != "Slots") }
def l3SlotsExtra : Kernel.L3Params := { l3Fixture with prelExtra := ("Slots", .nominalType) :: l3Fixture.prelExtra }

/-- `struct Holder { x: Slots<u8, 3> }`. -/
def slotsField := holder (tyN "Slots" [tyP "u8", [.const three]])

-- An extra nominal class alone cannot introduce a target (#1278).
#guard !(argumentsPass prelNoSlots l3SlotsExtra slotsField)
#guard slotsField.unitModules.all fun m => (Kernel.moduleDecls slotsField m).all fun (f, _) =>
  (Kernel.Modules.resolvePath prelNoSlots slotsField m f .typeName (here "Slots")).isNone

#guard (slotsOf prelNoSlots l3SlotsExtra slotsField "Holder").map
  (fun a => (a.token, a.value, a.receiver)) == [(2, three, none)]
#guard (Kernel.moduleDecls slotsField Kernel.bundleModule).any fun (f, d) =>
  let sc := Kernel.NameScope.of prelNoSlots l3SlotsExtra slotsField Kernel.bundleModule f d
  d.name == "Holder" && (Kernel.L3.argumentFaults sc).any (fun (_, r) => r.rule == "TYPE-5")

-- The same signature is available in both cases. Only the callable
-- declaration gives apply a function class, even with the extra entry (#1269).
private def valueOnly : Params := { fixtureParams with prel := ("apply", .value) :: fixtureParams.prel }
private def extraFunction : Kernel.L3Params :=
  { l3Fixture with
    prelExtra := ("apply", .function) :: l3Fixture.prelExtra
    prelSig := fun n => if n == "apply" then
      some { generics := [{ name := "k", kind := "const", ty := tyP "u64" }] }
      else l3Fixture.prelSig n }

private def valueCall : Program :=
  constructed [.decl (mainView
    [stmt (.call (callW (here "apply") (cat 30 40) [] [[.const three]])) (cat 29 41),
     exitWith "0" (cat 60 90)] (cat 20 28))]

#guard !(argumentsPass valueOnly extraFunction valueCall)
#guard (Kernel.prelClasses valueOnly extraFunction "apply") == [.namedConst]
#guard (Kernel.Modules.resolvePath valueOnly valueCall Kernel.bundleModule constructedFile
  .callable (here "apply")).isNone
#guard (slotsOf valueOnly extraFunction valueCall "main").map
  (fun a => (a.position, a.value, a.receiver)) == [(0, three, none)]
#guard (Kernel.moduleDecls valueCall Kernel.bundleModule).any fun (f, d) =>
  let sc := Kernel.NameScope.of valueOnly extraFunction valueCall Kernel.bundleModule f d
  d.name == "main" && (Kernel.L3.argumentFaults sc).any fun (stage, r) =>
    stage == .resolution && r.rule == "OP-7" && r.site == cat 30 40

private def callableOnly : Params := { fixtureParams with prel := ("apply", .callable) :: fixtureParams.prel }

#guard argumentsPass callableOnly extraFunction valueCall
#guard (slotsOf callableOnly extraFunction valueCall "main").map
  (fun a => (a.position, a.value, a.receiver)) == [(0, three, some Kernel.Ty.u64)]
#guard match resolvePath callableOnly valueCall Kernel.bundleModule constructedFile .callable (here "apply") with
  | some (.prelude "apply" .callable) => true
  | _ => false

/-! ## A type parameter and an interface alias at the receiving head -/

namespace AliasHead

open Kernel.L3

private def iface := ifaceView "I" [] (cat 6 9) [{ name := "n", kind := "const", ty := tyP "u8" }]
private def arg : ConstW := { left := .name "m" }
private def items : List TyW := [[.const arg]]
private def owner : DeclView :=
  { kind := .struct, name := "Holder", generic := true, site := cat 10 40,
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
def namedBinder : Program :=
  constructed
    [.decl { kind := .struct, name := "m", site := cat 3 5 },
     .decl (ifaceView "G" [] (cat 6 9) [{ name := "n", kind := "const", ty := tyP "u64" }]),
     .decl { kind := .struct, name := "Holder", generic := true, site := cat 10 40,
             header := { generics := [{ name := "G", kind := "interface", group := some (here "G"),
                                        binders := ["m"] }] },
             fields := [{ name := "x", ty := tyN "Slots" [tyP "u8", tyN "G" [tyN "m"]], site := cat 20 30 }] },
     .decl (mainView [exitWith "0" (cat 60 90)] (cat 50 59))]

#guard argumentsPass fixtureParams l3Fixture namedBinder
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
     .decl { kind := .struct, name := "Tag", generic := true, site := cat 15 19,
             header := { generics := [{ name := "k", kind := "const", ty := tyP "u8" }] } },
     .decl { kind := .struct, name := "Holder", site := cat 20 40,
             fields := [{ name := "x", ty := tyN "Tag" [tyN "B"], site := cat 25 35 }] },
     .decl (mainView [exitWith "0" (cat 60 90)] (cat 50 59))]

private def boundField := boundFieldWith {}

private def extraI : Kernel.L3Params :=
  { l3Fixture with prelExtra := ("I", .nominalType) :: l3Fixture.prelExtra }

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

-- The extra nominal class supplies neither a second target (#1278)
-- nor a prelude conflict in the inventory (#1269).
#guard bindingWidths extraI == some (1, 1)
#guard (slotsOf fixtureParams extraI boundField "Holder").map
  (fun a => (a.position, a.token, a.source.d.name, a.origin, a.value, a.receiver)) ==
  [(0, 1, "B", (0, 1), three, some Kernel.Ty.u8)]
#guard (Kernel.prelClasses fixtureParams extraI "I").isEmpty
#guard (Kernel.type6Inventory fixtureParams extraI boundField Kernel.bundleModule).isEmpty

-- A local type parameter still competes with the interface. This tests
-- local expansion alone, since the inventory rejects the shadowing.
private def shadowedI := boundFieldWith { generics := [{ name := "I" }] }

#guard bindingWidths l3Fixture shadowedI == some (2, 0)
#guard (slotsOf fixtureParams l3Fixture shadowedI "Holder").isEmpty
#guard (Kernel.type6Inventory fixtureParams l3Fixture shadowedI Kernel.bundleModule).any fun r =>
  r.rule == "TYPE-6" && r.payload.take 2 == ["condition 5", "I"]

/-! ## Direct, forwarded and repeated bound arguments of one application -/

namespace Complete

open Kernel.L3

private def wide : DeclView :=
  ifaceView "I" [] (cat 2 9) [{ name := "n", kind := "const", ty := tyP "u16" }]

private def large : ConstW := { left := .num 256 }
private def bound := bindingView "B" "I" [[.const large]] [] (cat 10 19)

private def pack : DeclView :=
  { kind := .struct, name := "Pack", generic := true, site := cat 20 29,
    header := { generics := ["a", "b", "c", "d"].map fun n =>
      { name := n, kind := "const", ty := tyP "u8" } } }

private def introI : Generic :=
  { name := "I", kind := "interface", group := some (here "I"), binders := ["m"] }

private def forwarded : List TyW := [[.const { left := .name "m" }]]
private def items : List TyW := [[.const one], tyN "I" forwarded, tyN "B", tyN "B"]

private def owner : DeclView :=
  { kind := .struct, name := "Owner", generic := true, site := cat 30 80,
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
    (args := [[.const large]]) (before := [(constructedFile, wide)])
    (after := [(constructedFile, pack), (constructedFile, owner)])
    rfl rfl rfl ⟨ref "I", wide, .interface, rfl, rfl⟩ rfl
    (.ordinary (by intro q k ts eq; cases eq) .nil) h

example : ConstSourceInputs (scope owner) none (constDeclarations program) items := by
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

example : Expands (scope owner) none (cat 40 70) items
    [.constant (.lit 1), .constant (.param 0), .constant (.lit 256), .constant (.lit 256)] :=
  .append _ _ _ _ _ [.constant (.lit 1)] [.constant (.param 0), .constant (.lit 256), .constant (.lit 256)]
    (.const _ _ _ one _ rfl)
    (.append _ _ _ _ _ [.constant (.param 0)] [.constant (.lit 256), .constant (.lit 256)]
      (.group _ _ _ (here "I") 1 forwarded.flatten forwarded (ref "I") wide 0 introI rfl rfl rfl)
      (.append _ _ _ _ _ [.constant (.lit 256)] [.constant (.lit 256)] bindingExpansion bindingExpansion))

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
end Kernel.Modules.Fixtures.ConstSources
