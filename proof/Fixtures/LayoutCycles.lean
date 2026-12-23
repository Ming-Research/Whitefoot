import Fixtures.Chapter6Testing
import Whitefoot.TypeProof.ModuleFields
import Whitefoot.ExpansionLimit

/-! # TYPE-2 condition 4 and the module verdict (MOD-8)

The first field on a cycle in source order can be in a dependency's
interface. Only the client's implementation closes the cycle. -/

namespace Kernel.Modules.Fixtures.LayoutCycles

open Kernel.Modules

private def valueSite : Site := ⟨dataIface, 28, 45⟩

private def wrap : DeclView :=
  { kind := .struct, name := "Wrap", isPublic := true, site := ⟨dataIface, 0, 23⟩,
    generic := true, header := { generics := [{ name := "T" }] },
    fields := [{ name := "value", ty := tyN "Option" [tyN "T"], site := valueSite }] }

private def client (cycle : Bool) : Program :=
  let q := pkgP ["data", "Wrap"]
  let ty := WTok.name q 1 :: (if cycle then tyN "S" else tyP "u8")
  let s : DeclView :=
    { kind := .struct, name := "S", site := mainAt 0 10,
      fields := [{ name := "w", ty, site := mainAt 11 33 }] }
  moduleProgram [[], ["data"]] [graphFile, dataIface, rootIface, rootMain]
    { rows := [row ["data"] [], row [] [pkgP ["data"]]] }
    [(dataIface, { items := [.decl wrap] }), (rootIface, {}),
     (rootMain, { items := [.decl s], uses := [useAt rootMain (.path .typeName q) 14 29] })]

private def sId := DeclId.program rootMod "S"
private def wrapId := DeclId.program dataMod "Wrap"

-- The only outgoing step at each of the three instances. Wrap<T> by
-- itself instead reaches T, which has no layout successor.
#guard
  let p := client true
  let inv := Inventory.ofProgram fixtureParams l3Fixture p
  let s := Ty.named sId [] [] []
  let w := fun t => Ty.named wrapId [t] [] []
  p.unitModules == [dataMod, rootMod] && ordinalsOf p dataIface < ordinalsOf p rootMain &&
    layoutFieldSteps inv s == [(w s, some "w")] &&
    layoutFieldSteps inv (w s) == [(s.option, some "value")] &&
    layoutFieldSteps inv s.option == [(s, some "value")] &&
    layoutStepTys inv (w (.param 0)) == [(Ty.param 0).option] &&
    layoutStepTys inv (Ty.param 0).option == [.param 0] &&
    (layoutStepTys inv (.param 0)).isEmpty

#guard
  let sc := NameScope.of fixtureParams l3Fixture (client true) dataMod dataIface wrap
  match lookup sc (typeNameUse (here "Option") none valueSite) with
  | .ok (.target (.prelude "Option" _) _) => true
  | _ => false

#guard ScopeView.of closureScope (client true) dataMod == ScopeView.of closureScope (client false) dataMod
#guard runProbe (client false) == .accept

private def reports (p : Program) (m : ModId) :=
  tagged (chapter6Judgments fixtureParams l3Fixture) p m

#guard (reports (client true) dataMod).isEmpty
#guard match reports (client true) rootMod with
  | [(.semantic, r)] => r.repair.isSome &&
      { r with repair := none } == condRej "TYPE-2" 4 valueSite [sId.text, wrapId.text, "Option"]
  | _ => false

-- TYPE-2 requires a repair even for a direct self-reference.
private def direct : Program :=
  bundleProgram rootMain { items := [.decl
    { kind := .struct, name := "S", site := mainAt 0 10,
      fields := [{ name := "w", ty := tyN "S", site := mainAt 11 16 }] }] }

#guard match reports direct rootMod with
  | [(.semantic, r)] => r.rule == "TYPE-2" && r.site == mainAt 11 16 && r.repair.isSome
  | _ => false

/-! ## How much a check over hand-built records can assume

The first field changes T to Grow<T>. Its recorded site can disagree
with the module supplying the argument, even with complete types. -/

private def completeGrowth (s : Site) : DeclView :=
  { kind := .struct, name := "Grow", site := mainAt 0 12, generic := true,
    header := { generics := [{ name := "T" }] },
    fields := [{ name := "more", ty := tyN "Grow" [tyN "Grow" [tyN "T"]], site := s },
               { name := "value", ty := tyN "T", site := mainAt 40 54 }] }

-- Add an incomplete token stream with an unresolved head.
private def growth (s : Site) : DeclView :=
  let d := completeGrowth s
  { d with fields := d.fields ++
      [{ name := "other", ty := [.name (here "Missing") 1], site := mainAt 55 70 }] }

private def raw (s : Site) := bundleProgram rootMain { items := [.decl (growth s)] }

private def noGrowthFault (p : Program) :=
  p.unitModules.all fun m =>
    (moduleReports fixtureParams l3Fixture p m).all fun x => x.2.rule != "FN-6"

#guard !noGrowthFault (raw (mainAt 13 39))
#guard
  let s := signAt 13 39
  let p := raw s
  let sc := NameScope.of fixtureParams l3Fixture p rootMod rootMain (growth s)
  let inv := Inventory.ofProgram fixtureParams l3Fixture p
  let g := fun t => Ty.named (.program rootMod "Grow") [t] [] []
  p.unitModules == [rootMod] && (type6Inventory fixtureParams l3Fixture p rootMod).isEmpty &&
    !L3.SourceRecord.shape (growth s) && !(L3.argumentFaults sc).isEmpty &&
    layoutStepTys inv (g (.param 0)) == [g (g (.param 0)), .param 0, .unit] &&
    layoutStepTys inv (g (g (.param 0))) == [g (g (g (.param 0))), g (.param 0), .unit] &&
    !(layoutCycles inv (g (.param 0)) 2 [] (g (.param 0))).isEmpty

-- Inspect the complete projected declaration and the uniqueness clauses
-- separately from the incomplete token stream.
#guard
  let inv := Inventory.ofProgram fixtureParams l3Fixture (raw (signAt 13 39))
  let id := DeclId.program rootMod "Grow"
  let g := fun t => Ty.named id [t] [] []
  let ids := inv.decls.map Prod.fst
  let names := ids.map DeclId.text
  ids == (Prelude.decls ++ Host.decls).map Prod.fst ++ [id] &&
    ids.eraseDups == ids && names.eraseDups == names &&
    match inv.find? id with
    | none => false
    | some d => d.tparams.length == 1 && d.cparams == 0 &&
        d.allFields.map (·.ty) == [g (g (.param 0)), .param 0, .unit]

private def growId := DeclId.program rootMod "Grow"
private def growTy (a : Ty) := Ty.named growId [a] [] []
private def growRow : Decl :=
  { tparams := [.none],
    fields := [{ name := "more", ty := growTy (growTy (.param 0)) },
               { name := "value", ty := .param 0 }, { name := "other", ty := .unit, reads := false }] }

-- The failed elaboration contributes unit. The projected declarations
-- satisfy the inventory premise even though source formation failed.
example : L3.Declarations (Inventory.ofProgram fixtureParams l3Fixture (raw (signAt 13 39))) := by
  let inv := Inventory.ofProgram fixtureParams l3Fixture (raw (signAt 13 39))
  have rows : inv.decls = Prelude.decls ++ Host.decls ++ [(growId, growRow)] := by rfl
  have get : inv.find? growId = some growRow := by
    unfold Inventory.find?
    rw [rows]
    rfl
  have fields : ∀ id d, (id, d) ∈ inv.decls → ∀ f ∈ d.allFields,
      L3.Applied inv f.ty ∧ L3.Scoped d.tparams.length d.cparams f.ty ∧
        ∀ k ∈ f.ty.fnParams, k < d.fparams := by
    intro id d hd f hf
    rw [rows] at hd
    rcases List.mem_append.mp hd with fixed | own
    · exact L3.ModuleFields.fixed_field fixed hf
    cases List.mem_singleton.mp own
    have app (t : Ty) (h : L3.Applied inv t) : L3.Applied inv (growTy t) :=
      L3.applied_named.mpr ⟨⟨growRow, get, rfl, .inl rfl, rfl⟩, by simpa using h, by simp⟩
    have scope (t : Ty) (h : L3.Scoped 1 0 t) : L3.Scoped 1 0 (growTy t) :=
      L3.scoped_named.mpr ⟨by simpa using h, by simp, by simp⟩
    have param : L3.Applied inv (.param 0) := by
      simp [L3.Applied, Inventory.Applies, Ty.namedIn, Ty.withArgs, Ty.fnArgs]
    have paramScope : L3.Scoped 1 0 (.param 0) := by
      simp [L3.Scoped, Ty.paramsIn, Ty.withArgs, Ty.fnArgs]
    simp only [growRow, Decl.allFields, List.flatMap_nil, List.append_nil,
      List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨app _ (app _ param), scope _ (scope _ paramScope), by simp [growTy, Ty.fnParams, Ty.fnParamsList, FnTy.fnParamsList]⟩
    · exact ⟨param, paramScope, by simp [Ty.fnParams]⟩
    · simp [L3.Applied, Inventory.Applies, Ty.namedIn, Ty.withArgs, Ty.fnArgs, L3.Scoped, Ty.paramsIn,
        Ty.fnParams]
  refine ⟨⟨[(rootMod, "Grow", growRow)], rows⟩, ⟨?_, ?_⟩, ?_, fields⟩
  · change (inv.decls.map Prod.fst).Nodup
    rw [rows]
    decide
  · intro id d hd f hf
    have checked := fields id d hd f hf
    exact ⟨checked.1.1, checked.2.1.1⟩
  · change (inv.decls.map fun x => x.1.text).Nodup
    rw [rows]
    decide

open L3.LayoutSearch

private def misplaced : RecordView := { items := [.decl (completeGrowth (signAt 13 39))] }
private def outside := bundleProgram rootMain misplaced
private def foreignSite :=
  moduleProgram signFiles.1 signFiles.2 { rows := [row ["data"] [], row [] [pkgP ["data"]]] }
    [(dataIface, {}), (dataSign, {}), (rootIface, {}), (rootMain, misplaced)]

-- Source shape and argument checking accept the complete record. The
-- reference return still exists, and the layout guard still excludes more.
#guard
  let d := completeGrowth (signAt 13 39)
  let sc := NameScope.of fixtureParams l3Fixture outside rootMod rootMain d
  let inv := Inventory.ofProgram fixtureParams l3Fixture outside
  let t := growTy (.param 0)
  outside.unitModules == [rootMod] && !(outside.recordsOf rootMod).contains dataSign &&
    L3.SourceRecord.shape d && L3.SourceRecord.paths rootMain misplaced d &&
    (type6Inventory fixtureParams l3Fixture outside rootMod).isEmpty &&
    (L3.argumentFaults sc).isEmpty && !(layoutCycles inv t 2 [] t).isEmpty &&
    search inv .belowRoot t == .blocked ⟨t, 0, ⟨growTy t, .ty t, []⟩⟩

#guard foreignSite.unitModules == [dataMod, rootMod] && (foreignSite.recordsOf dataMod).contains dataSign

-- Only the declaration's module reports FN-6. The diagnostic keeps the
-- field's original site, whether absent from the unit or in another module.
private def checkGrowthOwner (p : Program) : IO Unit := do
  let faults := p.unitModules.flatMap fun m =>
    (moduleReports fixtureParams l3Fixture p m).filterMap fun (stage, r) =>
      if r.rule == "FN-6" then some (m, stage, r) else none
  let [(m, Modules.Stage.semantic, r)] := faults
    | throw (IO.userError s!"expected one semantic FN-6 report for Grow.more, got {repr faults}")
  unless m == rootMod && r.site == signAt 13 39 && r.repair.isSome &&
      r.payload == [growId.text, growId.text,
        L3.ArgumentTable.render (.nominal growId [.typeParam 0])] do
    throw (IO.userError s!"expected FN-6 in the module declaring Grow, got {repr faults}")

#eval checkGrowthOwner outside
#eval checkGrowthOwner foreignSite

-- Each module's judgment on its restricted input keeps the same FN-6
-- reports, in the same order and at the same sites.
private def inputAgrees (p : Program) : Bool :=
  p.unitModules.all fun m =>
    ((L3.ModuleInput.read p m).checks fixtureParams l3Fixture).recursion ==
      (moduleChecks fixtureParams l3Fixture p m (Inventory.ofProgram fixtureParams l3Fixture p)
        p.nominals p.unitOrdinal).recursion

#guard inputAgrees outside
#guard inputAgrees foreignSite

-- The obstruction carries the reachable instance, the original field
-- index, the growing application, its argument and the zero-edge route
-- from Grow back to Grow. The other fields remain traversable.
#guard
  let inv := Inventory.ofProgram fixtureParams l3Fixture (raw (signAt 13 39))
  let g := fun t => Ty.named (.program rootMod "Grow") [t] [] []
  let t := g (.param 0)
  search inv .belowRoot t == .blocked ⟨t, 0, ⟨g t, .ty t, []⟩⟩

private def ex (arg : Ty) := Ty.named sId [arg] [] []
private def single (ty : Ty) : Inventory :=
  Inventory.of [("S", { tparams := [.none], fields := [{ name := "w", ty }] })]

-- A closed reset reaches a cycle without returning to its open start.
#guard
  let start := ex (.param 0)
  let child := ex Ty.u8
  let inv := single child
  search inv .exactRoot start == .done &&
    search inv .belowRoot start == .found ⟨[⟨start, 0, child⟩], [⟨child, 0, child⟩]⟩ &&
    search (single (.param 0)) .belowRoot (ex child) == .done &&
    search (single (Ty.prelude "Box" [child])) .belowRoot start == .done

-- An unrelated return must not hide the later exact return.
#guard
  let s := Ty.named sId [] [] []
  let c := Ty.named (.program rootMod "C") [] [] []
  let inv := Inventory.of
    [("S", { fields := [{ name := "far", ty := c }, { name := "near", ty := s }] }),
     ("C", { fields := [{ name := "far", ty := c }] })]
  search inv .exactRoot s == .found ⟨[], [⟨s, 1, s⟩]⟩ &&
    search inv .belowRoot s == .found ⟨[⟨s, 0, c⟩], [⟨c, 0, c⟩]⟩

-- Visiting an already finished child again is not an active return.
#guard
  let child := Ty.option Ty.u8
  let inv := Inventory.of [("S", { fields := [{ name := "a", ty := child }, { name := "b", ty := child }] })]
  search inv .belowRoot (.named sId [] [] []) == .done

-- TYPE-12 reads the element's layout even at constant capacity zero.
#guard
  let s := Ty.named sId [] [] []
  let array := Ty.prelude "Array" [s] [.lit 0]
  let inv := Inventory.of [("S", { fields := [{ name := "items", ty := array }] })]
  search inv .exactRoot s == .found ⟨[], [⟨s, 0, array⟩, ⟨array, 0, s⟩]⟩

-- A blocked first field does not stop the search or renumber the
-- second one, which alone gives a genuine return.
#guard
  let s := ex (.param 0)
  let inv := Inventory.of
    [("S", { tparams := [.none],
             fields := [{ name := "more", ty := ex s }, { name := "again", ty := s }] })]
  search inv .belowRoot s == .found ⟨[], [⟨s, 1, s⟩]⟩

-- A repeated key is resolved once per original record, in record
-- order. An equal position keeps the first candidate.
#guard
  let row := fun name => ItemView.decl
    { kind := .struct, name := "S", site := mainAt 0 10,
      fields := [{ name, ty := tyN "Option" [tyP "u8"], site := mainAt 11 30 }] }
  let p := bundleProgram rootMain { items := [row "first", row "second"] }
  let src := L3.LayoutReports.source fixtureParams l3Fixture p p.nominals p.unitOrdinal
  let x := ex Ty.u8
  let y := ex Ty.u64
  let steps : List L3.LayoutStep := [⟨x, 0, y⟩, ⟨y, 0, x.option⟩, ⟨x.option, 0, x⟩]
  (L3.LayoutReports.eligible src steps).map (·.field.name) == ["first", "second"] &&
    (L3.LayoutReports.first src steps).any (·.field.name == "first") &&
    L3.cycleNames steps == [sId.text, sId.text, "Option"]

/-! ## Function arguments on a cycle

`struct S<fn w> { next: S<...>; }`. The walk substitutes function arguments
as it does types [FN-2]. -/

private def fnArg (name : String) (args : List TyW := []) : TyW := .fnArg (here name) args.length :: args.flatten

private def selecting (arg : TyW) : Program :=
  bundleProgram rootMain { items := [
    .decl (fnDef "one" rootMain 40 41 [retAtom (lit "1" "u8" (mainAt 43 46)) (mainAt 42 47)] u8Sig),
    .decl (Chapter6Testing.applyDef "via" 60),
    .decl { kind := .struct, name := "S", site := mainAt 0 10, generic := true,
            header := { generics := [Chapter6Testing.u8Formal "w"] },
            fields := [{ name := "next", ty := tyN "S" [arg], site := mainAt 11 33 }] }] }

private def sOf (f : FnTy) : Ty := .named sId [] [] [f]
private def fnRef (name : String) (fs : List FnTy := []) : FnTy := .fn (.decl rootMod name) [] [] fs

private def walked (arg : TyW) :=
  search (Inventory.ofProgram fixtureParams l3Fixture (selecting arg)) .belowRoot (sOf (.param 0))

private def selectingReports (arg : TyW) : List (String × Option String) :=
  (reports (selecting arg) rootMod).map fun (_, r) => (r.rule, r.payload.head?)

-- The field has its own declaration's application: the start returns.
#guard
  let s := sOf (.param 0)
  walked (fnArg "w") == .found ⟨[], [⟨s, 0, s⟩]⟩
#guard selectingReports (fnArg "w") == [("TYPE-2", some "condition 4")]

-- A selected function resets the walk below its open start.
#guard
  let s := sOf (.param 0)
  let one := sOf (fnRef "one")
  walked (fnArg "one") == .found ⟨[⟨s, 0, one⟩], [⟨one, 0, one⟩]⟩
#guard selectingReports (fnArg "one") == [("TYPE-2", some "condition 4")]

-- A function argument that wraps the parameter grows at each step [FN-6].
#guard
  let s := sOf (.param 0)
  let grown := fnRef "via" [.param 0]
  walked (fnArg "via" [fnArg "w"]) == .blocked ⟨s, 0, ⟨sOf grown, .fn grown, []⟩⟩
#guard (selectingReports (fnArg "via" [fnArg "w"])).map Prod.fst == ["FN-6"]

end Kernel.Modules.Fixtures.LayoutCycles
