import Fixtures.Modules
import Whitefoot.TypeProof.Domains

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
  let s := Ty.named sId [] []
  let w := fun t => Ty.named wrapId [t] []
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
#guard (tagged (chapter6Judgments fixtureParams l3Fixture) (client true) dataMod).isEmpty
private def reports (p : Program) (m : ModId) :=
  tagged (chapter6Judgments fixtureParams l3Fixture) p m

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

-- Compare the report with both source sites and with the same module
-- judgment where the field ends at a byte.
#guard reports (client false) dataMod == [] && reports (client false) rootMod == []
#guard match reports (client true) rootMod with
  | [(.semantic, r)] => r.rule == "TYPE-2" && r.site == mainAt 11 33 &&
      r.payload == ["condition 4", "S", "Wrap", "S"]
  | _ => false
#guard match reports direct rootMod with
  | [(.semantic, r)] => r.rule == "TYPE-2" && r.site == mainAt 11 16 && r.repair.isNone
  | _ => false

/-! ## How much a check over hand-built records can assume

The first field changes T to Grow<T>. Only its site varies. The last
field is an incomplete token stream with an unresolved head. -/

private def growth (s : Site) : DeclView :=
  { kind := .struct, name := "Grow", site := mainAt 0 12, generic := true,
    header := { generics := [{ name := "T" }] },
    fields := [{ name := "more", ty := tyN "Grow" [tyN "Grow" [tyN "T"]], site := s },
               { name := "value", ty := tyN "T", site := mainAt 40 54 },
               { name := "other", ty := [.name (here "Missing") 1], site := mainAt 55 70 }] }

private def raw (s : Site) := bundleProgram rootMain { items := [.decl (growth s)] }

private def noGrowthFault (p : Program) :=
  p.unitModules.all fun m =>
    (moduleStaged fixtureParams l3Fixture p m).all fun x => x.2.rule != "FN-6"

#guard !noGrowthFault (raw (mainAt 13 39))
#guard noGrowthFault (raw (signAt 13 39))
#guard
  let s := signAt 13 39
  let p := raw s
  let sc := NameScope.of fixtureParams l3Fixture p rootMod rootMain (growth s)
  let inv := Inventory.ofProgram fixtureParams l3Fixture p
  let g := fun t => Ty.named (.program rootMod "Grow") [t] []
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
  let g := fun t => Ty.named id [t] []
  let ids := inv.decls.map Prod.fst
  let names := ids.map DeclId.text
  ids == (Prelude.decls ++ Host.decls).map Prod.fst ++ [id] &&
    ids.eraseDups == ids && names.eraseDups == names &&
    match inv.find? id with
    | none => false
    | some d => d.tparams.length == 1 && d.cparams == 0 &&
        d.allFields.map (·.ty) == [g (g (.param 0)), .param 0, .unit]

/-! ## Compare full-instance search with a declaration hit

A finite trial returns none on exhaustion, even when asking for the
absence of a return. The inner option distinguishes a finished search
from a cycle, with separate prefix and cycle. -/

private abbrev Trail := List L3.LayoutStep

private def trial (inv : Inventory) (start : Ty) (below : Bool) :
    Nat → List (Ty × Trail) → List Ty → Option (Option (Trail × Trail))
  | _, [], _ => some none
  | 0, _ :: _, _ => none
  | n + 1, (t, back) :: rest, seen =>
    if (below || t == start) && back.any (·.owner == t) then
      let path := back.reverse
      let before := path.takeWhile (fun e => e.owner != t)
      some (some (before, path.drop before.length))
    else if seen.contains t then trial inv start below n rest seen
    else
      let next := (indexed (layoutFieldSteps inv t)).map fun (i, u, _) =>
        (u, (⟨t, i, u⟩ : L3.LayoutStep) :: back)
      trial inv start below n (next ++ rest) (t :: seen)

private def checkLoop (inv : Inventory) (start : Ty) (below : Bool)
    (preLength : Nat) (names : List String) (indices : List Nat) : Bool :=
  match trial inv start below 20 [(start, [])] [] with
  | some (some (pre, loop)) =>
    pre.length == preLength && L3.cycleNames loop == names && loop.map (·.index) == indices
  | _ => false

private def noLoop (inv : Inventory) (start : Ty) (below : Bool) : Bool :=
  match trial inv start below 20 [(start, [])] [] with
  | some none => true
  | _ => false

#guard checkLoop (Inventory.ofProgram fixtureParams l3Fixture (client true))
  (.named sId [] []) false 0 [sId.text, wrapId.text, "Option"] [0, 0, 0]

private def ex (arg : Ty) := Ty.named sId [arg] []
private def t0 := Ty.param 0
private def single (ty : Ty) : Inventory :=
  Inventory.of [("S", { tparams := [.none], fields := [{ name := "w", ty }] })]

#guard noLoop (single (ex Ty.u8)) (ex t0) false
#guard checkLoop (single (ex Ty.u8)) (ex t0) true 1 [sId.text] [0]
#guard noLoop (single t0) (ex (ex Ty.u8)) true
#guard noLoop (single (Ty.prelude "Box" [ex Ty.u8])) (ex t0) true

-- The first edge leads into a cycle that cannot return to S.
-- The exact search must still visit the second edge.
private def branches := Inventory.of
  [("S", { fields := [{ name := "far", ty := Ty.named (.program rootMod "C") [] [] },
                      { name := "near", ty := Ty.named sId [] [] }] }),
   ("C", { fields := [{ name := "far", ty := Ty.named (.program rootMod "C") [] [] }] })]

#guard checkLoop branches (.named sId [] []) false 0 [sId.text] [1]
#guard checkLoop branches (.named sId [] []) true 1 [(DeclId.program rootMod "C").text] [0]

-- A second visit to a finished type has no returning path.
#guard
  let inv := Inventory.of [("S", { fields := [{ name := "a", ty := Ty.u8 }, { name := "b", ty := Ty.u8 }] })]
  noLoop inv (.named sId [] []) true

end Kernel.Modules.Fixtures.LayoutCycles
