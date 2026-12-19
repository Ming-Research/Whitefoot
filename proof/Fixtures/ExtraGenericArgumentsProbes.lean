import Fixtures.Chapter6Testing
import Whitefoot.TypeProof.EntryRequests
import Whitefoot.TypeProof.FullArguments

/-! Adversarial probes for the written generic arguments of FN-2 condition 4
and FN-3 condition 9 (item 1404). Each expectation below comes from the draft
text of `spec/next/kernel-spec.md` (FN-2 conditions 1 and 4, FN-3 conditions 6
and 9, TYPE-5), not from the model's earlier output: a generic header's
written form decides that a callee is generic, a callee that is not an
ordinary function is judged by its own rule, and each written violation is
reported once, at its own site. -/

namespace Kernel.Modules.Fixtures.ExtraGenericArgumentsProbes

open Kernel.Modules
open Kernel.Modules.Fixtures.Chapter6Testing

private def u8Args : List TyW := [tyP "u8"]

private def fnParam (name : String) : Generic :=
  { name, kind := "fn", fnSig := some unitSig }

private def reports (p : Program) : List (Stage × Rejection) :=
  Kernel.moduleStaged fixtureParams l3Fixture p Kernel.bundleModule

private def isCond (rule : String) (k : Nat) (r : Rejection) : Bool :=
  r.rule == rule && r.payload.head? == some s!"condition {k}"

private def count (p : Program) (rule : String) (k : Nat) : Nat :=
  ((reports p).filter fun (_, r) => isCond rule k r).length

private def atSite (p : Program) (rule : String) (k : Nat) (site : Site) (fields : List String) : Bool :=
  (reports p).any fun (s, r) => s == .semantic && isCond rule k r && r.site == site && r.payload.tail == fields

private def writtenCall (callee : Path) (args : List TyW) (a : Nat) (calleeSite : Site)
    (values : List (String × AtomW) := []) : StmtW :=
  let c := { callW callee (cat a (a + 14)) values args with calleeSite := some calleeSite }
  stmt (.call c) (cat a (a + 15))

private def f0 := unitGeneric "f" [] 100

private def twoCalls : Program :=
  constructed [f0, mainWith [writtenCall (here "f") u8Args 800 (cat 800 801),
    writtenCall (here "f") [tyP "u16"] 830 (cat 830 831)]]

private def constCall : Program :=
  constructed [f0, mainWith [writtenCall (here "f") [cTerm (.num 3)] 800 (cat 800 801)]]

/-- `fn f<interface Empty>()` called as `f::<EmptyBinding>()`: the written
header makes `f` generic, so condition 4 does not apply although the group
expands to no parameters. -/
private def genericHeaderEmptyGroup (args : List TyW) : Program :=
  let intro : Generic := { name := "Empty", kind := "interface", group := some (here "Empty") }
  constructed [.decl (ifaceView "Empty" [] (cat 10 19)),
    .decl (bindingView "EmptyBinding" "Empty" [] [] (cat 30 59)),
    unitGeneric "f" [intro] 100, mainWith [writtenCall (here "f") args 800 (cat 800 801)]]

/-- `fn helper<T>()` called with too many arguments: FN-2 condition 1. -/
private def genericOverApplied : Program :=
  constructed [unitGeneric "helper" [{ name := "T" }] 100,
    mainWith [writtenCall (here "helper") [tyP "u8", tyP "u16"] 800 (cat 800 801)]]

/-- A generic caller that writes the extra argument once; two instances. -/
private def writtenInGenericBody : Program :=
  constructed [f0, unitGeneric "g" [{ name := "T" }] 200 [writtenCall (here "f") [tyN "T"] 210 (cat 210 211)],
    mainWith [writtenCall (here "g") u8Args 800 (cat 800 801), writtenCall (here "g") [tyP "u16"] 830 (cat 830 831)]]

private def takeDecl := unitGeneric "take" [fnParam "callback"] 100

private def outerSite := cat 810 845
private def nestedSite := cat 823 842
private def rawSite := cat 810 830

/-- `take::<fn wrapper::<fn f::<u8>>>()`: the inner argument supplies an extra
argument to the nongeneric `f`. -/
private def nestedExtra : Program :=
  let wrapper := unitGeneric "wrapper" [fnParam "callback"] 140
  let w : TyW := [.fnArg (here "wrapper") 1 0, .fnArg (here "f") 1 0] ++ tyP "u8"
  let caller := { unitDecl "caller" [] 780 [callStmt "take" [w] 800]
    with rawArgSites := [(0, outerSite), (1, nestedSite)] }
  constructed [takeDecl, wrapper, f0, .decl caller, mainWith []]

/-- `fn helper::<u8, u16>` against `fn helper<T>`: not a nongeneric target. -/
private def rawOverApplied : Program :=
  let w : TyW := .fnArg (here "helper") 2 0 :: (tyP "u8" ++ tyP "u16")
  let caller := { unitDecl "caller" [] 780 [callStmt "take" [w] 800] with rawArgSites := [(0, rawSite)] }
  constructed [takeDecl, unitGeneric "helper" [{ name := "T" }] 140, .decl caller, mainWith []]

/-- A struct without parameters constructed with a written argument is
TYPE-5's, not FN-2 condition 4's. -/
private def nongenericConstruction : Program :=
  let s : ItemView := .decl { kind := .struct, name := "S", site := cat 1 6 }
  constructed [s, mainWith [writtenCall (here "S") u8Args 800 (cat 800 801)]]

private def preludeCall (q : Path) (args : List TyW) : Program :=
  let c := { callW q (cat 800 830) [("code", lit "0" "u8" (cat 815 820))] args with calleeSite := some (cat 800 811) }
  constructed [mainWith [stmt (.call c) (cat 800 831)]]

private def twoEntries : Program :=
  let iface := .decl (ifaceView "I" [{ name := "m", sig := unitSig, site := cat 20 30 },
    { name := "n", sig := unitSig, site := cat 31 40 }] (cat 10 19))
  let b := .decl (bindingView "B" "I" []
    [{ member := "m", fn := here "f", targs := u8Args, site := cat 312 335 },
     { member := "n", fn := here "f", targs := u8Args, site := cat 340 360 }] (cat 300 311))
  constructed [iface, f0, b, mainWith []]

private def check (label : String) (ok : Bool) (shown : String) : Bool × String := (ok, s!"{label}: {shown}")

private def verify : IO Unit := do
  let results : List (Bool × String) :=
    [ check "two callee sites" (atSite twoCalls "FN-2" 4 (cat 800 801) ["f", "u8"] &&
        atSite twoCalls "FN-2" 4 (cat 830 831) ["f", "u16"] && count twoCalls "FN-2" 4 == 2)
        s!"{repr (reports twoCalls)}",
      check "no condition 1 beside condition 4" (count twoCalls "FN-2" 1 == 0) s!"{repr (reports twoCalls)}",
      check "const argument is one written argument"
        (count constCall "FN-2" 4 == 1 && count constCall "FN-2" 1 == 0) s!"{repr (reports constCall)}",
      check "generic header, empty group, accepted" (runProbe (genericHeaderEmptyGroup [tyN "EmptyBinding"]) == .accept)
        s!"{repr (reports (genericHeaderEmptyGroup [tyN "EmptyBinding"]))}",
      check "generic header, empty group, no argument keeps its own verdict"
        (count (genericHeaderEmptyGroup []) "FN-2" 4 == 0) s!"{repr (reports (genericHeaderEmptyGroup []))}",
      check "generic over-applied is condition 1"
        (count genericOverApplied "FN-2" 1 ≥ 1 && count genericOverApplied "FN-2" 4 == 0)
        s!"{repr (reports genericOverApplied)}",
      check "extra argument in a generic body is reported once per written call"
        (count writtenInGenericBody "FN-2" 4 == 1 && atSite writtenInGenericBody "FN-2" 4 (cat 210 211) ["f", "T"])
        s!"{repr (reports writtenInGenericBody)}",
      check "nested raw argument reports its own site"
        (atSite nestedExtra "FN-3" 9 nestedSite ["f", "u8"] && count nestedExtra "FN-3" 9 == 1)
        s!"{repr (reports nestedExtra)}",
      check "raw over-application of a generic function is not condition 9"
        (runProbe rawOverApplied != .accept && count rawOverApplied "FN-3" 9 == 0)
        s!"{repr (reports rawOverApplied)}",
      check "nongeneric construction is not FN-2 condition 4" (count nongenericConstruction "FN-2" 4 == 0)
        s!"{repr (reports nongenericConstruction)}",
      check "prelude function with a written argument"
        (atSite (preludeCall (here "exit_status") u8Args) "FN-2" 4 (cat 800 811) ["exit_status", "u8"])
        s!"{repr (reports (preludeCall (here "exit_status") u8Args))}",
      check "qualified prelude function with a written argument"
        (count (preludeCall (stdP ["process", "exit_status"]) u8Args) "FN-2" 4 == 1)
        s!"{repr (reports (preludeCall (stdP ["process", "exit_status"]) u8Args))}",
      check "each binding entry reports at its own site"
        (atSite twoEntries "FN-3" 9 (cat 312 335) ["f", "u8"] && atSite twoEntries "FN-3" 9 (cat 340 360) ["f", "u8"] &&
          count twoEntries "FN-3" 9 == 2)
        s!"{repr (reports twoEntries)}" ]
  unless results.all Prod.fst do
    throw (IO.userError (String.intercalate "\n" (results.map fun (ok, s) => s!"{ok} {s}")))

#eval verify

end Kernel.Modules.Fixtures.ExtraGenericArgumentsProbes
