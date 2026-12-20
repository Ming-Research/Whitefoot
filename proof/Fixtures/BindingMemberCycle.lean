import Fixtures.VerdictInputs
import Whitefoot.TypeProof.FullArguments

/-! # A member dependency when the supplying binding has no table

I has one member and no header arguments. B's interface application
names either the empty A or the function-supplying C. C selects leaf
or B::run, directly or as the argument of relay [FN-3]. -/

namespace Kernel.Modules.Fixtures.BindingMemberCycle

open Kernel.L3

private def selectEntry (q : Path) (nested : Bool) (qualifier : List TyW := []) : BindEntry :=
  if nested then
    { member := "run", fn := here "relay", site := cat 72 90,
      targs := [.fnArg q 0 qualifier.length :: qualifier.flatten] }
  else { member := "run", fn := q, site := cat 72 90, qualifier }

private def entry (forward nested : Bool) : BindEntry :=
  selectEntry (if forward then ⟨.here, ["B", "run"]⟩ else here "leaf") nested

private def scopeWith (usesC : Bool) (e : BindEntry) : NameScope :=
  let i := ifaceView "I" [{ name := "run", sig := unitSigW, site := cat 5 8 }] (cat 2 10)
  let j := ifaceView "J" [] (cat 11 14)
  let a := bindingView "A" "J" [] [] (cat 15 20)
  let relay := unitFnAt "relay" 30 [{ name := "g", kind := "fn", fnSig := some unitSigW }]
  let b := bindingView "B" "I" [tyN (if usesC then "C" else "A")]
    [{ member := "run", fn := here "leaf", site := cat 50 60 }] (cat 40 64)
  let c := bindingView "C" "I" [] [e] (cat 65 92)
  let p := bundleProgram constructedFile
    { items := [.decl i, .decl j, .decl a, .decl (unitFnAt "leaf" 22), .decl relay,
                .decl b, .decl c] }
  NameScope.of fixtureParams l3Fixture p bundleModule constructedFile c

private def source (usesC forward nested : Bool) : NameScope :=
  scopeWith usesC (entry forward nested)

private def reads (sc : NameScope) (e : BindEntry) : Bool :=
  (FullArguments.read sc none e.site [entryItem e]).isSome

private def sources (sc : NameScope) : Bool :=
  sc.p.unitModules == [bundleModule] && VerdictInputs.sourceRecords sc.p &&
    SourceRecord.interfaceRecorded sc.p bundleModule &&
    (type6Inventory sc.pr sc.l3 sc.p sc.m).isEmpty &&
    (moduleDecls sc.p sc.m).all fun (f, d) =>
      let src := NameScope.of sc.pr sc.l3 sc.p sc.m f d
      d.initializerCalls.isEmpty &&
        d.bindsTo.all (fun (q, _) => match groupTarget src none d.site q with
          | some (.iface r i) => (scopeOf src r i).isSome
          | _ => false) &&
        d.entries.all (fun e => (lookup src (fnArgNameUse e.fn none e.site)).toOption.isSome) &&
        (rawTokens d).all (fun (pt, s, q, _, _, _) =>
          (lookup src (fnArgNameUse q pt s)).toOption.isSome)

-- Replacing C in B's application with the empty group breaks the cycle.
#guard [false, true].all fun nested =>
  let sc := source false true nested
  sources sc && VerdictInputs.judgedClean sc.p && reads sc (entry true nested)

-- With no return edge the application I<C> has an extra function position.
#guard [false, true].all fun nested =>
  let sc := source true false nested
  sources sc && reads sc (entry false nested) &&
    (bindingCycleFaults sc.pr sc.l3 sc.p sc.m).isEmpty &&
    (moduleDecls sc.p sc.m).any fun (f, d) =>
      let src := NameScope.of sc.pr sc.l3 sc.p sc.m f d
      d.name == "B" && (argumentFaults src).any fun (stage, r) =>
        stage == .semantic && r.rule == "FN-3" && r.payload.head? == some "condition 3"

-- The member selection cannot produce an entry. Both forms must be
-- refused even though the application has no completed list to compare.
#guard [false, true].all fun nested =>
  let sc := source true true nested
  sources sc && !reads sc (entry true nested)

#guard !VerdictInputs.judgedClean (source true true false).p
#guard !VerdictInputs.judgedClean (source true true true).p

-- Both declarations lie on the cycle. Each payload starts at the successor.
private def cycleReports (nested : Bool) : Bool :=
  let sc := source true true nested
  bindingDeps sc sc.d == [.decl bundleModule "B"] &&
    bindingCycleFaults sc.pr sc.l3 sc.p sc.m ==
      [(.semantic, condRej "FN-3" 7 (cat 40 64) ["C", "B"]),
       (.semantic, condRej "FN-3" 7 (cat 65 92) ["B", "C"])]

#guard cycleReports false
#guard cycleReports true

-- Neither an absent member nor a malformed qualifier names a supplier.
-- The interface alone establishes absence even while B has no table.
private def noReturn (e : BindEntry) (condition : Nat) (payload : List String) : Bool :=
  let sc := scopeWith true e
  sources sc && !reads sc e && (bindingDeps sc sc.d).isEmpty &&
    (bindingCycleFaults sc.pr sc.l3 sc.p sc.m).isEmpty &&
    argumentFaults sc == [(.semantic, condRej "FN-3" condition e.site payload)]

private def absentMember (nested : Bool) : Bool :=
  noReturn (selectEntry ⟨.here, ["B", "missing"]⟩ nested) 6 ["B::missing", "no such member"]

#eval [false, true].map fun nested =>
  let e := selectEntry ⟨.here, ["B", "missing"]⟩ nested
  let sc := scopeWith true e
  (sources sc, reads sc e, bindingDeps sc sc.d, bindingCycleFaults sc.pr sc.l3 sc.p sc.m,
    argumentFaults sc, VerdictInputs.judgedClean sc.p)

#guard absentMember false
#guard absentMember true
#guard [false, true].all fun nested =>
  noReturn (selectEntry ⟨.here, ["B", "run"]⟩ nested [tyP "u8"]) 3
    ["B<u8>", "a binding name takes no arguments"]

end Kernel.Modules.Fixtures.BindingMemberCycle
