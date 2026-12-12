import Whitefoot
import Fixtures.Chapter6

/-! Construction examples for the shared chapter 6 statements. -/

namespace Kernel.Modules.Fixtures

open Kernel.L3

-- FN-3 expands Key<K> to the type and the hash function, before the
-- following const and type. Each index counts only earlier peers.
private def groupKinds : List Kind :=
  let p := groupCall [tyN "SeedKey"]
  match (p.view constructedFile).decls.find? (·.name == "find") with
  | none => []
  | some d =>
    let sc := NameScope.of fixtureParams l3Fixture p bundleModule constructedFile d
    (expandParams sc (d.header.generics ++
      [{ name := "n", kind := "const", ty := tyP "u64" }, { name := "U" }])).map kindOf

#guard positions groupKinds == [⟨0, .ty, 0⟩, ⟨1, .fn, 0⟩, ⟨2, .const, 0⟩, ⟨3, .ty, 1⟩]
#guard ordinal? groupKinds .ty 1 == some 3
#guard ordinal? groupKinds .fn 1 == none

-- FN-6 uses the full position even when each kind has just one parameter.
#guard admitted [.ty, .const] [.ty, .const] 1 (.constant (.param 0))
#guard !admitted [.ty, .const] [.const, .ty] 0 (.constant (.param 0))
#guard !admitted groupKinds [.const, .ty, .fn, .ty] 2 (.formal .fn 0)
#guard admitted groupKinds groupKinds 1 (.formal .fn 0)
#guard !admitted groupKinds groupKinds 0 (.formal .fn 0)
#guard admitted groupKinds groupKinds 0 (.nominal (.prelude "Array") [.unit, .constant (.lit 2)])
#guard !admitted groupKinds groupKinds 0 (.nominal (.prelude "Array") [.unit, .constant (.param 0)])
#guard !admitted groupKinds groupKinds 1 (.function (.prel "f") [.function (.prel "g") [.formal .ty 0]])

-- OP-13 fixes the lengths. The word in part zero is the total element count.
private def totalWord (n : Nat) : Owned := .agg false 0 (.full (.int 64 false n) .nil)

#guard (List.range 4).map (checkedExtent (fun _ => some [2, 0, 3]) (totalWord 5)) ==
  [some (0, 2), some (2, 2), some (2, 5), none]
#guard checkedExtent (fun _ => some [1, 1, 3]) (totalWord 5) 1 == some (1, 2)
#guard checkedExtent (fun _ => some []) (totalWord 0) 0 == none
#guard checkedExtent (fun _ => some [0]) (totalWord 0) 0 == some (0, 0)
#guard checkedExtent (fun _ => some [2, 0, 3]) (totalWord 4) 0 == none
#guard checkedExtent (fun _ => some [2, 0, 3]) (totalWord 6) 0 == none
#guard checkedExtent (fun _ => none) (totalWord 0) 0 == none
#guard checkedExtent (fun _ => some [0]) .unit 0 == none

-- TYPE-1 and TYPE-12 determine both flags, even when the other cells
-- come from a record that marks every primitive as a handle.
private def projectedFlags (t : Ty) : Bool × Bool :=
  let inv := Inventory.of []
  let base := actualCells inv (fun _ => some [])
  let conflict := { base with primitive := fun _ => true, handle := fun _ => true }
  let tc := rowCells inv (pageFor inv) (fun _ => some []) conflict
  (tc.primitive t, tc.handle t)

#guard projectedFlags Ty.u64 == (true, false)
#guard projectedFlags (Ty.prelude "Shared" [Ty.u64]) == (false, true)
#guard projectedFlags Ty.bool == (false, false)

-- The release walk descends through map entries and array elements.
-- A readonly measure and a borrowed entries view add no owned child.
private def cells := actualCells (Inventory.of []) (fun _ => none)

#guard ownedPartTypes cells (Ty.prelude "ConcurrentHashMap" [Ty.u64]) == [Ty.option Ty.u64]
#guard ownedPartTypes cells (Ty.prelude "Array" [Ty.u8] [.lit 0]) == [Ty.u8]
#guard ownedPartTypes cells (Ty.prelude "Box" [Ty.u8]) == [Ty.u8]
#guard ownedPartTypes cells (Ty.prelude "Entries" [Ty.u8]) == []
#guard !(cells.subscript (Ty.prelude "Entries" [Ty.u8])).injective

-- Check the definition itself, even when the inventory lists its signature.
private def localErrors (second : String) : List String :=
  let sig : Sig := { params := [{ name := "x", ty := tyP "u8" }, { name := second, ty := tyP "u64" }] }
  let d := fnView "run" sig [] (cat 5 20)
  let pub := { d with body := false, header := { sig with params := sig.params.take 1 } }
  (recordLocalFaults fixtureParams l3Fixture [pub] d).map (·.rule)

#guard localErrors "x" == ["TYPE-6"]
#guard (localErrors "y").isEmpty
#guard !emptyEntryHeader (mainView [] (cat 2 4) { generics := [{ name := "T" }] })
#guard emptyEntryHeader (mainView [] (cat 2 4))

-- Omitting the function or exchanging the arguments preserves the Ty projection.
private def wrapArgument (xs : List Argument) : Bool :=
  let d : DeclView := {
    kind := .struct, name := "Wrap", site := cat 2 10,
    header := { generics := [{ name := "T" }, { name := "act", kind := "fn", fnSig := some {} }] } }
  let p := constructed [.decl d]
  let sc := NameScope.of fixtureParams l3Fixture p bundleModule constructedFile d
  fullArgument sc (Kernel.L3.header sc)
    (.nominal (.prelude "Option") [.nominal (.program bundleModule "Wrap") xs])

#guard wrapArgument [.unit, .fnParam 0]
#guard !wrapArgument [.unit]
#guard !wrapArgument [.fnParam 0, .unit]
#guard !wrapArgument [.unit, .fnParam 1]

-- Both sides of a function formal's signature contribute edges.
-- Strip only the reference wrapper, retaining the nominal and its arguments.
private def signatureWords : List TyW :=
  let elem := tyN "Option" [tyP "u8"]
  let sig : FnSigW := {
    params := [{ name := "a", kind := "&", ty := tyN "Run" [elem] }],
    results := [{ name := "r", ty := tyN "Box" [tyP "u8"] }] }
  let d := fnView "apply" { generics := [{ name := "pick", kind := "fn", fnSig := some sig }] } [] (cat 2 9)
  let sc := NameScope.of fixtureParams l3Fixture (constructed [.decl d]) bundleModule constructedFile d
  (formalTypes d).map (referentBody sc none d.site)

#guard signatureWords == [tyN "Option" [tyP "u8"], tyN "Box" [tyP "u8"]]

-- The function mentions only Buffer<n>. The subtraction is in its field.
private def bufferScope : NameScope :=
  let c : ConstW := { left := .name "n", op := some ("-", "", .num 1) }
  let d : DeclView := {
    kind := .struct, name := "Buffer", site := cat 2 10,
    header := { generics := [{ name := "n", kind := "const", ty := tyP "u64" }] },
    fields := [{ name := "data", site := cat 12 25, ty := tyN "Array" [tyP "u8", [.const c]] }] }
  let p := constructed [.decl d]
  NameScope.of fixtureParams l3Fixture p bundleModule constructedFile d

private def bufferFaults (n : Nat) : List (String × Site) :=
  (constQuestions bufferScope [.lit n]).map fun r => (r.rule, r.site)

#guard bufferFaults 0 == [("CONST-1", cat 12 25)]
#guard (bufferFaults 1).isEmpty

-- Only a direct exchange gets its type from its operands (OP-10).
private def helperScope : NameScope :=
  let d := fnView "helper" { generics := [{ name := "T" }] } [] (cat 2 10)
  let main := mainView [] (cat 11 40)
  NameScope.of fixtureParams l3Fixture (constructed [.decl d, .decl main]) bundleModule constructedFile main

#guard fullArgument helperScope [] (.function (.prel "swap") [.unit])
#guard !fullArgument helperScope [] (.function (.prel "swap") [])
#guard fullCall helperScope (.function (.prel "swap") [])
#guard !fullCall helperScope (.function (.prel "swap") [.unit])
#guard !fullCall helperScope (.function (.decl bundleModule "helper") [])
#guard fullCall helperScope (.function (.decl bundleModule "helper") [.unit])

-- A partial raw function is FN-3 condition 6 at the argument.
private def helperErrors (xs : List TyW) : List (String × Site × Option String) :=
  (rawArgFaults helperScope (some 0) (cat 22 31) (here "helper") xs.length xs.flatten).map
    fun x => (x.2.rule, x.2.site, x.2.payload.head?)

#guard helperErrors [] == [("FN-3", cat 22 31, some "condition 6")]
#guard (helperErrors [tyP "u8"]).isEmpty

-- The entry selects outer. Only the two fn tokens are raw arguments.
private def entryArgumentSites : List (Site × String) :=
  let e : BindEntry := {
    member := "run", fn := here "outer", site := cat 12 60,
    targs := [[.fnArg (here "wrapper") 1, .fnArg (here "helper") 0]] }
  let d := bindingView "Chosen" "I" [] [e] (cat 2 10)
  let located := { d with rawArgSites := [(0, cat 22 55), (1, cat 39 48)] }
  (rawTokens located).map fun (_, s, q, _, _) => (s, q.text)

#guard entryArgumentSites == [(cat 22 55, "wrapper"), (cat 39 48, "helper")]

-- The local entry table is empty in both cases. Only B : I<B> cycles.
private def bindingErrors (arg : TyW) : List (String × Site × Option String) :=
  let iface := ifaceView "I" [] (cat 2 10) [{ name := "T" }]
  let b := bindingView "B" "I" [arg] [] (cat 11 23)
  let p := constructed [.decl iface, .decl b]
  (bindingCycleFaults fixtureParams l3Fixture p bundleModule).map
    fun x => (x.2.rule, x.2.site, x.2.payload.head?)

#guard bindingErrors (tyN "B") == [("FN-3", cat 11 23, some "condition 7")]
#guard (bindingErrors (tyP "u8")).isEmpty

-- A caller can bind make<m>() without spelling either nominal.
private def inferredBuffer (n : Nat) : List Ty :=
  let result := Ty.option (.named (.program bundleModule "Buffer") [] [.param 0])
  rootNominals (AtInstance ⟨.decl bundleModule "f", [.constant (.lit n)]⟩ result)

#guard inferredBuffer 0 == [.named (.program bundleModule "Buffer") [] [.lit 0]]
#guard inferredBuffer 1 == [.named (.program bundleModule "Buffer") [] [.lit 1]]

-- Requests at two different sites, even in two different functions,
-- cannot justify checking the same key twice.
private def bufferVisit (k n : Nat) (s : Site) : Nat × NominalDemand :=
  (k, ⟨bufferScope, [.constant (.lit n)], s⟩)

example : ¬ (visitKeys [bufferVisit 0 1 (cat 20 30), bufferVisit 1 1 (cat 40 50)]).Nodup := by
  intro h
  exact (List.nodup_cons.mp h).1 (List.mem_cons_self ..)

#guard (visitKeys [bufferVisit 0 0 (cat 20 30), bufferVisit 0 1 (cat 40 50)]).filterMap typePart ==
  inferredBuffer 0 ++ inferredBuffer 1

#guard (nominalFaults (Inventory.ofProgram fixtureParams l3Fixture bufferScope.p)
  (bufferVisit 1 0 (cat 40 50)).2).map (·.rule) == ["CONST-1"]
#guard (nominalFaults (Inventory.ofProgram fixtureParams l3Fixture bufferScope.p)
  (bufferVisit 1 1 (cat 40 50)).2).isEmpty

end Kernel.Modules.Fixtures
