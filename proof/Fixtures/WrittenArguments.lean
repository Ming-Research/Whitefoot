import Fixtures.Chapter6
import Whitefoot.TypeProof.FullArguments
import Whitefoot.TypeProof.PartTypes

/-! # Written children omitted by the type projection

Probe individual FN-2, FN-3 and TYPE-9 judgments on the original
declaration. A successful parent type does not establish a child read. -/

namespace Kernel.Modules.Fixtures.WrittenArguments

open Kernel.L3

-- Neither list may use the referent of a Run in place of the item.
-- The consumer needs only the witnesses for its own declaration.
example {sc : NameScope} (lists : ExpansionWitnesses sc) (i : Nat) (c : CallW)
    (mem : (i, c) ∈ sc.d.writtenCalls) :
    (∃ xs, Expands sc (some i) c.site c.targs xs) ∧
    (∃ ys, Expands sc (some i) c.site c.bare ys) :=
  lists.call i c mem

private def callLists (construct : Bool) (args : List TyW)
    (expected : Option (List Argument) → Bool) (faults : List Staged) : Bool :=
  let i := ifaceView "I" [] (cat 1 8)
  let a := bindingView "A" "I" [] [] (cat 9 18)
  let header : Sig := { generics := [{ name := "T" }, { name := "U" }] }
  let f := fnView "f" header [] (cat 19 29)
  let pair : DeclView := { kind := .struct, name := "Pair", header, site := cat 30 45 }
  let site := cat 60 80
  let call := if construct then { callW (here "Pair") site with bare := args }
              else callW (here "f") site [] args
  let d := fnView "caller" {} [stmt (.call call) (cat 59 81)] (cat 46 90)
  let p := constructed [.decl i, .decl a, .decl f, .decl pair, .decl d]
  let sc := NameScope.of fixtureParams l3Fixture p bundleModule constructedFile d
  SourceRecord.shape d && writtenType8Faults sc (Inventory.ofProgram sc.pr sc.l3 p) == faults &&
    match d.writtenCalls with
    | [(0, c)] =>
      let read := FullArguments.read sc (some 0) c.site
      c.site == site && expected (read (if construct then c.bare else c.targs)) &&
        (read (if construct then c.targs else c.bare)).any List.isEmpty
    | _ => false

-- The empty group consumes a token between the two types. The
-- unused list on each call has a successful empty reading.
#guard [false, true].all fun construct =>
  callLists construct [tyP "u8", tyN "A", tyP "u64"]
    (fun | some [.int 8 false, .int 64 false] => true | _ => false) []
#guard [false, true].all fun construct =>
  callLists construct [tyN "Run" [tyP "u8"], tyP "u64"] Option.isNone
    [(.semantic, plainRej "TYPE-8" (cat 60 80) ["Run<u8>", "type argument"])]

private def formal (name : String) : Generic :=
  { name, kind := "fn", fnSig := some unitSigW }

private def scope (w : TyW) (sites : List (Nat × Site) := []) : NameScope :=
  let i := ifaceView "I" [] (cat 1 8)
  let a := bindingView "A" "I" [] [] (cat 9 18)
  let relay := fnView "relay" { generics := [formal "left", formal "right"] } [] (cat 19 39)
  let holder : DeclView :=
    { kind := .struct, name := "Holder", site := cat 40 54,
      header := { generics := [formal "apply"] } }
  let sig : Sig :=
    { generics := [{ name := "T" }, formal "p"], params := [{ name := "x", ty := w }] }
  let f := fnView "f" sig [] (cat 55 130)
  let d := { f with rawArgSites := sites }
  let p := constructed [.decl i, .decl a, .decl relay, .decl holder, .decl d]
  NameScope.of fixtureParams l3Fixture p bundleModule constructedFile d

private def parameter (sc : NameScope) (args : List TyW) : Bool :=
  SourceRecord.shape sc.d &&
    (elabTy sc none sc.d.site (tyN "T" args)).toOption == some (.param 0) &&
    (typeApplicationFault sc none sc.d.site (here "T") args).isNone

-- An empty binding supplies exactly the zero positions T expects.
#guard
  let args := [tyN "A"]
  let sc := scope (tyN "T" args)
  parameter sc args && (expandArgs sc none sc.d.site args).1.any List.isEmpty &&
    (FullArguments.read sc none sc.d.site args).any List.isEmpty

-- The type reader skips the function. Its illegal trailing argument
-- prevents FN-2 from counting positions and gives FN-3 condition 9.
#guard
  let args : List TyW := [[.fnArg (here "p") 1, .prim "u8"]]
  let site := cat 80 90
  let sc := scope (tyN "T" args) [(0, site)]
  parameter sc args && (expandArgs sc none sc.d.site args).1.isNone &&
    (FullArguments.read sc none sc.d.site args).isNone &&
    rawArgsOf sc (Inventory.ofProgram sc.pr sc.l3 sc.p) sc.d == [(.semantic, condRej "FN-3" 9 site ["p", "u8"])]

-- The fallback unit branch of namedTy needs a module or an enum
-- variant. Neither has a class admitted by a type-name lookup.
example {sc : NameScope} {pt : Point} {s : Site} {q : Path} {found : Found}
    (hit : lookup sc (typeNameUse q pt s) = .ok found) (args : List TArg) :
    namedTy found args sc ≠ .unit := by
  cases found with
  | «local» => intro eq; cases eq
  | target dst cls =>
    obtain ⟨_, candidate, allowed⟩ := PartTypes.target_source rfl hit
    change cls ∈ [DeclClass.genericType, .nominalType] at allowed
    cases dst with
    | module => simp [targetClasses] at candidate
    | variant =>
      simp only [targetClasses, List.mem_singleton] at candidate
      simp [candidate] at allowed
    | decl => intro eq; cases eq
    | prelude name dom =>
      by_cases run : name = "Run"
      · subst name; intro eq; cases eq
      · simp [namedTy]

private def nested (first : TyW) : TyW :=
  let swap := fun t => WTok.fnArg (here "swap") 1 :: t
  tyN "Holder" [.fnArg (here "relay") 2 :: (swap first ++ swap (tyN "T"))]

private def callbacks (first : TyW) : NameScope :=
  scope (nested first) [(0, cat 70 120), (1, cat 80 95), (2, cat 100 115)]

private def operands (sc : NameScope) : List (Ty × Site) :=
  (rawExchanges sc id).filterMap fun
    | (none, none, ⟨.value t, .exchangeOperand, .targ⟩, s) => some (t, s)
    | _ => none

-- Both written callbacks select T. The enclosing relay occupies raw
-- ordinal zero, so even equal operands have different source sites.
#guard
  let sc := callbacks (tyN "T")
  SourceRecord.shape sc.d && operands sc == [(.param 0, cat 80 95), (.param 0, cat 100 115)] &&
    match FullArguments.read sc none sc.d.site [nested (tyN "T")] with
    | some [.nominal _ [.function (.decl _ "relay")
        [.function (.prel "swap") [.typeParam 0], .function (.prel "swap") [.typeParam 0]]]] => true
    | _ => false

-- A failed first operand must neither manufacture a type nor move
-- the later occurrence to the earlier site.
#guard
  let sc := callbacks (tyN "Missing")
  SourceRecord.shape sc.d && operands sc == [(.param 0, cat 100 115)] &&
    (FullArguments.read sc none sc.d.site [nested (tyN "Missing")]).isNone

end Kernel.Modules.Fixtures.WrittenArguments
