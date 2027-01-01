import Fixtures.ExchangeRuns
import Fixtures.OwnershipProbes
import Fixtures.Chapter6Testing
import Whitefoot.Calls
import Whitefoot.ExchangeOf
import Whitefoot.StateCode
import Whitefoot.TypeProof.Storage

/-!
# OP-11 judged from one description of an exchange

OP-11 asks three things of `swap(first: p, second: q)`, and a different layer
settles each: one type for both operands is TYPE-5's (chapter 6's report, and
`evTyped` of part L4's body), a type that is no copy type is judged at the
written bound (`exchangeCopy`), and no possible ancestry is judged on the
places chapter 7 resolves (`exchangeTargetsApart`). `programOp11` gives the
last two as one verdict at each exchange's point.

A `Description` gives one function whose body is one exchange. The source
program chapter 6 checks and the body chapter 7 analyzes are both made from
it, over the inventory of that source program, and two parameters are apart
only where `rowApart` finds it in the description's own row. No answer about
types, copying or places is written beside a case.
-/

namespace ExchangeTargets

open Kernel

section
open Kernel.Modules Kernel.Modules.Fixtures Kernel.Modules.Fixtures.Chapter6Testing

/-- A step of an operand below its parameter: a field by its position, or the
slot an index parameter names. -/
inductive Step where
  | field (i : Nat)
  | slot (index : String)

/-- An operand: a reference parameter, passed whole or below its referent. -/
structure Operand where
  param : String
  steps : List Step := []

/-- `fn f<T: bound>(params, indices) writes(row) { swap(first: first, second: second); }`
beside the structs it names. Field `i` of a struct is written `fi`. -/
structure Description where
  /-- The `nocopy` structs, each with its fields' types. -/
  structs : List (String × List TyW) := []
  /-- The bound of the one type parameter `T`, where there is one. -/
  generic : Option (Option String) := none
  /-- The reference parameters with their referents' types. -/
  params : List (String × TyW)
  /-- The `u64` parameters. -/
  indices : List String := []
  first : Operand
  second : Operand
  /-- The paths the row writes, each a parameter and fields. -/
  row : List (String × List Nat)
  /-- The type argument of the instance chapter 7 analyzes, for `T`. -/
  actuals : List TyW := []

private def fieldName (i : Nat) : String := s!"f{i}"

private def Operand.atom (o : Operand) (s : Site) : AtomW :=
  if o.steps.isEmpty then rd o.param s else
    .borrow (place o.param s (.referent :: o.steps.map fun
      | .field i => .field (fieldName i)
      | .slot x => .index (.read { base := x, site := s })))

/-- The exchange as the source writes it. -/
def Description.call (d : Description) : CallW :=
  callW (here "swap") (cat 102 118) [("first", d.first.atom (cat 105 109)), ("second", d.second.atom (cat 112 117))]

/-- The source program. -/
def Description.source (d : Description) : Program :=
  constructed (((Modules.indexed d.structs).map fun (i, (name, fields)) =>
      .decl { kind := .struct, name, modifier := .nocopy, site := cat (10 + 20 * i) (15 + 20 * i),
              fields := (Modules.indexed fields).map fun (j, ty) =>
                { name := fieldName j, ty, site := cat (16 + 20 * i + 3 * j) (18 + 20 * i + 3 * j) } }) ++
    [unitGeneric "f" (d.generic.toList.map fun bound => { name := "T", bound }) 100
      [stmt (.call d.call) (cat 102 119)]
      (d.params.map (fun (name, ty) => { name, kind := "&", ty }) ++
        d.indices.map fun name => { name, ty := tyP "u64" })
      (d.row.flatMap fun (name, path) =>
        .lit "writes" :: .binder name :: path.map fun i => .lit ("." ++ fieldName i)),
     mainWith []])

/-- Chapter 6's reports on the source program. -/
def Description.reports (d : Description) : List (String × List String) :=
  (moduleReports fixtureParams l3Fixture d.source Kernel.Modules.Fixtures.bundleModule).map
    fun x => (x.2.rule, x.2.payload)

/-- The scope of `f` in the source program. -/
def Description.scope (d : Description) : Option NameScope :=
  (definitionOf d.source (.decl Kernel.Modules.Fixtures.bundleModule "f")).map
    fun (m, f, decl) => NameScope.of fixtureParams l3Fixture d.source m f decl

/-- The source program's inventory, which chapter 6 and the cells of chapter 7
both read. -/
def Description.inventory (d : Description) : Inventory :=
  Inventory.ofProgram fixtureParams l3Fixture d.source

/-- Whether `f`'s exchange is over a copy type at its written bound. -/
def Description.copy (d : Description) : Bool :=
  d.scope.any fun sc => exchangeCopy (typeDecl sc d.inventory).2 0 d.call

/-- A written type of the source program, in the instance analyzed. -/
def Description.typeOf (d : Description) (t : TyW) : Ty :=
  match d.scope with
  | none => .unit
  | some sc => (elabTy! sc none t).subst (d.actuals.map (elabTy! sc none)) [] []

/-- The property cells of the source program's types. -/
def Description.cells (d : Description) : TypeCells Ty := L3.actualCells d.inventory fun _ => none

/-- The type of `f`'s index parameters. -/
def Description.indexTy (d : Description) : Ty := d.typeOf (tyP "u64")

private def u64 : TyW := tyP "u64"
private def named (n : String) (args : List TyW := []) : TyW := tyN n args

private def whole (t u : TyW) (structs : List (String × List TyW) := []) : Description :=
  { structs, params := [("a", t), ("b", u)], first := ⟨"a", []⟩, second := ⟨"b", []⟩, row := [("a", []), ("b", [])] }

/-- Two structs, neither a copy type, with disjoint targets: only the types
are wrong. -/
def typesDiffer : Description := whole (named "A") (named "B") [("A", [u64]), ("B", [u64])]

/-- Two parameters of one type, both written: every layer accepts. -/
def twoWritten : Description := whole (named "A") (named "A") [("A", [u64])]

/-- Two parameters of a copy type. -/
def copied : Description := whole u64 u64

/-- `T` with no bound, analyzed at `u64`. -/
def generic : Description := { whole (named "T") (named "T") with generic := some none, actuals := [u64] }

/-- `T: copy`, analyzed at `u64`. -/
def genericCopy : Description := { generic with generic := some (some "copy") }

/-- `swap(first: a, second: &b^.f1)`: `a` may be passed `b^.f0`, and the row
keeps it apart from what is exchanged. -/
def besideField : Description := {
  structs := [("A", [u64]), ("Pair", [named "A", named "A"])]
  params := [("a", named "A"), ("b", named "Pair")]
  first := ⟨"a", []⟩, second := ⟨"b", [.field 1]⟩, row := [("a", []), ("b", [1])] }

/-- `swap(first: &rows^[i].f0, second: &rows^[j].f0)`, as
`own7-pos-exchange-of-field-ending-targets` writes it. -/
def fieldEnding (j : String) : Description := {
  structs := [("A", [u64]), ("Row", [named "A", u64])]
  params := [("rows", named "Slots" [named "Row"])], indices := ["i", "j"]
  first := ⟨"rows", [.slot "i", .field 0]⟩, second := ⟨"rows", [.slot j, .field 0]⟩, row := [("rows", [])] }

end

local instance : DecidableEq Ty := Ty.decEq
/-- Of the types, `rowApart` reads the invariants they carry; the descriptions
declare none. -/
local instance : TypeSys Ty where
  rangeReferent t := t matches .run ..
  intRange _ := none
  variants _ := none
  resultParts _ := none
  step _ _ := none
  invariantReads _ _ _ := []

local instance : ContractReads Unit where
  reads _ := []

/-- The steps of an operand below a referent of type `t`, its indices the
symbols of `f`'s index parameters. -/
private def lowerSteps (tc : TypeCells Ty) (indices : List String) : Ty → List Step → List (StepR Ty)
  | _, [] => []
  | t, .field i :: ss => .field i :: lowerSteps tc indices ((tc.fields t).getD i t) ss
  | t, .slot x :: ss => .index t (.at (100 + indices.idxOf x)) :: lowerSteps tc indices ((tc.elem t).getD t) ss

private def Description.place (d : Description) (o : Operand) : RPlace Ty :=
  let t := ((d.params.lookup o.param).map d.typeOf).getD .unit
  ⟨.binding o.param, .deref :: lowerSteps d.cells d.indices t o.steps⟩

/-- `f`'s instance as chapter 7 analyzes it. -/
def Description.body (d : Description) : Body Ty :=
  { params := d.params.map (fun (x, t) => (x, d.typeOf t, .ref)) ++ d.indices.map fun x => (x, d.indexTy, .own)
    syms := (List.range d.indices.length).map fun i => (.at (100 + i), d.indices.getD i "")
    row := d.row.map fun (x, path) => ⟨.writes, ⟨x, path.map .field⟩⟩
    nodes := [{ evs := [.swap (d.place d.first) (d.place d.second), .scopeExit []], succ := [1] },
      { evs := [.ret [.leaf (.lit .unit)] none] }] }

/-- The answers at `f`'s nodes: an index is below its window's length, two
parameters are apart where `f`'s row says so (`rowApart`), and nothing else is
proved. -/
def Description.answers (d : Description) (q : Query Ty) : Bool :=
  let boundary : Boundary Ty Unit := {
    params := d.params.map (fun (x, t) => ⟨x, .ref, d.typeOf t⟩) ++ d.indices.map fun x => ⟨x, .owned, d.indexTy⟩
    results := [.unit]
    row := d.row.map fun (x, path) => { cat := .writes, root := x, steps := path.map fun i => .field (fieldName i) }
    waits := false, requires := [], ensures := [], supplied := false }
  let step : RStep → Option (StepR Ty) := fun s =>
    ((List.range 8).find? fun i => s == .field (fieldName i)).map .field
  let node : OverlapAt Ty := {
    tc := d.cells
    pr := fun
      | .ltLen .. => true
      | _ => false
    resolve := fun c => (c.steps.mapM step).map fun ss => .path ⟨c.root, ss⟩
    opened := [] }
  (node.withRow boundary).pr q

/-- What each layer says of an exchange. -/
structure Judged where
  /-- Chapter 6's reports on the source. -/
  reports : List (String × List String) := []
  /-- Whether the operands' type is a copy type at the written bound. -/
  copy : Bool := false
  /-- Whether part L4's body has the exchange's operands of one type. -/
  typed : Bool := true
  /-- OWN-7's verdict on each possible pair of targets. -/
  pairs : List PathVerdict
  /-- Whether part L4's premise on exchanges holds. -/
  apart : Bool := true
  /-- `programOp11`: each exchange's point with its rejection, if any. -/
  op11 : List ((Nat × Nat × Nat) × Option String) := [((0, 0, 0), none)]
  deriving BEq, Repr

private def siteOf : Verdict → Option String
  | .accept => none
  | .reject rule _ site _ _ => some s!"{rule} at {site}"

/-- The layers' answers, each from the description alone. `alter` changes the
body chapter 7 analyzes and nothing chapter 6 reads. -/
def Description.judged (d : Description) (alter : Body Ty → Body Ty := id) : Judged :=
  let b := alter d.body
  let pr : Nat → Nat → Query Ty → Bool := fun _ _ => d.answers
  let c : Ctx Ty := { tc := d.cells, pr := pr 0, body := b, node := 0 }
  let copy := d.copy
  { reports := d.reports
    copy
    typed := callsTyped d.cells [b]
    pairs := (exchangePairs (entryState b) (d.place d.first) (d.place d.second)).map fun x =>
      exchangeVerdict c.tc c.proves x.1 x.2
    apart := programArgsApart d.cells pr [b]
    op11 := (programOp11 d.cells pr (fun _ _ _ => copy) [b]).map fun (k, v) => (k, siteOf v) }

private def expect (name : String) (got want : Judged) : IO Unit :=
  if got == want then pure () else throw (IO.userError s!"{name}: {reprStr got}, expected {reprStr want}")

/-! ## The operands' types [TYPE-5]

A report writes a declared type by its module and name (`DeclId.text`). `:..` is the
bundle's own module, whose package and path are empty. -/

#eval expect "operands of two types" typesDiffer.judged
  { reports := [("TYPE-5", ["condition 4", "&:..A", "&:..B"])], typed := false, pairs := [.disjoint] }

#eval expect "two written parameters" twoWritten.judged { pairs := [.disjoint] }

/-! Chapter 7's body is typed by its own declarations: changing the second
parameter's type there alone is found there, beside a source with no report. -/
#eval expect "the second operand's type changed in chapter 7's body alone"
  (twoWritten.judged fun b => { b with params := b.params.map fun (x, t, m) =>
    (x, if x == "b" then twoWritten.indexTy else t, m) })
  { typed := false, pairs := [.disjoint] }

/-! ## The copy type at the written bound

At `u64` the instance of an unbounded `T` has a copy type, and OP-11 asks it
nothing. -/

#eval expect "an exchange of two `u64`" copied.judged
  { copy := true, pairs := [.disjoint], op11 := [((0, 0, 0), some "OP-11 at first operand")] }
#guard generic.body.params.all fun (_, t, _) => generic.cells.copy t
#eval expect "an exchange of two `T` at `u64`" generic.judged { pairs := [.disjoint] }
#eval expect "an exchange of two `T: copy`" genericCopy.judged
  { copy := true, pairs := [.disjoint], op11 := [((0, 0, 0), some "OP-11 at first operand")] }

/-! ## The targets, apart by the function's row [EFF-5, OWN-7] -/

#eval expect "a parameter with a field of another" besideField.judged { pairs := [.disjoint] }
#eval expect "one field of two elements" (fieldEnding "j").judged { pairs := [.sameOrDisjoint] }
#eval expect "one field of one element" (fieldEnding "i").judged { pairs := [.same] }

/-! Without `b.f1` in its row nothing compares the two at a call, so nothing
tells them apart. Only chapter 7's side is asked: chapter 6 does not compare a
body with its row, which part L6 does [EFF-1], so the source has no report. -/
#eval expect "the second target left out of the row" { besideField with row := [("a", [])] }.judged
  { pairs := [.overlap], apart := false, op11 := [((0, 0, 0), some "OP-11 at exchange")] }

/-! ## Entries of a map [TYPE-12, OWN-7]

The fixtures of the abstract machine have no map, so these cases are judged
and not run. An entry is exchanged with a local, an `Option` of the value type
as an entry is; the key set that selects the entry is a local's, or lies in an
entry of the map itself. Two entries are exchanged whichever keys or key sets
select them, though nothing tells their keys apart; an entry under a key and
one below a key set begin places of different kinds and are not. -/

private def groupTy := Ty.named (.program Kernel.bundleModule "Group") [] [] []
private def mapTy := Ty.prelude "ConcurrentHashMap" [groupTy]
private def entriesTy := Ty.prelude "Entries" [groupTy]
private def groupCells := L3.actualCells (Inventory.of [("Group", {
  fields := [{ name := "keys", ty := keySetTy }] })]) (fun _ => none)

/-- Whether `entries = &m^[k]` is formed and `swap` of `entries^[8]` with
`spare` is typed, accepted by chapter 7, and kept apart by the premise and by
OP-11. -/
private def entryExchanged (inside entryFirst : Bool) : List Bool :=
  let c : Ctx Ty := {
    tc := groupCells
    body := {
      params := [("m", mapTy, .own), ("keys", keySetTy, .own), ("spare", Ty.option groupTy, .own)]
      locals := [("entries", entriesTy, .ref)] }
    node := 0
    pr := fun _ q => match q with
      | .ltLen .. | .variant .. => true
      | _ => false }
  let set : RPlace Ty := if inside then ⟨.binding "m", [.key 1, .payload 1 0, .field 0]⟩ else ⟨.binding "keys", []⟩
  let entry : RPlace Ty := ⟨.binding "entries", [.deref, .index entriesTy 8]⟩
  let spare : RPlace Ty := ⟨.binding "spare", []⟩
  let (p, q) := if entryFirst then (entry, spare) else (spare, entry)
  let (s, formed) := evStep c (entryState c.body) (.formEntries "entries" ⟨.binding "m", []⟩ set 7)
  [formed.isEmpty, evTyped c.tc [c.body] 0 c.body (.swap p q), (evStep c s (.swap p q)).2.isEmpty,
    argumentsApart c s (.swap p q), (judgeOp11 (exchangeOf c false s p q)).accepts]

/-- The two destinations are under different roots. Only the location
of the selecting key set changes. Test the second operand both before
and immediately after the first write, independently of the final state. -/
private def selectorAtExchange (inside : Bool) : List Bool :=
  let c : Ctx Ty := {
    tc := groupCells
    body := {
      params := [("m", mapTy, .own), ("keys", keySetTy, .own), ("spare", Ty.option groupTy, .own)]
      locals := [("entries", entriesTy, .ref)] }
    node := 0
    pr := fun _ q => match q with
      | .ltLen .. | .variant .. => true
      | _ => false }
  let spare : RPlace Ty := ⟨.binding "spare", []⟩
  let keys : RPlace Ty := if inside then spare.extend [.payload 1 0, .field 0] else ⟨.binding "keys", []⟩
  let entry : RPlace Ty := ⟨.binding "entries", [.deref, .index entriesTy 8]⟩
  let form := Ev.formEntries "entries" ⟨.binding "m", []⟩ keys 7
  let (s, errors) := evStep c (entryState c.body) form
  let swap := Ev.swap spare entry
  let copy := c.tc.copy (Ty.option groupTy)
  [evTyped c.tc [c.body] 0 c.body form, errors.isEmpty, evTyped c.tc [c.body] 0 c.body swap,
    (evStep c s swap).2.isEmpty,
    argumentsApart c s swap, (judgeOp11 (exchangeOf c copy s spare entry)).accepts,
    (accessRejection c s entry).isNone, (accessRejection c (writeEffect c s spare) entry).isNone]

#guard selectorAtExchange false == List.replicate 8 true
#guard selectorAtExchange true == List.replicate 7 true ++ [false]

/-- The corresponding history check in isolation. Neither write reaches
the entry. The second key path lies below the destination of the write. -/
private def selectorEnds (inside : Bool) : Bool :=
  let spare := Place.binding ([], 0) "spare"
  let entry := (Place.binding ([], 0) "m").below [8]
  let keys := if inside then spare.below [0, 0] else Place.binding ([], 0) "keys"
  (Held.ref entry [keys]).endedBy (.write spare)

#guard [false, true].map selectorEnds == [false, true]

/-- `entryExchanged`'s five answers for the exchange of two entries of `m`,
where `many` says of each whether it is an entry of a key set's selection or
the entry under one key. -/
private def entriesExchanged (many : Bool × Bool) : List Bool :=
  let c : Ctx Ty := {
    tc := groupCells
    body := {
      params := [("m", mapTy, .own), ("keys", keySetTy, .own), ("others", keySetTy, .own)]
      locals := [("entries", entriesTy, .ref), ("rest", entriesTy, .ref)] }
    node := 0
    pr := fun _ q => match q with
      | .ltLen .. | .variant .. => true
      | _ => false }
  let m : RPlace Ty := ⟨.binding "m", []⟩
  let entry := fun (selected : Bool) (r : String) (k : Sym) =>
    if selected then (⟨.binding r, [.deref, .index entriesTy k]⟩ : RPlace Ty) else m.extend [.key k]
  let (p, q) := (entry many.1 "entries" 8, entry many.2 "rest" 9)
  let (s, first) := evStep c (entryState c.body) (.formEntries "entries" m ⟨.binding "keys", []⟩ 6)
  let (s, second) := evStep c s (.formEntries "rest" m ⟨.binding "others", []⟩ 7)
  [first.isEmpty && second.isEmpty, evTyped c.tc [c.body] 0 c.body (.swap p q),
    (evStep c s (.swap p q)).2.isEmpty, argumentsApart c s (.swap p q),
    (judgeOp11 (exchangeOf c false s p q)).accepts]

/-! ## OP-11 at the exchanges the machine runs

`programOp11` over the bodies of `ExchangeRuns.lean`, whose types are the
machine fixtures' own names; a declaration there is no generic, so its type's
cell is its written bound. -/

open OwnFixture OwnCounter

#eval expectEq "an entry exchanged with a local"
  ([(false, false), (false, true), (true, false), (true, true)].map fun (inside, first) => entryExchanged inside first)
  (List.replicate 4 (List.replicate 5 true))

#eval expectEq "two entries of one map exchanged"
  ([(true, true), (false, false), (true, false), (false, true)].map entriesExchanged)
  (List.replicate 2 (List.replicate 5 true) ++ List.replicate 2 [true, true, true, false, false])

private def op11Of (L : Lowered) (tc : TypeCells T := OwnFixture.cells) : List ((Nat × Nat × Nat) × Option String) :=
  let copyAt := fun (fn j k : Nat) =>
    ((L.prog[fn]?).bind fun b => (b.nodes[j]?).bind fun node => (node.evs[k]?).bind fun
      | .swap p _ => b.placeTy tc p
      | _ => none).any tc.copy
  (programOp11 tc L.pr copyAt L.prog).map fun (k, v) => (k, siteOf v)

#eval expectNone "exchanges with a possible ancestor that OP-11 does not refuse"
  ((ExchangeRuns.ancestry.filter fun (_, L) => (op11Of L).map (·.2) != [some "OP-11 at exchange"]).map (·.1))
#eval expectNone "legal exchanges that OP-11 refuses"
  ((ExchangeRuns.legal.filter fun (_, L, pt, _) => op11Of L != [((pt.1, pt.2, 0), none)]).map (·.1))
#guard [false, true].all fun first =>
  op11Of (OwnProbe.probeAncestorExchange first) OwnProbe.pcells == [((0, 4, 0), some "OP-11 at exchange")]

end ExchangeTargets
