module

public import Whitefoot.Constants
public import Whitefoot.Disposition

/-!
# The judgments of TYPE-9, MSR-1 and CONST-2

Each judgment takes the facts of a program it reads and gives a verdict:
acceptance, or the rejection the rule states at its site, in its stage of
DIAG-4. `Chapter6.lean` derives those facts from the record view: the places
a function's type and const parameters take in its signature and typed body
[FN-2], and the consts a lexical lookup sees [TYPE-6]; it runs each
judgment over each module of a program.
-/

@[expose] public section


namespace Kernel

/-- The condition of CONST-2 that fails, the payload of its rejection. -/
inductive ConstFailure where
  /-- The const item's type is not admitted. -/
  | typeNotAdmitted (item : String) (ty : Ty)
  /-- The const item is the first in item order on a dependency cycle. -/
  | cycle (item : String)
  /-- The `cvalue` defines no value of the type it is judged at. -/
  | noValue (cv : CValue) (ty : Ty)
  /-- A target or an argument writes the const item. -/
  | written (item : String)
  deriving Repr

/-- What CONST-2's lookup payload names after the IDENT's spelling, its role
and the const class: the origins of the consts of that spelling not visible
at the use, or, where there is none, the classes of the visible declarations
of that spelling. -/
inductive LookupOthers where
  | origins (modules : List String)
  | classes (classes : List String)
  deriving Repr

/-- An obligation of an occurrence of an operation table row [OP-17]: its
positive domain atom, the predicate, the selected type arguments and the
operands' positions; or the Domain cell's relation of the row a spelling
names, over its operands. -/
inductive OpObligation where
  | atom (pred : String) (tys : List Ty) (operands : List Nat)
  | domain (row : String)
  deriving Repr

/-- How an operation's resolution fails [OP-7]: no family, a wrong number of
operands or operands of the wrong kind, a written type argument the row does
not take, or agreeing operands with no row whose Operand types cell their
types or the written pair meet. -/
inductive ResolveFailure where
  | noFamily
  | argCount (wanted written : Nat)
  | argKind
  | writtenArg
  | noRow (tys targs : List Ty)
  deriving Repr

/-- How a subscript fails [OP-4]: a base whose cell admits no subscript, a run
selector in another use, an offset outside its cell's offset type or exact
value mode, or the bounds obligation with its disposition. -/
inductive SubscriptFailure where
  | noSubscript (base : Ty)
  | runSelectorUse
  | offset (expected : List Ty)
  | bounds (d : Disposition)
  deriving Repr

/-- What a branch condition fails [OP-5]: its value mode and type, or its
being decided by its basis, with its truth: redundant where the deletion alone
does what the program did, and decided where it does not. -/
inductive ConditionFailure where
  | modeAndType (exact : Bool) (ty : Ty)
  | redundant (truth : Bool)
  | decided (truth : Bool)
  deriving Repr

/-- The payload of a rejection [DIAG-1], as its rule's Rejection line names
it. -/
inductive Payload where
  /-- TYPE-9: the type, the place it would take and the places its Placement
  cell admits. -/
  | placement (ty : Ty) (place : ValuePlace) (admitted : List ValuePlace)
  /-- MSR-1: the measure. -/
  | measure (name : String)
  /-- CONST-2: the condition that fails. -/
  | constCondition (failure : ConstFailure)
  /-- CONST-2's lookup payload: the IDENT's spelling, its role, the const
  class, and the others its lookup names. -/
  | lookup (spelling role constClass : String) (others : LookupOthers)
  /-- OP-7's refusal of `==` or `!=` (part L5): the operands' type. -/
  | operands (ty : Ty)
  /-- OP-17 and OP-4: the obligation and its disposition. -/
  | obligation (o : OpObligation) (d : Disposition)
  /-- OP-7: the spelling and the failed resolution. -/
  | resolution (spelling : String) (f : ResolveFailure)
  /-- OP-4: the condition that fails. -/
  | subscript (f : SubscriptFailure)
  /-- OP-5: the condition's failure. -/
  | condition (f : ConditionFailure)
  /-- OP-10 and OP-14: the argument's type and the shapes the row admits. -/
  | shape (arg : Ty) (admitted : List String)
  /-- OP-11: the two targets whose proper-ancestry exclusion is unproved, or
  the copy place. -/
  | exchange (targets : List String) (copyPlace : Bool)
  /-- OP-12: the substituted path of p that f's row writes, moves out of or
  frees. -/
  | inPlace (path : List String)
  deriving Repr

/-- What a rule states of the repair its rejection carries [DIAG-5]. DIAG-5
selects a repair's alternatives (part L13); a rule states that a repair is
carried and, where it does, what the repair states. -/
inductive Repair where
  /-- A repair, its alternatives as DIAG-5 selects them. -/
  | given
  /-- CONST-2's repair for a STRING of another byte length, which states the
  STRING's byte length. -/
  | stringLength (bytes : Nat)
  /-- The repair of an `==` whose operands' type is not an equality type: the
  part OP-16 names (`eqRepairPart`). -/
  | eqPart (part : Ty)
  /-- OP-5's repair of a condition its basis decides: remove the test and its
  dead branch, keeping the selected branch, the true one or the false one, with its
  execution and delivery [GIVE-1]. -/
  | removeTest (keeps : Bool)
  deriving Repr

/-- A verdict: acceptance, or a rejection by a rule at a site in a stage, with
its payload and the repair it carries, if any. -/
inductive Verdict where
  | accept
  | reject (rule : String) (stage : Modules.Stage) (site : String) (payload : Payload) (repair : Option Repair)
  deriving Repr

/-- Whether a verdict accepts. -/
def Verdict.accepts : Verdict → Bool
  | .accept => true
  | _ => false

/-- The rule a rejection names, if any. -/
def Verdict.rule? : Verdict → Option String
  | .reject r .. => some r
  | _ => none

/-- The first rejection among verdicts, in order. -/
def firstReject : List Verdict → Verdict
  | [] => .accept
  | .accept :: vs => firstReject vs
  | v :: _ => v

/-! ## TYPE-9 -/

/-- Each place's index, below `siteCount`. -/
def ValuePlace.idx : ValuePlace → Nat
  | .binding => 0 | .valueParam => 1 | .result => 2 | .field => 3 | .payloadField => 4
  | .element => 5 | .entry => 6 | .cellContent => 7 | .sharedState => 8 | .frozenValue => 9
  | .exchangeOperand => 10 | .constItem => 11

/-- The number of places. -/
def siteCount : Nat := 12

/-- Every place, in index order. -/
def ValuePlace.all : List ValuePlace :=
  [.binding, .valueParam, .result, .field, .payloadField, .element, .entry, .cellContent,
    .sharedState, .frozenValue, .exchangeOperand, .constItem]

-- spec TYPE-9 555070c9eb3f89ed
/-- The types one step below a place of a type, each with the place it takes:
a struct's fields at a field, an enum's payload fields at a payload field, the
element type at an element, a map's entry type at an entry, a cell's content
type at the content of a cell, a shared object's state type at its state, and
a frozen object's value type at its value, as the Parts cell gives them. A
form of constant capacity zero takes its element type at an element all the
same. A type parameter's places are its argument's, in each instance. -/
def placeStepTys (inv : Inventory) (t : Ty) : List (Ty × ValuePlace) :=
  match t with
  | .named _ ts cs fs =>
    match (rowOf inv t).parts with
    | .fieldsOwned => (declFieldTys inv t ts cs fs).map (·, ValuePlace.field)
    | .payloadFieldsOwned => (declFieldTys inv t ts cs fs).map (·, ValuePlace.payloadField)
    | .elementsOwned => (ts.take 1).map (·, ValuePlace.element)
    | .contentOwned => (ts.take 1).map (·, ValuePlace.cellContent)
    | .entriesOwned | .entriesReached => (ts.take 1).map fun v => (Ty.option v, ValuePlace.entry)
    | .stateReached => (ts.take 1).map (·, ValuePlace.sharedState)
    | .valueReached => (ts.take 1).map (·, ValuePlace.frozenValue)
    | _ => []
  | _ => []

/-- A type at a place reachable from a type at a place by steps of
`placeStepTys`. -/
inductive PlaceReach (inv : Inventory) : Ty → ValuePlace → Ty → ValuePlace → Prop where
  | refl (t : Ty) (s : ValuePlace) : PlaceReach inv t s t s
  | step (t : Ty) (s : ValuePlace) (u : Ty) (s' : ValuePlace) (w : Ty) (s'' : ValuePlace) :
      (u, s') ∈ placeStepTys inv t → PlaceReach inv u s' w s'' → PlaceReach inv t s w s''

-- spec TYPE-9 94b345fbf75e3f0b
/-- A value of a type takes a place: the type's Placement cell admits it, and
each type below it takes the place its step gives, its row admitting that
place. A type argument is judged at its instance: the instance's type is the
form with its arguments substituted, so each argument takes the places its
parameter takes in the declaration's fields. -/
def PlacementHolds (inv : Inventory) (t : Ty) (s : ValuePlace) : Prop :=
  ∀ u s', PlaceReach inv t s u s' → (rowOf inv u).placement.admits s' = true

/-- What a type at a place reaches of TYPE-9: a type at or below it whose
Placement cell refuses the place it takes, with that place, and which pairs of
a type parameter and a place (`k * siteCount + idx`) it reaches. -/
structure PlaceSum where
  refused : Option (Ty × ValuePlace) := none
  needs : List Nat := []
  deriving BEq, Repr

/-- Two summaries joined: the first refused type, and every pair either reaches. -/
def PlaceSum.join (a b : PlaceSum) : PlaceSum := ⟨a.refused <|> b.refused, unionSorted a.needs b.needs⟩

/-- The placement summary table: one summary per declaration and capacity
form, its refused type written in the declaration's own parameters. -/
abbrev PlaceTable := List ((DeclId × Cap) × PlaceSum)

def PlaceTable.get (S : PlaceTable) (k : DeclId × Cap) : PlaceSum :=
  ((S.find? (·.1 == k)).map (·.2)).getD {}

/-- A type's summary at a place where its own row decides it: the type itself
where its Placement cell refuses the place. -/
def ownPlaceSum (inv : Inventory) (t : Ty) (s : ValuePlace) : PlaceSum :=
  if (rowOf inv t).placement.admits s then {} else { refused := some (t, s) }

mutual
/-- A type's summaries at every place, in index order, under a table. The
refused type is the type itself where its row refuses the place; else the one
its declaration's summary names, read at its arguments; else the first its
arguments give at a pair of a parameter and a place the declaration reaches. -/
def placeSums (inv : Inventory) (S : PlaceTable) : Ty → List PlaceSum
  | .param k => ValuePlace.all.map fun s => ({ needs := [k * siteCount + s.idx] } : PlaceSum)
  | .named d ts cs fs =>
    let args := placeSumsList inv S ts
    let inner := S.get (d, capOf cs)
    let below := inner.needs.foldl
      (fun (acc : PlaceSum) n => acc.join ((args.getD (n / siteCount) []).getD (n % siteCount) {}))
      ({ refused := inner.refused.map fun (u, s') => (u.subst ts cs fs, s') } : PlaceSum)
    ValuePlace.all.map fun s => (ownPlaceSum inv (.named d ts cs fs) s).join below
  | .int b s => ValuePlace.all.map (ownPlaceSum inv (.int b s))
  | .float b => ValuePlace.all.map (ownPlaceSum inv (.float b))
  | .unit => ValuePlace.all.map (ownPlaceSum inv .unit)
  | .run q e => ValuePlace.all.map (ownPlaceSum inv (.run q e))

/-- `placeSums` over a list, in order. -/
def placeSumsList (inv : Inventory) (S : PlaceTable) : List Ty → List (List PlaceSum)
  | [] => []
  | t :: ts => placeSums inv S t :: placeSumsList inv S ts
end

/-- One round of the placement summaries: each key's summary over the types
one step below its generic instance, each at the place its step gives. A
key's refused type, once found, stays: so it is one that the fewest rounds
reach, the first in step order among them, and each round that changes a key
turns its refused type from none to some or adds a pair to its `needs`. -/
def placeRound (inv : Inventory) (S : PlaceTable) : PlaceTable :=
  (keys inv).map fun k =>
    let found := (placeStepTys inv (keyTy inv k)).foldl
      (fun (acc : PlaceSum) (u, s) => acc.join ((placeSums inv S u).getD s.idx {})) ({} : PlaceSum)
    (k, { found with refused := (S.get k).refused <|> found.refused })

/-- The placement summaries: the least fixed point of `placeRound`. -/
def placeSummaries (inv : Inventory) : PlaceTable :=
  iterateRounds (placeRound inv) (roundBoundBy inv siteCount) ((keys inv).map fun k => (k, ({} : PlaceSum)))

/-- A type's summary at a place, under a table. A caller with many questions
computes `placeSummaries` once and reads it here. -/
def placeSumIn (inv : Inventory) (S : PlaceTable) (t : Ty) (s : ValuePlace) : PlaceSum :=
  (placeSums inv S t).getD s.idx {}

/-- A type's summary at a place, under the placement summaries. -/
def placeSumAt (inv : Inventory) (t : Ty) (s : ValuePlace) : PlaceSum :=
  placeSumIn inv (placeSummaries inv) t s

/-- Whether a value of a type may take a place: `PlacementHolds`, computed. -/
def decidePlacement (inv : Inventory) (t : Ty) (s : ValuePlace) : Bool :=
  (placeSumAt inv t s).refused.isNone

-- spec TYPE-9 64126a5817638ae9
/-- The first type of a list, each at its place, whose Placement cell refuses
the place, each type's parts taken in declared order before the next of the
list. A type met before gives nothing new, since its parts take the same
places wherever it stands; this ends the walk of a recursive type. The first
argument bounds the steps. -/
def firstRefusedPart (inv : Inventory) : Nat → List (Ty × ValuePlace) → List Ty → Option (Ty × ValuePlace)
  | 0, _, _ => none
  | _ + 1, [], _ => none
  | n + 1, (t, s) :: rest, seen =>
    if (rowOf inv t).placement.admits s then
      if seen.contains t then firstRefusedPart inv n rest seen
      else firstRefusedPart inv n (placeStepTys inv t ++ rest) (t :: seen)
    else some (t, s)

/-- What a rejection of a type at a place reports: the type itself or its
first refused part, with the place it would take. The summaries decide whether
one is refused; they keep the refusal the fewest rounds reach, which need not
be the first, so the walk names it. Where the walk's steps run out the
summaries' own refusal is named. `S` is the inventory's `placeSummaries`. -/
def misplacedIn (inv : Inventory) (S : PlaceTable) (t : Ty) (s : ValuePlace) : Option (Ty × ValuePlace) :=
  (placeSumIn inv S t s).refused.map fun found => (firstRefusedPart inv (2 ^ 24) [(t, s)] []).getD found

/-- `misplacedIn` under the placement summaries. -/
def misplacedAt (inv : Inventory) (t : Ty) (s : ValuePlace) : Option (Ty × ValuePlace) :=
  misplacedIn inv (placeSummaries inv) t s

-- spec TYPE-9 5cc920af2ad11b35
/-- What takes a place: a value of a type, or a reference, which takes no
place [TYPE-8] and so may name a referent of any type. -/
inductive Placed where
  | value (t : Ty)
  | reference (referent : Ty)
  deriving Repr

/-- Where a TYPE-9 rejection is reported: the complete `type`, the complete
`targ` of a written type argument, the complete `call` whose operand supplies
a type argument, or the complete consumed `place` of a move. -/
inductive Type9At where
  | type
  | targ
  | call
  | consumed
  deriving DecidableEq, Repr

/-- One question of TYPE-9: what takes a place, the place, and where a
refusal is reported. -/
structure PlaceQuestion where
  placed : Placed
  site : ValuePlace
  at_ : Type9At
  deriving Repr

/-- The places a function's signature and body give values of types written
with its type and const parameters, which its signature and typed body give
(`fnPlaces` in `Chapter6.lean`). A type argument takes, in each instance,
every place its parameter takes in the instantiated declaration, so these
types are read at the instance's arguments (`instQuestions`). -/
abbrev FnPlaces := List (Ty × ValuePlace)

/-- The questions of an instance of a function: each of its places read at the
instance's type, const and function arguments `args`, `cargs` and `fargs`, reported at a
written `targ` or at the `call` whose operands supply them. -/
def instQuestions (places : FnPlaces) (args : List Ty) (cargs : List CArg) (fargs : List FnTy) (at_ : Type9At) :
    List PlaceQuestion :=
  places.map fun (t, s) => (⟨.value (t.subst args cargs fargs), s, at_⟩ : PlaceQuestion)

/-- The questions of a program's own declarations: each field type at a
field, and each payload field type at a payload field, reported at the
`type` written there. -/
def declQuestions (own : List (String × Decl)) : List PlaceQuestion :=
  own.flatMap fun (_, d) =>
    d.fields.map (fun f => (⟨.value f.ty, .field, .type⟩ : PlaceQuestion)) ++
      (d.variants.flatMap (·.fields)).map fun f => (⟨.value f.ty, .payloadField, .type⟩ : PlaceQuestion)

-- spec TYPE-9 656f45a032f0d80a
/-- The question a move asks: the moved value takes the place it moves to,
reported at the consumed place. A value whose type takes only the content of
a cell is refused there, as no move's destination is a cell's content. -/
def moveQuestion (t : Ty) (dest : ValuePlace) : PlaceQuestion := ⟨.value t, dest, .consumed⟩

/-- The text of a TYPE-9 site. -/
def Type9At.text : Type9At → String
  | .type => "type" | .targ => "targ" | .call => "call" | .consumed => "place"

-- spec TYPE-9 21ab60044be41602
-- spec TYPE-9 998e88cee4269034
/-- TYPE-9 over a program's questions, in the semantic stage: the first
question whose type refuses its place, or a type below it refuses the place
its step gives, is rejected at its site, with the refused type `misplacedIn`
gives (`PlaceFaultReached`), the place it would take and the places its
Placement cell admits, and with a repair. `S` is the inventory's
`placeSummaries`. -/
def judgeType9In (inv : Inventory) (S : PlaceTable) (qs : List PlaceQuestion) : Verdict :=
  firstReject (qs.map fun q =>
    match q.placed with
    | .reference _ => .accept
    | .value t =>
      match misplacedIn inv S t q.site with
      | none => .accept
      | some found =>
        .reject "TYPE-9" .semantic q.at_.text
          (.placement found.1 found.2 (ValuePlace.all.filter (rowOf inv found.1).placement.admits)) (some .given))

/-- `judgeType9In` under the placement summaries. -/
def judgeType9 (inv : Inventory) (qs : List PlaceQuestion) : Verdict :=
  judgeType9In inv (placeSummaries inv) qs

/-! ## OP-16 -/

/-- What OP-16 gives an `==` or `!=` whose operands have type `t`: acceptance
for an equality type; otherwise no row of the operation table [OP-7, part L5]
admits the pair, a rejection whose repair names `eqRepairPart`. The rejecting
rule is OP-7's, so OP-16 is only the source of the repair. -/
def eqVerdict (inv : Inventory) (ctx : List Bound) (t : Ty) : Verdict :=
  if decideEq inv ctx t then .accept
  else .reject "OP-7" .semantic "operator" (.operands t) ((eqRepairPart inv ctx t).map .eqPart)

/-! ## MSR-1 -/

-- spec MSR-1 486b5cf085f66348
-- spec MSR-1 a8a3ec5c1e4f1fbd
/-- The measure of a type a name reads, if its Measures cell names one: a
readonly field for `len`, `cap`, `head` and `bytes`; a run's length and a page
count are read in the same form and are no place. -/
def measureNamed (inv : Inventory) (t : Ty) (name : String) : Option MeasureCell :=
  (measuresOf inv t).find? (·.name == name)

-- spec MSR-1 21ab60044be41602
-- spec MSR-1 af2659873a2759bb
/-- MSR-1 at a borrow whose complete place selects the measure `name` of a
place of type `t`, in the semantic stage: refused when no field declares the
measure, with the measure and a repair. -/
def judgeMsr1Borrow (inv : Inventory) (t : Ty) (name : String) : Verdict :=
  match measureNamed inv t name with
  | some m => if m.isField then .accept else .reject "MSR-1" .semantic "place" (.measure name) (some .given)
  | none => .accept

/-! ## CONST-2 -/

/-- What CONST-2 judges of a module: its const items in item order, what its
lookups find, and the const items a target or an argument writes. What a
lookup finds is TYPE-6's (`constProgramWith` in `Chapter6.lean`): each const
item with each IDENT of its `cvalue` whose lookup found a visible const,
whatever that const's value; the consts of other modules those lookups find,
each with the type and value it has in its own module's interface, where it
has one; the consts not visible there, each with its spelling and origin;
and the visible declarations of other classes, each with its spelling and
class. -/
structure ConstProgram where
  items : List ConstItem
  resolved : List (String × String) := []
  visible : ConstEnv := []
  hidden : List (String × String) := []
  declared : List (String × String) := []
  writes : List String := []

-- spec CONST-2 4a03f5b2de71108a
/-- The first IDENT `cvalue`, in item order, whose lookup finds no visible
const of its spelling, with its lookup payload: its spelling, its role, which
a `cvalue` gives as a value, the const class, and the origins of the consts
of that spelling not visible there or, where there is none, the classes of
the visible declarations of that spelling. Whether an IDENT resolves is its
lookup's alone, never whether the const it finds has a value. -/
def unresolvedIdent (p : ConstProgram) : Option Payload :=
  (p.items.findSome? fun c => c.value.idents.find? fun x => !p.resolved.contains (c.name, x)).map fun x =>
    let origins := (p.hidden.filter (·.1 == x)).map (·.2)
    .lookup x "value" "const"
      (if origins.isEmpty then .classes ((p.declared.filter (·.1 == x)).map (·.2)) else .origins origins)

/-- The repair of a `cvalue` that defines no value: for a STRING judged at a
type of `len constant` with `u8` elements, one that states the STRING's byte
length; otherwise a repair DIAG-5 selects. -/
def cvalueRepair (inv : Inventory) : CValue → Ty → Repair
  | .str text, t =>
    match (rowOf inv t).measures, elementType inv t with
    | [.lenConstant], some (.int 8 false) => .stringLength (stringBytes text).length
    | _, _ => .given
  | _, _ => .given

/-- The fault of a const that has no value, with that const: each such const is judged with
every other const that has none standing for its declared type, with a value
no `cvalue` reads, as `evalCV` only copies the value an IDENT names. So each
fault is the const's own, whatever the consts it names hold. Of these, the
first in item order whose `cvalue` defines no value of its type. Where no
const has a fault of its own, the fault of the first without a value judged
with the values alone, whose `cvalue` names a const that has none. So a module
with a const that has no value is never accepted. -/
def firstFaultItem (inv : Inventory) (env : ConstEnv) (items : List ConstItem) : Option (ConstItem × CFault) :=
  let missing := items.filter fun c => !env.any (·.1 == c.name)
  let faultIn (e : ConstEnv) (c : ConstItem) : Option (ConstItem × CFault) :=
    match evalCV inv e c.value c.ty with
    | .error f => some (c, f)
    | .ok _ => none
  let typed : ConstEnv := env ++ missing.map fun c => (c.name, c.ty, Owned.unit)
  let faults := missing.filterMap (faultIn typed)
  match faults.head? with
  | some f => some f
  | none => missing.head?.bind (faultIn env)

/-- The fault `firstFaultItem` finds, without its const item. -/
def firstFault (inv : Inventory) (env : ConstEnv) (items : List ConstItem) : Option CFault :=
  (firstFaultItem inv env items).map (·.2)

-- spec CONST-2 1e1f091c366696a8
-- spec CONST-2 ca7f5c14d161be8a
-- spec CONST-2 8f0f46abfd3c291c
-- spec CONST-2 63c2385430930271
-- spec CONST-2 964ad55c68b0c198
-- spec CONST-2 fcd90197196b8035
-- spec CONST-2 e525e71bac124e20
-- spec CONST-2 eeec7d40d72622d1
/-- CONST-2 over a module: the lookups in the resolution stage, refused with
the lookup payload; then, in the semantic stage, each const item's type
admitted, the dependency graph acyclic, each `cvalue` defining a value of its
type, and no target or argument writing a const item, each refused with the
condition that fails. Every rejection carries a repair, one that states a
STRING's byte length for a STRING of another byte length. -/
def judgeConst2 (inv : Inventory) (p : ConstProgram) : Verdict :=
  let reject (site : String) (f : ConstFailure) (r : Repair) : Verdict :=
    .reject "CONST-2" .semantic site (.constCondition f) (some r)
  match unresolvedIdent p with
  | some payload => .reject "CONST-2" .resolution "IDENT" payload (some .given)
  | none =>
    match p.items.find? (!decideConstAdmitted inv ·.ty) with
    | some c => reject "const item" (.typeNotAdmitted c.name c.ty) .given
    | none =>
      match firstOnCycle p.items with
      | some x => reject "const item" (.cycle x) .given
      | none =>
        match firstFault inv (evalConsts inv p.visible p.items) p.items with
        | some (.noValue cv t) => reject "cvalue" (.noValue cv t) (cvalueRepair inv cv t)
        | none =>
          match p.writes with
          | x :: _ => reject "target" (.written x) .given
          | [] => .accept

end Kernel
