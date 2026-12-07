import Whitefoot.Constants

/-!
# The judgments of TYPE-9, MSR-1 and CONST-2

Each judgment takes the facts of a program it reads as data and gives a
verdict: acceptance, or the rejection the rule states at its site. The facts
the rules that are not in the draft yet would give (the places a function's
type parameter takes in its signature and body [FN-2], the consts a lexical
lookup sees [TYPE-6]) are inputs here; #764 models those rules.
-/

namespace Kernel

/-- The stage a condition is judged in [DIAG-4]. -/
inductive Stage where
  | resolution
  | semantic
  deriving DecidableEq, Repr

/-- A verdict: acceptance, or a rejection by a rule at a site in a stage. -/
inductive Verdict where
  | accept
  | reject (rule : String) (stage : Stage) (site : String)
  deriving DecidableEq, Repr

/-- Whether a verdict accepts. -/
def Verdict.accepts : Verdict → Bool
  | .accept => true
  | .reject .. => false

/-- The rule a rejection names, if any. -/
def Verdict.rule? : Verdict → Option String
  | .accept => none
  | .reject r _ _ => some r

/-- The first rejection among verdicts, in order. -/
def firstReject : List Verdict → Verdict
  | [] => .accept
  | .accept :: vs => firstReject vs
  | v :: _ => v

/-! ## TYPE-9 -/

/-- Each place's index, below `siteCount`. -/
def Site.idx : Site → Nat
  | .binding => 0 | .valueParam => 1 | .result => 2 | .field => 3 | .payloadField => 4
  | .element => 5 | .entry => 6 | .cellContent => 7 | .sharedState => 8 | .frozenValue => 9
  | .exchangeOperand => 10 | .constItem => 11

/-- The number of places. -/
def siteCount : Nat := 12

/-- Every place, in index order. -/
def Site.all : List Site :=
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
def placeStepTys (inv : Inventory) (t : Ty) : List (Ty × Site) :=
  match t with
  | .named _ ts cs =>
    match (rowOf inv t).parts with
    | .fieldsOwned => (declFieldTys inv t ts cs).map (·, Site.field)
    | .payloadFieldsOwned => (declFieldTys inv t ts cs).map (·, Site.payloadField)
    | .elementsOwned => (ts.take 1).map (·, Site.element)
    | .contentOwned => (ts.take 1).map (·, Site.cellContent)
    | .entriesOwned | .entriesReached => (ts.take 1).map fun v => (Ty.option v, Site.entry)
    | .stateReached => (ts.take 1).map (·, Site.sharedState)
    | .valueReached => (ts.take 1).map (·, Site.frozenValue)
    | _ => []
  | _ => []

/-- A type at a place reachable from a type at a place by steps of
`placeStepTys`. -/
inductive PlaceReach (inv : Inventory) : Ty → Site → Ty → Site → Prop where
  | refl (t : Ty) (s : Site) : PlaceReach inv t s t s
  | step (t : Ty) (s : Site) (u : Ty) (s' : Site) (w : Ty) (s'' : Site) :
      (u, s') ∈ placeStepTys inv t → PlaceReach inv u s' w s'' → PlaceReach inv t s w s''

-- spec TYPE-9 94b345fbf75e3f0b
/-- A value of a type takes a place: the type's Placement cell admits it, and
each type below it takes the place its step gives, its row admitting that
place. A type argument is judged at its instance: the instance's type is the
form with its arguments substituted, so each argument takes the places its
parameter takes in the declaration's fields. -/
def PlacementHolds (inv : Inventory) (t : Ty) (s : Site) : Prop :=
  ∀ u s', PlaceReach inv t s u s' → (rowOf inv u).placement.admits s' = true

mutual
/-- A type's summaries at every place, in index order, under a table: whether
some type at or below it refuses the place it takes, and which pairs of a
type parameter and a place (`k * siteCount + idx`) it reaches. -/
def placeSums (inv : Inventory) (S : Table) : Ty → List Summary
  | .param k => Site.all.map fun s => ({ needs := [k * siteCount + s.idx] } : Summary)
  | .named d ts cs =>
    let args := placeSumsList inv S ts
    let inner := S.get (d, capOf cs)
    let below := inner.needs.foldl
      (fun (acc : Summary) n => acc.join ((args.getD (n / siteCount) []).getD (n % siteCount) {}))
      ({ hit := inner.hit } : Summary)
    Site.all.map fun s =>
      ({ hit := !(rowOf inv (.named d ts cs)).placement.admits s } : Summary).join below
  | .int b s => Site.all.map fun p => ({ hit := !(rowOf inv (.int b s)).placement.admits p } : Summary)
  | .float b => Site.all.map fun p => ({ hit := !(rowOf inv (.float b)).placement.admits p } : Summary)
  | .unit => Site.all.map fun p => ({ hit := !(rowOf inv .unit).placement.admits p } : Summary)
  | .run q e => Site.all.map fun p => ({ hit := !(rowOf inv (.run q e)).placement.admits p } : Summary)

/-- `placeSums` over a list, in order. -/
def placeSumsList (inv : Inventory) (S : Table) : List Ty → List (List Summary)
  | [] => []
  | t :: ts => placeSums inv S t :: placeSumsList inv S ts
end

/-- One round of the placement summaries: each key's summary over the types
one step below its generic instance, each at the place its step gives. -/
def placeRound (inv : Inventory) (S : Table) : Table :=
  (keys inv).map fun k =>
    (k, (placeStepTys inv (keyTy inv k)).foldl
      (fun (acc : Summary) (u, s) => acc.join ((placeSums inv S u).getD s.idx {})) ({} : Summary))

/-- The placement summaries: the least fixed point of `placeRound`. -/
def placeSummaries (inv : Inventory) : Table :=
  iterateRounds (placeRound inv) (roundBoundBy inv siteCount) (initTable inv)

/-- Whether a value of a type may take a place: `PlacementHolds`, computed. -/
def decidePlacement (inv : Inventory) (t : Ty) (s : Site) : Bool :=
  !((placeSums inv (placeSummaries inv) t).getD s.idx {}).hit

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
  site : Site
  at_ : Type9At
  deriving Repr

/-- The places a function's signature and body give values of types written
with its type and const parameters: an input standing for FN-2 until #764
models it. A type argument takes, in each instance, every place its parameter
takes in the instantiated declaration, so these types are read at the
instance's arguments (`instQuestions`). -/
abbrev FnPlaces := List (Ty × Site)

/-- The questions of an instance of a function: each of its places read at the
instance's type arguments `args` and const arguments `cargs`, reported at a
written `targ` or at the `call` whose operands supply them. -/
def instQuestions (places : FnPlaces) (args : List Ty) (cargs : List CArg) (at_ : Type9At) :
    List PlaceQuestion :=
  places.map fun (t, s) => (⟨.value (t.subst args cargs), s, at_⟩ : PlaceQuestion)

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
def moveQuestion (t : Ty) (dest : Site) : PlaceQuestion := ⟨.value t, dest, .consumed⟩

/-- The text of a TYPE-9 site. -/
def Type9At.text : Type9At → String
  | .type => "type" | .targ => "targ" | .call => "call" | .consumed => "place"

-- spec TYPE-9 21ab60044be41602
-- spec TYPE-9 998e88cee4269034
/-- TYPE-9 over a program's questions, in the semantic stage: the first
question whose type refuses its place, or a type below it refuses the place
its step gives, is rejected at its site. -/
def judgeType9 (inv : Inventory) (qs : List PlaceQuestion) : Verdict :=
  firstReject (qs.map fun q =>
    match q.placed with
    | .reference _ => .accept
    | .value t =>
      if decidePlacement inv t q.site then .accept else .reject "TYPE-9" .semantic q.at_.text)

/-! ## OP-16 -/

/-- What OP-16 gives an `==` or `!=` whose operands have type `t`: acceptance
for an equality type; otherwise no row of the operation table [OP-7, part L5]
admits the pair, a rejection whose repair names `eqRepairPart`. The rejecting
rule is OP-7's, so the site names OP-16 only as the source of the repair. -/
def eqVerdict (inv : Inventory) (ctx : List Bound) (t : Ty) : Verdict :=
  if decideEq inv ctx t then .accept else .reject "OP-7" .semantic "operator"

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
measure. -/
def judgeMsr1Borrow (inv : Inventory) (t : Ty) (name : String) : Verdict :=
  match measureNamed inv t name with
  | some m => if m.isField then .accept else .reject "MSR-1" .semantic "place"
  | none => .accept

/-! ## CONST-2 -/

/-- What CONST-2 judges of a module: its const items in item order, the
consts its lookups see beyond them, and the const items a target or an
argument writes. -/
structure ConstProgram where
  items : List ConstItem
  /-- Consts of other modules visible to the module's lookups [TYPE-6]. -/
  visible : List String := []
  writes : List String := []
  deriving Repr

-- spec CONST-2 4a03f5b2de71108a
/-- The first IDENT `cvalue`, in item order, whose lookup finds no visible
const of its spelling: the module's consts are visible throughout it [MOD-3]. -/
def unresolvedIdent (p : ConstProgram) : Option String :=
  let seen := p.items.map (·.name) ++ p.visible
  (p.items.flatMap (·.value.idents)).find? (!seen.contains ·)

-- spec CONST-2 1e1f091c366696a8
-- spec CONST-2 f681d11e91ef2889
-- spec CONST-2 000f4f432c63d400
/-- CONST-2 over a module: the lookups in the resolution stage; then, in the
semantic stage, each const item's type admitted, the dependency graph acyclic,
each `cvalue` defining a value of its type, and no target or argument writing
a const item. -/
def judgeConst2 (inv : Inventory) (p : ConstProgram) : Verdict :=
  match unresolvedIdent p with
  | some _ => .reject "CONST-2" .resolution "IDENT"
  | none =>
    match p.items.find? (!decideConstAdmitted inv ·.ty) with
    | some _ => .reject "CONST-2" .semantic "const item"
    | none =>
      match firstOnCycle p.items with
      | some _ => .reject "CONST-2" .semantic "const item"
      | none =>
        let env := evalConsts inv p.items
        if !p.items.all (fun c => env.any (·.1 == c.name)) then
          .reject "CONST-2" .semantic "cvalue"
        else if !p.writes.isEmpty then .reject "CONST-2" .semantic "target"
        else .accept

end Kernel
