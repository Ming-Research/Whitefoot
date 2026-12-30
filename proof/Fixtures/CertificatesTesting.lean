import Whitefoot.LaunchSteps
import Whitefoot.CertProofs
import Fixtures.Certificates

/-!
# Further probes of part L10's certificates

`#guard`s, beside `Fixtures/Certificates.lean`, for what its probes leave
open: the order of rejections of different stages [DIAG-4], the payload of a
separation certificate's PRF rejection, where a type relation's instance
asserts its conclusion, and some of PRF-1's and PRF-2's sentences that no
other probe reaches. Each names the sentence it rests on.
-/

namespace CertTesting

open Kernel CertProbe
open RelProbe (T u64 arrV pairV)

/-! ## A rejection of an earlier stage comes first [DIAG-4]

DIAG-4: "a rejection of an earlier stage outranks every rejection of a later
one, whatever their source positions". PRF-1: "The lookup of a
multiplicity's name is judged in the resolution stage"; REL-5 judges the
lookup of a read's root name at an invariant in the resolution stage. -/

/-- A step that fails formation in the semantic stage: a product with no
constant factor. -/
def semanticStep : ProofUse := .cmp .lt (.mul (v "x") (v "y")) (v "k")

def runSteps (steps : List ProofUse) : Except PrfRejection (List Stated) :=
  run { state := termState, target := fitsTarget, steps }

-- Alone, it fails formation in the semantic stage.
#guard failsAt (runSteps [semanticStep]) "PRF-1" (.step 0) "formation"
-- A later step's multiplicity that names nothing, in the resolution stage,
-- comes first.
#guard failsAt (runSteps [semanticStep, .scaled "zz" .lt (v "p") (v "k")])
  "PRF-1" (.step 1) "multiplicity unknown" .resolution
-- Within one step, the same over its own comparison.
#guard failsAt (runSteps [.scaled "zz" .lt (.mul (v "x") (v "y")) (v "k")])
  "PRF-1" (.step 0) "multiplicity unknown" .resolution
-- Within one step and one stage, the failure written first comes first: the
-- multiplicity, before its comparison. In the resolution stage a
-- multiplicity that names nothing comes before a root of the comparison the
-- place does not admit, and in the semantic stage a multiplicity of a signed
-- type before a product with no constant factor.
#guard failsAt (runSteps [.scaled "zz" .lt (v "zz2") (v "k")])
  "PRF-1" (.step 0) "multiplicity unknown" .resolution
#guard failsAt (runSteps [.scaled "NEG" .lt (.mul (v "x") (v "y")) (v "k")])
  "PRF-1" (.step 0) "multiplicity not unsigned"
-- A later step's read of a root the place does not admit, in the
-- resolution stage, comes first.
#guard failsAt (runSteps [semanticStep, .cmp .lt (v "zz") (v "k")])
  "PRF-1" (.step 1) "formation" .resolution
-- An earlier named step that neither lookup finds fails in the semantic
-- stage [PRF-2], after a later multiplicity that names nothing.
#guard failsAt (runSteps [.named "nothing" [v "i"], .scaled "zz" .lt (v "p") (v "k")])
  "PRF-1" (.step 1) "multiplicity unknown" .resolution
-- At a local invariant, a read whose definedness is not derived [REL-6] is
-- judged in the semantic stage, after its certificate's multiplicity that
-- names nothing.
def unknownAtRead : LocalInvariant :=
  { name := "read", rel := .cmp .lt (.index (v "values") (v "j")) (l64 100),
    certificate := some [.scaled "zz" .lt (v "p") (v "k")] }
#guard match invariantRejection toyC sc { termState with definedReads := false } "read" unknownAtRead with
  | some (.inl r) => r.rule == "PRF-1" && r.stage == .resolution && r.condition.tag == "multiplicity unknown"
  | _ => false
-- Within the semantic stage the invariant's own read still comes first.
#guard ruleOf (invariantRejection toyC sc { termState with definedReads := false } "read"
  { unknownAtRead with certificate := some [semanticStep] }) == "REL-6 defined"

/-! ## A separation certificate's PRF payload

PRF-1's rejection: "payload the step, the condition it fails and, for a
derivation, its goal, disposition and residual"; PRF-2's: "payload the
name, the lookups that found it and the number of values its instance
takes". Two rejections whose payloads must differ are compared, so the
probes read no wording. -/

/-- The toy's setting with a derivation that refutes what it does not
derive. -/
def refutedC : CertSetting cs toyD := { toyC with outcome := fun _ _ => (.refuted, "1 <= 0") }

/-- The toy's judges with the steps judged under a setting. -/
def judgesUnder (C : CertSetting cs toyD) (st : Toy) : Judges String :=
  { sepJudges st [("out[k]", "out[k]")] with steps := fun _ => StepJudge.at C sc st }

def sepPayload (J : Judges String) (steps : List ProofUse) : Option (String × String) :=
  (J.certificate (loopWith steps)).map fun r => (r.rule, r.payload)

def jn : ProofUse := .cmp .lt (v "j") (v "n")

-- One step not derived, unproved under one setting and refuted under the
-- other: both PRF-1, with different payloads.
#guard (sepPayload (judgesUnder toyC {}) [jn]).map (·.1) == some "PRF-1"
#guard (sepPayload (judgesUnder refutedC {}) [jn]).map (·.1) == some "PRF-1"
#guard sepPayload (judgesUnder toyC {}) [jn] != sepPayload (judgesUnder refutedC {}) [jn]
-- Two names neither lookup finds: both PRF-2, with different payloads.
#guard (sepPayload (sepJudges termState []) [.named "nothing" [v "i"]]).map (·.1) == some "PRF-2"
#guard (sepPayload (sepJudges termState []) [.named "missing" [v "i"]]).map (·.1) == some "PRF-2"
#guard sepPayload (sepJudges termState []) [.named "nothing" [v "i"]] !=
  sepPayload (sepJudges termState []) [.named "missing" [v "i"]]

/-! ## A certificate at a concrete instance of a generic body

FN-2: the template judges once what a rule judges of the written body, as
PRF-1 judges whether a certificate is redundant and whether it repeats a
step. PRF-1: a step inactive at the current substitution states nothing and
is no failure. -/

/-- A certificate judged at a concrete instance, where these steps are
inactive. -/
def atInstance (c : Case) (off : ProofUse → Bool := fun _ => false) : Case :=
  { c with scope := { c.scope with concrete := some off } }

-- A repeated step rejects the written body, and a concrete instance accepts
-- the same steps.
#guard failsAt (run dupComparison) "PRF-1" (.step 2) "repeated"
#guard match run (atInstance dupComparison) with
  | .ok rels => rels.length == 3
  | .error _ => false
-- So does a basis that decides the target.
def decidedByBasis : Case :=
  { state := { termState with basis := fun _ => true }, target := fitsTarget, steps := [jn] }
#guard failsAt (run decidedByBasis) "PRF-1" .certificate "redundant"
#guard acceptsWith (atInstance decidedByBasis) [rel .lt (v "j") (v "n")]
-- The count of steps is judged at every instance.
#guard failsAt (run (atInstance overCapacity)) "PRF-1" (.step 4096) "count"

/-- A comparison of an enum's values beside `j < n`. As written it does not
form; where it is inactive the certificate states `j < n` alone. -/
def enumCompared : Case :=
  { state := termState, target := fitsTarget, steps := [.cmp .le (v "op") (v "op"), jn] }
def isCmpOfOp : ProofUse → Bool
  | .cmp _ (.name "op") _ => true
  | _ => false
#guard failsAt (run enumCompared) "PRF-1" (.step 0) "formation"
#guard failsAt (run (atInstance enumCompared)) "PRF-1" (.step 0) "formation"
#guard acceptsWith (atInstance enumCompared isCmpOfOp) [rel .lt (v "j") (v "n")]

/-- A named range fact whose instance the state does not derive, beside
`j < n`. Where the instance is inactive the step owes no derivation. -/
def namedBeside : Case :=
  { state := termState, target := fitsTarget, steps := [.named "kept" [v "i"], jn] }
def isKept : ProofUse → Bool
  | .named "kept" _ => true
  | _ => false
#guard failsAt (run (atInstance namedBeside)) "PRF-1" (.step 0) "not derived"
#guard acceptsWith (atInstance namedBeside isKept) [rel .lt (v "j") (v "n")]
-- The other steps keep their places, and a target that needs the inactive
-- step is the place's rejection.
#guard failsAt (run (atInstance { namedBeside with steps := [.named "kept" [v "i"], .cmp .lt (v "n") (v "j")] }
  isKept)) "PRF-1" (.step 1) "not derived"
#guard atPlace (atInstance namedBeside isKept) == "none"
#guard atPlace (atInstance { namedBeside with target := rel .lt (v "p") (v "n") } isKept) == "REL-6"

/-- A named range fact at a value of an enum type, for its bound variable. As
written the step does not form, whatever the instance, and where it is
inactive the certificate states `j < n` alone. The first value of a fact
found by type stands for its binder, which need be no integer. -/
def enumForBound (name : String) (args : List Term) : Case :=
  { state := termState, target := fitsTarget, steps := [.named name args, jn] }
#guard failsAt (run (enumForBound "kept" [v "op"])) "PRF-1" (.step 0) "formation"
#guard failsAt (run (enumForBound "small" [v "values", v "op"])) "PRF-1" (.step 0) "formation"
#guard failsAt (run (enumForBound "kept" [v "i"])) "PRF-1" (.step 0) "not derived"
#guard failsAt (run (enumForBound "small" [v "values", v "i"])) "PRF-1" (.step 0) "not derived"
#guard acceptsWith (atInstance (enumForBound "kept" [v "op"]) isKept) [rel .lt (v "j") (v "n")]

/-! ## A type relation's instance asserts its conclusion where its reads are defined

PRF-2: "The instance asserts each conclusion where its ranges and its
guards hold at the written values and every read the conclusion depends on
is defined [REL-1, REL-4]". An invariant a type carries to a part is named
with that part as the first value [PRF-2, INV-2], such as an element. -/

/-- The toy's point with an array of pairs `prs`. -/
def scPrs : Scope cs :=
  { sc with ctx := { ctx with params := ctx.params ++ ([("prs", T.arr T.pair)] : List (String × cs.Ty)) } }

def prsFrame (prs : List Owned) : RelFrame cs :=
  { entry := { roots := [] }, now := { roots := [] }, history := ([] : List Root),
    roots := [entryOf "i" u64 (.owned (.int 64 false 0)),
              entryOf "prs" (T.arr T.pair) (.owned (.fullArray prs))] }

/-- Whether `ordered(prs[i])`, found by the type lookup, holds at `i = 0`. -/
def orderedAt (prs : List Owned) : Bool :=
  match lookupNamed toyC scPrs "ordered" [.index (v "prs") (v "i")] with
  | .ok s => decideStated cs (prsFrame prs) s.stated
  | .error _ => false

#guard orderedAt [pairV 1 2 3]
#guard !orderedAt [pairV 5 2 3]
-- `prs[0]` is not defined: the instance asserts nothing there.
#guard orderedAt []

/-! ## Sentences no other probe reaches -/

-- PRF-1: "its count of steps and a repeated step": over the count, the
-- count is reported before a repeated step.
#guard failsAt (run { capacity with steps := capacitySteps ++ [.cmp .lt (v "j") (.add (v "n") (l64 1))] })
  "PRF-1" (.step 4096) "count"
-- PRF-1: a repeated step is reported before each step's derivation.
#guard failsAt (run { state := {}, target := fitsTarget, steps := [jn, jn] }) "PRF-1" (.step 1) "repeated"

-- PRF-1: "each step's relation is then added to the problem of the
-- certificate's target", which PAR-3's obligation is proved with. The
-- judges prove the obligation only with a relation among the steps'.
def needing (need : Stated) : Judges String :=
  { sepJudges termState [] with
    separateWith := fun rels p q =>
      if p == "out[k]" && q == "out[k]" && rels.any (·.sameWritten need) then .proved else .unproved }

def sepRuleOf (J : Judges String) (steps : List ProofUse) : Option String :=
  (J.certificate (loopWith steps)).map (·.rule)

#guard sepRuleOf (needing (rel .lt (v "j") (v "n"))) [jn] == none
#guard sepRuleOf (needing (rel .lt (v "j") (v "n"))) [.cmp .lt (v "p") (v "k")] == some "PAR-3"
-- A scaled step's relation is `n * e` with its products folded: the
-- obligation is proved with that relation and not with the comparison.
#guard sepRuleOf (needing (scaledLe (.add (.sub (v "base") (v "span")) (one "n"))))
  [.scaled "n" .lt (v "p") (v "k")] == none
#guard sepRuleOf (needing (rel .lt (v "p") (v "k"))) [.scaled "n" .lt (v "p") (v "k")] == some "PAR-3"

-- PAR-3: the first name stands for the lower iteration, so a pair of two
-- accesses is judged with each of them in it: `row` proved apart from a later
-- iteration's `rest` says nothing of `rest` and a later iteration's `row`.
def twoAccesses : CertifiedLoop String :=
  { iteration := { accesses := [{ use := .write, place := some "row" }, { use := .read, place := some "rest" }] },
    steps := [jn], location := "apart(i, j)" }

def orderedRule (separated : List (String × String)) : Option String :=
  ((sepJudges termState separated).certificate twoAccesses).map (·.rule)

#guard orderedRule [("row", "row"), ("row", "rest"), ("rest", "row")] == none
#guard orderedRule [("row", "row"), ("row", "rest")] == some "PAR-3"
#guard orderedRule [("row", "row"), ("rest", "row")] == some "PAR-3"

-- `certified` judges an obligation with a certificate itself: a derivation
-- that derives every such obligation changes none of its verdicts.
@[reducible] def lenientD : Derivation cs where
  State := Toy
  derives st o :=
    match o with
    | .holds _ _ _ (some _) => true
    | .holds _ _ s none => st.derives s
    | .entails _ t => st.entails t
    | .defined .. => st.definedReads
    | _ => false
  models _ _ := True

def lenientC : CertSetting cs lenientD where
  basis (st : Toy) s := st.basis s
  outcome _ _ := (.unproved, "")
  products (st : Toy) := st.products
  same _ a b := a.norm.beq b.norm
  declared := declaredOf
  held (st : Toy) fact vals := st.held fact vals

#guard !(certified lenientC (fun _ => sc)).derives termState
  (.holds .localInvariant 0 fitsTarget (some dupComparison.steps))
#guard !(certified lenientC (fun _ => sc)).derives { termState with entails := fun _ => false }
  (.holds .localInvariant 0 fitsTarget (some termSteps))
#guard (certified lenientC (fun _ => sc)).derives termState
  (.holds .localInvariant 0 fitsTarget (some termSteps))

-- PRF-2: "the instance takes the written values in order, one for each
-- bound variable", substituted at once.
def le2Fact : RangeClause :=
  { name := "le2", binders := [{ var := "x", lo := l64 0, hi := l64 10 }, { var := "y", lo := l64 0, hi := l64 10 }],
    guards := [], concl := [.cmp .le (v "x") (v "y")] }

def scLe2 : Scope cs := { ctx, requires := [.range le2Fact] }

def le2At (vals : List Term) : Bool :=
  match lookupNamed toyC scLe2 "le2" vals with
  | .ok s => decideStated cs (frameOf [("x", 1), ("y", 2)]) s.stated
  | .error _ => false

#guard le2At [v "x", v "y"]
#guard !le2At [v "y", v "x"]

-- PRF-2: the lexical lookup reads "the range invariants of each loop whose
-- body encloses the step": a header's relation invariant is none.
def scHeaderRel : Scope cs := { ctx, headers := [.rel "hrel" (.cmp .lt (v "i") (v "n"))] }
#guard namedFails (lookupNamed toyC scHeaderRel "hrel" [v "i"]) [] none

/-! ## A named step whose fact the state holds

PRF-1: "Where the entering state holds the named range fact without a
condition, the step is not derived, since its instance holds with the fact".
PRF-2: that instance "reads what that fact reads, each at the version at
which the state holds the fact, whatever was written since". -/

/-- A fact of `values`' content when the function was entered, `forall
capped(x in 0..3): values[x] <= 10`. -/
def cappedFact : RangeClause :=
  { name := "capped", binders := [{ var := "x", lo := l64 0, hi := l64 3 }], guards := [],
    concl := [.cmp .le (.index (v "values") (v "x")) (l64 10)] }

/-- The same fact over the content before a write, which the toy names
`before`. -/
def cappedBefore : RangeClause :=
  { cappedFact with concl := [.cmp .le (.index (v "before") (v "x")) (l64 10)] }

def scCapped : Scope cs := { ctx, requires := [.range cappedFact] }

/-- `i = 0`, the content of `values` before a write of 11 and after it. -/
def writtenFrame (before : Int) : RelFrame cs :=
  { entry := { roots := [] }, now := { roots := [] }, history := ([] : List Root),
    roots := [entryOf "i" u64 (.owned (.int 64 false 0)),
              entryOf "before" (T.arr u64) (.owned (arrV [before, 1, 2])),
              entryOf "values" (T.arr u64) (.owned (arrV [11, 1, 2]))] }

/-- The frames a derivation reads its obligations at: with and without the
fact of the content before the write. -/
def candidates : List (RelFrame cs) := [writtenFrame 3, writtenFrame 12]

/-- A derivation by the candidates, which the state's facts leave out: a
relation is derived where every candidate satisfies it, and a target with
premises where every candidate that satisfies them satisfies it. The frames
its state describes are the candidates at which the held fact holds. -/
@[reducible] def writtenD : Derivation cs where
  State := Unit
  derives _ o :=
    match o with
    | .holds _ _ s none => candidates.all fun f => decideStated cs f s
    | .entails ps g => candidates.all fun f => !(ps.all (decideStated cs f)) || decideStated cs f g
    | .defined _ _ t => candidates.all fun f => t.definedIn cs f
    | _ => false
  models _ f := f ∈ candidates ∧ Holds cs f (.range cappedBefore)

/-- The setting whose state holds `capped` over the content before the
write, or, with `holds` false, holds it nowhere. -/
def writtenC (holds : Bool) : CertSetting cs writtenD where
  basis _ _ := false
  outcome _ _ := (.unproved, "")
  products _ := []
  same _ a b := a.norm.beq b.norm
  declared := declaredOf
  held _ fact vals :=
    match fact with
    | .range c =>
      if holds && c.name == "capped" then (NamedFact.range cappedBefore).instanceAt? vals else none
    | _ => none

/-- The rule of the rejection a target gives with the step `capped(i)`. -/
def cappedAt (holds : Bool) (target : Stated) : String :=
  match certificateRejection (writtenC holds) scCapped () [.named "capped" [v "i"]] target () with
  | none => "none"
  | some (.inl r) => r.rule
  | some (.inr _) => "the place"

-- After the write the step is still judged, and it says of the content before
-- the write what the fact says: that target is derived with it, and the same
-- target about the content after the write is the place's rejection.
#guard cappedAt true (rel .le (.index (v "before") (v "i")) (l64 10)) == "none"
#guard cappedAt true (rel .le (.index (v "values") (v "i")) (l64 10)) == "the place"
-- Where the state does not hold the fact the step is derived, over the
-- content its place reads, and fails.
#guard cappedAt false (rel .le (.index (v "before") (v "i")) (l64 10)) == "PRF-1"
-- The held instance holds at the frame the state describes, and the written
-- instance does not.
#guard decideStated cs (writtenFrame 3) (rangeInstance cappedBefore [] [v "i"])
#guard !decideStated cs (writtenFrame 3) (rangeInstance cappedFact [] [v "i"])

-- PRF-1: "Two equalities, or two disequalities, are one where their
-- expressions are equal or each is the negation of the other": swapped sides
-- repeat, and an equality beside a disequality, an equality of other values
-- and two bounds with swapped sides do not.
def twoSteps (op op' : Cmp) (a b a' b' : Term) (scope : Scope cs := sc) : Case :=
  { scope, state := {}, target := fitsTarget, steps := [.cmp op a b, .cmp op' a' b'] }
#guard failsAt (run (twoSteps .eq .eq (v "j") (v "n") (v "n") (v "j"))) "PRF-1" (.step 1) "repeated"
#guard failsAt (run (twoSteps .eq .eq (v "n") (v "j") (v "j") (v "n"))) "PRF-1" (.step 1) "repeated"
#guard failsAt (run (twoSteps .ne .ne (v "j") (v "n") (v "n") (v "j"))) "PRF-1" (.step 1) "repeated"
#guard repeatOf (run (twoSteps .eq .ne (v "j") (v "n") (v "n") (v "j"))) == none
#guard repeatOf (run (twoSteps .eq .eq (v "j") (v "n") (v "p") (v "j"))) == none
#guard repeatOf (run (twoSteps .le .le (v "j") (v "n") (v "n") (v "j"))) == none
-- The same of two `Bool`s. The control's steps form and are no repeat: its
-- first step is then not derived, in a state that derives nothing.
def scBools : Scope cs := { ctx := { params := ["ready", "open"].map (fun x => (x, T.bool)) } }
def twoBoolSteps (op op' : Cmp) : Case :=
  twoSteps op op' (v "ready") (v "open") (v "open") (v "ready") scBools
#guard failsAt (run (twoBoolSteps .eq .eq)) "PRF-1" (.step 1) "repeated"
#guard failsAt (run (twoBoolSteps .ne .ne)) "PRF-1" (.step 1) "repeated"
#guard failsAt (run (twoBoolSteps .eq .ne)) "PRF-1" (.step 0) "not derived"

/-- `cappedFact`'s range stating a comparison of the element and `i`. -/
def comparing (op : Cmp) (swapped : Bool) : Stated :=
  let e := Term.index (v "values") (v "x")
  .range { cappedFact with concl := [if swapped then .cmp op (v "i") e else .cmp op e (v "i")] }
#guard (comparing .eq false).sameWritten (comparing .eq true)
#guard (comparing .ne false).sameWritten (comparing .ne true)
#guard !(comparing .le false).sameWritten (comparing .le true)
#guard !(comparing .eq false).sameWritten (comparing .ne true)

/-- The toy's state where it holds each fact named, stating `capped`'s
instance over the content before the write. -/
def heldState : Toy := { termState with held := fun _ _ => some (rangeInstance cappedBefore [] [v "i"]) }

-- A held instance is the step's relation, and the written instance is what
-- the test for a repeated step reads.
#guard acceptsWith { state := heldState, target := fitsTarget, steps := [.named "kept" [v "i"], jn] }
  [rangeInstance cappedBefore [] [v "i"], rel .lt (v "j") (v "n")]
#guard acceptsWith { state := heldState, target := fitsTarget, steps := [.named "kept" [v "i"], .named "kept" [v "j"]] }
  [rangeInstance cappedBefore [] [v "i"], rangeInstance cappedBefore [] [v "i"]]
#guard failsAt (run { state := heldState, target := fitsTarget, steps := [.named "kept" [v "i"], .named "kept" [v "i"]] })
  "PRF-1" (.step 1) "repeated"
-- The reads a written value depends on are derived to be defined, held or not.
def readValue : List ProofUse := [.named "kept" [.index (v "values") (v "i")]]
#guard failsAt (run { state := { heldState with definedReads := false }, target := fitsTarget, steps := readValue })
  "PRF-1" (.step 0) "not derived"
#guard acceptsWith { state := heldState, target := fitsTarget, steps := readValue }
  [rangeInstance cappedBefore [] [v "i"]]

/-! ## What `NamedInstanceSound` needs of a range fact

Four clauses whose instance at written values could fail where the clause
holds (`research/investigations/spec-redesign/LEAN-L10.md`,
"NamedInstanceSound"). Each is either rejected by formation at the places
PRF-2's lexical lookup reads, a range requirement or a loop header's range
invariant [REL-5], or is no longer a counterexample once each range's ends
substitute only the bound variables before it [REL-3]. -/

/-- Whether a range clause forms at a place of the toy's point. -/
def formedAt (k : PlaceKind) (c : RangeClause) : Bool := (rangeFailure cs ctx k [] c).isNone

/-- An instance of a lexical range fact at written values, decided. -/
def instanceHolds (f : RelFrame cs) (c : RangeClause) (vals : List Term) : Bool :=
  decideStated cs f (rangeInstance c [] vals)

-- A range end reads a root that its own bound variable's name hides in the
-- clause [REL-3]: `x in x..10` ranges from the root `x`, 5. At the written
-- value 0, outside that range, the instance asserts nothing: the end is not
-- the written value. TYPE-6 rejects the program, whose bound variable
-- shadows a parameter; the model forms the clause.
def ownNameFact : RangeClause :=
  { name := "own", binders := [{ var := "x", lo := v "x", hi := l64 10 }], guards := [],
    concl := [.cmp .lt (.index (v "values") (v "x")) (l64 20)] }

def ownFrame : RelFrame cs :=
  { entry := { roots := [] }, now := { roots := [] }, history := ([] : List Root),
    roots := [entryOf "x" u64 (.owned (.int 64 false 5)),
              entryOf "values" (T.arr u64) (.owned (RelProbe.arrV [50, 50, 50, 50, 50, 3, 3, 3, 3, 3]))] }

#guard formedAt .requirement ownNameFact
#guard decideRange cs ownFrame ownNameFact
#guard instanceHolds ownFrame ownNameFact [l64 0]

-- The same through a later bound variable's name: `x in 0..y, y in 0..10`,
-- where `y` in the first range is the root `y`, 2. At `x = 2, y = 5` the
-- first range is `0..2`, which 2 is outside.
def laterNameFact : RangeClause :=
  { name := "later", binders := [{ var := "x", lo := l64 0, hi := v "y" }, { var := "y", lo := l64 0, hi := l64 10 }],
    guards := [], concl := [.cmp .lt (.index (v "values") (v "x")) (l64 20)] }

def laterFrame : RelFrame cs :=
  { entry := { roots := [] }, now := { roots := [] }, history := ([] : List Root),
    roots := [entryOf "y" u64 (.owned (.int 64 false 2)),
              entryOf "values" (T.arr u64) (.owned (RelProbe.arrV [3, 10, 30]))] }

#guard formedAt .requirement laterNameFact
#guard decideRange cs laterFrame laterNameFact
#guard instanceHolds laterFrame laterNameFact [l64 2, l64 5]

-- A read with a step from a bound variable, and a variant atom of one: the
-- clause has no value there, while a written value may. The toy's integer
-- types have no parts [TYPE-12], so formation rejects both at a lexical place.
def stepFact (concl : Rel) : RangeClause :=
  { name := "step", binders := [{ var := "x", lo := l64 0, hi := l64 3 }], guards := [], concl := [concl] }

#guard !formedAt .requirement (stepFact (.cmp .le (.field (v "x") "lo") (l64 1)))
#guard !formedAt .headerInvariant (stepFact (.cmp .le (len (v "x")) (l64 1)))
#guard !formedAt .requirement (stepFact (.cmp .le (.index (v "x") (l64 0)) (l64 1)))
#guard !formedAt .requirement (stepFact (.isV (v "x") false "Jump"))

-- The entry former of a bound variable, which shadows a written reference
-- parameter: no read in the clause. A postcondition forms it; the places the
-- lexical lookup reads do not [REL-5 condition 2].
def ctxWritten : PlaceCtx cs := { params := [("x", T.ref (T.arr u64))], written := ["x"] }

def entryFact : RangeClause := stepFact (.cmp .le (.entry (v "x")) (l64 5))

#guard (rangeFailure cs ctxWritten .postcondition [] entryFact).isNone
#guard (rangeFailure cs ctxWritten .requirement [] entryFact).isSome
#guard (rangeFailure cs ctxWritten .headerInvariant [] entryFact).isSome

-- A row over a bound variable: `x +defined 1` takes the bound variable's type
-- in the clause and the written value's in the instance, so the clause holds
-- over `0..256` while its instance at a `u8` of 255 does not. A bound variable
-- is no operand of a row, nor is an affine expression over one [REL-3], so
-- REL-5's condition 1 rejects the domain atom and a conversion.
def wrapFact : RangeClause := stepFact (.defined "+defined" (v "x") (.lit 64 true 1))

def wrapFrame : RelFrame cs :=
  { entry := { roots := [] }, now := { roots := [] }, history := ([] : List Root),
    roots := [entryOf "b" u8T (.owned (.int 8 false 255))] }

#guard decideRange cs wrapFrame { wrapFact with binders := [{ var := "x", lo := l64 0, hi := l64 256 }] }
#guard !instanceHolds wrapFrame { wrapFact with binders := [{ var := "x", lo := l64 0, hi := l64 256 }] } [v "b"]
#guard !formedAt .requirement wrapFact
#guard (rangeFailure cs ctx .requirement [] wrapFact).any (·.condition == 1)
#guard !formedAt .requirement (stepFact (.cmp .le (.row "widen" ["u64"] (.cons (v "x") .nil)) (l64 100)))
#guard !formedAt .headerInvariant
  (stepFact (.cmp .le (.row "widen" ["u64"] (.cons (.add (v "x") (l64 1)) .nil)) (l64 100)))
-- A bound variable stays a value where REL-2 reads its mathematical value:
-- an end of a later range, a side of a comparison, a term of an affine
-- expression, a subscript.
#guard formedAt .requirement
  { name := "tri", binders := [{ var := "r", lo := l64 0, hi := v "n" }, { var := "c", lo := .add (v "r") (l64 1), hi := v "n" }],
    guards := [], concl := [.cmp .lt (v "r") (v "c")] }
#guard formedAt .requirement boundedFact
#guard formedAt .requirement (stepFact (.cmp .le (.index (v "values") (.add (v "x") (l64 1))) (l64 10)))
#guard formedAt .headerInvariant (stepFact (.cmp .lt (.add (.mul (l64 2) (v "x")) (l64 1)) (v "n")))
#guard formedAt .requirement (stepFact (.defined "+defined" (.index (v "values") (v "x")) (l64 1)))

/-! ## `NamedInstanceSound` applied

The proved statement at a range requirement of the toy's point, `bounded`,
and the live binding `i` as its written value. Every premise the rules give
is discharged here, so none of them excludes every clause: the place is a
requirement, the clause forms there, the toy's integer types have no parts
and the bound variables' names are distinct. What is left to the frame is
what the statement asks of any frame: the clause holds and `i` has an
integer value. -/

/-- The toy gives no integer type a field, a payload field, variants, a
referent, an element or a measure [TYPE-12]. -/
theorem csIntsHaveNoParts : cs.IntsHaveNoParts := by
  intro _ _
  exact ⟨fun _ => rfl, fun _ _ => rfl, rfl, rfl, rfl, fun _ => rfl⟩

example (f : RelFrame cs) (z : Int) (hi : evalInt cs f (v "i") = some z)
    (h : holdsRange cs f boundedFact) : Holds cs f (rangeInstance boundedFact [] [v "i"]) :=
  namedInstanceSound cs f ctx .requirement boundedFact [v "i"] (Or.inl rfl)
    (Option.isNone_iff_eq_none.1 (by decide +kernel)) csIntsHaveNoParts (by decide +kernel) rfl
    (fun w hw => ⟨z, by rw [List.mem_singleton.1 hw]; exact hi⟩) h

/-! ## Two keys of a range clause are one by value (REL-5 condition 5) -/

/-- `xs[i]` selected as the variant `variant`. -/
def variantAt (i : Term) (variant : String) : Rel :=
  .cmp .eq (.payload (.index (v "xs") i) variant "to") (l64 0)

/-- Whether a conclusion that reads the payload of `Jump` at `i` is
impossible under a guard that the value at `j` is `Branch`, the constant
`first` having the value 0. -/
def impossibleAt (i j : Term) : Bool :=
  impossibleConclusion [("first", l64 0)] [.isV (.index (v "xs") j) false "Branch"] (variantAt i "Jump")

#guard impossibleAt (l64 0) (l64 0)
#guard impossibleAt (v "first") (l64 0)
#guard impossibleAt (l64 0) (v "first")
#guard !impossibleAt (v "other") (l64 0)
#guard !impossibleAt (v "first") (l64 1)

/- Only the second step survives. The first comparison is false in every
frame, and the derivation here has no soundness premise for other steps. -/
private def comparisons : List ProofUse :=
  [.cmp .lt (l64 1) (l64 0), .cmp .lt (l64 0) (l64 1)]

private def formedComparisons : List FormedStep :=
  [.of 0 (rel .lt (l64 1) (l64 0)), .of 1 (rel .lt (l64 0) (l64 1))]

private def surviving := formedComparisons.filter (fun s => s.index == 1)

example (f : RelFrame cs) : Holds cs f (rel .lt (l64 0) (l64 1)) := by
  have form : formSteps toyC sc comparisons = .ok formedComparisons := by rfl
  have subset : ∀ s ∈ surviving, s ∈ formedComparisons :=
    fun _ h => (List.mem_filter.mp h).1
  let st : Toy := { derives := fun _ => true }
  have derived : deriveSteps toyC st surviving = .ok [rel .lt (l64 0) (l64 1)] := by rfl
  refine cert_steps_of_subset toyC sc st f form subset derived ?_ _ (List.mem_singleton_self _)
  intro s hs
  change s ∈ [FormedStep.of 1 (rel .lt (l64 0) (l64 1))] at hs
  obtain rfl := List.mem_singleton.mp hs
  constructor
  · intro _ _ _ h
    cases h
  · intro _ _
    rfl
  · intro _ _ _ h
    cases h

example (f : RelFrame cs) : ¬ Holds cs f (rel .lt (l64 1) (l64 0)) := by
  change ¬ (some false : Option Bool) = some true
  decide

section Access

open RelProbe (fr setting u)

private def lower : Stated := rel .lt (v "i") (v "j")

private def extra := RelProbe.entryOf "unrelated" u64 (.owned (u 0))

example : Holds setting { fr with roots := extra :: fr.roots } lower := by
  refine CertifiedAt.stepsAtAccess fr (extra :: fr.roots) (rels := [lower]) ?_ ?_ lower (by simp)
  · intro q h
    obtain rfl := List.mem_singleton.mp h
    rfl
  · intro q h
    obtain rfl := List.mem_singleton.mp h
    refine ⟨rfl, ?_⟩
    intro x hx
    change x ∈ ["i", "j"] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> rfl

/-- A later binding can shadow the lower iteration. -/
example : ¬ Holds setting { fr with roots := RelProbe.entryOf "i" u64 (.owned (u 5)) :: fr.roots } lower := by
  change ¬ (some false : Option Bool) = some true
  decide

end Access

section Product

-- The product table uses a state node. Only p is a frame binding.
private def productState : State secondCaseStateSetting :=
  boundTo (({} : State secondCaseStateSetting).addNode "%binder" (.val .own)
    (.owned (.int 64 false))) "p" "%binder"

private def productSetting : CertSetting cs toyD := { toyC with same := fun _ => sameValue productState }
private def productTable : Toy := { products := [(v "words", v "%binder", v "product")] }
private def productFrame (z : Int) := CertProbe.frameOf [("words", 3), ("p", 2), ("product", z)]

example : ¬ FoldAt productSetting productTable (productFrame 6) := by
  intro all
  have bad := all.2 (v "p") (v "%binder") rfl
  change (some (.int 2) : Option Val) = none at bad
  cases bad

example : scaleTerm productSetting productTable "words" (v "p") = .ok (v "product") := by rfl

example : FoldInputs productSetting productTable (productFrame 6) "words" (v "p") := by
  intro t used r found z x hz hx
  change t = v "p" ∧ _ at used
  obtain ⟨rfl, _⟩ := used
  change some (v "product") = some r at found
  cases found
  change (some 3 : Option Int) = some z at hz
  change (some 2 : Option Int) = some x at hx
  cases hz
  cases hx
  rfl

example : ¬ FoldInputs productSetting productTable (productFrame 7) "words" (v "p") := by
  intro folds
  have bad := folds (v "p") ⟨rfl, rfl⟩ (v "product") rfl 3 2 rfl rfl
  change (some 7 : Option Int) = some 6 at bad
  cases bad

end Product

section Selection

variable {σ : StateSetting} {st : State σ} {f : RelFrame σ.toRelSetting}
  {skip use later : LaunchRange} {arg : Term} {args : List Term} {out : Stated}
  {pick : LaunchRange → Option Stated}

/-- Neither an earlier miss nor a later duplicate needs any sources. -/
example (miss : pick skip = none) (hit : pick use = some out)
    (inputs : LaunchRange.RangeInputs st f arg args use) :
    LaunchRange.SelectedInputs st f arg args [skip, use, later] pick := by
  intro h chosen
  simp [List.find?, miss, hit] at chosen
  cases chosen
  exact inputs

example (hit : pick use = some out) (missing : ¬ LaunchRange.BoundReads σ f use) :
    ¬ LaunchRange.SelectedInputs st f arg args [use, later] pick := by
  intro inputs
  exact missing (inputs use (by simp [List.find?, hit])).1

end Selection

end CertTesting
