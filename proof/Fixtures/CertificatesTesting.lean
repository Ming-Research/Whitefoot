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
open RelProbe (T u64 pairV)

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
              entryOf "prs" (T.arr T.pair) (.owned (.agg false 0 (Parts.ofList (prs.map some))))] }

/-- Whether `ordered(prs[i])`, found by the type lookup, holds at `i = 0`. -/
def orderedAt (prs : List Owned) : Bool :=
  match lookupNamed toyC scPrs "ordered" [.index (v "prs") (v "i")] with
  | .ok s => decideStated cs (prsFrame prs) s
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
      if p == "out[k]" && q == "out[k]" && rels.any (·.sameWritten need) then .proved else .notProved }

def sepRuleOf (J : Judges String) (steps : List ProofUse) : Option String :=
  (J.certificate (loopWith steps)).map (·.rule)

#guard sepRuleOf (needing (rel .lt (v "j") (v "n"))) [jn] == none
#guard sepRuleOf (needing (rel .lt (v "j") (v "n"))) [.cmp .lt (v "p") (v "k")] == some "PAR-3"
-- A scaled step's relation is `n * e` with its products folded: the
-- obligation is proved with that relation and not with the comparison.
#guard sepRuleOf (needing (scaledLe (.add (.sub (v "base") (v "span")) (one "n"))))
  [.scaled "n" .lt (v "p") (v "k")] == none
#guard sepRuleOf (needing (rel .lt (v "p") (v "k"))) [.scaled "n" .lt (v "p") (v "k")] == some "PAR-3"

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
  | .ok s => decideStated cs (frameOf [("x", 1), ("y", 2)]) s
  | .error _ => false

#guard le2At [v "x", v "y"]
#guard !le2At [v "y", v "x"]

-- PRF-2: the lexical lookup reads "the range invariants of each loop whose
-- header encloses the step": a header's relation invariant is none.
def scHeaderRel : Scope cs := { ctx, headers := [.rel "hrel" (.cmp .lt (v "i") (v "n"))] }
#guard namedFails (lookupNamed toyC scHeaderRel "hrel" [v "i"]) [] none

end CertTesting
