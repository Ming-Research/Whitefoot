import Whitefoot.Permission
import Fixtures.Relations

/-!
# Probes of part L10's certificates

`#guard`s that fail the build when part L10 judges a certificate otherwise
than PRF-1 and PRF-2 state. They run `checkCertificate` over a toy
derivation (`toyD`) and setting (`toyC`), on part L7's probe types with a
few named consts added, and they hold:

- the certificates of the conformance cases with PRF-1 or PRF-2 among their
  rules, transcribed step by step, each with its target under the draft:
  the T3 ledger's or ready line's (`tests/conformance/next/ledger/t3.jsonl`,
  `research/investigations/spec-redesign/T3-READY-LINES.jsonl`), or, for a
  case with no T3 line, the verdict the PRF sentence it cites gives. Group
  (i) cases are decided by PRF-1's and PRF-2's own conditions, so their
  verdict here agrees with the target. Group (ii) cases rest on the
  derivation (DER-1, DER-3): what the toy derives, what its basis decides and
  which products it holds are taken from what the T3 line says the state
  holds, so they check the order and the wiring of the checks, and the
  derivation's part is item 762's;
- each condition of PRF-1 failing once, in its order and with its stage;
- the scaled relation's meaning at the values that tell a too lax meaning;
- each condition of PRF-2;
- the one rejection of an obligation with a certificate.

`research/investigations/spec-redesign/LEAN-L10.md` lists the cases.
-/

namespace CertProbe

open Kernel
open RelProbe (T u64 arrV pairV rootOf)

/-! ## The setting -/

def u8T : T := .int 8 false
def i64T : T := .int 64 true

/-- The named consts of the transcribed cases: `two`, `three` and `five` of
`prf1-neg-mismatched-multiplicities-redundant`, `N`, and a signed `NEG`. -/
def cConst : String → Option (T × Option Int)
  | "N" => some (u64, some 8)
  | "two" => some (u8T, some 2)
  | "three" => some (u8T, some 3)
  | "five" => some (u8T, some 5)
  | "NEG" => some (i64T, some (-1))
  | _ => none

/-- Part L7's probe setting, with these consts. -/
def cs : RelSetting := { RelProbe.setting with constant := cConst }

def v (x : String) : Term := .name x
def l64 (z : Int) : Term := .lit 64 false z
def l8 (z : Int) : Term := .lit 8 false z
def len (t : Term) : Term := .measure t "len"
def rel (op : Cmp) (a b : Term) : Stated := .rel (.cmp op a b)

/-- The names the transcribed cases write: integers of `u64` and `u8`, an
array, a struct and an enum, a reference to an array, and the live bindings
`i`, a counted loop's binder, and `stride`, a `let`. -/
def names64 : List String :=
  ["p", "k", "j", "n", "base", "span", "x", "y", "scaled_x", "scaled_y", "height", "row",
   "width", "sum", "limit", "count", "value", "at", "first_at", "a0", "b0", "a1", "b1", "a2", "b2",
   "middle", "lo", "hi", "half", "mid", "t", "a", "idx", "bound_room", "z", "ny", "nz"]

def names8 : List String :=
  ["first", "first_limit", "second", "second_limit", "third", "third_limit"]

def ctx : PlaceCtx cs :=
  { params := names64.map (fun x => (x, u64)) ++ names8.map (fun x => (x, u8T)) ++
      [("values", T.arr u64), ("pr", T.pair), ("limits", T.pair), ("op", T.insn),
       ("arena", T.ref (T.arr u64)), ("targets", T.ref (T.arr u64))],
    live := [("i", u64), ("stride", u64)],
    consts := ["N", "two", "three", "five", "NEG"] }

/-- A range requirement of the function, `bounded`. -/
def boundedFact : RangeClause :=
  { name := "bounded", binders := [{ var := "x", lo := l64 0, hi := len (v "values") }], guards := [],
    concl := [.cmp .le (.index (v "values") (v "x")) (l64 10)] }

/-- An enclosing loop header's range invariant, `kept`. -/
def keptFact : RangeClause :=
  { name := "kept", binders := [{ var := "x", lo := l64 0, hi := l64 3 }], guards := [],
    concl := [.cmp .lt (.index (v "values") (v "x")) (l64 20)] }

/-- Two range invariants an array of `u64` declares over its binder `w`:
`small`, and `left_before`, which stands for the arena's invariant of
`inv1-pos-generic-arena-invariant-written-instance` (an element at `k` is
below `k`), the arena being an array in the toy's types. -/
def smallFact : RangeClause :=
  { name := "small", binders := [{ var := "x", lo := l64 0, hi := len (v "w") }], guards := [],
    concl := [.cmp .lt (.index (v "w") (v "x")) (l64 100)] }

def leftBeforeFact : RangeClause :=
  { name := "left_before", binders := [{ var := "k", lo := l64 0, hi := len (v "w") }], guards := [],
    concl := [.cmp .lt (.index (v "w") (v "k")) (v "k")] }

/-- The relation `ordered` a pair declares over its binder `w`. -/
def orderedRel : Rel := .cmp .le (.field (v "w") "lo") (.field (v "w") "hi")

/-- `ordered` as its instance states it: a clause with no bound variable and
no guard, so the relation is asserted where its reads are defined [PRF-2]. -/
def orderedClause : RangeClause := { name := "ordered", binders := [], guards := [], concl := [orderedRel] }

def declaredOf : T → List TypeInvariant
  | .arr (.int 64 false) => [.range "w" smallFact, .range "w" leftBeforeFact]
  | .pair => [.rel "ordered" "w" orderedRel]
  | _ => []

/-- The point most probes are written at: `bounded` among the function's
requirements and `kept` an enclosing header's. -/
def sc : Scope cs := { ctx, requires := [.range boundedFact], headers := [.range keptFact] }

/-- `small` also among the function's requirements. -/
def scBoth : Scope cs := { sc with requires := [.range boundedFact, .range smallFact] }

/-- `prf1-neg-signed-multiplicity`'s point: the same names, of `i64`. -/
def scSigned : Scope cs :=
  { ctx := { params := ["p", "k", "j", "n", "base", "span"].map (fun x => (x, i64T)) } }

/-- `inv1-neg-loop-range-invariant-name-after-loop`'s and `-before-loop`'s
point: the requirement `small`, and no loop header enclosing the step. -/
def scOutsideLoop : Scope cs := { ctx, requires := [.range { keptFact with name := "small" }] }

/-- `prf1-neg-redundant-range-use`'s point: the requirement `small` over an
array and a limit. -/
def scRangeUse : Scope cs :=
  { ctx,
    requires := [.range { name := "small", binders := [{ var := "k", lo := l64 0, hi := len (v "values") }],
                          guards := [], concl := [.cmp .lt (.index (v "values") (v "k")) (v "limit")] }] }

/-- `inv1-neg-false-target-with-range-fact`'s requirement `valid`: every
element of `targets^` is below 4. -/
def validFact : RangeClause :=
  { name := "valid", binders := [{ var := "j", lo := l64 0, hi := l64 4 }], guards := [],
    concl := [.cmp .lt (.index (.deref (v "targets")) (v "j")) (l64 4)] }

def scValid : Scope cs := { ctx, requires := [.range validFact] }

/-! ## The toy derivation -/

/-- A toy state: which relations it derives without a certificate, which its
basis decides, which targets it derives with any steps' relations, whether
it derives every read's definedness, the applications of the exact
multiplication row it holds, and the instances of range facts it holds
without a condition. -/
structure Toy where
  derives : Stated → Bool := fun _ => false
  basis : Stated → Bool := fun _ => false
  entails : Stated → Bool := fun _ => false
  definedReads : Bool := true
  products : List (Term × Term × Term) := []
  held : NamedFact → List Term → Option Stated := fun _ _ => none

/-- The relations of a list, once each is written as DER-1 writes it. -/
def among (xs : List Stated) (s : Stated) : Bool := xs.any fun x => x.sameWritten s

@[reducible] def toyD : Derivation cs where
  State := Toy
  derives st o :=
    match o with
    | .holds _ _ s none => st.derives s
    | .entails _ t => st.entails t
    | .defined .. => st.definedReads
    | _ => false
  models _ _ := True

def toyC : CertSetting cs toyD where
  basis (st : Toy) s := st.basis s
  outcome _ _ := (.unproved, "")
  products (st : Toy) := st.products
  same _ a b := a.norm.beq b.norm
  declared := declaredOf
  held (st : Toy) fact vals := st.held fact vals

/-- A transcribed certificate: its point, its state, its steps and its target. -/
structure Case where
  scope : Scope cs := sc
  state : Toy
  steps : List ProofUse
  target : Stated

def run (c : Case) : Except PrfRejection (List Stated) :=
  checkCertificate toyC c.scope c.state c.steps c.target

def facts (c : Case) : List Stated := factsAfter toyC c.scope c.state c.steps c.target

/-- Whether a certificate is rejected by a rule at a node, for a condition,
in a stage. -/
def failsAt (res : Except PrfRejection (List Stated)) (rule : String) (node : PrfNode) (cond : String)
    (stage : Modules.Stage := .semantic) : Bool :=
  match res with
  | .error r => r.rule == rule && r.node == node && r.condition.tag == cond && r.stage == stage
  | .ok _ => false

/-- The earlier step a repeated step repeats. -/
def repeatOf : Except PrfRejection (List Stated) → Option Nat
  | .error r =>
    match r.condition with
    | .repeated i => some i
    | _ => none
  | .ok _ => none

/-- The lookups that found a named step's name, and the values its instance
takes, for a PRF-2 rejection. -/
def namedOf : Except PrfRejection (List Stated) → Option (List Lookup × Option Nat)
  | .error r =>
    match r.condition with
    | .named e => some (e.found, e.takes)
    | _ => none
  | .ok _ => none

/-- Whether a redundant certificate's rejection has the disposition redundant
and a repair that deletes its steps. -/
def redundantPayload : Except PrfRejection (List Stated) → Bool
  | .error r => r.disposition == some .redundant && r.deletesSteps
  | .ok _ => false

/-- Whether a certificate is accepted with these relations, once each is
written as DER-1 writes it. -/
def acceptsWith (c : Case) (expected : List Stated) : Bool :=
  match run c with
  | .ok rels => rels.length == expected.length && (rels.zip expected).all fun (a, b) => a.sameWritten b
  | .error _ => false

/-- Whether the target, and only the target, enters the state. -/
def entersOnlyTarget (c : Case) : Bool :=
  match facts c with
  | [t] => t.sameWritten c.target
  | _ => false

/-- The rule of a local invariant's rejection: none, PRF-1's or PRF-2's, or
the place's, REL-6, for its relation or for a read it owes first. -/
def ruleOf : Option (PrfRejection ⊕ Rejection6) → String
  | none => "none"
  | some (.inl r) => r.rule
  | some (.inr r) =>
    match r.obligation with
    | .defined .. => "REL-6 defined"
    | _ => "REL-6"

/-- The rule of the rejection a local invariant gives whose relation is the
case's target and whose certificate is its steps (`invariantRejection`). -/
def atPlace (c : Case) : String :=
  match c.target with
  | .rel r => ruleOf (invariantRejection toyC c.scope c.state "inv" { name := "inv", rel := r, certificate := some c.steps })
  | .range _ => "no invariant"

/-- What `n * e` folds to against `0`, written as `deriveSteps` gives it. -/
def scaledLe (e : Term) : Stated := .rel (.cmp .le e (.lit 64 true 0))

def one (m : String) : Term := .mul (.lit 64 true 1) (v m)

/-! ## Group (i): PRF-1's and PRF-2's own conditions decide the verdict -/

/-- The state of `prf1-pos-term-multiplicity` and its neighbours: the
requirements `p < k` and `j < n` derive the comparisons, `base` and `span`
are `n * p` and `n * k`, and the target `base + j < span` is derived with the
steps' relations, which the basis, with no products, does not decide. -/
def termState : Toy :=
  { derives := among [rel .lt (v "p") (v "k"), rel .lt (v "j") (v "n")],
    entails := among [rel .lt (.add (v "base") (v "j")) (v "span")],
    products := [(v "n", v "p", v "base"), (v "n", v "k", v "span")] }

def fitsTarget : Stated := rel .lt (.add (v "base") (v "j")) (v "span")

/-- `prf1-neg-duplicate-comparison-step`, T3 ledger: reject PRF-1. PRF-1: "No
two steps state one comparison or instance once each is written as [DER-1]
writes it": the third step repeats the second. -/
def dupComparison : Case :=
  { state := termState, target := fitsTarget,
    steps := [.scaled "n" .lt (v "p") (v "k"), .cmp .lt (v "j") (v "n"), .cmp .lt (v "j") (v "n")] }
#guard failsAt (run dupComparison) "PRF-1" (.step 2) "repeated"
#guard repeatOf (run dupComparison) == some 1

/-- `prf1-neg-duplicate-step-two-multiplicities`, T3 ledger: reject PRF-1.
PRF-1: "…whatever their multiplicities": `n times (p < k)` and `(p < k)`
state `p < k` twice. -/
def dupTwoMultiplicities : Case :=
  { state := termState, target := fitsTarget,
    steps := [.scaled "n" .lt (v "p") (v "k"), .cmp .lt (v "j") (v "n"), .cmp .lt (v "p") (v "k")] }
#guard failsAt (run dupTwoMultiplicities) "PRF-1" (.step 2) "repeated"
#guard repeatOf (run dupTwoMultiplicities) == some 0

/-- `prf1-neg-signed-multiplicity`, no T3 line. PRF-1: "its multiplicity
names a live binding or a named const [CONST-2] whose type is an unsigned
integer type", in the semantic stage: `n` is an `i64`. -/
def signedMultiplicity : Case :=
  { scope := scSigned, state := termState, target := fitsTarget,
    steps := [.scaled "n" .lt (v "p") (v "k"), .cmp .lt (v "j") (v "n")] }
#guard failsAt (run signedMultiplicity) "PRF-1" (.step 0) "multiplicity not unsigned"

/-- The 4,096 steps of `prf1-pos-full-use-capacity-nonredundant` (T3 ready
line: accept): the scaled premise, `j < n`, and `j < n + c` for `c` from 1
to 4,094. -/
def capacitySteps : List ProofUse :=
  .scaled "n" .lt (v "p") (v "k") :: .cmp .lt (v "j") (v "n") ::
    (List.range 4094).map fun (c : Nat) => .cmp .lt (v "j") (.add (v "n") (l64 ((c : Int) + 1)))

def capacity : Case :=
  { state := { termState with derives := fun _ => true }, target := fitsTarget, steps := capacitySteps }
#guard capacitySteps.length == 4096
-- Its count half: 4,096 distinct steps are within the count and repeat none.
-- PRF-1: "a certificate holds at most 4096 steps".
#guard match run capacity with
  | .ok rels => rels.length == 4096
  | .error _ => false
-- One step more is over the count, at the 4,097th step.
def overCapacity : Case :=
  { capacity with steps := capacitySteps ++ [.cmp .lt (v "j") (.add (v "n") (l64 4095))] }
#guard failsAt (run overCapacity) "PRF-1" (.step 4096) "count"

/-- `inv1-neg-arena-invariant-step-names-no-first-value`, T3 ready line:
reject PRF-2. PRF-2: a name "that both lookups find or neither finds" is
judged in the semantic stage. `left_before` is no lexical fact, and the
type of `at`, the first value, declares no invariant. -/
def arenaNoFirstValue : Case :=
  { state := termState, target := rel .lt (v "first_at") (len (.deref (v "arena"))),
    steps := [.named "left_before" [v "at"]] }
#guard failsAt (run arenaNoFirstValue) "PRF-2" (.step 0) "named"
#guard namedOf (run arenaNoFirstValue) == some ([], none)

/-- `inv1-neg-loop-range-invariant-name-after-loop` and `-before-loop`, T3
ready lines: reject PRF-2. PRF-2: the lexical lookup reads "the range
invariants of each loop whose body encloses the step", which a step after
or before the loop is not enclosed by; `i`'s type declares no invariant. -/
def keptOutsideLoop : Case :=
  { scope := scOutsideLoop, state := termState, target := rel .lt (.index (v "values") (v "i")) (l64 10),
    steps := [.named "kept" [v "i"]] }
#guard failsAt (run keptOutsideLoop) "PRF-2" (.step 0) "named"
#guard namedOf (run keptOutsideLoop) == some ([], none)

-- The lookup half of `inv1-pos-concrete-arena-invariant-written-instance`
-- and `inv1-pos-generic-arena-invariant-written-instance` (T3 ready lines:
-- accept): `left_before(arena^, at)` is found by the type lookup, through the
-- first value's type, with the two values its instance takes.
#guard match lookupNamed toyC sc "left_before" [.deref (v "arena"), v "at"] with
  | .ok s => s.stated.sameWritten (rangeInstance leftBeforeFact [("w", .deref (v "arena"))] [v "at"])
  | .error _ => false

/-! ## Group (ii): the verdict rests on the derivation -/

-- `prf1-pos-term-multiplicity`, no T3 line (run in the manifest). PRF-1:
-- the scaled step's relation is `n * (p - k + 1) <= 0`, its products `n*p`
-- and `n*k` folded to `base` and `span`, the constant `1` giving `1 * n`.
def termMultiplicity : Case :=
  { state := termState, target := fitsTarget,
    steps := [.scaled "n" .lt (v "p") (v "k"), .cmp .lt (v "j") (v "n")] }
#guard acceptsWith termMultiplicity
  [scaledLe (.add (.sub (v "base") (v "span")) (one "n")), rel .lt (v "j") (v "n")]
#guard entersOnlyTarget termMultiplicity

-- `prf1-pos-term-multiplicity-shared-product`, no T3 line (run): two
-- bindings hold `n * p`; the product folds to the first the state holds.
def sharedProduct : Case :=
  { state := { termState with
                products := [(v "n", v "p", v "first"), (v "n", v "p", v "second"), (v "n", v "k", v "span")],
                entails := among [rel .lt (.add (v "second") (v "j")) (v "span")] },
    target := rel .lt (.add (v "second") (v "j")) (v "span"),
    steps := [.scaled "n" .lt (v "p") (v "k"), .cmp .lt (v "j") (v "n")] }
#guard acceptsWith sharedProduct
  [scaledLe (.add (.sub (v "first") (v "span")) (one "n")), rel .lt (v "j") (v "n")]

-- `prf1-pos-derived-multiplicity`, no T3 line (run): the multiplicity is the
-- live binding `stride`, a `let`, and `stride*row` and `stride*height` fold
-- to `base` and `span`.
def derivedState : Toy :=
  { derives := among [rel .lt (v "row") (v "height"), rel .le (v "width") (v "stride")],
    entails := among [rel .le (.add (v "base") (v "width")) (v "span")],
    products := [(v "stride", v "row", v "base"), (v "stride", v "height", v "span")] }

def derivedMultiplicity : Case :=
  { state := derivedState, target := rel .le (.add (v "base") (v "width")) (v "span"),
    steps := [.scaled "stride" .lt (v "row") (v "height"), .cmp .le (v "width") (v "stride")] }
#guard acceptsWith derivedMultiplicity
  [scaledLe (.add (.sub (v "base") (v "span")) (one "stride")), rel .le (v "width") (v "stride")]
#guard entersOnlyTarget derivedMultiplicity
-- With the application that `base` holds removed, `stride*row` folds to no
-- result: the step fails at its fold.
def derivedNoBase : Case :=
  { derivedMultiplicity with state := { derivedState with products := [(v "stride", v "height", v "span")] } }
#guard failsAt (run derivedNoBase) "PRF-1" (.step 0) "no fold"

-- `prf1-pos-binder-multiplicity-comparison-step`, T3 ledger: run, exit 0.
-- The counted loop's binder `i` is a live binding of `u64`; `i*x` and `i*y`
-- fold to `scaled_x` and `scaled_y`.
def binderState : Toy :=
  { derives := among [rel .le (v "x") (v "y")],
    entails := among [rel .le (v "scaled_x") (v "scaled_y")],
    products := [(v "i", v "x", v "scaled_x"), (v "i", v "y", v "scaled_y")] }

def binderMultiplicity : Case :=
  { state := binderState, target := rel .le (v "scaled_x") (v "scaled_y"),
    steps := [.scaled "i" .le (v "x") (v "y")] }
#guard acceptsWith binderMultiplicity [scaledLe (.sub (v "scaled_x") (v "scaled_y"))]
#guard entersOnlyTarget binderMultiplicity
-- The same with each application's operands the other way round: a product
-- folds to an application whose operands are one with n and w "in either
-- order".
def binderSwapped : Case :=
  { binderMultiplicity with
    state := { binderState with products := [(v "x", v "i", v "scaled_x"), (v "y", v "i", v "scaled_y")] } }
#guard acceptsWith binderSwapped [scaledLe (.sub (v "scaled_x") (v "scaled_y"))]

-- `prf1-neg-unfolded-nonlinear-sum`, no T3 line (reject PRF-1 in the
-- manifest). PRF-1: "a product that folds to no such result fails": only
-- `n*k` is held, as `span`, so `n*p` folds to nothing.
def unfoldedNonlinear : Case :=
  { state := { derives := among [rel .lt (v "p") (v "k")], products := [(v "n", v "k", v "span")] },
    target := rel .lt (v "p") (v "span"), steps := [.scaled "n" .lt (v "p") (v "k")] }
#guard failsAt (run unfoldedNonlinear) "PRF-1" (.step 0) "no fold"
#guard match run unfoldedNonlinear with
  | .error r =>
    match r.condition with
    | .noFold w => w.beq (v "p")
    | _ => false
  | .ok _ => false

-- The accept half of `prf1-pos-full-use-capacity-nonredundant` (T3 ready
-- line: accept): every step derived, the basis not deciding the target, and
-- the target entering the state.
#guard entersOnlyTarget capacity

-- The rest of `inv1-pos-concrete-arena-invariant-written-instance` and
-- `-generic-` (T3 ready lines: accept): the instance is derived, and the
-- target is derived with it.
def arenaWritten : Case :=
  { state := { derives := fun _ => true, entails := among [rel .lt (v "first_at") (len (.deref (v "arena")))] },
    target := rel .lt (v "first_at") (len (.deref (v "arena"))),
    steps := [.named "left_before" [.deref (v "arena"), v "at"]] }
#guard acceptsWith arenaWritten [rangeInstance leftBeforeFact [("w", .deref (v "arena"))] [v "at"]]
#guard entersOnlyTarget arenaWritten

/-- A state whose basis decides the target: the redundant certificates. -/
def decided (target : Stated) : Toy := { derives := fun _ => true, basis := among [target] }

/-- A redundant certificate: rejected for redundancy at the certificate, with
the disposition redundant and a repair that deletes the steps. -/
def redundant (c : Case) : Bool :=
  failsAt (run c) "PRF-1" .certificate "redundant" && redundantPayload (run c)

def sum3 (a b c : Term) : Term := .add (.add a b) c

-- `prf1-neg-mismatched-multiplicities-redundant`, T3 ledger: reject PRF-1.
-- Its multiplicities are the named consts `two`, `three` and `five` of `u8`.
def mismatchedTarget : Stated :=
  rel .le (sum3 (.mul (l8 2) (v "first")) (.mul (l8 2) (v "second")) (.mul (l8 2) (v "third")))
    (sum3 (.mul (l8 2) (v "first_limit")) (.mul (l8 2) (v "second_limit")) (.mul (l8 2) (v "third_limit")))
#guard redundant
  { state := decided mismatchedTarget, target := mismatchedTarget,
    steps := [.scaled "two" .le (v "first") (v "first_limit"), .scaled "three" .le (v "second") (v "second_limit"),
              .scaled "five" .le (v "third") (v "third_limit")] }

-- `prf1-neg-redundant-mixed-bound-comparison-steps`, T3 ledger: reject PRF-1.
def mixedTarget : Stated :=
  rel .le (sum3 (.mul (l8 2) (v "first")) (.mul (l8 2) (v "second")) (v "third"))
    (.add (sum3 (.mul (l8 2) (v "first_limit")) (.mul (l8 2) (v "second_limit")) (v "third_limit")) (l8 3))
#guard redundant
  { state := decided mixedTarget, target := mixedTarget,
    steps := [.cmp .le (.add (v "first") (v "second")) (.add (v "first_limit") (v "second_limit")),
              .cmp .le (v "third") (v "third_limit")] }

-- `prf1-neg-certificate-redundant-after-exhaustion`, T3 ledger: reject PRF-1.
def exhaustedTarget : Stated := rel .le (.mul (l64 3) (v "sum")) (.mul (l64 3) (v "limit"))
#guard redundant
  { state := decided exhaustedTarget, target := exhaustedTarget, steps := [.cmp .le (v "sum") (v "limit")] }

-- `prf1-neg-certificate-redundant-after-header-bound`, T3 ledger: reject PRF-1.
def headerTarget : Stated := rel .le (.mul (l64 3) (v "sum")) (.mul (l64 3) (v "i"))
#guard redundant
  { state := decided headerTarget, target := headerTarget, steps := [.cmp .le (v "sum") (v "i")] }

-- `prf1-neg-box-content-field-factor`, T3 ledger: reject PRF-1. The box's
-- `len` field is the pair's `hi` in the toy's types.
def boxTarget : Stated :=
  rel .le (sum3 (v "first") (v "second") (v "third"))
    (sum3 (.field (v "limits") "hi") (v "second_limit") (v "third_limit"))
#guard redundant
  { state := decided boxTarget, target := boxTarget,
    steps := [.cmp .le (v "first") (.field (v "limits") "hi"), .cmp .le (v "second") (v "second_limit"),
              .cmp .le (v "third") (v "third_limit")] }

-- `prf1-pos-proof-to-postcondition`, `prf1-pos-explicit-affine-proof`,
-- `prf1-pos-one-proof-many-consumers` and `prf1-neg-fact-killed-by-write`,
-- T3 ready lines: reject PRF-1, redundant. The four write one certificate,
-- `component_sum`, over one state.
def componentTarget : Stated :=
  rel .le (sum3 (v "first") (v "second") (v "third"))
    (.add (sum3 (v "first_limit") (v "second_limit") (v "third_limit")) (l8 1))
def componentSteps : List ProofUse :=
  [.cmp .le (v "first") (v "first_limit"), .cmp .le (v "second") (v "second_limit"),
   .cmp .le (v "third") (v "third_limit")]
#guard redundant { state := decided componentTarget, target := componentTarget, steps := componentSteps }

-- `prf1-pos-reprove-replacement-image`, T3 ready line: reject PRF-1; its
-- first certificate, `original_bound`, is redundant.
def originalTarget : Stated :=
  rel .le (sum3 (v "first") (v "second") (v "third")) (sum3 (v "first_limit") (v "second_limit") (v "third_limit"))
#guard redundant { state := decided originalTarget, target := originalTarget, steps := componentSteps }

-- `prf1-pos-measure-named-field-factor`, T3 ready line: reject PRF-1. The
-- struct's `len` field is the pair's `lo` in the toy's types.
def measureTarget : Stated :=
  rel .le (sum3 (v "first") (v "second") (v "third"))
    (sum3 (.field (v "limits") "lo") (v "second_limit") (v "third_limit"))
#guard redundant
  { state := decided measureTarget, target := measureTarget,
    steps := [.cmp .le (v "first") (.field (v "limits") "lo"), .cmp .le (v "second") (v "second_limit"),
              .cmp .le (v "third") (v "third_limit")] }

-- `prf1-pos-full-use-capacity`, T3 ready line: reject PRF-1. Its 4,096 steps
-- `a_r <= b_r + c` are redundant, which is reported before their count.
def capacityOldSteps : List ProofUse :=
  ((List.range 1365).flatMap fun (c : Nat) =>
    [0, 1, 2].map fun (r : Nat) =>
      let bound : Term := if c == 0 then v s!"b{r}" else .add (v s!"b{r}") (l64 (c : Int))
      ProofUse.cmp .le (v s!"a{r}") bound) ++
    [.cmp .le (v "a0") (.add (v "b0") (l64 1365))]
def capacityOldTarget : Stated :=
  rel .le (sum3 (.mul (l64 1366) (v "a0")) (.mul (l64 1365) (v "a1")) (.mul (l64 1365) (v "a2")))
    (.add (sum3 (.mul (l64 1366) (v "b0")) (.mul (l64 1365) (v "b1")) (.mul (l64 1365) (v "b2"))) (l64 2794155))
#guard capacityOldSteps.length == 4096
#guard redundant { state := decided capacityOldTarget, target := capacityOldTarget, steps := capacityOldSteps }

-- `prf1-neg-redundant-use-block`, no T3 line. PRF-1: "A certificate that has
-- steps is redundant when its basis [DER-3] decides its target".
def useBlockTarget : Stated := rel .le (v "value") (v "limit")
#guard redundant
  { state := decided useBlockTarget, target := useBlockTarget, steps := [.cmp .le (v "value") (v "limit")] }

-- `prf1-neg-redundant-counted-bound`, no T3 line.
def countedTarget : Stated := rel .le (v "i") (v "count")
#guard redundant
  { state := decided countedTarget, target := countedTarget, steps := [.cmp .ge (v "count") (l64 0)] }

-- `prf1-neg-redundant-pair-bound`, no T3 line.
def pairTarget : Stated := rel .le (.add (v "first") (v "second")) (.add (v "first_limit") (v "second_limit"))
#guard redundant
  { state := decided pairTarget, target := pairTarget,
    steps := [.cmp .le (v "first") (v "first_limit"), .cmp .le (v "second") (v "second_limit")] }

-- `prf1-neg-redundant-range-use`, no T3 line: the named step `small(count)`
-- is found lexically, with the one value it takes, and the certificate is
-- then redundant.
def rangeUseTarget : Stated := rel .le (v "count") (v "count")
#guard redundant
  { scope := scRangeUse, state := decided rangeUseTarget, target := rangeUseTarget,
    steps := [.named "small" [v "count"]] }

-- `prf1-neg-step-over-replaced-image`, T3 ledger: reject PRF-1. The step is
-- not derived in the entering state, where the bound on the replaced `first`
-- does not hold, and the basis does not decide the target: the step's
-- derivation fails, with its goal and disposition.
def replacedTarget : Stated :=
  rel .le (.add (.mul (l8 3) (v "first")) (.mul (l8 3) (v "second")))
    (.add (.mul (l8 3) (v "first_limit")) (.mul (l8 3) (v "second_limit")))
def replacedImage : Case :=
  { state := {}, target := replacedTarget,
    steps := [.cmp .le (.add (v "first") (v "second")) (.add (v "first_limit") (v "second_limit"))] }
#guard failsAt (run replacedImage) "PRF-1" (.step 0) "not derived"
#guard match run replacedImage with
  | .error r => r.goal.isSome && r.disposition == some .unproved
  | .ok _ => false

-- `prf1-neg-unproved-premise`, T3 ledger: reject PRF-1. No requirement gives
-- `x <= middle`, so the first step is not derived in the entering state, and
-- the invariant's rejection is PRF-1's, not the place's.
def premiseSteps : List ProofUse := [.cmp .le (v "x") (v "middle"), .cmp .le (v "middle") (l64 254)]
def unprovedPremise : Case :=
  { state := { derives := among [rel .le (v "middle") (l64 254)] }, target := rel .le (v "x") (l64 254),
    steps := premiseSteps }
#guard failsAt (run unprovedPremise) "PRF-1" (.step 0) "not derived"
#guard atPlace unprovedPremise == "PRF-1"

-- `prf1-neg-inexact-combination`, T3 ready line: reject REL-6. Both steps are
-- derived and the basis does not decide `x <= 253`; the target is not derived
-- with them, which is the rejection of the place that owes it.
def inexactCombination : Case :=
  { state := { derives := among [rel .le (v "x") (v "middle"), rel .le (v "middle") (l64 254)] },
    target := rel .le (v "x") (l64 253), steps := premiseSteps }
#guard acceptsWith inexactCombination [rel .le (v "x") (v "middle"), rel .le (v "middle") (l64 254)]
#guard atPlace inexactCombination == "REL-6"
#guard (facts inexactCombination).isEmpty

-- `prf1-neg-wrapped-index-certificate`, T3 ready line: reject REL-6. The step
-- is derived from the requirement, the basis does not decide `idx <
-- bound_room`, and the target is not derived with the step.
def wrappedIndex : Case :=
  { state := { derives := among [rel .le (v "a") (v "bound_room")] },
    target := rel .lt (v "idx") (v "bound_room"), steps := [.cmp .le (v "a") (v "bound_room")] }
#guard acceptsWith wrappedIndex [rel .le (v "a") (v "bound_room")]
#guard atPlace wrappedIndex == "REL-6"

-- `inv1-neg-false-target-with-range-fact`, T3 ready line: reject REL-6.
-- `valid(i)` is found lexically among the requirements, with the one value it
-- takes, and its instance is derived; the false target `t < 0` is not derived
-- with it.
def falseTargetRangeFact : Case :=
  { scope := scValid, state := { derives := fun _ => true }, target := rel .lt (v "t") (l64 0),
    steps := [.named "valid" [v "i"]] }
#guard acceptsWith falseTargetRangeFact [rangeInstance validFact [] [v "i"]]
#guard atPlace falseTargetRangeFact == "REL-6"

-- `prf1-pos-integer-tightening-midpoint`, T3 ledger: run, exit 0. The basis
-- does not decide `mid < hi`; both steps are derived, and the target is
-- derived with them.
def integerMidpoint : Case :=
  { state := { derives := among [rel .lt (v "lo") (v "hi"), rel .le (.mul (l64 2) (v "half")) (v "span")],
               entails := among [rel .lt (v "mid") (v "hi")] },
    target := rel .lt (v "mid") (v "hi"),
    steps := [.cmp .lt (v "lo") (v "hi"), .cmp .le (.mul (l64 2) (v "half")) (v "span")] }
#guard acceptsWith integerMidpoint [rel .lt (v "lo") (v "hi"), rel .le (.mul (l64 2) (v "half")) (v "span")]
#guard entersOnlyTarget integerMidpoint
#guard atPlace integerMidpoint == "none"

-- `prf1-neg-fact-killed-by-write-needs-certificate`, T3 ledger: reject OP-17.
-- Its certificate is `prf1-pos-term-multiplicity`'s, which holds; the
-- rejection is the later addition's domain after `set base`, which is no
-- part of the certificate's judgment [OP-17, STATE-3].
#guard atPlace termMultiplicity == "none"

/-! ## Each condition of PRF-1, in order and with its stage -/

-- Formation comes first, before redundancy: a root the place does not admit,
-- whose lookup REL-5 judges in the resolution stage at an invariant.
#guard failsAt (run { state := decided fitsTarget, target := fitsTarget, steps := [.cmp .lt (v "zz") (v "k")] })
  "PRF-1" (.step 0) "formation" .resolution
-- A multiplicity that names nothing, in the resolution stage.
#guard failsAt (run { state := termState, target := fitsTarget, steps := [.scaled "zz" .lt (v "p") (v "k")] })
  "PRF-1" (.step 0) "multiplicity unknown" .resolution
-- A named const multiplicity of a signed type.
#guard failsAt (run { state := termState, target := fitsTarget, steps := [.scaled "NEG" .lt (v "p") (v "k")] })
  "PRF-1" (.step 0) "multiplicity not unsigned"
-- A named const multiplicity of an unsigned type is formed.
#guard match run { state := { termState with derives := fun _ => true }, target := fitsTarget,
                   steps := [.scaled "N" .lt (v "p") (v "k")] } with
  | .error r => r.condition.tag == "no fold"
  | .ok _ => false
-- A scaled `!=`, and a scaled value equality of two values that are no
-- integers.
#guard failsAt (run { state := termState, target := fitsTarget, steps := [.scaled "n" .ne (v "p") (v "k")] })
  "PRF-1" (.step 0) "scaled comparison"
#guard failsAt (run { state := termState, target := fitsTarget, steps := [.scaled "n" .eq (v "op") (v "op")] })
  "PRF-1" (.step 0) "scaled comparison"
-- Redundancy is judged only for a certificate that has steps.
#guard failsAt (run { state := decided fitsTarget, target := fitsTarget, steps := [.cmp .lt (v "j") (v "n")] })
  "PRF-1" .certificate "redundant"
#guard match run { state := decided fitsTarget, target := fitsTarget, steps := [] } with
  | .ok rels => rels.isEmpty
  | .error _ => false
-- Redundancy is reported before a repeated step, and before a count over
-- 4096 steps.
#guard failsAt
  (run { state := decided fitsTarget, target := fitsTarget,
         steps := [.cmp .lt (v "j") (v "n"), .cmp .lt (v "j") (v "n")] })
  "PRF-1" .certificate "redundant"
#guard failsAt (run { overCapacity with state := decided fitsTarget }) "PRF-1" .certificate "redundant"
-- `x <= y` and `y >= x` are one comparison once written as DER-1 writes it.
#guard repeatOf (run { state := binderState, target := fitsTarget,
                       steps := [.cmp .le (v "x") (v "y"), .cmp .ge (v "y") (v "x")] }) == some 0
-- The writing compares written terms, not their values: `x + 0 < y` and
-- `x < y` are two comparisons (LEAN-L10.md, the readings).
#guard match run { state := { derives := fun _ => true }, target := fitsTarget,
                   steps := [.cmp .lt (.add (v "x") (l64 0)) (v "y"), .cmp .lt (v "x") (v "y")] } with
  | .ok rels => rels.length == 2
  | .error _ => false
-- The fold walks the written term unmerged (LEAN-L10.md, the readings):
-- `n times (x + y <= x + z)` asks for `n * x`, which a state holding only
-- `n * y` and `n * z` does not hold, so the step fails at `x`.
def sharedSideState : Toy :=
  { derives := fun _ => true, products := [(v "n", v "y", v "ny"), (v "n", v "z", v "nz")] }
#guard match run { state := sharedSideState, target := fitsTarget,
                   steps := [.scaled "n" .le (.add (v "x") (v "y")) (.add (v "x") (v "z"))] } with
  | .error r =>
    r.node == .step 0 &&
      match r.condition with
      | .noFold w => w.beq (v "x")
      | _ => false
  | .ok _ => false
-- A named step's lookup fails before a later repeated step is judged.
#guard failsAt
  (run { state := termState, target := fitsTarget,
         steps := [.cmp .lt (v "j") (v "n"), .named "nothing" [v "i"], .cmp .lt (v "j") (v "n")] })
  "PRF-2" (.step 1) "named"
-- ... and before the certificate's redundancy: T3's ready line for
-- `inv1-neg-loop-range-invariant-name-before-loop` rejects "before any
-- judgment of the certificate".
#guard failsAt (run { keptOutsideLoop with state := decided keptOutsideLoop.target })
  "PRF-2" (.step 0) "named"
-- A formation failure at an earlier step is reported before a named step's
-- lookup fails.
#guard failsAt
  (run { state := termState, target := fitsTarget,
         steps := [.cmp .lt (v "zz") (v "k"), .named "nothing" [v "i"]] })
  "PRF-1" (.step 0) "formation" .resolution

/-! ## The scaled relation's meaning -/

def entryOf (x : String) (ty : T) (h : Held) : RootEntry cs :=
  { name := x, root := rootOf x, held := h, ty }

def frameOf (vals : List (String × Int)) : RelFrame cs :=
  { entry := { roots := [] }, now := { roots := [] }, history := ([] : List Root),
    roots := vals.map fun (x, z) => entryOf x u64 (.owned (.int 64 false z)) }

/-- Whether a scaled step's own relation holds in a frame. -/
def scaledHolds (f : RelFrame cs) (m : String) (op : Cmp) (a b : Term) : Bool :=
  match ProofUse.unfolded (.scaled m op a b) with
  | some s => decideStated cs f s
  | none => false

-- `n = 0` gives a relation that holds whatever the comparison.
#guard !decideStated cs (frameOf [("n", 0), ("a", 5), ("b", 3)]) (rel .lt (v "a") (v "b"))
#guard scaledHolds (frameOf [("n", 0), ("a", 5), ("b", 3)]) "n" .lt (v "a") (v "b")
-- `n * (a < b)` is false at `a = b` with `n > 0`: a strict comparison is
-- written with its `+ 1`.
#guard !scaledHolds (frameOf [("n", 2), ("a", 3), ("b", 3)]) "n" .lt (v "a") (v "b")
#guard scaledHolds (frameOf [("n", 2), ("a", 2), ("b", 3)]) "n" .lt (v "a") (v "b")
#guard !scaledHolds (frameOf [("n", 2), ("a", 3), ("b", 3)]) "n" .gt (v "a") (v "b")
#guard scaledHolds (frameOf [("n", 2), ("a", 3), ("b", 3)]) "n" .ge (v "a") (v "b")
#guard !scaledHolds (frameOf [("n", 2), ("a", 4), ("b", 3)]) "n" .le (v "a") (v "b")
#guard !scaledHolds (frameOf [("n", 2), ("a", 4), ("b", 3)]) "n" .eq (v "a") (v "b")
#guard scaledHolds (frameOf [("n", 2), ("a", 3), ("b", 3)]) "n" .eq (v "a") (v "b")
-- A scaled `!=` states nothing.
#guard (ProofUse.unfolded (.scaled "n" .ne (v "a") (v "b"))).isNone

/-! ## PRF-2 -/

/-- Whether a named step's lookups fail with these lookups and this count. -/
def namedFails (r : Except NamedFailure NamedInstance) (found : List Lookup) (takes : Option Nat) : Bool :=
  match r with
  | .error e => e.found == found && e.takes == takes && e.stage == .semantic
  | .ok _ => false

def namedGives (r : Except NamedFailure NamedInstance) (s : Stated) : Bool :=
  match r with
  | .ok t => t.stated.sameWritten s
  | .error _ => false

-- Found lexically, among the function's range requirements and among an
-- enclosing header's range invariants.
#guard namedGives (lookupNamed toyC sc "bounded" [v "i"]) (rangeInstance boundedFact [] [v "i"])
#guard namedGives (lookupNamed toyC sc "kept" [v "i"]) (rangeInstance keptFact [] [v "i"])
-- Found by type: a range invariant over the first value, and a relation.
#guard namedGives (lookupNamed toyC sc "small" [v "values", v "i"])
  (rangeInstance smallFact [("w", v "values")] [v "i"])
#guard namedGives (lookupNamed toyC sc "ordered" [v "pr"]) (rangeInstance orderedClause [("w", v "pr")] [])
-- Found by both, by neither, and with a count of values other than the
-- instance takes, lexically and by type.
#guard namedFails (lookupNamed toyC scBoth "small" [v "values", v "i"]) [.lexical, .type] none
#guard namedFails (lookupNamed toyC sc "nothing" [v "i"]) [] none
#guard namedFails (lookupNamed toyC sc "bounded" [v "i", v "j"]) [.lexical] (some 1)
#guard namedFails (lookupNamed toyC sc "small" [v "values"]) [.type] (some 2)
#guard namedFails (lookupNamed toyC sc "ordered" [v "pr", v "i"]) [.type] (some 1)
#guard Lookup.lexical.stage == .resolution && Lookup.type.stage == .semantic

/-- A frame with `values = [3, 10, 11]`, and the pairs `pr` (ordered) and
`bad` (not). -/
def valuesFrame : RelFrame cs :=
  { entry := { roots := [] }, now := { roots := [] }, history := ([] : List Root),
    roots := [entryOf "i" u64 (.owned (.int 64 false 1)), entryOf "j" u64 (.owned (.int 64 false 2)),
              entryOf "values" (T.arr u64) (.owned (arrV [3, 10, 11])),
              entryOf "pr" T.pair (.owned (pairV 1 2 3)), entryOf "bad" T.pair (.owned (pairV 5 2 3))] }

-- Each instance true and false at chosen values: `values[1] = 10 <= 10`,
-- `values[2] = 11`, `1 <= 2` and `5 <= 2`.
#guard decideStated cs valuesFrame (rangeInstance boundedFact [] [v "i"])
#guard !decideStated cs valuesFrame (rangeInstance boundedFact [] [v "j"])
#guard decideStated cs valuesFrame (rangeInstance smallFact [("w", v "values")] [v "j"])
#guard decideStated cs valuesFrame (rangeInstance orderedClause [("w", v "pr")] [])
#guard !decideStated cs valuesFrame (rangeInstance orderedClause [("w", v "bad")] [])
-- An instance holds where its ranges do not hold: its conclusion is
-- asserted only where they do. `kept` ranges over `0..3`; at `i = 4`, where
-- `values[4] = 50` is defined and not below 20, the instance holds, and at
-- `i = 2` it does not hold where `values[2] = 30`.
def longFrame (i : Int) : RelFrame cs :=
  { entry := { roots := [] }, now := { roots := [] }, history := ([] : List Root),
    roots := [entryOf "i" u64 (.owned (.int 64 false i)),
              entryOf "values" (T.arr u64) (.owned (arrV [3, 10, 30, 40, 50]))] }
#guard decideStated cs (longFrame 4) (rangeInstance keptFact [] [v "i"])
#guard !decideStated cs (longFrame 2) (rangeInstance keptFact [] [v "i"])

/-! ## The one rejection of an obligation with a certificate -/

def fitsInvariant (steps : List ProofUse) : LocalInvariant :=
  { name := "fits", rel := .cmp .lt (.add (v "base") (v "j")) (v "span"), certificate := some steps }

def termSteps : List ProofUse := [.scaled "n" .lt (v "p") (v "k"), .cmp .lt (v "j") (v "n")]

-- A holding certificate: no rejection; `certified` derives the obligation,
-- which the derivation alone, asked no obligation with a certificate, does not.
#guard ruleOf (invariantRejection toyC sc termState "fits" (fitsInvariant termSteps)) == "none"
#guard (certified toyC (fun _ => sc)).derives termState (.holds .localInvariant 0 fitsTarget (some termSteps))
#guard !toyD.derives termState (.holds .localInvariant 0 fitsTarget (some termSteps))
-- A certificate that fails PRF-1, and one that fails PRF-2, gets that rule's
-- rejection and no REL-6 rejection.
#guard ruleOf (invariantRejection toyC sc termState "fits" (fitsInvariant dupComparison.steps)) == "PRF-1"
#guard ruleOf (invariantRejection toyC sc termState "fits" (fitsInvariant [.named "nothing" [v "i"]])) == "PRF-2"
#guard !(certified toyC (fun _ => sc)).derives termState
  (.holds .localInvariant 0 fitsTarget (some dupComparison.steps))
-- A holding certificate whose target is not derived with its steps gets the
-- place's rejection, REL-6, and no PRF rejection.
#guard ruleOf (invariantRejection toyC sc { termState with entails := fun _ => false } "fits"
  (fitsInvariant termSteps)) == "REL-6"
-- A read the invariant owes before its relation is judged first.
def readingInvariant : LocalInvariant :=
  { name := "read", rel := .cmp .lt (.index (v "values") (v "j")) (l64 100),
    certificate := some [.cmp .lt (v "j") (v "n")] }
#guard ruleOf (invariantRejection toyC sc { termState with definedReads := false } "read" readingInvariant) ==
  "REL-6 defined"

/-! ## A separation certificate's steps (part L12)

Part L12's judgment of a separation certificate reaches PRF-1's and PRF-2's
rejections through `rejectCertificate`, its steps judged here at the toy's
point and state, and reaches PAR-3's only once they hold. -/

/-- Judges of loops over named places: two places are proved apart only
when listed, the basis decides what `basis` says, and each loop's
certificate steps are judged by part L10 at the toy's state and at the point
`scopeOf` gives that loop, the toy's own by default. -/
def sepJudges (st : Toy) (separated : List (String × String)) (basis : Bool := false)
    (scopeOf : CertifiedLoop String → Scope cs := fun _ => sc) : Judges String :=
  let sep : String → String → Derived := fun p q => if separated.contains (p, q) then .proved else .unproved
  { separate := sep, obligations := fun _ => .proved, separateWith := fun _ => sep,
    steps := fun l => StepJudge.at toyC (scopeOf l) st,
    basis := fun _ _ => basis, identity := fun _ _ => false, body := fun _ => [], callees := [],
    next := fun _ => [], oneWord := fun _ => false, nodes := [],
    holdsHandle := fun _ => false }

/-- An iteration that writes the slot its binder selects. -/
def writesSlot : Member String := { accesses := [{ use := .write, place := some "out[k]" }] }

def loopWith (steps : List ProofUse) : CertifiedLoop String :=
  { iteration := writesSlot, steps, location := "apart(i, j)" }

def sepRule (J : Judges String) (steps : List ProofUse) : Option String :=
  (J.certificate (loopWith steps)).map (·.rule)

-- A repeated step, and a named step neither lookup finds, reject under PRF-1
-- and PRF-2, before PAR-3 is judged.
#guard sepRule (sepJudges termState []) [.cmp .lt (v "j") (v "n"), .cmp .lt (v "j") (v "n")] == some "PRF-1"
#guard sepRule (sepJudges termState []) [.named "nothing" [v "i"]] == some "PRF-2"
-- Steps whose obligation the basis decides are redundant [PRF-1].
#guard sepRule (sepJudges termState [] (basis := true)) [.cmp .lt (v "j") (v "n")] == some "PRF-1"
-- Holding steps over an obligation not proved with them reject under PAR-3,
-- and hold where it is proved.
#guard sepRule (sepJudges termState []) [.cmp .lt (v "j") (v "n")] == some "PAR-3"
#guard sepRule (sepJudges termState [("out[k]", "out[k]")]) [.cmp .lt (v "j") (v "n")] == none
-- A step the derivation does not derive rejects under PRF-1, even where the
-- obligation would be proved.
#guard sepRule (sepJudges {} [("out[k]", "out[k]")]) [.cmp .lt (v "j") (v "n")] == some "PRF-1"

-- Two certified loops with the same iteration and the same named step, each
-- judged at its own point: `valid` is a range requirement live at the first
-- loop and not at the second, so the step forms and holds at the first and
-- neither lookup finds it at the second [PRF-2].
def twoLoops : Judges String :=
  sepJudges { derives := fun _ => true } [("out[k]", "out[k]")]
    (scopeOf := fun l => if l.location == "apart(i, j) first" then scValid else sc)

def loopAt (location : String) : CertifiedLoop String :=
  { iteration := writesSlot, steps := [.named "valid" [v "i"]], location }

#guard twoLoops.certificate (loopAt "apart(i, j) first") == none
#guard (twoLoops.certificate (loopAt "apart(i, j) second")).map (·.rule) == some "PRF-2"

end CertProbe
