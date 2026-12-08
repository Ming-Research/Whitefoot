import Whitefoot.NamedStep
import Std.Data.HashMap

/-!
# Certificates (PRF-1)

A certificate is a list of steps written after a local invariant or in a
separation certificate. Each step is derived in the entering state without
the other steps, and each step's relation is then added to the problem of
the certificate's target. `checkCertificate` judges the steps in PRF-1's
order of failures and gives their relations; whether the target is derived
with them is the owing place's (`TargetJudge`), and `certificateRejection`
gives the one rejection of an obligation that carries a certificate.
`certified` is the derivation that judges such an obligation, built from a
derivation that is asked only obligations without one.
-/

namespace Kernel

variable {σ : RelSetting} {D : Derivation σ}

/-- How DER-1 writes a comparison over the integers: a bound `e <= 0`, an
equality `e == 0` or a disequality `e != 0`. -/
inductive CmpForm where
  | le
  | eq
  | ne
  deriving DecidableEq, Repr

/-- The comparison of a written form, against `0`. -/
def CmpForm.cmp : CmpForm → Cmp
  | .le => .le
  | .eq => .eq
  | .ne => .ne

-- spec DER-1 e3fdffabe5db6fec
/-- DER-1's writing of a comparison over the integers, on part L7's terms:
`a < b` as `a - b + 1 <= 0`, `a <= b` as `a - b <= 0`, `a > b` as
`b - a + 1 <= 0`, `a >= b` as `b - a <= 0`, `a == b` as `a - b == 0` and
`a != b` as `a - b != 0`. PRF-1's uses of the writing, the test for a
repeated step, a scaled step's term and its relation, read it here. Part L9
writes the same sentence as `Der.ofCmp` on its affine expressions, whose
terms are merged; the map from L7's relations to L9's literals, which no part
has yet (LEAN-L9.md), joins the two. The terms here are not merged, so the
repeat test is narrower and the fold stricter than L9's writing
(LEAN-L10.md, the readings). When the uses read `Der.ofCmp` through that
map, this definition and its mark go. -/
def Cmp.written : Cmp → Term → Term → Term × CmpForm
  | .lt, a, b => (.add (.sub a b) (.lit 64 true 1), .le)
  | .le, a, b => (.sub a b, .le)
  | .gt, a, b => (.add (.sub b a) (.lit 64 true 1), .le)
  | .ge, a, b => (.sub b a, .le)
  | .eq, a, b => (.sub a b, .eq)
  | .ne, a, b => (.sub a b, .ne)

mutual
/-- A term as text that tells every two terms apart: each node with its kind
and its parts, a name quoted. -/
def Term.key : Term → String
  | .lit b s z => s!"(lit {b} {s} {z})"
  | .name x => s!"(name {x.quote})"
  | .entry t => s!"(entry {Term.key t})"
  | .field t f => s!"(field {Term.key t} {f.quote})"
  | .payload t v f => s!"(payload {Term.key t} {v.quote} {f.quote})"
  | .deref t => s!"(deref {Term.key t})"
  | .index t i => s!"(index {Term.key t} {Term.key i})"
  | .measure t m => s!"(measure {Term.key t} {m.quote})"
  | .row r tys args => s!"(row {r.quote} {tys.map String.quote} {Terms.key args})"
  | .add a b => s!"(add {Term.key a} {Term.key b})"
  | .sub a b => s!"(sub {Term.key a} {Term.key b})"
  | .mul a b => s!"(mul {Term.key a} {Term.key b})"

/-- Operands as text, in order. -/
def Terms.key : Terms → String
  | .nil => "nil"
  | .cons t r => s!"(cons {Term.key t} {Terms.key r})"
end

/-- A comparison's name. -/
def Cmp.tag : Cmp → String
  | .eq => "==" | .ne => "!=" | .lt => "<" | .le => "<=" | .gt => ">" | .ge => ">="

/-- A truth row's name. -/
def TruthRow.tag : TruthRow → String
  | .band => "band" | .bor => "bor" | .bxor => "bxor" | .bnot => "bnot"

/-- A relation as text, with each comparison as DER-1 writes it and each term
in the form formation gives it (`Term.norm`): two relations have one key
exactly when they are written identically once so written. -/
def Rel.writtenKey : Rel → String
  | .truth1 r a => s!"(truth1 {r.tag} {Rel.writtenKey a})"
  | .truth2 r a b => s!"(truth2 {r.tag} {Rel.writtenKey a} {Rel.writtenKey b})"
  | .cmp op a b =>
    let w := Cmp.written op a b
    s!"(cmp {w.2.cmp.tag} {w.1.norm.key})"
  | .defined q a b => s!"(defined {q.quote} {a.norm.key} {b.norm.key})"
  | .isV t neg v => s!"(is {t.norm.key} {neg} {v.quote})"
  | .unchanged t => s!"(unchanged {t.norm.key})"
  | .bare t => s!"(bare {t.norm.key})"

/-- What a clause states, as text written as `Rel.writtenKey` writes a
relation. A range clause's name is left out: an instance states its
relations, not its name. -/
def Stated.writtenKey : Stated → String
  | .rel r => s!"(rel {r.writtenKey})"
  | .range c =>
    let bs := c.binders.map fun b => s!"({b.var.quote} {b.lo.norm.key} {b.hi.norm.key})"
    s!"(range {bs} {c.guards.map Rel.writtenKey} {c.concl.map Rel.writtenKey})"

/-- Whether two clauses state one comparison or instance once each is
written as DER-1 writes it. -/
def Stated.sameWritten (s t : Stated) : Bool := s.writtenKey == t.writtenKey

-- spec PRF-1 38142ad43ba2bef6
/-- The condition a PRF-1 or PRF-2 rejection names: a step's formation as a
local invariant's relation forms, with REL-5's failure; a multiplicity that
names no live binding or named const, or one whose type is no unsigned
integer type; a scaled comparison that is not one of `<`, `<=`, `==`, `>=`
and `>` over integers; PRF-2's lookups; the certificate's redundancy; its
count of steps; a repeated step, with the earlier step it repeats; a step not
derived; and a product that folds to no result. -/
inductive PrfCondition where
  | formation (e : Failure)
  | multiplicityUnknown (name : String)
  | multiplicityNotUnsigned (name : String)
  | scaledComparison (op : Cmp)
  | named (e : NamedFailure)
  | redundant
  | overCount (count : Nat)
  | repeated (first : Nat)
  | notDerived
  | noFold (value : Term)

/-- The smallest node of a failure: a step, by its index in source order, or
the certificate as a whole. -/
inductive PrfNode where
  | step (index : Nat)
  | certificate
  deriving DecidableEq, Repr

-- spec PRF-1 38142ad43ba2bef6
-- spec PRF-1 ae736e85554c87af
/-- A rejection of a certificate: the rule, PRF-1 or PRF-2 for a named step's
lookups; the smallest node of the first failure; the condition it fails;
for a derivation, its goal, disposition and residual [DIAG-1]; whether the
repair deletes the steps, as it does for a redundant certificate [DIAG-3];
and the stage that judges it. -/
structure PrfRejection where
  rule : String
  node : PrfNode
  condition : PrfCondition
  goal : Option Obligation := none
  disposition : Option Disposition := none
  residual : Option String := none
  deletesSteps : Bool := false
  stage : Modules.Stage := .semantic

/-- A rejection of PRF-1 at a step. -/
def PrfRejection.atStep (i : Nat) (c : PrfCondition) (stage : Modules.Stage := .semantic) :
    PrfRejection :=
  { rule := "PRF-1", node := .step i, condition := c, stage }

/-- A condition's name, which a rejection's payload states. -/
def PrfCondition.tag : PrfCondition → String
  | .formation _ => "formation"
  | .multiplicityUnknown _ => "multiplicity unknown"
  | .multiplicityNotUnsigned _ => "multiplicity not unsigned"
  | .scaledComparison _ => "scaled comparison"
  | .named _ => "named"
  | .redundant => "redundant"
  | .overCount _ => "count"
  | .repeated _ => "repeated"
  | .notDerived => "not derived"
  | .noFold _ => "no fold"

/-- A rejection's node and condition as text, for a rule whose payload is
text (part L12's `Rejection`). -/
def PrfRejection.describe (r : PrfRejection) : String :=
  let node := match r.node with
    | .step i => s!"step {i}"
    | .certificate => "the certificate"
  s!"{node}: {r.condition.tag}" ++ (if r.deletesSteps then "; delete its steps" else "")

-- spec PRF-1 716bbbdba59ddb7a
-- spec PRF-1 ae736e85554c87af
/-- The type of a multiplicity's name, looked up in the resolution stage: a
live binding at the invariant, a live parameter or another, or a named const
in scope [CONST-2]. -/
def multiplicityType (sc : Scope σ) (m : String) : Option σ.Ty :=
  match List.lookup m (sc.ctx.params ++ sc.ctx.live) with
  | some ty => some ty
  | none => if sc.ctx.consts.contains m then (σ.constant m).map (·.1) else none

/-- Whether both sides of a comparison are integers at the step's place. -/
def integerSides (sc : Scope σ) (a b : Term) : Bool :=
  match typeOf σ (sc.ctx.rootTy .localInvariant []) a, typeOf σ (sc.ctx.rootTy .localInvariant []) b with
  | some ta, some tb => σ.isInteger ta && σ.isInteger tb
  | _, _ => false

/-- A step once formed: its index, what it derives (its comparison or its
instance), that relation as DER-1 writes it, which the test for a repeated
step compares, and for a scaled step its multiplicity and DER-1's writing of
its comparison. -/
structure FormedStep where
  index : Nat
  derived : Stated
  key : String
  scaled : Option (String × Term × CmpForm) := none

/-- A step formed, stating a relation. -/
def FormedStep.of (i : Nat) (s : Stated) (scaled : Option (String × Term × CmpForm) := none) :
    FormedStep :=
  { index := i, derived := s, key := s.writtenKey, scaled }

-- spec PRF-1 5dd46bff47c13006
-- spec PRF-1 cdb18b89d119050d
-- spec PRF-1 716bbbdba59ddb7a
-- spec PRF-1 ae736e85554c87af
/-- A step's formation, as a local invariant's relation forms [REL-5], and
its multiplicity. A comparison forms as that comparison. A scaled step forms
its comparison; then its multiplicity's name is looked up, in the resolution
stage, among the live bindings and the named consts, whose type must be an
unsigned integer type; and its comparison must be one of `<`, `<=`, `==`,
`>=` and `>` over integers, which DER-1 writes as a bound or an equality. A
named step forms each written value, and then its name is found and its
instance stated by PRF-2's lookups (`lookupNamed`). A formation failure
keeps REL-5's stage. -/
def formStep (C : CertSetting σ D) (sc : Scope σ) (i : Nat) : ProofUse → Except PrfRejection FormedStep
  | .cmp op a b =>
    match relFailure σ sc.ctx .localInvariant [] (.cmp op a b) with
    | some e => .error (.atStep i (.formation e) e.stage)
    | none => .ok (.of i (.rel (.cmp op a b)))
  | .scaled m op a b =>
    match relFailure σ sc.ctx .localInvariant [] (.cmp op a b) with
    | some e => .error (.atStep i (.formation e) e.stage)
    | none =>
      match multiplicityType sc m with
      | none => .error (.atStep i (.multiplicityUnknown m) .resolution)
      | some ty =>
        if !σ.unsigned ty then .error (.atStep i (.multiplicityNotUnsigned m))
        else if op == Cmp.ne || !integerSides sc a b then .error (.atStep i (.scaledComparison op))
        else
          let w := Cmp.written op a b
          .ok (.of i (.rel (.cmp op a b)) (some (m, w.1, w.2)))
  | .named name args =>
    match args.findSome? (termFailure σ sc.ctx .localInvariant []) with
    | some e => .error (.atStep i (.formation e) e.stage)
    | none =>
      match lookupNamed C sc name args with
      | .error nf => .error { rule := "PRF-2", node := .step i, condition := .named nf, stage := nf.stage }
      | .ok s => .ok (.of i s)

/-- Each step formed, in source order, up to the first that fails. -/
def formSteps (C : CertSetting σ D) (sc : Scope σ) (steps : List ProofUse) :
    Except PrfRejection (List FormedStep) :=
  steps.zipIdx.mapM fun (u, i) => formStep C sc i u

-- spec PRF-1 d19ad4ecc0bce3b5
/-- The first step that states a comparison or instance an earlier step
states, once each is written as DER-1 writes it, whatever their
multiplicities: the earlier step's index and its own. Each step's written
form is kept by its key, so each step is looked up once. -/
def repeatedStep (formed : List FormedStep) : Option (Nat × Nat) :=
  let rec go (seen : Std.HashMap String Nat) : List FormedStep → Option (Nat × Nat)
    | [] => none
    | s :: rest =>
      match seen.get? s.key with
      | some i => some (i, s.index)
      | none => go (seen.insert s.key s.index) rest
  go {} formed

-- spec PRF-1 716bbbdba59ddb7a
/-- The result an application of the exact multiplication row folds a product
of `n` with a value `w` to: one the state holds on every path to the step,
with its domain derived, whose operands are one with `n` and `w`, in either
order. -/
def foldValue (C : CertSetting σ D) (st : D.State) (m : String) (w : Term) : Option Term :=
  (C.products st).findSome? fun (x, y, r) =>
    if (C.same st x (.name m) && C.same st y w) || (C.same st x w && C.same st y (.name m)) then
      some r
    else none

/-- A value's product with the multiplicity, folded, or the value whose
product folds to no result. -/
def foldOrFail (C : CertSetting σ D) (st : D.State) (m : String) (w : Term) : Except Term Term :=
  match foldValue C st m w with
  | some r => .ok r
  | none => .error w

-- spec PRF-1 716bbbdba59ddb7a
/-- `n * e` with `n` distributed over `e`'s sums, differences and constant
factors: a constant `c` of `e` gives `c * n`, and each value `w` of `e` the
result its product with `n` folds to (`foldValue`). The error is the first
value, left to right, whose product folds to no result. -/
def scaleTerm (C : CertSetting σ D) (st : D.State) (m : String) : Term → Except Term Term
  | .add a b =>
    match scaleTerm C st m a, scaleTerm C st m b with
    | .ok a', .ok b' => .ok (.add a' b')
    | .error w, _ => .error w
    | .ok _, .error w => .error w
  | .sub a@(.add p q) b@(.add p' r) =>
    if p.beq p' then
      match scaleTerm C st m q, scaleTerm C st m r with
      | .ok q', .ok r' => .ok (.sub q' r')
      | .error w, _ => .error w
      | .ok _, .error w => .error w
    else
      match scaleTerm C st m a, scaleTerm C st m b with
      | .ok a', .ok b' => .ok (.sub a' b')
      | .error w, _ => .error w
      | .ok _, .error w => .error w
  | .sub a b =>
    match scaleTerm C st m a, scaleTerm C st m b with
    | .ok a', .ok b' => .ok (.sub a' b')
    | .error w, _ => .error w
    | .ok _, .error w => .error w
  | .mul a b =>
    if ((Term.mul a b).foldConst σ).isSome then .ok (.mul (.mul a b) (.name m))
    else if (a.foldConst σ).isSome then
      match scaleTerm C st m b with
      | .ok b' => .ok (.mul a b')
      | .error w => .error w
    else if (b.foldConst σ).isSome then
      match scaleTerm C st m a with
      | .ok a' => .ok (.mul a' b)
      | .error w => .error w
    else foldOrFail C st m (.mul a b)
  | t => if (t.foldConst σ).isSome then .ok (.mul t (.name m)) else foldOrFail C st m t

-- spec PRF-1 716bbbdba59ddb7a
/-- What a scaled step states before its products fold: `n * e <= 0` or
`n * e == 0`, for its comparison written as `e <= 0` or `e == 0`. A `!=`,
which DER-1 writes as a disequality, states nothing scaled: formation
rejects it. -/
def scaledRel (m : String) (op : Cmp) (a b : Term) : Option Rel :=
  match Cmp.written op a b with
  | (e, .le) => some (.cmp .le (.mul (.name m) e) (.lit 64 true 0))
  | (e, .eq) => some (.cmp .eq (.mul (.name m) e) (.lit 64 true 0))
  | (_, .ne) => none

-- spec PRF-1 5dd46bff47c13006
-- spec PRF-1 716bbbdba59ddb7a
/-- What a comparison step or a scaled step states, with no product folded:
a comparison is itself. A named step's relation is its instance, which
PRF-2's lookups give (`lookupNamed`). -/
def ProofUse.unfolded : ProofUse → Option Stated
  | .cmp op a b => some (.rel (.cmp op a b))
  | .named .. => none
  | .scaled m op a b => (scaledRel m op a b).map Stated.rel

-- spec PRF-1 8787fe5131e3d6b9
-- spec PRF-1 716bbbdba59ddb7a
/-- Each step derived in the entering state on its own, as an obligation with
no certificate, and its products folded, in source order: a scaled step is
derived as its comparison, and its relation is then `n * e` with each product
folded, against `0`. The result is each step's relation. -/
def deriveSteps (C : CertSetting σ D) (st : D.State) (formed : List FormedStep) :
    Except PrfRejection (List Stated) :=
  formed.mapM fun s =>
    let o := Obligation.holds .localInvariant 0 s.derived none
    if !D.derives st o then
      let out := C.outcome st o
      .error { rule := "PRF-1", node := .step s.index, condition := .notDerived, goal := some o,
               disposition := some out.1, residual := some out.2 }
    else
      match s.scaled with
      | none => .ok s.derived
      | some (m, e, k) =>
        match scaleTerm C st m e with
        | .ok e' => .ok (.rel (.cmp k.cmp e' (.lit 64 true 0)))
        | .error w => .error (.atStep s.index (.noFold w))

/-- How the place that owes a certificate's target judges it: what a target
is, whether the basis decides it in a state [DER-3], whether it is derived
there with the steps' relations added to its problem, and what it says of a
frame. A local invariant's target is its relation (`TargetJudge.ofInvariant`); a
separation certificate's is part L12's. -/
structure TargetJudge (σ : RelSetting) (State : Type) where
  Target : Type
  basis : State → Target → Bool
  derivesWith : State → List Stated → Target → Bool
  holds : RelFrame σ → Target → Prop

/-- A local invariant's target: its relation, decided by the basis the
setting gives and derived as the goal of an obligation whose premises are the
steps' relations. -/
def TargetJudge.ofInvariant (C : CertSetting σ D) : TargetJudge σ D.State where
  Target := Stated
  basis := C.basis
  derivesWith st rels t := D.derives st (.entails rels t)
  holds f t := Holds σ f t

/-- The most steps a certificate holds. -/
def maxSteps : Nat := 4096

/-- What judges a certificate's steps in its entering state: each step's
formation and multiplicity, a named step's lookups among them, in source
order, and each step's derivation and its products' fold. A local
invariant's is `StepJudge.at` its place, setting and state; a separation
certificate's is the same at the loop's state after its endpoints are
evaluated [PAR-2], which part L12's judges carry. -/
structure StepJudge where
  form : List ProofUse → Except PrfRejection (List FormedStep)
  derive : List FormedStep → Except PrfRejection (List Stated)

/-- The judgment of steps at a place, a setting and a state. -/
def StepJudge.at (C : CertSetting σ D) (sc : Scope σ) (st : D.State) : StepJudge where
  form := formSteps C sc
  derive := deriveSteps C st

-- spec PRF-1 8787fe5131e3d6b9
-- spec PRF-1 d19ad4ecc0bce3b5
-- spec PRF-1 eb45e7f310fa3a37
-- spec PRF-1 465c4b7ef7a18625
/-- The judgment of a certificate's steps, in PRF-1's order: each step's
formation and multiplicity, in source order, a named step's lookups among
them; the certificate's redundancy, when it has steps and its basis decides
its target (`basisDecides`), with the disposition redundant and a repair that
deletes the steps; its count of steps, then a repeated step; then each step's
derivation and its products' fold, in source order. It gives each step's
relation, which the target's problem then holds. -/
def judgeSteps (S : StepJudge) (basisDecides : Bool) (steps : List ProofUse) :
    Except PrfRejection (List Stated) :=
  match S.form steps with
  | .error e => .error e
  | .ok formed =>
    if !steps.isEmpty && basisDecides then
      .error { rule := "PRF-1", node := .certificate, condition := .redundant,
               disposition := some .redundant, deletesSteps := true }
    else if steps.length > maxSteps then
      .error (.atStep maxSteps (.overCount steps.length))
    else
      match repeatedStep formed with
      | some (i, j) => .error (.atStep j (.repeated i))
      | none => S.derive formed

/-- The judgment of a local invariant's certificate in the entering state:
`judgeSteps` at its place, its setting and that state, the basis judging its
target. -/
def checkCertificate (C : CertSetting σ D) (J : TargetJudge σ D.State) (sc : Scope σ)
    (st : D.State) (steps : List ProofUse) (target : J.Target) : Except PrfRejection (List Stated) :=
  judgeSteps (StepJudge.at C sc st) (J.basis st target) steps

-- spec PRF-1 465c4b7ef7a18625
/-- The one rejection of an obligation that carries a certificate: the first
failure of its steps, PRF-1's or PRF-2's, and only when the steps hold, the
rejection of the place that owes the target, given the steps' relations,
when the target is not derived with them [REL-6, PAR-3]. Part L12's
separation certificate reaches it with its own steps' judgment, basis and
PAR-3's rejection. -/
def rejectCertificate {R : Type} (S : StepJudge) (basisDecides : Bool)
    (placeReject : List Stated → Option R) (steps : List ProofUse) : Option (PrfRejection ⊕ R) :=
  match judgeSteps S basisDecides steps with
  | .error e => some (.inl e)
  | .ok rels => (placeReject rels).map Sum.inr

-- spec PRF-1 465c4b7ef7a18625
/-- The rejection of a local invariant's certificate in a state:
`rejectCertificate` at its place, with the place's rejection when the target
is not derived with the steps' relations. -/
def certificateRejection {R : Type} (C : CertSetting σ D) (J : TargetJudge σ D.State)
    (sc : Scope σ) (st : D.State) (steps : List ProofUse) (target : J.Target) (place : R) :
    Option (PrfRejection ⊕ R) :=
  rejectCertificate (StepJudge.at C sc st) (J.basis st target)
    (fun rels => if J.derivesWith st rels target then none else some place) steps

/-- The rejection of a site that owes these obligations: in order, an
obligation with a certificate through `certificateRejection`, with REL-6's
rejection for its target, and any other through the derivation, REL-6's
rejection when it is not derived. -/
def obligationsRejection (C : CertSetting σ D) (sc : Scope σ) (st : D.State) (site : String) :
    List Obligation → Option (PrfRejection ⊕ Rejection6)
  | [] => none
  | o :: rest =>
    match o with
    | .holds _ _ s (some steps) =>
      match certificateRejection C (TargetJudge.ofInvariant C) sc st steps s
          ({ site, obligation := o } : Rejection6) with
      | some r => some r
      | none => obligationsRejection C sc st site rest
    | _ =>
      if D.derives st o then obligationsRejection C sc st site rest
      else some (.inr { site, obligation := o })

-- spec PRF-1 37ae6876c79a9c58
/-- The rejection a local invariant gives, judged in the state before it: the
definedness of its reads, then its relation with its certificate. -/
def invariantRejection (C : CertSetting σ D) (sc : Scope σ) (st : D.State) (site : String)
    (inv : LocalInvariant) : Option (PrfRejection ⊕ Rejection6) :=
  obligationsRejection C sc st site (owedAtInvariant inv)

-- spec PRF-1 37ae6876c79a9c58
/-- The derivation that judges an obligation with a certificate: in the
entering state, the state before the local invariant, the steps are checked
and the target is derived with their relations, both by `D`, which is asked
only obligations without a certificate. Every other obligation is `D`'s. -/
def certified (C : CertSetting σ D) (sc : D.State → Scope σ) : Derivation σ where
  State := D.State
  derives st o :=
    match o with
    | .holds _ _ s (some steps) =>
      match checkCertificate C (TargetJudge.ofInvariant C) (sc st) st steps s with
      | .ok rels => D.derives st (.entails rels s)
      | .error _ => false
    | o => D.derives st o
  models := D.models

-- spec PRF-1 c0cbea1f1beeed4e
/-- What a local invariant's certificate adds to the state [STATE-2]: the
target, once derived with the steps' relations, and nothing of the steps. -/
def factsAfter (C : CertSetting σ D) (sc : Scope σ) (st : D.State) (steps : List ProofUse)
    (target : Stated) : List Stated :=
  match checkCertificate C (TargetJudge.ofInvariant C) sc st steps target with
  | .ok rels => if D.derives st (.entails rels target) then [target] else []
  | .error _ => []

end Kernel
