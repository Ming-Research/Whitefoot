module

public import Whitefoot.NamedStep
public import Std.Data.HashMap

/-!
# Certificates (PRF-1)

A certificate is a list of steps written after a local invariant or in a
separation certificate. Each step is judged in the entering state without
the other steps, and each step's relation is then added to the problem of
the certificate's target. A named step whose fact the state holds without a
condition is not derived. `checkCertificate` judges the steps in PRF-1's
order of failures and gives their relations; whether the target is derived
with them is the owing place's, and `rejectCertificate` gives the one
rejection of an obligation that carries a certificate, at a local invariant
(`certificateRejection`) and at a separation certificate (part L12).
`certified` is the derivation that judges such an obligation, built from a
derivation that is asked only obligations without one.
-/

@[expose] public section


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

-- spec DER-1 507ca9ce0085d0d5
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
  | .flt b p => s!"(flt {b} {p})"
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
exactly when they are written identically once so written, an equality and a
disequality being keyed by the lesser text of their expression and of that
with the sides swapped, its negation [PRF-1]. -/
def Rel.writtenKey : Rel → String
  | .truth1 r a => s!"(truth1 {r.tag} {Rel.writtenKey a})"
  | .truth2 r a b => s!"(truth2 {r.tag} {Rel.writtenKey a} {Rel.writtenKey b})"
  | .cmp op a b =>
    let w := Cmp.written op a b
    let key := w.1.norm.key
    let swapped := (Cmp.written op b a).1.norm.key
    s!"(cmp {w.2.cmp.tag} {if w.2 != .le && swapped < key then swapped else key})"
  | .defined q a b => s!"(defined {q.quote} {a.norm.key} {b.norm.key})"
  | .isV t neg v => s!"(is {t.norm.key} {neg} {v.quote})"
  | .paired a b => s!"(paired {a.norm.key} {b.norm.key})"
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

/-- A lookup's name. -/
def Lookup.tag : Lookup → String
  | .lexical => "lexical"
  | .type => "type"

/-- A condition as text: its name and what it names, PRF-2's name, the
lookups that found it and the number of values its instance takes among
them. -/
def PrfCondition.text : PrfCondition → String
  | .formation e => s!"formation: REL-5 condition {e.condition}, {e.form}"
  | .multiplicityUnknown m => s!"multiplicity unknown: {m}"
  | .multiplicityNotUnsigned m => s!"multiplicity not unsigned: {m}"
  | .scaledComparison op => s!"scaled comparison: {op.tag}"
  | .named e =>
    let takes := match e.takes with
      | some n => s!"{n}"
      | none => "none"
    s!"named: {e.name}, found by {e.found.map Lookup.tag}, takes {takes}"
  | .redundant => "redundant"
  | .overCount n => s!"count: {n} steps"
  | .repeated i => s!"repeated: step {i}"
  | .notDerived => "not derived"
  | .noFold w => s!"no fold: {w.key}"

/-- What an obligation's goal states, as text. -/
def Obligation.goalText : Obligation → String
  | .defined _ _ t => s!"(defined {t.key})"
  | .scopedDefined _ _ bs t =>
    let ctx := bs.map fun b => s!"({b.var.quote} {b.lo.norm.key} {b.hi.norm.key})"
    s!"(defined {ctx} {t.key})"
  | .holds _ _ s _ => s.writtenKey
  | .routed _ _ s => s.writtenKey
  | .entails ps g => s!"(entails {ps.map Stated.writtenKey} {g.writtenKey})"

/-- A disposition's name. -/
def Disposition.tag : Disposition → String
  | .refuted => "refuted"
  | .unproved => "unproved"
  | .overCeiling => "over ceiling"
  | .redundant => "redundant"

-- spec PRF-1 38142ad43ba2bef6
-- spec PRF-2 5882e69a8c0a21b8
/-- A rejection's payload as text, for a rule whose payload is text (part
L12's `PermissionRejection`): the step or the certificate, the condition it fails with
what that names, and for a derivation its goal, disposition and residual,
and the repair that deletes the steps. -/
def PrfRejection.describe (r : PrfRejection) : String :=
  let node := match r.node with
    | .step i => s!"step {i}"
    | .certificate => "the certificate"
  let goal := match r.goal with
    | some o => s!"; goal {o.goalText}"
    | none => ""
  let disposition := match r.disposition with
    | some d => s!"; disposition {d.tag}"
    | none => ""
  let residual := match r.residual with
    | some s => s!"; residual {s}"
    | none => ""
  s!"{node}: {r.condition.text}{goal}{disposition}{residual}" ++
    (if r.deletesSteps then "; delete its steps" else "")

/-- Of rejections listed in the order that ranks them within one stage, the
one reported: the first of the earliest stage, since a rejection of an
earlier stage outranks every rejection of a later one, whatever their source
positions [DIAG-4]. -/
def firstOfEarliestStage {α : Type} (stage : α → Modules.Stage) : List α → Option α
  | [] => none
  | a :: rest =>
    match firstOfEarliestStage stage rest with
    | some b => if (stage b).index < (stage a).index then some b else some a
    | none => some a

-- spec PRF-1 911a16600f63205f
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
step compares, for a scaled step its multiplicity and DER-1's writing of its
comparison, and for a named step the fact its name is found as and the
written values. -/
structure FormedStep where
  index : Nat
  derived : Stated
  key : String
  scaled : Option (String × Term × CmpForm) := none
  named : Option (NamedFact × List Term) := none

/-- A step formed, stating a relation. -/
def FormedStep.of (i : Nat) (s : Stated) (scaled : Option (String × Term × CmpForm) := none)
    (named : Option (NamedFact × List Term) := none) : FormedStep :=
  { index := i, derived := s, key := s.writtenKey, scaled, named }

/-- Formation failures of a scaled step in source order. Resolution
precedes the check that the multiplicity has been delivered. -/
def certScaledFails (sc : Scope σ) (i : Nat) (m : String) (op : Cmp) (a b : Term) :
    List PrfRejection :=
  (match multiplicityType sc m with
    | none => [PrfRejection.atStep i (.multiplicityUnknown m) .resolution]
    | some ty =>
      match pendingFailure sc.ctx .localInvariant [] m with
      | some e => [PrfRejection.atStep i (.formation e) e.stage]
      | none => if σ.unsigned ty then [] else [PrfRejection.atStep i (.multiplicityNotUnsigned m)]) ++
  (match relFailure σ sc.ctx .localInvariant [] (.cmp op a b) with
    | some e => [PrfRejection.atStep i (.formation e) e.stage]
    | none =>
      if op == Cmp.ne || !integerSides sc a b then [PrfRejection.atStep i (.scaledComparison op)] else [])

/-- The formation failure of a named step whose name was found and which
writes as many values as its instance takes: the first value written for a
bound variable that is no integer. A bound variable is an integer [REL-3],
and the first value of a fact found by type stands for its binder. -/
def boundValueFailure (sc : Scope σ) (name : String) (args : List Term) : Option Failure :=
  let values := if (lexicalLookup sc name).isSome then args else args.drop 1
  if values.all fun t => (typeOf σ (sc.ctx.rootTy .localInvariant []) t).any σ.isInteger then none
  else some (fail .localInvariant 1 "a value written for a bound variable that is no integer")

-- spec PRF-1 5dd46bff47c13006
-- spec PRF-1 722ce8c0897c8b2b
-- spec PRF-1 911a16600f63205f
-- spec PRF-1 ae736e85554c87af
/-- A step's formation, as a local invariant's relation forms [REL-5], and
its multiplicity. A comparison forms as that comparison. A scaled step's
multiplicity names a live binding or a named const, looked up in the
resolution stage, whose type must be an unsigned integer type; its
comparison forms, and must be one of `<`, `<=`, `==`, `>=` and `>` over
integers, which DER-1 writes as a bound or an equality. Of these failures a
failure of an earlier stage comes first [DIAG-4], and within one stage they
come in source order, as PRF-1 orders formation and multiplicity: the
multiplicity, written first, before its comparison. A named step forms each
written value, and then its name is found and its instance stated by PRF-2's
lookups (`lookupNamed`), whose values for bound variables are integers. A formation failure keeps REL-5's stage. -/
def formStep (C : CertSetting σ D) (sc : Scope σ) (i : Nat) : ProofUse → Except PrfRejection FormedStep
  | .cmp op a b =>
    match relFailure σ sc.ctx .localInvariant [] (.cmp op a b) with
    | some e => .error (.atStep i (.formation e) e.stage)
    | none => .ok (.of i (.rel (.cmp op a b)))
  | .scaled m op a b =>
    match firstOfEarliestStage PrfRejection.stage (certScaledFails sc i m op a b) with
    | some r => .error r
    | none =>
      let w := Cmp.written op a b
      .ok (.of i (.rel (.cmp op a b)) (some (m, w.1, w.2)))
  | .named name args =>
    match args.findSome? (termFailure σ sc.ctx .localInvariant []) with
    | some e => .error (.atStep i (.formation e) e.stage)
    | none =>
      match lookupNamed C sc name args with
      | .error nf => .error { rule := "PRF-2", node := .step i, condition := .named nf, stage := nf.stage }
      | .ok s =>
        match boundValueFailure sc name args with
        | some e => .error (.atStep i (.formation e) e.stage)
        | none => .ok (.of i s.stated (named := some (s.fact, args)))

-- spec PRF-1 ae736e85554c87af
-- spec PRF-1 ff4e81a734c899b8
-- spec PRF-2 05252b2edca34bc6
/-- Each step formed, but for one that is inactive at the current instance
(`Scope.inactive`), which states nothing and fails nothing: it is not formed,
so no later judgment reads it. The failure reported is the first, in source order, of
the earliest stage among the steps' failures, since a rejection of an
earlier stage outranks every rejection of a later one [DIAG-4]: a
multiplicity's lookup, judged in the resolution stage, comes before an
earlier step's failure in the semantic stage. -/
def formSteps (C : CertSetting σ D) (sc : Scope σ) (steps : List ProofUse) :
    Except PrfRejection (List FormedStep) :=
  let results := (steps.zipIdx.filter fun (u, _) => !sc.inactive u).map fun (u, i) => formStep C sc i u
  let failures := results.filterMap fun
    | .error e => some e
    | .ok _ => none
  match firstOfEarliestStage PrfRejection.stage failures with
  | some e => .error e
  | none => .ok (results.filterMap fun
    | .ok s => some s
    | .error _ => none)

-- spec PRF-1 1a0eae339473aedc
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

-- spec PRF-1 911a16600f63205f
/-- The result an application of the exact multiplication row folds a product
of `n` with a value `w` to: one the state holds on every path to the step,
with its domain derived, or one of the loop's body at the iteration `w` names
(`CertSetting.products`), whose operands are one with `n` and `w`, in either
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

-- spec PRF-1 911a16600f63205f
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

-- spec PRF-1 911a16600f63205f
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
-- spec PRF-1 911a16600f63205f
/-- What a comparison step or a scaled step states, with no product folded:
a comparison is itself. A named step's relation is its instance, which
PRF-2's lookups give (`lookupNamed`). -/
def ProofUse.unfolded : ProofUse → Option Stated
  | .cmp op a b => some (.rel (.cmp op a b))
  | .named .. => none
  | .scaled m op a b => (scaledRel m op a b).map Stated.rel

/-- The definedness of the reads a named step's written values depend on
[REL-4], in written order. -/
def FormedStep.valueReads (s : FormedStep) : List Obligation :=
  match s.named with
  | none => []
  | some (_, vals) =>
    ((vals.flatMap Term.reads).filter Term.hasStep).map (Obligation.defined .localInvariant 0)

-- spec PRF-1 722ce8c0897c8b2b
-- spec PRF-2 7a225d41d4a70cf3
/-- The instance a named step's fact has where the entering state holds that
fact without a condition. -/
def FormedStep.heldInstance (C : CertSetting σ D) (st : D.State) (s : FormedStep) : Option Stated :=
  match s.named with
  | none => none
  | some (fact, vals) => C.held st fact vals

/-- A step's rejection for an obligation the state does not derive. -/
def PrfRejection.notDerivedAt (C : CertSetting σ D) (st : D.State) (i : Nat) (o : Obligation) :
    PrfRejection :=
  { rule := "PRF-1", node := .step i, condition := .notDerived, goal := some o,
    disposition := some (C.outcome st o).1, residual := some (C.outcome st o).2 }

-- spec PRF-1 70a4956c8c68dbc7
-- spec PRF-1 911a16600f63205f
/-- Each step judged in the entering state on its own, in source order. A named
step owes the definedness of its written values' reads, and where the state
holds its fact without a condition its relation is the instance the state
holds (`FormedStep.heldInstance`), which is not derived. Every other step is
derived as an obligation with no certificate, and its products are folded: a
scaled step is derived as its comparison, and its relation is then `n * e`
with each product folded, against `0`. The result is each step's relation. -/
def deriveSteps (C : CertSetting σ D) (st : D.State) (formed : List FormedStep) :
    Except PrfRejection (List Stated) :=
  formed.mapM fun s =>
    match s.valueReads.find? (fun o => !D.derives st o) with
    | some o => .error (.notDerivedAt C st s.index o)
    | none =>
      match s.heldInstance C st with
      | some held => .ok held
      | none =>
        let o := Obligation.holds .localInvariant 0 s.derived none
        if !D.derives st o then .error (.notDerivedAt C st s.index o)
        else
          match s.scaled with
          | none => .ok s.derived
          | some (m, e, k) =>
            match scaleTerm C st m e with
            | .ok e' => .ok (.rel (.cmp k.cmp e' (.lit 64 true 0)))
            | .error w => .error (.atStep s.index (.noFold w))

/-- The most steps a certificate holds. -/
def maxSteps : Nat := 4096

/-- What judges a certificate's steps in its entering state: each step's
formation and multiplicity, a named step's lookups among them, in source
order, and each step's derivation and its products' fold. A local
invariant's is `StepJudge.at` its place, setting and state; a separation
certificate's is the same at its loop's place and at the loop's state after
its endpoints are evaluated [PAR-2], which part L12's judges give each
certified loop. `written` says whether the certificate is judged as its body
is written, and not at a concrete instance of a generic body. -/
structure StepJudge where
  form : List ProofUse → Except PrfRejection (List FormedStep)
  derive : List FormedStep → Except PrfRejection (List Stated)
  written : Bool := true

/-- The judgment of steps at a place, a setting and a state. -/
def StepJudge.at (C : CertSetting σ D) (sc : Scope σ) (st : D.State) : StepJudge where
  form := formSteps C sc
  derive := deriveSteps C st
  written := sc.concrete.isNone

-- spec PRF-1 1a0eae339473aedc
-- spec FN-2 07534810e7f6d4a9
/-- The repeated step a certificate rejects for, which is judged of the
written body and not again at a concrete instance. -/
def StepJudge.repeated (S : StepJudge) (formed : List FormedStep) : Option (Nat × Nat) :=
  if S.written then repeatedStep formed else none

-- spec PRF-1 70a4956c8c68dbc7
-- spec PRF-1 1a0eae339473aedc
-- spec PRF-1 941dff16565563be
-- spec PRF-1 465c4b7ef7a18625
-- spec FN-2 07534810e7f6d4a9
/-- The judgment of a certificate's steps, in PRF-1's order: each step's
formation and multiplicity, in source order, a named step's lookups among
them; the certificate's redundancy, when it has steps and its basis decides
its target (`basisDecides`), with the disposition redundant and a repair that
deletes the steps; its count of steps, then a repeated step; then each step's
derivation and its products' fold, in source order. Redundancy and a repeated
step are judged of the written body alone, since both are properties of what
is written. It gives each step's relation, which the target's problem then
holds. -/
def judgeProofSteps (S : StepJudge) (basisDecides : Bool) (steps : List ProofUse) :
    Except PrfRejection (List Stated) :=
  match S.form steps with
  | .error e => .error e
  | .ok formed =>
    if S.written && (!steps.isEmpty && basisDecides) then
      .error { rule := "PRF-1", node := .certificate, condition := .redundant,
               disposition := some .redundant, deletesSteps := true }
    else if steps.length > maxSteps then
      .error (.atStep maxSteps (.overCount steps.length))
    else
      match S.repeated formed with
      | some (i, j) => .error (.atStep j (.repeated i))
      | none => S.derive formed

/-- The judgment of a local invariant's certificate in the entering state:
`judgeProofSteps` at its place, its setting and that state, the setting's basis
judging its target, the invariant's relation. -/
def checkCertificate (C : CertSetting σ D) (sc : Scope σ) (st : D.State) (steps : List ProofUse)
    (target : Stated) : Except PrfRejection (List Stated) :=
  judgeProofSteps (StepJudge.at C sc st) (C.basis st target) steps

-- spec PRF-1 465c4b7ef7a18625
/-- The one rejection of an obligation that carries a certificate: the first
failure of its steps, PRF-1's or PRF-2's, and only when the steps hold, the
rejection of the place that owes the target, given the steps' relations,
when the target is not derived with them [REL-6, PAR-3]. Part L12's
separation certificate reaches it with its own steps' judgment, basis and
PAR-3's rejection. -/
def rejectCertificate {R : Type} (S : StepJudge) (basisDecides : Bool)
    (placeReject : List Stated → Option R) (steps : List ProofUse) : Option (PrfRejection ⊕ R) :=
  match judgeProofSteps S basisDecides steps with
  | .error e => some (.inl e)
  | .ok rels => (placeReject rels).map Sum.inr

-- spec PRF-1 465c4b7ef7a18625
/-- The rejection of a local invariant's certificate in a state:
`rejectCertificate` at its place, with the place's rejection when the target
is not derived as the goal of an obligation whose premises are the steps'
relations. -/
def certificateRejection {R : Type} (C : CertSetting σ D) (sc : Scope σ) (st : D.State)
    (steps : List ProofUse) (target : Stated) (place : R) : Option (PrfRejection ⊕ R) :=
  rejectCertificate (StepJudge.at C sc st) (C.basis st target)
    (fun rels => if D.derives st (.entails rels target) then none else some place) steps

/-- The rejection of one obligation a site owes: an obligation with a
certificate through `certificateRejection`, with REL-6's rejection for its
target, and any other through the derivation, REL-6's rejection when it is
not derived. -/
def obligationRejection (C : CertSetting σ D) (sc : Scope σ) (st : D.State) (site : String)
    (o : Obligation) : Option (PrfRejection ⊕ Rejection6) :=
  match o with
  | .holds _ _ s (some steps) =>
    certificateRejection C sc st steps s ({ site, obligation := o } : Rejection6)
  | _ => if D.derives st o then none else some (.inr { site, obligation := o })

/-- The stage that judges a rejection of a site. -/
def siteRejectionStage : PrfRejection ⊕ Rejection6 → Modules.Stage
  | .inl r => r.stage
  | .inr r => r.stage

/-- The rejection of a site that owes these obligations: of their
rejections, in the order the obligations are owed, the first of the
earliest stage [DIAG-4], so a certificate's failure judged in the resolution
stage comes before a read's definedness the site owes first. -/
def obligationsRejection (C : CertSetting σ D) (sc : Scope σ) (st : D.State) (site : String)
    (os : List Obligation) : Option (PrfRejection ⊕ Rejection6) :=
  firstOfEarliestStage siteRejectionStage (os.filterMap (obligationRejection C sc st site))

-- spec PRF-1 653094dd6b4bb89c
/-- The rejection a local invariant gives, judged in the state before it: the
definedness of its reads, then its relation with its certificate. -/
def invariantRejection (C : CertSetting σ D) (sc : Scope σ) (st : D.State) (site : String)
    (inv : LocalInvariant) : Option (PrfRejection ⊕ Rejection6) :=
  obligationsRejection C sc st site (owedAtInvariant inv)

-- spec PRF-1 653094dd6b4bb89c
/-- The derivation that judges an obligation with a certificate: in the
entering state, the state before the local invariant, the steps are checked
and the target is derived with their relations, both by `D`, which is asked
only obligations without a certificate. Every other obligation is `D`'s. -/
def certified (C : CertSetting σ D) (sc : D.State → Scope σ) : Derivation σ where
  State := D.State
  derives st o :=
    match o with
    | .holds _ _ s (some steps) =>
      match checkCertificate C (sc st) st steps s with
      | .ok rels => D.derives st (.entails rels s)
      | .error _ => false
    | o => D.derives st o
  models := D.models

-- spec PRF-1 c0cbea1f1beeed4e
/-- What a local invariant's certificate adds to the state [STATE-2]: the
target, once derived with the steps' relations, and nothing of the steps. -/
def factsAfter (C : CertSetting σ D) (sc : Scope σ) (st : D.State) (steps : List ProofUse)
    (target : Stated) : List Stated :=
  match checkCertificate C sc st steps target with
  | .ok rels => if D.derives st (.entails rels target) then [target] else []
  | .error _ => []

end Kernel
