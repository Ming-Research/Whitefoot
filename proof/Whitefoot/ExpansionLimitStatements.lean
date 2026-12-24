import Whitefoot.ExpansionLimit
import Whitefoot.TypeProof.Dependencies

/-! # Statements about the limit on generic expansion

The search decides the limit for any graph. The later statements are about
one module: what its input generates, what its verdict reads, and how a
reader of its interface repeats the verdict. The last two join the limit to
a unit's module checks. No statement bounds a whole program. -/

namespace Kernel

namespace L3.ExpansionLimit

open Modules (Params Program ModId DeclRef)
open WrittenGraph (Template edgesOf distinct)

/-! ## What the instances of a module's input are counted by -/

/-- The closed applications of source declarations that the records write. -/
def closedApplications (ts : List Template) : List (DeclRef × List Argument) :=
  ts.flatMap fun (_, sc) => (edgesOf sc).filterMap fun e =>
    match e.dst with
    | .decl .. => if closedArgs e.args then some (e.dst, e.args) else none
    | .prel _ => none

/-- Where an instance can start: a declaration at its own parameters, or a
closed application, those in the types of constants (`cs`) included. -/
def starts (ts : List Template) (cs : List (DeclRef × List Argument)) : List (DeclRef × List Argument) :=
  ts.map (fun t => (t.1, parameters t.2)) ++
    (distinct (closedApplications ts ++ cs)).filterMap fun c =>
      (substituteList [] c.2).map fun xs => (c.1, xs)

mutual
/-- Every const parameter in the argument is one of the writer's `n`. -/
def constsWithin (n : Nat) : Argument → Bool
  | .constant c => constInScope n c
  | .nominal _ xs | .function _ xs => constsWithinList n xs
  | _ => true

def constsWithinList (n : Nat) : List Argument → Bool
  | [] => true
  | a :: xs => constsWithin n a && constsWithinList n xs
end

/-- The arguments have the kinds of the header of each record of `d`. -/
def fitsHeaders (ts : List Template) (d : DeclRef) (xs : List Argument) : Bool :=
  ts.all fun u => decide (u.1 = d → xs.map Argument.kind = header u.2)

/-- What the argument checks give each written application: the kinds of its
target's header [FN-2, FN-3], and no const parameter but its writer's. The
records of one name agree on their header [MOD-7]. It says nothing about how
many vectors arrive anywhere. -/
def argumentsFit (ts : List Template) (cs : List (DeclRef × List Argument)) : Bool :=
  ts.all (fun t => fitsHeaders ts t.1 (parameters t.2) &&
    (edgesOf t.2).all fun e =>
      constsWithinList ((header t.2).count .const) e.args && fitsHeaders ts e.dst e.args) &&
  cs.all fun c => fitsHeaders ts c.1 c.2

/-- A function or type the toolchain declares, applied to its arguments. -/
def isPrelude : Argument → Bool
  | .function (.prel _) _ | .nominal (.prelude _) _ | .nominal (.host _) _ => true
  | _ => false

/-- The different prelude applications each declaration writes. -/
def preludeApplications (ts : List Template) : List (DeclRef × Argument) :=
  distinct (ts.flatMap fun (r, sc) =>
    ((ArgumentTable.order ((Discovery.uses FullArguments.read sc).map Prod.snd)).filter isPrelude).map
      fun a => (r, a))

/-- The terms that the declarations of `ts` generate: the rules of
`Generated`, for these records alone. Each term is read in its record's own
scope. A function's constants and signature are read in each record of its
name, where `Generated` chooses the definition or the interface record. -/
inductive GeneratedFrom (ts : List Template) : Argument → Prop where
  | seed (r sc) : (r, sc) ∈ ts → sc.d.kind = .func → GeneratedFrom ts (.function r (parameters sc))
  | nominal (m n sc) : (.decl m n, sc) ∈ ts → (sc.d.kind = .struct ∨ sc.d.kind = .enum) →
      GeneratedFrom ts (.nominal (.program m n) (parameters sc))
  | use (r sc xs s a b) : (r, sc) ∈ ts → GeneratedFrom ts (.function r xs) →
      Use sc s a → substitute xs a = some b → GeneratedFrom ts b
  | constant (r sc xs a b) : (r, sc) ∈ ts → GeneratedFrom ts (.function r xs) →
      ConstantItem sc a → substitute [] a = some b → GeneratedFrom ts b
  | signature (r sc xs a b) : (r, sc) ∈ ts → GeneratedFrom ts (.function r xs) →
      SignatureItem sc a → substitute xs a = some b → GeneratedFrom ts b
  | field (m n sc xs s a b) : (.decl m n, sc) ∈ ts → GeneratedFrom ts (.nominal (.program m n) xs) →
      Use sc s a → substitute xs a = some b → GeneratedFrom ts b
  | part (a b) : GeneratedFrom ts a → Subterm a b → GeneratedFrom ts b

/-- A generated application of a source declaration to its arguments. -/
def SourceInstance (ts : List Template) (x : DeclRef × List Argument) : Prop :=
  ∃ m n, x.1 = .decl m n ∧
    (GeneratedFrom ts (.function (.decl m n) x.2) ∨ GeneratedFrom ts (.nominal (.program m n) x.2))

/-- `cs` holds the source applications in the types of the constants the
records read. `WrittenUsesFinite` makes them finitely many. -/
def ConstantApplications (ts : List Template) (cs : List (DeclRef × List Argument)) : Prop :=
  ∀ t ∈ ts, ∀ a m n xs, ConstantItem t.2 a →
    (Subterm a (.function (.decl m n) xs) ∨ Subterm a (.nominal (.program m n) xs)) →
    (.decl m n, xs) ∈ cs

/-- `ds` holds the prelude applications in those types. -/
def ConstantPreludes (ts : List Template) (ds : List Argument) : Prop :=
  ∀ t ∈ ts, ∀ a b, ConstantItem t.2 a → Subterm a b → isPrelude b = true → b ∈ ds

end L3.ExpansionLimit

open L3.ExpansionLimit

/-- The search accepts exactly within the limit and then holds each vector
that arrives, once. The order of the applications and their repeats do not
change the verdict. -/
def ExpansionWalkExact : Prop :=
  (∀ es g start,
    ((∃ s, search es g start = .ok s) ↔ WithinLimit es g start) ∧
    (∀ s, search es g start = .ok s → (s.found.map L3.ExpansionLimit.Found.key).Nodup ∧
      ∀ d ys, (d, ys) ∈ s.found.map L3.ExpansionLimit.Found.key ↔ Arrives es g start d ys) ∧
    ∀ es', (∀ e, e ∈ es' ↔ e ∈ es) →
      ((∃ s, search es' g start = .ok s) ↔ ∃ s, search es g start = .ok s)) ∧
  ∀ ts judged, refusal ts judged = none ↔ Within ts judged

/-- A refusal gives one more vector than its target's allowance, each with
open applications that carry it there from a judged declaration's own
parameters and with a site that writes each application. -/
def ExpansionRefusalWitness : Prop :=
  ∀ ts judged r, refusal ts judged = some r →
    ∃ t ∈ judged, r.origin = t.1 ∧
      (∃ ws : List Application, ws.Nodup ∧
        (∀ e, e ∈ ws ↔ Leads (applications ts) t.1 r.target e) ∧
        r.allowance = factor * ws.length) ∧
      r.routes.length = r.allowance + 1 ∧ (r.routes.map Prod.fst).Nodup ∧
      ∀ route ∈ r.routes, route.2 ≠ [] ∧
        Trace (applications ts) t.1 (parameters t.2) (route.2.map Prod.fst).reverse r.target route.1 ∧
        ∀ e ∈ route.2, e ∈ openEdges ts

/-- On acceptance and on refusal, the search expands at most one vector more
than the allowances admit, tries at most the largest number of applications
one declaration writes for each, and visits at most the largest written
argument list for each application tried. Numbering the results compares at
most the square of the nodes visited in table rows, the starting vector's
included, and finding repeats at most the square of the applications tried in
vectors. -/
def ExpansionWalkBounded : Prop :=
  ∀ es g start (out size : Nat),
    let own := searched es g
    (∀ r, (own.filter fun e => decide (e.src = r)).length ≤ out) →
    (∀ e ∈ own, nodesList e.args ≤ size) →
    ∀ cost, ((∃ s, search es g start = .ok s ∧ s.cost = cost) ∨
        ∃ b, search es g start = .error b ∧ b.cost = cost) →
      cost.keys ≤ 1 + factor * own.length * (targets own).length ∧
      cost.tried ≤ cost.keys * out ∧
      cost.nodes ≤ cost.tried * size ∧
      cost.rows ≤ (nodesList start + cost.nodes) * (nodesList start + cost.nodes) ∧
      cost.vectors ≤ cost.tried * cost.tried

/-- The declarations a declaration does not reach are never read: the
result is the same on every graph with the same reached applications. -/
def ExpansionLocal : Prop :=
  ∀ es es' g start,
    (es.filter fun e => holds (reached es g) e.src) =
      (es'.filter fun e => holds (reached es g) e.src) →
    search es' g start = search es g start

/-- Equal comparison views give equal verdicts [MOD-8]. The view holds the
module's own records and the interface records it may read, so no change to
another module's body changes either result. -/
def ExpansionReadsInterfaces : Prop :=
  ∀ pr l3 p q m, Modules.ScopeView.of Modules.closureScope p m =
      Modules.ScopeView.of Modules.closureScope q m →
    moduleRefusal pr l3 p m = moduleRefusal pr l3 q m ∧ readsRefusal pr l3 p m = readsRefusal pr l3 q m

/-- The check of the interfaces a module reads refuses exactly when the
interface part of one of those modules' verdicts does. So it never refuses a
module whose own verdict accepts, although the reader sees no body. -/
def ExpansionInterfacesAgree : Prop :=
  ∀ pr l3 p m, L3.SourceFormat p → m ∈ p.unitModules →
    (readsRefusal pr l3 p m = none ↔
      ∀ n ∈ (L3.ModuleInput.read p m).interfaces, interfaceRefusal pr l3 p n = none)

open L3 L3.WrittenGraph in
/-- Within the limit, every source instance that a module's input generates
starts at a kept declaration's own parameters or at a closed application and
is carried from there by open ones. The starts number at most the records
and the closed applications, and each leads to at most `factor` vectors for
each open application at each target. So a list of the bound's length holds
every such instance. The kinds of FN-2 and FN-3 that `argumentsFit` asks
of the applications are what `ArgumentKindsAndScope` states of a checked
program.

Every count is of `m`'s input. A program whose levels lie in the bodies of
different modules has no such bound: each module is within the limit, and
the instances of the whole program can double at each level. -/
def ExpansionCoversInstances : Prop :=
  ∀ pr l3 p m cs, moduleRefusal pr l3 p m = none → readsRefusal pr l3 p m = none →
    let ts := moduleTemplates pr l3 p m
    let es := applications ts
    ConstantApplications ts cs → argumentsFit ts cs = true →
    (∀ x, SourceInstance ts x → ∃ o ∈ starts ts cs, ∃ q, Trace es o.1 o.2 q x.1 x.2) ∧
    ∃ found : List (Modules.DeclRef × List Argument),
      found.length ≤ (ts.length + (distinct (closedApplications ts ++ cs)).length) *
        (1 + factor * (distinct es).length * (targets es).length) ∧
      ∀ x, SourceInstance ts x → x ∈ found

open L3 in
/-- A prelude declaration writes no application, so each prelude instance
that a module's input generates is one that a kept declaration writes, at an
instance of that declaration, or one in a constant's type. This needs no
limit of its own, and bounds no whole program either. -/
def ExpansionBoundsPrelude : Prop :=
  ∀ pr l3 p m ds, let ts := moduleTemplates pr l3 p m
    ConstantPreludes ts ds →
    ∀ sources : List (Modules.DeclRef × List Argument),
      (∀ x, SourceInstance ts x → x ∈ sources) →
      ∃ found : List Argument,
        found.length ≤ sources.length * (preludeApplications ts).length + ds.length ∧
        ∀ a, GeneratedFrom ts a → isPrelude a = true → a ∈ found

/-- A unit whose module checks pass has every module within the limit, and
so are the interfaces that each module reads: the two premises that
`ExpansionCoversInstances` takes of the limit. -/
def ExpansionLimitPasses : Prop :=
  ∀ pr l3 sel p u, L3.ModulesPass pr l3 sel p u → ∀ m ∈ p.unitModules,
    moduleRefusal pr l3 p m = none ∧ readsRefusal pr l3 p m = none

open L3 L3.WrittenGraph in
/-- The instances that the input of a module in a passing unit generates:
the source ones within the bound of `ExpansionCoversInstances`, and the
prelude ones within that of `ExpansionBoundsPrelude`. `argumentsFit` is a
premise here, since no theorem yet derives it from the module checks.
`ArgumentKindsAndScope`, which is proved, gives the kinds and the const
parameters of one scope; `argumentsFit` also asks that the records of one
name agree on their header [MOD-7].

Each number is one module's. An entry's closure, which `InstancesFinite`
and `AcceptedClosureEnds` are about, also follows the bodies of the modules
it selects, and nothing here bounds its size. -/
def PassingModulesBounded : Prop :=
  ∀ pr l3 sel p u m cs ds, L3.ModulesPass pr l3 sel p u → m ∈ p.unitModules →
    let ts := moduleTemplates pr l3 p m
    let es := applications ts
    ConstantApplications ts cs → ConstantPreludes ts ds → argumentsFit ts cs = true →
    ∃ sources : List (Modules.DeclRef × List Argument),
      sources.length ≤ (ts.length + (distinct (closedApplications ts ++ cs)).length) *
        (1 + factor * (distinct es).length * (targets es).length) ∧
      (∀ x, SourceInstance ts x → x ∈ sources) ∧
      ∃ preludes : List Argument,
        preludes.length ≤ sources.length * (preludeApplications ts).length + ds.length ∧
        ∀ a, GeneratedFrom ts a → isPrelude a = true → a ∈ preludes

end Kernel
