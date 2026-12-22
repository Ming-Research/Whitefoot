import Whitefoot.ExpansionLimit
import Whitefoot.TypeProof.Dependencies

/-! # Statements about the limit on generic expansion

The search decides the limit for any graph, so the same theorems serve a
module's verdict and composition. The last two apply it to the terms a
program generates. None reads FN-6's judgment. -/

namespace Kernel

namespace L3.ExpansionLimit

open Modules (Params Program DeclRef)
open WrittenGraph (Template edgesOf distinct)

/-! ## What the instances of a program are counted by -/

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

/-- A generated application of a source declaration to its arguments. -/
def SourceInstance (pr : Params) (l3 : L3Params) (p : Program) (x : DeclRef × List Argument) : Prop :=
  ∃ m n, x.1 = .decl m n ∧
    (Generated pr l3 p (.function (.decl m n) x.2) ∨ Generated pr l3 p (.nominal (.program m n) x.2))

/-- `cs` holds the source applications in the types of the constants the
program reads. `WrittenUsesFinite` makes them finitely many. -/
def ConstantApplications (pr : Params) (l3 : L3Params) (p : Program)
    (cs : List (DeclRef × List Argument)) : Prop :=
  ∀ r sc a m n xs, ScopeOf pr l3 p r sc → ConstantItem sc a →
    (Subterm a (.function (.decl m n) xs) ∨ Subterm a (.nominal (.program m n) xs)) →
    (.decl m n, xs) ∈ cs

/-- `ds` holds the prelude applications in those types. -/
def ConstantPreludes (pr : Params) (l3 : L3Params) (p : Program) (ds : List Argument) : Prop :=
  ∀ r sc a t, ScopeOf pr l3 p r sc → ConstantItem sc a → Subterm a t → isPrelude t = true → t ∈ ds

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

open L3 L3.WrittenGraph in
/-- Within the limit, every source instance of a program starts at a
declaration's own parameters or at a closed application and is carried from
there by open ones. The starts number at most the records and the closed
applications, and each leads to at most `factor` vectors for each open
application at each target. So a list of the bound's length holds every
source instance, each one an entry reaches included, with the calls made
through function parameters. -/
def ExpansionCoversInstances : Prop :=
  ∀ pr l3 p cs, L3.Formed pr l3 p → compositionRefusal pr l3 p = none →
    ConstantApplications pr l3 p cs → argumentsFit (templates pr l3 p p.unitModules) cs = true →
    let ts := templates pr l3 p p.unitModules
    let es := applications ts
    (∀ x, SourceInstance pr l3 p x → ∃ o ∈ starts ts cs, ∃ q, Trace es o.1 o.2 q x.1 x.2) ∧
    ∃ found : List (Modules.DeclRef × List Argument),
      found.length ≤ (ts.length + (distinct (closedApplications ts ++ cs)).length) *
        (1 + factor * (distinct es).length * (targets es).length) ∧
      (∀ x, SourceInstance pr l3 p x → x ∈ found) ∧
      ∀ u, Modules.boundUnit p = .ok u → ∀ r, L3.Entry pr l3 p r → ∀ i, L3.Reachable pr l3 p r i →
        ∀ m n, i.fn = .decl m n → (i.fn, i.args) ∈ found

open L3 L3.WrittenGraph in
/-- A prelude declaration writes no application, so each prelude instance is
one that a source declaration writes, at an instance of that declaration, or
one in a constant's type. This needs no limit of its own. -/
def ExpansionBoundsPrelude : Prop :=
  ∀ pr l3 p ds, L3.Formed pr l3 p → ConstantPreludes pr l3 p ds →
    ∀ sources : List (Modules.DeclRef × List Argument),
      (∀ x, SourceInstance pr l3 p x → x ∈ sources) →
      ∃ found : List Argument,
        found.length ≤ sources.length *
          (preludeApplications (templates pr l3 p p.unitModules)).length + ds.length ∧
        (∀ a, Generated pr l3 p a → isPrelude a = true → a ∈ found) ∧
        ∀ u, Modules.boundUnit p = .ok u → ∀ r, L3.Entry pr l3 p r → ∀ i, L3.Reachable pr l3 p r i →
          ∀ n, i.fn = .prel n → .function i.fn i.args ∈ found

end Kernel
