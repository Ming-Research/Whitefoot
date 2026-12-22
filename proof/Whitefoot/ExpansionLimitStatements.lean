import Whitefoot.ExpansionLimit

/-! # Statements about the limit on generic expansion

The search decides the limit for any graph, so the same theorems serve a
module's verdict and composition. None reads FN-6's judgment. -/

namespace Kernel

open L3.ExpansionLimit

/-- The search accepts exactly within the limit and then holds each vector
that arrives, once. The order of the applications and their repeats do not
change the verdict. -/
def ExpansionWalkExact : Prop :=
  (∀ es g start,
    ((∃ s, search es g start = .ok s) ↔ WithinLimit es g start) ∧
    (∀ s, search es g start = .ok s → (s.found.map Found.key).Nodup ∧
      ∀ d ys, (d, ys) ∈ s.found.map Found.key ↔ Arrives es g start d ys) ∧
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
one declaration writes for each, and builds at most the largest written
argument list for each application tried. -/
def ExpansionWalkBounded : Prop :=
  ∀ es g start (out size : Nat),
    let own := searched es g
    (∀ r, (own.filter fun e => decide (e.src = r)).length ≤ out) →
    (∀ e ∈ own, nodesList e.args ≤ size) →
    ∀ cost, ((∃ s, search es g start = .ok s ∧ s.cost = cost) ∨
        ∃ b, search es g start = .error b ∧ b.cost = cost) →
      cost.keys ≤ 1 + factor * own.length * (targets own).length ∧
      cost.tried ≤ cost.keys * out ∧
      cost.nodes ≤ cost.tried * size

/-- The declarations a declaration does not reach are never read: the
result is the same on every graph with the same reached applications. -/
def ExpansionLocal : Prop :=
  ∀ es es' g start,
    (es.filter fun e => decide (e.src ∈ reached es g)) =
      (es'.filter fun e => decide (e.src ∈ reached es g)) →
    search es' g start = search es g start

end Kernel
