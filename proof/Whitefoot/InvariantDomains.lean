module

public import Whitefoot.Carried
public import Whitefoot.ObligationProblem.Derives

/-! REL-4 at a type declaration. The binder stands for an arbitrary value
of the instance. Giving it the usual entry invariants would let a later
clause justify an earlier subscript, or a clause justify itself. -/

@[expose] public section

namespace Kernel.InvariantDomains

variable {σ : StateSetting}

/-- A fresh binding without any carried assumptions. -/
def context (σ : StateSetting) (ty : σ.Ty) (x : String) : State σ :=
  let st : State σ := {}
  let v := entryVerName x
  { (st.addNode v (.ver .base) ty).setRoot x v with names := [(x, x)] }

/-- Earlier declarations may use other binder names. Substitute before
introducing the current clause's scoped endpoint obligations. -/
def premises (prior : List TypeInvariant) (x : String) : List Stated :=
  prior.map fun i => i.stated.substMany [(i.binder, .name x)]

/-- This question requires actual evaluation even for an endpoint under
earlier binders. No guard of the clause is a premise. -/
def question (st : State σ) (r : ScopedRead) : Stated :=
  match r.binders with
  | [] => .rel (.paired r.term r.term)
  | bs => ObligationProblem.definedQuestion st bs r.term

def missing (σ : StateSetting) (ty : σ.Ty) (prior : List TypeInvariant)
    (i : TypeInvariant) : List ScopedRead :=
  let st := context σ ty i.binder
  let ps := premises prior i.binder
  i.stated.owedSelections.filter fun r => !ObligationProblem.derivesStated st [] ps (question st r)

/-- Keep the written ordinal and the failing read, including its scope. -/
def failures (σ : StateSetting) (ty : σ.Ty) (items : List TypeInvariant) : List (Nat × ScopedRead) :=
  items.zipIdx.flatMap fun (i, k) =>
    (missing σ ty (items.take k) i).map (k, ·)

theorem missing_eq_nil (ty : σ.Ty) (prior : List TypeInvariant) (i : TypeInvariant) :
    missing σ ty prior i = [] ↔
      ∀ r ∈ i.stated.owedSelections, ObligationProblem.derivesStated (context σ ty i.binder)
        [] (premises prior i.binder) (question (context σ ty i.binder) r) = true := by
  simp [missing, List.filter_eq_nil_iff]

end Kernel.InvariantDomains
