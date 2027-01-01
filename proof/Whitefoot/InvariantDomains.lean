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

/-- A view of the constants actually used by a question. Integer constants
already translate as literals. For aggregates use private bindings so a
user binder cannot capture one of their values. -/
structure View (σ : StateSetting) where
  state : State σ
  replacements : List (String × Term) := []

def View.bind (v : View σ) (value : String → Option Owned) (x : String) : View σ :=
  match σ.constant x, value x with
  | some (ty, none), some w =>
    let name := v.state.unused "constant value" (v.state.names.map Prod.fst)
    let st := v.state.addValue name (.lit w) ty
    let root := st.unused "constant binding" (st.names.map Prod.fst)
    let ver := st.unused "constant version" [root]
    ⟨st.declare root root name ver, (x, .name root) :: v.replacements⟩
  | _, _ => v

def View.derived (v : View σ) (ps : List Stated) (g : Stated) : Bool :=
  ObligationProblem.derivesStated v.state [] (ps.map (·.substMany v.replacements))
    (g.substMany v.replacements)

def view (σ : StateSetting) (value : String → Option Owned) (ty : σ.Ty)
    (prior : List TypeInvariant) (i : TypeInvariant) : View σ :=
  let names := (i.stated :: premises prior i.binder).flatMap Stated.names
  (names.eraseDups.filter (· != i.binder)).foldl (fun (v : View σ) x => v.bind value x)
    { state := context σ ty i.binder }

def missing (σ : StateSetting) (value : String → Option Owned) (ty : σ.Ty)
    (prior : List TypeInvariant) (i : TypeInvariant) : List ScopedRead :=
  let v := view σ value ty prior i
  i.stated.owedSelections.filter fun r => !v.derived (premises prior i.binder) (question v.state r)

/-- Keep the written ordinal and the failing read, including its scope. -/
def failures (σ : StateSetting) (value : String → Option Owned) (ty : σ.Ty)
    (items : List TypeInvariant) : List (Nat × ScopedRead) :=
  items.zipIdx.flatMap fun (i, k) =>
    (missing σ value ty (items.take k) i).map (k, ·)

theorem missing_eq_nil (value : String → Option Owned) (ty : σ.Ty)
    (prior : List TypeInvariant) (i : TypeInvariant) :
    missing σ value ty prior i = [] ↔
      ∀ r ∈ i.stated.owedSelections, (view σ value ty prior i).derived
        (premises prior i.binder) (question (view σ value ty prior i).state r) = true := by
  simp [missing, List.filter_eq_nil_iff]

end Kernel.InvariantDomains
