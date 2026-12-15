import Whitefoot.Rows
import Whitefoot.OpTable
import Whitefoot.ReadyArrivals
import Whitefoot.RootPlaces

/-!
# Reading the second operand of an infix operation through a reference

The expression statement of the model covers any continuation of the
construct row. The two machine statements specialize it to an assignment
and to strands that use the store directly. This makes the read the one
that gives a state root its value [GRAM-13, TYPE-7, STATE-1].
-/

namespace Kernel

mutual
/-- No consumption by this atom or by the offsets it evaluates. The fuel
counts down as in `withAtom`. Running out of fuel stops before a move. -/
def atomKeepsStore : Nat → Tree → Bool
  | 0, _ => true
  | fuel + 1, a =>
    match a.kids with
    | [.leaf _] => true
    | [.leaf _, _] => false
    | [.node "borrow_expr" [_, p]] => placeKeepsStore fuel p
    | [p] => placeKeepsStore fuel p
    | _ => true

/-- Selecting a place evaluates the offsets along its path. -/
def placeKeepsStore : Nat → Tree → Bool
  | 0, _ => true
  | fuel + 1, p => stepsKeepStore fuel p.kids.tail

/-- A plain reference takes one step. A range reference takes the referent
step and the following subscript together, at the same depth [REF-4]. -/
def stepsKeepStore : Nat → List Tree → Bool
  | 0, _ | _ + 1, [] => true
  | fuel + 1, s :: rest =>
    stepsKeepStore fuel rest &&
      match s.kids with
      | [.leaf _] =>
        match rest with
        | [] => true
        | s' :: more =>
          match s'.kids with
          | .leaf _ :: a :: _ => atomKeepsStore fuel a && stepsKeepStore fuel more
          | _ => true
      | .leaf _ :: a :: _ => atomKeepsStore fuel a
      | _ => true
end

/-- The binding a single referent step reads, resolved in the row's scope. -/
def referentAtom? (scope : List (String × String)) (b : Tree) : Option String :=
  match b.kids with
  | [.node _ [.node "pbase" [.leaf x], s]] =>
    match s.kids with
    | [.leaf _] => List.lookup x.text scope
    | _ => none
  | _ => none

/-- The operation and binding of `set … = a op x^` at the statement's
initial phase, where evaluating `a` keeps the store. -/
def referentOperandSite? (_prm : Params) (src : Source) (info : PosLookup) (pt : SourcePt) :
    Option (String × String) :=
  match src.fn? pt.fn with
  | none => none
  | some f =>
    match info f pt.pos with
    | none => none
    | some pi =>
      if pt.phase = 0 ∧ pi.stmt.prod = "set_stmt" then
        match pi.stmt.kids.find? (·.prod == "expr") with
        | some e =>
          match e.kids with
          | [a, .node "infix_tail" [op, b]] =>
            if atomKeepsStore pi.fuel a then
              (referentAtom? pi.scope b).map fun r => (String.join (op.tokens.map (·.text)), r)
            else none
          | _ => none
        | none => none
      else none

/-- A stop before the operation, distinguishable from any Domain failure. -/
def OtherStuck {P : Type} (res : RowResult P) : Prop :=
  ∃ why, res = .stuck why ∧ ∀ sp, why ≠ domainFailureText sp

/-- After the first atom, the binding and then the place it names are
read through the executing strand's copies. The resulting owned value is
the second operand, whether the operation fails or gives a value to `k`. -/
def InfixReadsReferent : Prop :=
  ∀ {P : Type} (prm : Params) (src : Source) (act : ActId) scope fuel (e a op b : Tree)
    (k : Held → Row P) (R : StrandReach) (s : Store) acc r,
    e.kids = [a, .node "infix_tail" [op, b]] → referentAtom? scope b = some r →
    let res := execRow R (withExpr prm src act scope fuel e k) s acc
    OtherStuck res ∨
      ∃ (va : Owned) (s' : Store) (q : Place) (vb : Owned),
        (atomKeepsStore fuel a = true → s' = s) ∧
        s'.get? ((Place.binding act r).redirectBy R.redirect) = some (.ref q) ∧
        s'.get? (q.redirectBy R.redirect) = some (.owned vb) ∧
        let result := prm.operation (String.join (op.tokens.map (·.text))) [] [va, vb]
        (∃ why, result = .error why ∧ res = .stuck why) ∨
        (∃ v acc', result = .ok v ∧ res = execRow R (k (.owned v)) s' acc')

/-- At the assignment, a Domain stop identifies the selected operation,
its failed Domain and the value of the referent root in the initial store. -/
def StepStuckAtDomain : Prop :=
  ∀ (c : SourceCodeK) (n : NanRule) sp r (env : Env) (m : Machine SourcePt) s f st,
    (∀ vs, c.params.operation sp [] vs = tableOperation n sp [] vs) →
    Ready m s f → m.strand? s = some st → st.redirect = [] →
    referentOperandSite? c.params c.source posInfo f.point = some (sp, r) →
    stepStrand c env m s = .stop (.stuck (domainFailureText sp)) →
    ∃ (va vb : Owned) (o : Op) (ts : List Ty),
      rootHeld m.store f.act (referentName r) = some (.owned vb) ∧
      OpFamily.ofSpelling? sp = some (.op o) ∧ [].mapM numTyNamed? = some ts ∧
      o.apply n ts [va, vb] = none ∧ o.domainAt ts [va, vb] = some false

/-- For unsigned division only zero can give this stop. Signed division
also excludes the least value divided by -1 [OP-17]. -/
def DivisionStuckOnlyAtZero : Prop :=
  ∀ (c : SourceCodeK) (n : NanRule) r (env : Env) (m : Machine SourcePt) s f st,
    (∀ vs, c.params.operation "/" [] vs = tableOperation n "/" [] vs) →
    Ready m s f → m.strand? s = some st → st.redirect = [] →
    referentOperandSite? c.params c.source posInfo f.point = some ("/", r) →
    stepStrand c env m s = .stop (.stuck (domainFailureText "/")) →
    ∃ (t : IntTy) (a b : Int),
      rootHeld m.store f.act (referentName r) = some (.owned (.int t.bits t.signed b)) ∧
      divDomain t a b = false ∧ (t.signed = false → b = 0)

end Kernel
