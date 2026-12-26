import Whitefoot.Rows
import Whitefoot.OpTable
import Whitefoot.ReadyArrivals
import Whitefoot.RootPlaces

/-!
# Reading the second operand of an infix operation through a reference

The expression statement of the model covers any continuation of the
construct row. The two machine statements specialize it to an assignment
and to strands that use the store directly. This makes the read the one
that gives a state root its value [GRAM-13, TYPE-7, STATE-1]; a
Domain failure reads that root (`OpProof/DomainFailure.lean`), with the
division examples in `FirstCaseProof/DivisorRead.lean`.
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
    | [.node "borrow_expr" [_, p]] =>
      match runBorrow? p with
      | some run => runKeepsStore fuel run
      | none =>
        placeKeepsStore fuel p &&
          match namedLast? p with
          | some (b, _) =>
            match referentHolder? b with
            | some holder => placeKeepsStore fuel holder
            | none => true
          | none => true
    | [p] =>
      placeKeepsStore fuel p &&
        match namedLast? p with
        | some (b, _) =>
          placeKeepsStore fuel b &&
            ((match runBorrow? b with
              | some run => runKeepsStore fuel run
              | none => true) &&
              match referentHolder? b with
              | some holder => placeKeepsStore fuel holder
              | none => true)
        | none => true
    | _ => true

/-- Forming a run evaluates its base, then its endpoints. -/
def runKeepsStore : Nat → RunBorrow → Bool
  | 0, _ => true
  | fuel + 1, run =>
    placeKeepsStore fuel (run.holder.getD run.base) && (atomKeepsStore fuel run.lo && atomKeepsStore fuel run.hi)

/-- Selecting a place evaluates the offsets along its path. -/
def placeKeepsStore : Nat → Tree → Bool
  | 0, _ => true
  | fuel + 1, p => stepsKeepStore fuel p.kids.tail

/-- A step of a name evaluates nothing, a subscript its offset and a range
step its endpoints. A range reference's referent step goes on with the step
that follows it [REF-4]. -/
def stepsKeepStore : Nat → List Tree → Bool
  | 0, _ | _ + 1, [] => true
  | fuel + 1, s :: rest =>
    stepsKeepStore fuel rest &&
      match s.kids with
      | [.leaf _] =>
        match rest with
        | [] => true
        | s' :: more =>
          if hasNode s'.kids "range_tail" then rangeKeepsStore fuel s' more
          else elementKeepsStore fuel (s' :: more)
      | .leaf _ :: a :: more =>
        if hasNode more "range_tail" then rangeKeepsStore fuel s rest else atomKeepsStore fuel a
      | _ => true

/-- A range step evaluates its endpoints, then the steps below its run. -/
def rangeKeepsStore : Nat → Tree → List Tree → Bool
  | 0, _, _ => true
  | fuel + 1, s, rest =>
    match rangeEnds? s with
    | some (a, b) => atomKeepsStore fuel a && (atomKeepsStore fuel b && elementKeepsStore fuel rest)
    | none => true

/-- A run's subscript evaluates its offset, then the steps below the
element. -/
def elementKeepsStore : Nat → List Tree → Bool
  | 0, _ | _ + 1, [] => true
  | fuel + 1, s :: rest =>
    match s.kids with
    | .leaf _ :: a :: _ => atomKeepsStore fuel a && stepsKeepStore fuel rest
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
def referentOperandSite? (_prm : RowParams) (src : Source) (info : PosLookup) (pt : SourcePt) :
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

/-- End the row at the atom's value, so the control records what the
atom would supply to its continuation, including a value just moved. -/
def finishAtom (v : Held) : Row Held := .finish (.goto v)

/-- Run the first atom alone at an infix site. Follow the same source
lookups as the assignment and retain the resulting store and trace. -/
def firstOperandAt (c : SourceCodeK) (f : Frame SourcePt) (R : StrandReach) (s : Store) :
    Option (RowResult Held) := do
  let fn ← c.source.fn? f.point.fn
  let pi ← posInfo fn f.point.pos
  let e ← pi.stmt.kids.find? (·.prod == "expr")
  let a ← e.kids.head?
  return execRow R (withAtom c.params c.source f.act pi.scope pi.fuel a finishAtom) s []

/-- Running the first atom alone gives the operation's first operand
and the store in which the binding and then the place it names are
read through the executing strand's copies. The resulting owned value is
the second operand, whether the operation fails or gives a value to `k`. -/
def InfixReadsReferent : Prop :=
  ∀ {P : Type} (prm : RowParams) (src : Source) (act : ActId) scope fuel (e a op b : Tree)
    (k : Held → Row P) (R : StrandReach) (s : Store) acc r,
    e.kids = [a, .node "infix_tail" [op, b]] → referentAtom? scope b = some r →
    let res := execRow R (withExpr prm src act scope fuel e k) s acc
    OtherStuck res ∨
      ∃ (va : Owned) (s' : Store) (es : List RowEvent) (q : Place) (ks : List Place) (vb : Owned),
        execRow R (withAtom prm src act scope fuel a finishAtom) s acc =
          .ok s' es (.goto (.owned va)) ∧
        (atomKeepsStore fuel a = true → s' = s) ∧
        s'.get? ((Place.binding act r).redirectBy R.redirect) = some (.ref q ks) ∧
        s'.get? (q.redirectBy R.redirect) = some (.owned vb) ∧
        let result := prm.operation (String.join (op.tokens.map (·.text))) [] [va, vb]
        (∃ why, result = .error why ∧ res = .stuck why) ∨
        (∃ v acc', result = .ok v ∧ res = execRow R (k (.owned v)) s' acc')

/-- A Domain stop identifies both operands at the assignment. The first
is the result of its source atom, the second the initial referent root. -/
def StepStuckAtDomain : Prop :=
  ∀ (c : SourceCodeK) sp r (env : Env) (m : Machine SourcePt) s f st,
    (∀ vs, c.params.operation sp [] vs = tableOperation sp [] vs) →
    Ready m s f → m.strand? s = some st → st.redirect = [] →
    referentOperandSite? c.params c.source posInfo f.point = some (sp, r) →
    stepStrand c env m s = .stop (.stuck (domainFailureText sp)) →
    ∃ (va vb : Owned) (o : Op) (ts : List Ty) (es : List RowEvent),
      firstOperandAt c f st.reach m.store = some (.ok m.store es (.goto (.owned va))) ∧
      rootHeld m.store f.act (referentName r) = some (.owned vb) ∧
      OpFamily.ofSpelling? sp = some (.op o) ∧ [].mapM numTyNamed? = some ts ∧
      o.apply ts [va, vb] = none ∧ o.domainAt ts [va, vb] = some false

/-- For unsigned division only zero can give this stop. Signed division
also excludes the least value divided by -1 [OP-17]. -/
def DivisionStuckOnlyAtZero : Prop :=
  ∀ (c : SourceCodeK) r (env : Env) (m : Machine SourcePt) s f st,
    (∀ vs, c.params.operation "/" [] vs = tableOperation "/" [] vs) →
    Ready m s f → m.strand? s = some st → st.redirect = [] →
    referentOperandSite? c.params c.source posInfo f.point = some ("/", r) →
    stepStrand c env m s = .stop (.stuck (domainFailureText "/")) →
    ∃ (t : IntTy) (a b : Int),
      rootHeld m.store f.act (referentName r) = some (.owned (.int t.bits t.signed b)) ∧
      divDomain t a b = false ∧ (t.signed = false → b = 0)

end Kernel
