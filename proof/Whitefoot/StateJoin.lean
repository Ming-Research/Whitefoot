import Whitefoot.StateSources

/-!
# Joins and loop headers (STATE-4, STATE-5)

A join leaves out each input the one derivation finds contradictory, keeps a
root's version where every remaining input passes it, and gives every other
root a joined version; each input's own facts stay under that input's
literal, and the join records bounds as facts with no condition, each the
greatest of the remaining inputs' suprema of a candidate form, which the
theory step gives (`StateSetting.theorySup`, part L9). A loop's header gives
each root one header version for every iteration, adds the counted binder's
facts and, once the base batch is derived, the loop's invariants; no fact of
a next-header input enters it.
-/

namespace Kernel

/-- An affine form over atoms: each atom, a term that is no sum, difference,
product or literal, with its coefficient, and a constant. -/
structure Lin where
  terms : List (Term × Int) := []
  k : Int := 0

namespace Lin

/-- The form with `c` more of an atom. -/
def addAtom (l : List (Term × Int)) (t : Term) (c : Int) : List (Term × Int) :=
  if l.any (·.1.beq t) then
    (l.map fun (u, d) => if u.beq t then (u, d + c) else (u, d)).filter (·.2 != 0)
  else if c == 0 then l else l ++ [(t, c)]

/-- The sum of two forms. -/
def plus (a b : Lin) : Lin :=
  { terms := b.terms.foldl (fun acc (t, c) => addAtom acc t c) a.terms, k := a.k + b.k }

/-- A form times an integer. -/
def scale (c : Int) (a : Lin) : Lin :=
  { terms := (a.terms.map fun (t, d) => (t, c * d)).filter (·.2 != 0), k := c * a.k }

/-- The form as a term: its constant, then each atom times its coefficient. -/
def toTerm (l : Lin) : Term :=
  l.terms.foldl (fun acc (t, c) => .add acc (if c == 1 then t else .mul (.lit 128 true c) t))
    (.lit 128 true l.k)

/-- Whether two forms have the same atoms with the same coefficients. -/
def sameAtoms (a b : Lin) : Bool :=
  a.terms.length == b.terms.length && a.terms.all fun (t, c) => b.terms.any fun (u, d) => t.beq u && c == d

/-- The coefficient of the atom that names a value. -/
def coeffOf (l : Lin) (x : String) : Int :=
  ((l.terms.find? fun (t, _) => t.beq (.name x)).map (·.2)).getD 0

/-- The form with each name the list maps replaced in its atoms. -/
def rename (m : List (String × Term)) (l : Lin) : Lin :=
  { l with terms := l.terms.map fun (t, c) => (t.substMany m, c) }

end Lin

/-- A term as an affine form, where it is one: a product needs a constant
expression as a factor [REL-2]. -/
def Term.lin (σ : RelSetting) : Term → Option Lin
  | .lit _ _ z => some { k := z }
  | .add a b =>
    match Term.lin σ a, Term.lin σ b with
    | some x, some y => some (x.plus y)
    | _, _ => none
  | .sub a b =>
    match Term.lin σ a, Term.lin σ b with
    | some x, some y => some (x.plus (Lin.scale (-1) y))
    | _, _ => none
  | .mul a b =>
    match a.foldConst σ, b.foldConst σ with
    | some c, _ => (Term.lin σ b).map (Lin.scale c)
    | _, some c => (Term.lin σ a).map (Lin.scale c)
    | _, _ => none
  | t => some { terms := [(t, 1)] }

/-- A comparison written over the integers as bounds `e <= 0` [DER-1]: `a < b`
as `a - b + 1 <= 0`, `a <= b` as `a - b <= 0`, `a > b` and `a >= b` the
other way, and `a == b` as both; a disequality is no bound. -/
def Rel.asBounds (σ : RelSetting) : Rel → List Lin
  | .cmp op a b =>
    match Term.lin σ a, Term.lin σ b with
    | some x, some y =>
      let d := x.plus (Lin.scale (-1) y)
      match op with
      | .le => [d]
      | .lt => [{ d with k := d.k + 1 }]
      | .ge => [Lin.scale (-1) d]
      | .gt => [{ Lin.scale (-1) d with k := (Lin.scale (-1) d).k + 1 }]
      | .eq => [d, Lin.scale (-1) d]
      | .ne => []
    | _, _ => []
  | _ => []

/-- The facts of a list connected to a set of names: a fact is connected when
it names one of them or a value that a connected fact names. -/
def connected (facts : List Rel) (start : List String) : List Rel :=
  let rec go : Nat → List String → List Nat → List Nat
    | 0, _, taken => taken
    | n + 1, names, taken =>
      let more := (facts.zipIdx.filter fun (r, i) => !taken.contains i && r.names.any names.contains).map (·.2)
      if more.isEmpty then taken
      else go n (names ++ more.flatMap fun i => (facts[i]?.map Rel.names).getD []) (taken ++ more)
  (go facts.length start []).filterMap fun i => facts[i]?

/-- A place a join bounds: its value where the inputs fork, where the fork
names it; its joined value; and each remaining input's value at its end. -/
structure Bounded where
  x0 : Option String
  v : String
  ends : List (Nat × String)

/-- A candidate form of a join's bound: the form, whether it is a state form,
and for a state form the constant of the fact it came from. -/
structure Form where
  F : Lin
  state : Bool
  const : Int := 0

namespace State

variable {σ : StateSetting}

/-- The value a version holds whole, where the state names one: the written
value of a whole-root version, or a read of the version along no path. -/
def valueOf (st : State σ) (ver : String) : Option String :=
  match st.node? ver with
  | some ⟨_, .ver (.value x), _⟩ => some (st.canon x)
  | _ =>
    (st.nodes.find? fun m =>
      match m.kind with
      | .val (.read u []) => u == ver
      | _ => false).map (·.name)

/-- The value a node names a measure of, where it is a measure. -/
def measureOf? (st : State σ) (x m : String) : Option String :=
  (st.nodes.find? fun n =>
    match n.kind with
    | .val (.measure y m') => y == x && m' == m
    | _ => false).map (·.name)

/-- The facts of a state with no condition, as relations. -/
def plainRels (st : State σ) : List Rel :=
  (st.facts.filter (·.cond.isEmpty)).filterMap fun f =>
    match f.stated with
    | .rel r => some r
    | _ => none

/-- The nodes of the inputs of a join, each input's after the fork's, so that
each node still follows the older ones it names. -/
def unionNodes (fork : State σ) (inputs : List (State σ)) : List (SNode σ) :=
  inputs.foldl (fun acc st => st.nodes.filter (fun n => !acc.any (·.name == n.name)) ++ acc) fork.nodes

end State

-- spec STATE-4 569fb132586dd526
/-- The state forms: each fact of the state at the fork that names `x0` of a
bounded place with the coefficient 1 or -1, with the joined value `v` in
place of `x0` for every bounded place; a fact that names `x0` of a bounded
place with any other coefficient gives none, and a bound a join recorded
that gives no state form later gives none. -/
def stateForms (σ : StateSetting) (fork : State σ) (bs : List Bounded) : List Form :=
  fork.facts.flatMap fun f =>
    if !f.formsLater then []
    else
      match f.stated with
      | .rel r =>
        (r.asBounds σ.toRelSetting).filterMap fun l =>
          let named := bs.filterMap fun b => b.x0.map fun x => (x, b.v, l.coeffOf x)
          let hits := named.filter (·.2.2 != 0)
          if hits.isEmpty || hits.any (fun (_, _, c) => c != 1 && c != -1) then none
          else some { F := (Lin.rename (hits.map fun (x, v, _) => (x, Term.name v)) { l with k := 0 }),
                      state := true, const := -l.k }
      | _ => []

-- spec STATE-4 a1440d5a042acf24
/-- The transition forms: `v - x0` and `x0 - v`, and `v - E` and `E - v` for
each input whose value at its end is an affine expression over values that
exist at the fork and names `x0`, which the result facts of the row that
computed it state [OP-17]. -/
def transitionForms (σ : StateSetting) (fork : State σ) (inputs : List (Nat × State σ))
    (bs : List Bounded) : List Form :=
  bs.flatMap fun b =>
    match b.x0 with
    | none => []
    | some x =>
      let base : List Form :=
        [{ F := { terms := [(.name b.v, 1), (.name x, -1)] }, state := false },
         { F := { terms := [(.name x, 1), (.name b.v, -1)] }, state := false }]
      let viaE := b.ends.flatMap fun (i, e) =>
        match inputs.lookup i with
        | some st =>
          (st.plainRels.filterMap fun r =>
            match r with
            | .cmp .eq (.name y) t =>
              if y == e then
                match Term.lin σ.toRelSetting t with
                | some l =>
                  if l.coeffOf x != 0 && (l.terms.all fun (u, _) => u.names.all fork.has) then
                    some ([{ F := (Lin.plus { terms := [(.name b.v, 1)] } (Lin.scale (-1) l)), state := false },
                           { F := (Lin.plus l { terms := [(.name b.v, -1)] }), state := false }] : List Form)
                  else none
                | none => none
              else none
            | _ => none).flatten.map fun (f : Form) => { f with F := { f.F with k := 0 } }
        | none => []
      base ++ viaE

-- spec STATE-4 26ca069a9c398377
/-- The interval forms: `v` and `-v`. -/
def intervalForms (bs : List Bounded) : List Form :=
  bs.flatMap fun b =>
    [{ F := { terms := [(.name b.v, 1)] }, state := false }, { F := { terms := [(.name b.v, -1)] }, state := false }]

-- spec STATE-4 d9112e58a57d2d2f
/-- The arm forms: each comparison other than a disequality that a remaining
input's facts state over values that all exist at the fork, the bounds of a
join nested in that input among them. -/
def armForms (σ : StateSetting) (fork : State σ) (inputs : List (Nat × State σ)) : List Form :=
  inputs.flatMap fun (_, st) =>
    (st.facts.filter fun f => f.cond.isEmpty && !fork.facts.any (·.id == f.id)).flatMap fun f =>
      match f.stated with
      | .rel r =>
        if r.names.all fork.has then
          (r.asBounds σ.toRelSetting).map fun l => { F := { l with k := 0 }, state := false }
        else []
      | _ => []

-- spec STATE-4 8e264b76cc74ac63
/-- The candidate forms, a form that is both a state form and a transition
form being a state form, each once. -/
def joinForms (σ : StateSetting) (fork : State σ) (inputs : List (Nat × State σ)) (bs : List Bounded) :
    List Form :=
  let states := stateForms σ fork bs
  let others := (transitionForms σ fork inputs bs ++ intervalForms bs ++ armForms σ fork inputs).filter
    fun f => !states.any fun s => s.F.sameAtoms f.F
  (states ++ others).foldl (fun acc f => if acc.any (·.F.sameAtoms f.F) then acc else acc ++ [f]) []

-- spec STATE-4 8e264b76cc74ac63
/-- An input's supremum of a form: the least integer `c` for which the theory
step finds `F >= c + 1` contradictory with the input's facts connected to
`F`'s values, with the input's values in place of the joined values, with no
case split and no definition of a joined value opened. The ranges of the
values' types are among the facts [STATE-2]. -/
def inputSup (σ : StateSetting) (st : State σ) (i : Nat) (bs : List Bounded) (F : Lin) : Option Int :=
  let m := bs.filterMap fun b => (b.ends.lookup i).map fun e => (b.v, Term.name e)
  let Fi := (Lin.rename m F).toTerm
  let names := Fi.names
  let ranges := names.flatMap fun x =>
    match st.tyOf x with
    | some ty => (typeFacts σ x ty).filterMap fun s =>
        match s with
        | .rel r => some r
        | _ => none
    | none => []
  σ.theorySup (connected st.plainRels names ++ ranges) Fi

-- spec STATE-4 1e8d68e3d0b01f5f
-- spec STATE-4 8e264b76cc74ac63
-- spec STATE-4 fbc4f24eb154d3eb
-- spec STATE-2 2217806ccd090fbe
/-- The bounds a join records, as facts with no condition: for each
candidate form whose every remaining input has a supremum, `F <= c` with
`c` the greatest of them. A bound of a state form whose `c` exceeds the
constant of the fact it came from, and every bound of a transition, interval
or arm form, gives no state form at a later join. -/
def joinBounds (σ : StateSetting) (j : String) (fork : State σ) (inputs : List (Nat × State σ))
    (bs : List Bounded) (st : State σ) : State σ :=
  (joinForms σ fork inputs bs).zipIdx.foldl (fun st (f, n) =>
    let sups := inputs.map fun (i, s) => inputSup σ s i bs f.F
    match sups.mapM id with
    | some (c :: cs) =>
      let c := cs.foldl max c
      st.addFact s!"{j} bound {n}" [] (.rel (.cmp .le f.F.toTerm (.lit 128 true c))) .join
        (f.state && decide (c ≤ f.const))
    | _ => st) st

-- spec STATE-4 442947b56ff186d9
-- spec STATE-4 1e8d68e3d0b01f5f
-- spec STATE-4 fbc4f24eb154d3eb
/-- The state at a join `j`, any point other than a loop header that two or
more edges reach, from the state where its inputs fork and each input's
state at its end. Each input the one derivation finds contradictory is left
out (`joins` records the rest, so that a valuation takes one of them, and
none where every input is left out). A root keeps its version where every
remaining input passes that version, and every other root takes a joined
version, whose read is the read of the version the input taken passes. A
fact every remaining input holds stays as it is, and each other fact of a
remaining input holds under that input's literal. The places the join
bounds are each binding whose value is an integer or a truth value and
whose remaining inputs pass different versions, and each measure an input
reads of such a binding's value. A join splits no case, and its joined
versions are opened only by the one derivation, which probes them. -/
def join (σ : StateSetting) (derives : State σ → Obligation → Bool) (j : String) (fork : State σ)
    (inputs : List (State σ)) : State σ :=
  let all := inputs.zipIdx.map fun (st, i) => (i, st)
  let remaining := all.filter fun (_, st) => !contradictoryIn derives st
  let live := if remaining.isEmpty then all else remaining
  match live with
  | [] => fork
  | (_, first) :: _ =>
    let inAll := fun (p : String × String) => live.all fun (_, st) => st.roots.lookup p.1 |>.isSome
    let roots := first.roots.filter inAll
    let joined := roots.filter fun (r, ver) => !(live.all fun (_, st) => st.rootVer r == some ver)
    let commonFact := fun (f : Fact) => live.all fun (_, st) => st.facts.any (·.id == f.id)
    let commonJoin := fun (e : Cond × String × List Nat) => live.all fun (_, st) => st.joins.any (·.2.1 == e.2.1)
    let base : State σ :=
      { nodes := State.unionNodes fork inputs,
        roots := roots,
        names := first.names.filter fun p => live.all fun (_, st) => st.names.contains p,
        aliases := (live.flatMap fun (_, st) => st.aliases).eraseDups,
        facts := first.facts.filter commonFact ++
          live.flatMap fun (i, st) =>
            (st.facts.filter (!commonFact ·)).map fun f => { f with cond := { join := j, input := i } :: f.cond },
        joins := ([], j, remaining.map (·.1)) :: first.joins.filter commonJoin ++
          live.flatMap fun (i, st) =>
            (st.joins.filter (!commonJoin ·)).map fun (c, j', ins) => ({ join := j, input := i } :: c, j', ins),
        known := (live.flatMap fun (_, st) => st.known).eraseDups }
    let base := joined.foldl (fun (st : State σ) (r, ver) =>
      match st.tyOf ver with
      | some ty =>
        let jv := j ++ " " ++ r
        let vers := inputs.map fun s => (s.rootVer r).getD ver
        (st.addNode jv (.ver (.joined j vers)) ty).setRoot r jv
      | none => st) base
    -- The places the join bounds, with their values.
    let bounded := joined.foldl (fun (acc : State σ × List Bounded) (r, ver) =>
      let (st, bs) := acc
      match st.tyOf ver with
      | some ty =>
        if σ.isInteger ty || σ.sameTy ty σ.truth then
          let vName := j ++ " " ++ r ++ " value"
          let st := st.readInto vName r []
          let v := st.canon vName
          let x0 := (fork.rootVer r).bind fork.valueOf
          let ends := remaining.filterMap fun (i, s) =>
            ((s.rootVer r).bind s.valueOf).map fun e => (i, e)
          let b : Bounded := { x0, v, ends }
          let ms := (ends.flatMap fun (i, e) =>
            match all.lookup i with
            | some s => s.nodes.filterMap fun n =>
                match n.kind with
                | .val (.measure y m) => if y == e then some m else none
                | _ => none
            | none => []).eraseDups
          let (st, mbs) := ms.foldl (fun (acc : State σ × List Bounded) m =>
            let (st, mbs) := acc
            let vm := v ++ "." ++ m
            let st := st.measureRead vm v m
            let x0m := x0.bind fun x => fork.measureOf? x m
            let endsM := ends.filterMap fun (i, e) =>
              (all.lookup i).bind fun s => (s.measureOf? e m).map fun y => (i, y)
            (st, mbs ++ [{ x0 := x0m, v := st.canon vm, ends := endsM }])) (st, [])
          (st, bs ++ b :: mbs)
        else (st, bs)
      | none => (st, bs)) (base, [])
    let (st, bs) := bounded
    if remaining.isEmpty then st else joinBounds σ j fork remaining bs st

/-- What a loop's header reads of a counted loop: the name its binder is read
by and its root, the names of the binder's value at the header and of its
version there, the names that read the lower and the upper endpoint's
values, evaluated once before the loop, and the root that holds the
binder's next value, `b + 1`, on each next-header input. -/
structure Counted where
  name : String
  root : String
  value : String
  ver : String
  lower : String
  upper : String
  next : String

-- spec STATE-5 d98e43bd77fd1b53
/-- What a loop's header is given: its name, each root and the place a step
on some path from the header to a next-header input may write, the next
inputs being the end of the loop's body and each edge that continues this
loop, and a step only on paths that leave the loop and reach no next-header
input writing nothing here; each reference root's summary [REF-1]; its
counted binder; and its invariants in written order. -/
structure HeaderInfo where
  name : String
  writes : List (String × SPath)
  summaries : List (String × List RefTarget) := []
  counted : Option Counted := none
  invariants : List HeaderInvariant := []

/-- What a header invariant states. -/
def HeaderInvariant.stated : HeaderInvariant → Stated
  | .rel _ r => .rel r
  | .range c => .range c

/-- The obligations the loop's invariants owe at one input, as one batch. -/
def HeaderInfo.batch (h : HeaderInfo) : List Obligation :=
  owedFrom .headerInvariant 0 (h.invariants.map HeaderInvariant.stated)

namespace State

variable {σ : StateSetting}

/-- The state with the counted binder's name reading another root, so that
an input's batch reads the binder at that root's value. -/
def withBinder (st : State σ) (h : HeaderInfo) (root : Option String) : State σ :=
  match h.counted, root with
  | some b, some r => { st with names := (b.name, r) :: st.names.filter (·.1 != b.name) }
  | _, _ => st

end State

-- spec STATE-5 3f713fde3b9ba3ad
/-- The state the base batch is derived in: the state on entering the loop,
with the binder at the lower endpoint's value. -/
def baseBatchState {σ : StateSetting} (entering : State σ) (h : HeaderInfo) : State σ :=
  entering.withBinder h (h.counted.bind fun b => entering.names.lookup b.lower)

-- spec STATE-5 3f713fde3b9ba3ad
/-- The state a next-header input's batch is derived in: the input's state,
with the binder at `b + 1`. -/
def nextBatchState {σ : StateSetting} (input : State σ) (h : HeaderInfo) : State σ :=
  input.withBinder h (h.counted.map (·.next))

-- spec STATE-5 76fa11ce9f035fe6
-- spec STATE-5 42c5538b0272151b
-- spec STATE-5 7249828fa74b2fcc
-- spec STATE-5 37e67becdcb3b070
-- spec STATE-5 3f713fde3b9ba3ad
-- spec STATE-5 4f714efee0dcc223
-- spec STATE-2 6948ca64e9bcc652
/-- The state at a loop's header: the state on entering the loop, with each
root that a step on a path to a next-header input may write at a header
version, one for every iteration (`Ver.header`); each reference root at its
summary; the counted binder at a value `b` of its own, at or above the
lower endpoint's value, and at or below the upper's where the one
derivation proves, on entering the loop, that the lower is at or below the
upper; and the loop's invariants over the header's values, once the base
batch is derived. No fact of a next-header input enters it. Every fact of
the header is a fact of the header's values, so it holds on each edge that
leaves the loop, and the loop's exits join as STATE-4 states. -/
def header (σ : StateSetting) (derives : State σ → Obligation → Bool) (entering : State σ)
    (h : HeaderInfo) : State σ :=
  let written := (h.writes.map (·.1)).eraseDups
  let st := written.foldl (fun (st : State σ) r =>
    match st.rootVer r with
    | some ev =>
      match st.tyOf ev with
      | some ty =>
        let hv := h.name ++ " " ++ r
        let pats := (h.writes.filter (·.1 == r)).map (·.2)
        (st.addNode hv (.ver (.header ev pats)) ty).setRoot r hv
      | none => st
    | none => st) entering
  let st := h.summaries.foldl (fun (st : State σ) (r, ts) =>
    match (st.rootVer r).bind st.tyOf with
    | some ty =>
      let hv := h.name ++ " " ++ r
      let st := st.addValue (hv ++ " summary") (.ref ts) ty
      (st.addNode hv (.ver (.value (hv ++ " summary"))) ty).setRoot r hv
    | none => st) st
  let st := match h.counted with
    | some b =>
      let (st, m) := st.valuesFor [b.lower, b.upper]
      match m.name b.lower, m.name b.upper with
      | some lo, some hi =>
        match st.tyOf lo with
        | some ty =>
          let st := st.addValue b.value .own ty
          let st := (st.addNode b.ver (.ver (.value b.value)) ty).setRoot b.root b.ver
          let st := { st with names := (b.name, b.root) :: st.names.filter (·.1 != b.name) }
          let st := st.addFact (h.name ++ " binder lower") [] (.rel (.cmp .le (st.termOf lo) (.name b.value))) .header
          if derives entering (.holds .headerInvariant 0 (.rel (.cmp .le (.name b.lower) (.name b.upper))) none) then
            st.addFact (h.name ++ " binder upper") [] (.rel (.cmp .le (.name b.value) (st.termOf hi))) .header
          else st
        | none => st
      | _, _ => st
    | none => st
  if h.batch.all (derives (baseBatchState entering h)) then
    let ss := h.invariants.map HeaderInvariant.stated
    let (st, m) := st.valuesFor (ss.flatMap Stated.names).eraseDups
    ss.zipIdx.foldl (fun st (s, i) => st.addFact s!"{h.name} invariant {i}" [] (s.toValues m) .header) st
  else st

-- spec STATE-5 3f713fde3b9ba3ad
/-- The judgment of a loop's invariants, in its order: their names and
formation first [REL-5], which `formed` gives, then the base batch, then
each next-header input's batch in source order, every member derived in
that input's state and none adding a fact for another member or input; an
instance not derived rejects [REL-6]. -/
def headerRejection {σ : StateSetting} (derives : State σ → Obligation → Bool) (h : HeaderInfo)
    (formed : Option Failure) (entering : State σ) (nexts : List (State σ)) : Option (Failure ⊕ Rejection6) :=
  match formed with
  | some f => some (.inl f)
  | none =>
    let D := stateDerivation σ derives
    let batches := (baseBatchState entering h) :: nexts.map fun s => nextBatchState s h
    batches.findSome? fun s => (rejectAt D s h.name h.batch).map Sum.inr

end Kernel
