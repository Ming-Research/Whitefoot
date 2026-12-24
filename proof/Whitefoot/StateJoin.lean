import Whitefoot.StateSources

/-!
# Joins and loop headers (STATE-4, STATE-5)

A join leaves out each input at whose end the basis decides `1 <= 0`, keeps
a root's version where every remaining input passes it, and gives every
other root a joined version; each input's own facts stay under that input's
literal. The join records bounds as facts, a payload's under its holder's
variant and every other with no condition, each the greatest of the
remaining inputs' suprema of a candidate form, which the theory step gives
(`StateSetting.theorySup`, part L9), where it is below what the type ranges
of the form's values give the form. A state form whose margin is at most 0
it carries instead, and records at its constant plus its margin where the
form names only joined values. A carried form is no fact: it stays with the
state, and a later join whose fork the carrying join dominates reads it as a
state form. A loop's header gives each root one header version for every
iteration, adds the counted binder's facts and, once the base batch is
derived, the loop's invariants; no fact of a next-header input enters it.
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

/-- The term that stands for an atom: the one the list maps its name to,
where the atom is a name the list maps, and the atom itself otherwise. A name
inside an atom, as the subscript of an element, is read by a value of its
own, which stays [STATE-4]. -/
def renameAtom (m : List (String × Term)) : Term → Term
  | .name x => (m.lookup x).getD (.name x)
  | t => t

/-- The form with each atom that is a name the list maps replaced. -/
def rename (m : List (String × Term)) (l : Lin) : Lin :=
  { l with terms := l.terms.map fun (t, c) => (renameAtom m t, c) }

/-- The form with a function applied to each atom. -/
def mapAtoms (g : Term → Term) (l : Lin) : Lin :=
  { l with terms := l.terms.map fun p => (g p.1, p.2) }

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

/-- The opposite of a comparison, which holds where it does not. -/
def Cmp.opposite : Cmp → Cmp
  | .eq => .ne
  | .ne => .eq
  | .lt => .ge
  | .ge => .lt
  | .gt => .le
  | .le => .gt

/-- A comparison written over the integers as bounds `e <= 0` [DER-1]: `a < b`
as `a - b + 1 <= 0`, `a <= b` as `a - b <= 0`, `a > b` and `a >= b` the
other way, and `a == b` as both; a disequality is no bound. -/
def Cmp.asBounds (σ : RelSetting) (op : Cmp) (a b : Term) : List Lin :=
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

-- spec STATE-4 a04921a51d519b9a
/-- The comparisons a relation states, or those it denies where the flag is
false, as bounds. A comparison states itself and denies its opposite; a
conjunction states what a member states; a disjunction denies what a member
denies; and a negation states what the relation it negates denies and denies
what that states. No other combination states or denies a comparison. -/
def Rel.boundsWhere (σ : RelSetting) : Bool → Rel → List Lin
  | true, .cmp op a b => op.asBounds σ a b
  | false, .cmp op a b => op.opposite.asBounds σ a b
  | true, .truth2 .band a b => a.boundsWhere σ true ++ b.boundsWhere σ true
  | false, .truth2 .bor a b => a.boundsWhere σ false ++ b.boundsWhere σ false
  | holds, .truth1 .bnot a => a.boundsWhere σ (!holds)
  | _, _ => []

/-- The comparisons a relation states [STATE-4], as bounds `e <= 0`. -/
def Rel.asBounds (σ : RelSetting) (r : Rel) : List Lin :=
  r.boundsWhere σ true

/-- The measures of values a relation reads: each value with the measure
read of it. -/
def Rel.valueMeasures (r : Rel) : List (String × String) :=
  r.reads.filterMap fun t =>
    match t with
    | .measure (.name y) m => some (y, m)
    | _ => none

/-- The measures of values the facts with no condition read, as relations. -/
def plainMeasures (fs : List Fact) : List (String × String) :=
  fs.flatMap fun f =>
    if f.plain then
      match f.stated with
      | .rel r => r.valueMeasures
      | _ => []
    else []

/-- A term with each measure of a value that `φ` names, among the summands
and factors of the term, written as that name. -/
def Term.nameMeasures (φ : String → String → Option String) : Term → Term
  | .measure (.name y) m =>
    match φ y m with
    | some k => .name k
    | none => .measure (.name y) m
  | .add a b => .add (a.nameMeasures φ) (b.nameMeasures φ)
  | .sub a b => .sub (a.nameMeasures φ) (b.nameMeasures φ)
  | .mul a b => .mul (a.nameMeasures φ) (b.nameMeasures φ)
  | t => t

/-- A relation with `Term.nameMeasures` applied to the sides of each
comparison it combines. -/
def Rel.nameMeasures (φ : String → String → Option String) : Rel → Rel
  | .truth1 k a => .truth1 k (a.nameMeasures φ)
  | .truth2 k a b => .truth2 k (a.nameMeasures φ) (b.nameMeasures φ)
  | .cmp op a b => .cmp op (a.nameMeasures φ) (b.nameMeasures φ)
  | r => r

/-- The values and the facts connected to a set of values: a value is
connected when it is one of them or a value that a connected fact of `facts`
names, and a fact of `facts` or of `bounds` when it names a connected value;
a fact of `bounds`, a join's bound, connects no value further. Each round
that adds a value connects a fact it had not, so `facts.length + 1` rounds
reach the fixed point. -/
def connected (facts bounds : List Rel) (start : List String) : List String × List Rel :=
  let rec go : Nat → List String → List String
    | 0, names => names
    | n + 1, names =>
      let more := ((facts.filter fun r => r.names.any names.contains).flatMap Rel.names).filter
        fun x => !names.contains x
      if more.isEmpty then names else go n (names ++ more.eraseDups)
  let names := go (facts.length + 1) start.eraseDups
  (names, (facts ++ bounds).filter fun r => r.names.any names.contains)

/-- A place a join bounds: its value where the inputs fork, where the fork
names it; its joined value; and each remaining input's value at its end. -/
structure Bounded where
  x0 : Option String
  v : String
  ends : List (Nat × String)

/-- A candidate form of a join's bound: the form, whether it is a state form,
and for a state form the least constant that the facts and carried forms it
comes from state, and those carried forms, which its supremum reads as facts
of each input. -/
structure Form where
  F : Lin
  state : Bool
  const : Int := 0
  sources : List Rel := []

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

/-- The measures a state names of reads of a version: each with the path it
is read along, the empty one for the version's whole value. -/
def measuresOfVer (st : State σ) (ver : String) : List (SPath × String) :=
  st.nodes.filterMap fun n =>
    match n.kind with
    | .val (.measure y m) =>
      if st.valueOf ver == some y then some ([], m)
      else
        match st.node? y with
        | some ⟨_, .val (.read u p), _⟩ => if u == ver && !p.isEmpty then some (p, m) else none
        | _ => none
    | _ => none

/-- The value a state names that is the measure `m` of the read of a version
along a path, where it names one. -/
def measureAt? (st : State σ) (ver : String) (p : SPath) (m : String) : Option String :=
  (st.nodes.find? fun n =>
    match n.kind with
    | .val (.measure y m') =>
      m' == m &&
        if p.isEmpty then st.valueOf ver == some y
        else
          match st.node? y with
          | some ⟨_, .val (.read u q), _⟩ => u == ver && q == p
          | _ => false
    | _ => false).map (·.name)

/-- Whether a state holds, with no condition, a fact of a value's type that
names a value: the state read it on every path to its point. -/
def readPlain (st : State σ) (x : String) : Bool :=
  st.facts.any fun f => f.source == FactSource.type && f.plain && f.stated.names.contains x

/-- The facts of a state with no condition, as relations. -/
def plainRels (st : State σ) : List Rel :=
  (st.facts.filter (·.plain)).filterMap fun f =>
    match f.stated with
    | .rel r => some r
    | _ => none

/-- The facts of a state with no condition that `keep` admits, as
relations. -/
def plainRelsWhere (st : State σ) (keep : Fact → Bool) : List Rel :=
  (st.facts.filter fun f => f.plain && keep f).filterMap fun f =>
    match f.stated with
    | .rel r => some r
    | _ => none

/-- The value that is the measure `m` of `y`, where the state has one whose
type's facts it holds with no condition. -/
def measureValue? (st : State σ) (y m : String) : Option String :=
  (st.nodes.find? fun n =>
    match n.kind with
    | .val (.measure x k) => x == y && k == m && σ.sameTy n.ty (σ.int 64 false) && st.readPlain n.name
    | _ => false).map (·.name)

/-- Whether `y` is a value whose type has the measure `m`. Such a type has
neither a range nor variants, so a relation that reads the measure has a
truth value only where `y` has a content (`frameHeld`). -/
def measured (st : State σ) (y m : String) : Bool :=
  match st.node? y with
  | some ⟨_, .val _, ty⟩ => σ.hasMeasure ty m && (defaultHeld σ ty).isNone
  | _ => false

/-- The state with a read of each measure of `todo`, and of each the facts
those reads state read in turn. -/
def measuresRead : Nat → List (String × String) → State σ → State σ
  | 0, _, st => st
  | _ + 1, [], st => st
  | n + 1, (y, m) :: todo, st =>
    if st.measured y m && (st.measureValue? y m).isNone then
      let st' := st.measureRead (st.unused ("measure " ++ (m ++ " of " ++ y))) y m
      measuresRead n (todo ++ plainMeasures (st'.facts.drop st.facts.length)) st'
    else measuresRead n todo st

/-- Each fact with no condition that compares a measure the state has a value
for, stated of that value as well, unless a join put the fact there. -/
def measuresRestated (st : State σ) : State σ :=
  st.facts.foldl (fun acc f =>
    match f.stated with
    | .rel r =>
      let r' := r.nameMeasures st.measureValue?
      if f.plain && f.source != FactSource.join && decide (r'.valueMeasures.length < r.valueMeasures.length) then
        acc.addFact (f.id ++ ":measured") [] (.rel r') .measure
      else acc
    | _ => acc) st

-- spec STATE-2 c14eb6946a052f7a
/-- A relation that holds in the state reads the measures it names as a step
that reads them does, so STATE-2's measure row states its facts of them. The
measure is then a value of the state, which a join can bound as it bounds one
a step read [STATE-4]. -/
def readMeasures (st : State σ) : State σ :=
  match plainMeasures st.facts with
  | [] => st
  | todo => (st.measuresRead (16 * todo.length) todo).measuresRestated

/-- The nodes of the inputs of a join, each input's after the fork's, so that
each node still follows the older ones it names. -/
def unionNodes (fork : State σ) (inputs : List (State σ)) : List (SNode σ) :=
  inputs.foldl (fun acc st => st.nodes.filter (fun n => !acc.any (·.name == n.name)) ++ acc) fork.nodes

end State

-- spec STATE-4 f15e60574af8aa40
/-- The state forms: each comparison (`Rel.asBounds`) that a fact of the
state at the fork, other than a join's bound, states under no condition and
no route (`Fact.plain`), and each form carried by a join that dominates
the fork, which are the forms the fork's state carries, that names `x0` of a
bounded place with the coefficient 1 or -1, with the joined value `v` in
place of `x0` for every bounded place; a comparison or form that names `x0` of a
bounded place with any other coefficient gives none, and so does one that
names the value at the fork of a place no joined value was made for
(`barred`). A carried form's state form reads it in its supremum. A fact
under a condition holds only where an earlier join took that input, and a
routed one only where the call's result is the route's variant, while a
state form's bound and a carried form have no condition, so neither gives
one. -/
def stateForms (σ : StateSetting) (fork : State σ) (bs : List Bounded) (barred : List String) : List Form :=
  let ofRel := fun (r : Rel) (sources : List Rel) =>
    (r.asBounds σ.toRelSetting).filterMap fun l =>
      let named := bs.filterMap fun b => b.x0.map fun x => (x, b.v, l.coeffOf x)
      let hits := named.filter (·.2.2 != 0)
      if hits.isEmpty || hits.any (fun (_, _, c) => c != 1 && c != -1) ||
          barred.any (fun x => l.coeffOf x != 0) then none
      else some ({ F := Lin.rename (hits.map fun (x, v, _) => (x, Term.name v)) { l with k := 0 },
                   state := true, const := -l.k, sources } : Form)
  ((fork.facts.filter fun f => f.source != FactSource.join && f.plain).flatMap fun f =>
    match f.stated with
    | .rel r => ofRel r []
    | _ => []) ++
  fork.carried.flatMap fun c => ofRel c.rel [c.rel]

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

-- spec STATE-4 4afeb2dd0c33eba0
/-- The arm forms: each comparison other than a disequality that a fact
which a remaining input holds and the state at the fork does not hold states
over values that all exist at the fork, the bounds of a join nested in that
input among them. -/
def armForms (σ : StateSetting) (fork : State σ) (inputs : List (Nat × State σ)) : List Form :=
  inputs.flatMap fun (_, st) =>
    (st.facts.filter fun f => f.plain && !fork.facts.any (·.id == f.id)).flatMap fun f =>
      match f.stated with
      | .rel r =>
        if r.names.all fork.has then
          (r.asBounds σ.toRelSetting).map fun l => { F := { l with k := 0 }, state := false }
        else []
      | _ => []

-- spec STATE-4 60b0e5250d981fd1
-- spec STATE-4 e533228f4eb94852
/-- The candidate forms, each once: a form that is a state form and also a
transition, interval or arm form is a state form, and a state form that
several facts and carried forms give has the least constant they state and
reads each of those carried forms. -/
def joinForms (σ : StateSetting) (fork : State σ) (inputs : List (Nat × State σ)) (bs : List Bounded)
    (barred : List String) : List Form :=
  let states := (stateForms σ fork bs barred).foldl (fun (acc : List Form) f =>
    if acc.any (·.F.sameAtoms f.F) then
      (acc.map fun g =>
        if g.F.sameAtoms f.F then { g with const := min g.const f.const, sources := g.sources ++ f.sources }
        else g)
    else acc ++ [f]) []
  let others := (transitionForms σ fork inputs bs ++ intervalForms bs ++ armForms σ fork inputs).filter
    fun f => !states.any fun s => s.F.sameAtoms f.F
  states ++ others.foldl (fun (acc : List Form) f => if acc.any (·.F.sameAtoms f.F) then acc else acc ++ [f]) []

/-- The ranges of the types of values, as relations [STATE-2]. -/
def rangeRels (σ : StateSetting) (st : State σ) (names : List String) : List Rel :=
  names.flatMap fun x =>
    match st.tyOf x with
    | some ty => (typeFacts σ x ty).filterMap fun s =>
        match s with
        | .rel r => some r
        | _ => none
    | none => []

-- spec STATE-4 60b0e5250d981fd1
/-- An input's supremum of a form: the least integer `c` for which the theory
step finds `F >= c + 1` contradictory with the input's facts connected to
`F`, the carried forms the form comes from among them, and the ranges of the
types of the connected values, with the input's values in place of the
joined values, each as a fact reads it (`State.termOf`, a literal as the
constant it is), with no case split and no definition of a joined value
opened. A join's bound is connected where it names a connected value, and
connects no value further. -/
def inputSup (σ : StateSetting) (st : State σ) (i : Nat) (bs : List Bounded) (f : Form) : Option Int :=
  let m := bs.filterMap fun b => (b.ends.lookup i).map fun e => (b.v, st.termOf e)
  let Fi := (Lin.rename m f.F).toTerm
  let (names, facts) := connected (st.plainRelsWhere (fun g => g.source != FactSource.join) ++ f.sources)
    (st.plainRelsWhere fun g => g.source == FactSource.join) Fi.names
  σ.theorySup (facts ++ rangeRels σ st names) Fi

/-- The greatest of the remaining inputs' suprema of a form, where every
remaining input has one. -/
def greatestSup (σ : StateSetting) (inputs : List (Nat × State σ)) (bs : List Bounded) (f : Form) :
    Option Int :=
  match (inputs.map fun (i, s) => inputSup σ s i bs f).mapM id with
  | some (c :: cs) => some (cs.foldl max c)
  | _ => none

/-- The greatest value the ranges of the types of a form's values give the
form, where every value it names has an integer type. -/
def rangeTop (σ : StateSetting) (st : State σ) (F : Lin) : Option Int :=
  F.terms.foldl (fun (acc : Option Int) (t, c) =>
    acc.bind fun top =>
      match t with
      | .name x => ((st.tyOf x).bind σ.range).map fun (lo, hi) => top + c * (if c > 0 then hi else lo)
      | _ => none) (some F.k)

-- spec STATE-4 60b0e5250d981fd1
-- spec STATE-4 e533228f4eb94852
/-- The bound a join records of a form at `c`: `c`, where it is below the
greatest value the ranges of the types of the form's values give the
form. -/
def recordedBound (σ : StateSetting) (st : State σ) (F : Lin) (c : Int) : Option Int :=
  match rangeTop σ st F with
  | some top => if c < top then some c else none
  | none => some c

-- spec STATE-4 e533228f4eb94852
/-- A state form's margin: the sum, over the bounded places it names, of the
bound the join records of `v - x0` where the place's coefficient is 1 and of
`x0 - v` where it is -1, which `recorded` gives; none where one of those is
not recorded. -/
def margin (bs : List Bounded) (recorded : Lin → Option Int) (f : Form) : Option Int :=
  bs.foldl (fun (acc : Option Int) b =>
    match b.x0 with
    | none => acc
    | some x =>
      let c := f.F.coeffOf b.v
      if c == 0 then acc
      else
        let moved : Lin :=
          if c > 0 then { terms := [(.name b.v, 1), (.name x, -1)] } else { terms := [(.name x, 1), (.name b.v, -1)] }
        acc.bind fun m => (recorded moved).map (m + ·)) (some 0)

-- spec STATE-4 5260c867e79e3c33
-- spec STATE-4 60b0e5250d981fd1
-- spec STATE-4 e533228f4eb94852
-- spec STATE-2 2217806ccd090fbe
/-- The bounds a join records, as facts with no condition, and the forms it
carries. A transition, interval or arm form is bounded: where every
remaining input has a supremum, the join records `F <= c`, with `c` the
greatest of them, where `c` is below what the type ranges of `F`'s values
give `F`. A state form `F <= k` whose margin `m` is at most 0 is not
bounded: the join carries `F <= k`, and records `F <= k + m` where every
value `F` names is one of the join's joined values and `k + m` is below what
the type ranges give `F`. Every other state form is bounded, and the join
also carries its `F <= c` where `c` is at most `k`. -/
def joinBounds (σ : StateSetting) (j : String) (fork : State σ) (inputs : List (Nat × State σ))
    (bs : List Bounded) (barred : List String) (st : State σ) : State σ :=
  let forms := joinForms σ fork inputs bs barred
  let atMost := fun (f : Form) (c : Int) => Rel.cmp .le f.F.toTerm (.lit 128 true c)
  let bounded : Form → Option Int × Option Int := fun f =>
    match greatestSup σ inputs bs f with
    | some c => (recordedBound σ st f.F c, if f.state && decide (c ≤ f.const) then some c else none)
    | none => (none, none)
  let others := (forms.filter (!·.state)).map fun f => (f, (bounded f).1, (none : Option Int))
  let recorded := fun (l : Lin) => (others.find? fun (g, _, _) => g.F.sameAtoms l).bind (·.2.1)
  let joinedOnly := fun (f : Form) => f.F.terms.all fun (t, _) => bs.any fun b => t.beq (.name b.v)
  let states : List (Form × Option Int × Option Int) := (forms.filter (·.state)).map fun f =>
    match margin bs recorded f with
    | some m =>
      if m ≤ 0 then (f, (if joinedOnly f then recordedBound σ st f.F (f.const + m) else none), some f.const)
      else (f, bounded f)
    | none => (f, bounded f)
  (states ++ others).zipIdx.foldl (fun (st : State σ) ((f, c, k), n) =>
    let st := match c with
      | some c => st.addFact s!"{j} bound {n}" [] (.rel (atMost f c)) .join
      | none => st
    match k with
    | some k => st.carry s!"{j} carries {n}" (atMost f k)
    | none => st) st

/-- Whether the basis decides `1 <= 0` at a state [DER-3]: the theory step
finds its negation, `1 > 0`, contradictory with the state's facts with no
condition, the join bounds among them, and the ranges of the types of the
values they name, which are among the facts [STATE-2]. -/
def basisContradictory (σ : StateSetting) (st : State σ) : Bool :=
  σ.theoryContra (.cmp .gt (.lit 128 true 1) (.lit 128 true 0) :: st.plainRels)

/-- The inputs of a join, each with its position. -/
def joinInputs {σ : StateSetting} (inputs : List (State σ)) : List (Nat × State σ) :=
  inputs.zipIdx.map fun (st, i) => (i, st)

-- spec STATE-4 73dcbbad95f56c9a
/-- The inputs that remain: each input at whose end the basis decides
`1 <= 0` is left out. -/
def joinRemaining (σ : StateSetting) (inputs : List (State σ)) : List (Nat × State σ) :=
  (joinInputs inputs).filter fun (_, st) => !basisContradictory σ st

/-- The inputs a join's state is made from: those that remain, and every
input where none remains. -/
def liveInputs (σ : StateSetting) (inputs : List (State σ)) : List (Nat × State σ) :=
  if (joinRemaining σ inputs).isEmpty then joinInputs inputs else joinRemaining σ inputs

/-- The roots every input has, at the first input's versions. -/
def commonRoots {σ : StateSetting} (live : List (Nat × State σ)) (first : State σ) : List (String × String) :=
  first.roots.filter fun p => live.all fun (_, st) => st.roots.lookup p.1 |>.isSome

/-- The roots that take a joined version: those the inputs do not all pass
at one version. -/
def joinedRoots {σ : StateSetting} (live : List (Nat × State σ)) (first : State σ) : List (String × String) :=
  (commonRoots live first).filter fun (r, ver) => !(live.all fun (_, st) => st.rootVer r == some ver)

/-- The name of a root's joined version. -/
def joinedVer (j r : String) : String := j ++ " " ++ r

-- spec STATE-4 73dcbbad95f56c9a
-- spec STATE-4 e533228f4eb94852
/-- What a join takes from its inputs, before it makes anything: the nodes
of all of them, the roots and names they share, each root at the first
input's version, the facts and joins every input holds as they are and each
other fact and join of an input under that input's literal, the join itself
with the inputs that remain, and the forms every input carries. The joins
that carry such a form dominate every input, so they dominate this join. -/
def joinBase {σ : StateSetting} (j : String) (fork : State σ) (inputs : List (State σ))
    (remaining live : List (Nat × State σ)) (first : State σ) : State σ :=
  let commonFact := fun (f : Fact) => live.all fun (_, st) => st.facts.any (·.id == f.id)
  let commonJoin := fun (e : Cond × String × List Nat) => live.all fun (_, st) => st.joins.any (·.2.1 == e.2.1)
  { nodes := State.unionNodes fork inputs,
    roots := commonRoots live first,
    names := first.names.filter fun p => live.all fun (_, st) => st.names.contains p,
    aliases := (live.flatMap fun (_, st) => st.aliases).eraseDups,
    facts := first.facts.filter commonFact ++
      live.flatMap fun (i, st) =>
        (st.facts.filter (!commonFact ·)).map fun f => { f with cond := { join := j, input := i } :: f.cond },
    joins := ([], j, remaining.map (·.1)) :: first.joins.filter commonJoin ++
      live.flatMap fun (i, st) =>
        (st.joins.filter (!commonJoin ·)).map fun (c, j', ins) => ({ join := j, input := i } :: c, j', ins),
    known := fork.known,
    carried := first.carried.filter fun c => (joinInputs inputs).all fun (_, st) => st.carried.any (·.id == c.id) }

/-- A root's joined version, whose read is the read of the version the input
taken passes. -/
def joinVersion {σ : StateSetting} (j : String) (inputs : List (State σ)) (st : State σ) (rv : String × String) :
    State σ :=
  match st.tyOf rv.2 with
  | some ty =>
    (st.addNode (joinedVer j rv.1) (.ver (.joined j (inputs.map fun s => (s.rootVer rv.1).getD rv.2))) ty).setRoot
      rv.1 (joinedVer j rv.1)
  | none => st

-- spec STATE-4 73dcbbad95f56c9a
/-- The joined version of each root whose inputs pass different versions. -/
def joinVersions {σ : StateSetting} (j : String) (inputs : List (State σ)) (joined : List (String × String))
    (base : State σ) : State σ :=
  joined.foldl (joinVersion j inputs) base

/-- What a join has made while it goes through its places: the state, the
places it bounds, and the values at the fork of the places it makes no
joined value for (`stateForms`). -/
abbrev JoinPlaced (σ : StateSetting) := State σ × List Bounded × List String

/-- The value of a joined binding at the end of each remaining input that
has one and holds its type's facts with no condition (`readPlain`). -/
def bindingEnds {σ : StateSetting} (remaining : List (Nat × State σ)) (r : String) : List (Nat × String) :=
  remaining.filterMap fun (i, s) =>
    ((s.rootVer r).bind s.valueOf).bind fun e => if s.readPlain e then some (i, e) else none

/-- A joined binding as a bounded place, where its value is an integer or a
truth value: its joined value where every remaining input has a value for
it, else its value at the fork among those that give no state form. -/
def bindingPlace {σ : StateSetting} (j : String) (fork : State σ) (remaining : List (Nat × State σ))
    (acc : JoinPlaced σ) (r : String) (ty : σ.Ty) : JoinPlaced σ :=
  if σ.isInteger ty || σ.sameTy ty σ.truth then
    let x0 := (fork.rootVer r).bind fork.valueOf
    if (bindingEnds remaining r).length == remaining.length then
      let name := acc.1.unused (joinedVer j r ++ " value")
      let st := acc.1.readInto name r []
      (st, acc.2.1 ++ [({ x0, v := st.canon name, ends := bindingEnds remaining r } : Bounded)], acc.2.2)
    else (acc.1, acc.2.1, acc.2.2 ++ x0.toList)
  else acc

/-- Each measure some remaining input reads of a read of a root's version of
a type, with the path of that read, of those a join bounds. -/
def measuredPlaces {σ : StateSetting} (remaining : List (Nat × State σ)) (r : String) (ty : σ.Ty) :
    List (SPath × String) :=
  ((remaining.flatMap fun (_, s) => ((s.rootVer r).map s.measuresOfVer).getD []).filter fun pm =>
    σ.boundsPart ty pm.1 (some pm.2)).eraseDups

/-- The value of a measured place at the end of each remaining input that
has one and holds its type's facts with no condition. -/
def measureEnds {σ : StateSetting} (remaining : List (Nat × State σ)) (r : String) (p : SPath) (m : String) :
    List (Nat × String) :=
  remaining.filterMap fun (i, s) =>
    ((s.rootVer r).bind fun e => s.measureAt? e p m).bind fun y =>
      if s.readPlain y then some (i, y) else none

/-- A measured place as a bounded place: the measure of the joined version's
read along the path where every remaining input has a value for it, else
its value at the fork among those that give no state form. -/
def measurePlace {σ : StateSetting} (j : String) (fork : State σ) (remaining : List (Nat × State σ)) (r : String)
    (acc : JoinPlaced σ) (pm : SPath × String) : JoinPlaced σ :=
  let x0 := (fork.rootVer r).bind fun fv => fork.measureAt? fv pm.1 pm.2
  if (measureEnds remaining r pm.1 pm.2).length == remaining.length then
    let name := acc.1.unused (joinedVer j r ++ SPath.key pm.1 ++ " value")
    let st := acc.1.readInto name r pm.1
    let measured := st.unused (name ++ "." ++ pm.2)
    let st := st.measureRead measured name pm.2
    (st, acc.2.1 ++ [({ x0, v := st.canon measured, ends := measureEnds remaining r pm.1 pm.2 } : Bounded)], acc.2.2)
  else (acc.1, acc.2.1, acc.2.2 ++ x0.toList)

/-- The bounded places of one joined root: its binding, and each measure of
a read of its version. -/
def joinPlace {σ : StateSetting} (j : String) (fork : State σ) (remaining : List (Nat × State σ))
    (acc : JoinPlaced σ) (rv : String × String) : JoinPlaced σ :=
  match acc.1.tyOf rv.2 with
  | some ty =>
    (measuredPlaces remaining rv.1 ty).foldl (measurePlace j fork remaining rv.1)
      (bindingPlace j fork remaining acc rv.1 ty)
  | none => acc

-- spec STATE-4 5260c867e79e3c33
/-- The places the join bounds, with their joined values: each binding whose
value is an integer or a truth value and whose remaining inputs pass
different versions, and each measure that some remaining input reads of the
read of a joined root's version along a path, the whole value among them,
whatever the root's type, of those `boundsPart` admits. Where every remaining input has at its end a value
of the place whose type's facts it holds with no condition (`readPlain`),
the join makes the place's joined value, the read of the joined version or
the measure of its read along the path; where some has none, it makes none,
and a fact or carried form of the fork that names the place's value there
gives no state form, the rule recording no bound of that place. A joined
value's type facts enter with no condition, so it must have a content at
each arrival [STATE-2's type row]: the input taken gives it one where that
input read the place on every path, and nothing gives one where it did not,
a consumed binding or a part the arrival does not have. -/
def joinPlaces {σ : StateSetting} (j : String) (fork : State σ) (remaining : List (Nat × State σ))
    (joined : List (String × String)) (st : State σ) : JoinPlaced σ :=
  joined.foldl (joinPlace j fork remaining) (st, [], [])

-- spec STATE-4 73dcbbad95f56c9a
-- spec STATE-4 5260c867e79e3c33
-- spec STATE-4 e533228f4eb94852
/-- The state at a join `j` before it bounds the parts of its joined values
(`join`), from the state where its inputs fork and each input's
state at its end. The inputs that remain (`joinRemaining`) give what they
share as it is and the rest under each input's literal (`joinBase`), so that
a valuation takes one of them, and none where every input is left out. A
root keeps its version where every remaining input passes that version, and
every other root takes a joined version (`joinVersions`). The places whose
inputs differ then get their joined values (`joinPlaces`), over which the
join records its bounds and carries its forms (`joinBounds`). A join splits
no case, and its joined versions are opened only by the one derivation,
which probes them. -/
def joinWhole (σ : StateSetting) (j : String) (fork : State σ) (inputs : List (State σ)) : State σ :=
  match liveInputs σ inputs with
  | [] => fork
  | (_, first) :: _ =>
    let remaining := joinRemaining σ inputs
    let joined := joinedRoots (liveInputs σ inputs) first
    let placed := joinPlaces j fork remaining joined
      (joinVersions j inputs joined (joinBase j fork inputs remaining (liveInputs σ inputs) first))
    if remaining.isEmpty then placed.1 else joinBounds σ j fork remaining placed.2.1 placed.2.2 placed.1

/-! ## The parts of a joined value -/

/-- The value a term is a part of, where the term is that value or a
selection of its fields and payloads, or a measure of one. -/
def Term.partOf : Term → Option String
  | .name x => some x
  | .field t _ => t.partOf
  | .payload t _ _ => t.partOf
  | .measure t _ => t.partOf
  | _ => none

/-- The path a term takes from the value it is a part of, and the measure at
its end. -/
def Term.partPath : Term → SPath × Option String
  | .field t f => ((t.partPath).1 ++ [.field f], none)
  | .payload t v f => ((t.partPath).1 ++ [.payload v f], none)
  | .measure t m => ((t.partPath).1, some m)
  | _ => ([], none)

/-- A part as the same part of another value. -/
def Term.reroot (y : String) : Term → Term
  | .name _ => .name y
  | .field t f => .field (t.reroot y) f
  | .payload t v f => .payload (t.reroot y) v f
  | .measure t m => .measure (t.reroot y) m
  | t => t

/-- The enum value and the variant whose payload a part of a value is in, none
for a part in no payload. A part of a payload that is in a payload has none
of the two answers, nor has one whose holder is no value a name names, since
a bound's route names its value. -/
def Term.holder? : Term → Option (Option (String × String))
  | .name _ => some none
  | .field t _ => t.holder?
  | .measure t _ => t.holder?
  | .payload (.name x) v _ => some (some (x, v))
  | _ => none

/-- A part of a joined value that a node names: the read of a version along a
path, or a measure of that read. -/
abbrev PartKey := SPath × Option String

/-- Whether a path takes fields alone. -/
def SPath.fieldsOnly (p : SPath) : Bool :=
  p.subscripts.isEmpty && p.all fun
    | .field _ => true
    | _ => false

namespace State

variable {σ : StateSetting}

/-- The parts of a version that a state's nodes name: its whole value, its
reads along fields, and the measures of each. -/
def partsOfVer (st : State σ) (ver : String) : List PartKey :=
  ([], none) :: (st.nodes.filterMap (fun n =>
    match n.kind with
    | .val (.read u p) => if u == ver && !p.isEmpty && p.fieldsOnly then some (p, none) else none
    | _ => none) ++
    (st.measuresOfVer ver).filterMap fun (p, m) => if p.fieldsOnly then some (p, some m) else none)

/-- The value a state names that is a part of a version. -/
def partAt? (st : State σ) (ver : String) : PartKey → Option String
  | (p, none) =>
    if p.isEmpty then st.valueOf ver
    else (st.nodes.find? fun n =>
      match n.kind with
      | .val (.read u q) => u == ver && q == p
      | _ => false).map (·.name)
  | (p, some m) => st.measureAt? ver p m

/-- Whether a value is made by a join: a read of a joined version, or a
measure of one. -/
def joinMade (st : State σ) (x : String) : Bool :=
  let read := fun y =>
    match st.node? y with
    | some ⟨_, .val (.read u _), _⟩ =>
      match st.node? u with
      | some ⟨_, .ver (.joined _ _), _⟩ => true
      | _ => false
    | _ => false
  read x ||
    match st.node? x with
    | some ⟨_, .val (.measure y _), _⟩ => read y
    | _ => false

-- spec STATE-4 b7bbd941d7e6f331
/-- Whether a value may hold a variant: a value built as another variant does
not, nor does one that a fact of the state with no condition selects as
another. A value a join made may hold every variant here, so an input that
STATE-4 leaves out for such a value is kept, and its bound is no lower. -/
def mayHold (st : State σ) (x variant : String) : Bool :=
  !(st.facts.any fun f => f.plain &&
    match f.stated with
    | .rel (.isV (.name y) false w) => y == x && w != variant
    | _ => false) &&
  match st.node? x with
  | some ⟨_, .val (.construct tag _), ty⟩ =>
    !st.readPlain x || (match σ.variants ty with
      | some vs => indexIn variant vs == some tag
      | none => true)
  | _ => true

end State

/-- A candidate form over the parts of a joined value, with the enum value
and the variant that the bound of a payload's part is under. -/
structure PartForm where
  F : Lin
  route : Option (String × String)

/-- A joined version of a state with the version each input passes and its
type. -/
abbrev JoinedVer (σ : StateSetting) := String × List String × σ.Ty

/-- The joined versions a join made that some root has. -/
def joinedVers {σ : StateSetting} (j : String) (st : State σ) : List (JoinedVer σ) :=
  st.roots.filterMap fun (_, ver) =>
    match st.node? ver with
    | some ⟨_, .ver (.joined j' ins), ty⟩ => if j' == j then some (ver, ins, ty) else none
    | _ => none

/-- One part of a joined version placed: the value the state names, or a new
read of the version where the part is none. -/
def placePart {σ : StateSetting} (ver : String) (acc : State σ × List (PartKey × String)) (k : PartKey) :
    State σ × List (PartKey × String) :=
  if k.1.subscripts.isEmpty then
    match acc.1.partAt? ver k with
    | some v => (acc.1, acc.2 ++ [(k, v)])
    | none =>
      match k.2, (acc.1.tyOf ver).bind fun ty => pathTy σ ty k.1 with
      | none, some t =>
        let x := acc.1.unused (ver ++ SPath.key k.1 ++ " part")
        if acc.1.fresh x && acc.1.isVer ver then
          (acc.1.addNode x (.val (.read ver k.1)) t, acc.2 ++ [(k, x)])
        else acc
      | _, _ => acc
  else acc

/-- The values an input passes for the placed parts of a joined version,
each with the joined one. -/
def partEnds {σ : StateSetting} (T st : State σ) (ins : List String) (ty : σ.Ty) (i : Nat)
    (placed : List (PartKey × String)) : List (String × String) :=
  match ins[i]? with
  | some u =>
    if (st.tyOf u).any (σ.sameTy ty) then
      placed.filterMap fun (k, v) => (st.partAt? u k).bind fun e =>
        match st.tyOf e, T.tyOf v with
        | some a, some b => if σ.sameTy a b then some (e, v) else none
        | _, _ => none
    else []
  | none => []

/-- The input's part in place of a joined one, a literal as the constant it
is. -/
def partPassed {σ : StateSetting} (st : State σ) (ends : List (String × String)) (t : Term) : Term :=
  match t.partOf.bind fun v => ends.find? (·.2 == v) with
  | some (e, _) =>
    match t with
    | .name _ => if st.readPlain e then st.termOf e else .name e
    | _ => t.reroot e
  | none => t

-- spec STATE-4 02650aa28078f218
/-- What stands for another part's value in a pair form of a part under
`route`: the first part in order that the input passes the value for, among
those in no payload and those in the payload `route` names, of the parts the
join bounds (`bounds`). -/
def pairAtom (bounds : Term → Bool) (ends : List (String × String)) (route : Option (String × String)) (q : Term) :
    Option Term :=
  ends.findSome? fun p =>
    if q.partOf == some p.1 && bounds (q.reroot p.2) then
      match (q.reroot p.2).holder? with
      | some h => if h.isNone || h == route then some (q.reroot p.2) else none
      | none => none
    else none

-- spec STATE-4 000c3045234971bf
-- spec STATE-4 02650aa28078f218
/-- The relative and the pair form that one comparison an input states gives
the part `t`, whose value there the comparison names with the coefficient `c`
beside the atoms `others`. The relative form keeps the others, each a value
that exists at the fork and that no join made (`existing`); the pair form
has the part that passes it in place of at least one of them. -/
def relatedForms (bounds : Term → Bool) (ends : List (String × String)) (existing : Term → Bool)
    (route : Option (String × String)) (t : Term) (c : Int) (others : List (Term × Int)) : List PartForm :=
  if (c == 1 || c == -1) && !others.isEmpty then
    let paired := others.map fun q => (pairAtom bounds ends route q.1, q)
    (if others.all fun q => existing q.1 then [{ F := { terms := (t, c) :: others }, route }] else []) ++
      if (paired.any fun s => s.1.isSome) && paired.all fun s => s.1.isSome || existing s.2.1 then
        [{ F := { terms := (t, c) :: paired.map fun s => (s.1.getD s.2.1, s.2.2) }, route }]
      else []
  else []

-- spec STATE-4 26ca069a9c398377
-- spec STATE-4 98713d0603ac465f
/-- The forms an input gives the parts of a joined value, from each fact it
states with no condition, and for a part in a payload also from those it
states of the value it passes for the holder under the part's variant: `v`
and `-v` for each part the fact names, and the relative and the pair forms
of each comparison the fact states (`relatedForms`). Where an input passes
one value for several parts, each of them gets its forms. A part no fact of
any input names has its type's range alone, which records nothing. A measure
that `joinBounds` bounds (`whole`) has its interval forms there. The state
gives a construction's field a read of its own, so a fact of the value the
field was built of names no part. No part past those the join bounds
(`bounds`) has a form or stands in one. -/
def partForms (σ : StateSetting) (fork st : State σ) (bounds : Term → Bool) (ends : List (String × String))
    (whole : List String) : List PartForm :=
  let existing := fun (q : Term) => q.names.all fun x =>
    (fork.has x && !fork.joinMade x) || ((σ.constant x).isSome && !fork.has x)
  (st.facts.filter (·.cond.isEmpty)).flatMap fun f =>
    match f.stated with
    | .rel r =>
      (r.asBounds σ.toRelSetting).flatMap fun l => l.terms.flatMap fun p => ends.flatMap fun s =>
        if p.1.partOf == some s.1 && bounds (p.1.reroot s.2) then
          match p.1.holder?, (p.1.reroot s.2).holder? with
          | some passed, some route =>
            if f.route.isNone || f.route == passed then
              let t := p.1.reroot s.2
              (if whole.any fun v => t.beq (.name v) then []
                else [{ F := { terms := [(t, 1)] }, route }, { F := { terms := [(t, -1)] }, route }]) ++
                relatedForms bounds ends existing route t p.2 (l.terms.filter fun q => !q.1.beq p.1)
            else []
          | _, _ => []
        else []
    | _ => []

/-- The forms, each once. -/
def oncePart (fs : List PartForm) : List PartForm :=
  fs.foldl (fun acc f => if acc.any fun g => g.route == f.route && g.F.sameAtoms f.F then acc else acc ++ [f]) []

-- spec STATE-4 b7bbd941d7e6f331
/-- Whether an input is one that a form is bounded over: every input for a
form of parts outside a payload, and for a payload's the inputs whose value
of the holder may hold the variant. -/
def partInput {σ : StateSetting} (st : State σ) (ends : List (String × String)) (f : PartForm) : Bool :=
  f.route.all fun (v, variant) => (ends.find? (·.2 == v)).all fun (e, _) => st.mayHold e variant

-- spec STATE-4 60b0e5250d981fd1
-- spec STATE-4 b7bbd941d7e6f331
/-- An input's supremum of a form over parts, as `inputSup` gives one, among
its facts those it states of its value of the holder where that value holds
the variant. It has none where it has no value for a part the form names. A
selection from a value is no value a name names, and gets no range of its
type here, so the supremum is never below the rule's. -/
def partSup (σ : StateSetting) (st : State σ) (ends : List (String × String)) (f : PartForm) : Option Int :=
  if f.F.terms.all fun p =>
      (p.1.partOf.bind fun v => ends.find? (·.2 == v)).isSome ||
        p.1.names.all (fun y => st.isVal y || ((σ.constant y).isSome && !st.has y)) then
    let Fi := (Lin.mapAtoms (partPassed st ends) f.F).toTerm
    let route := f.route.bind fun (v, variant) => (ends.find? (·.2 == v)).map fun p => (p.1, variant)
    let rels := fun (keep : Fact → Bool) =>
      (st.facts.filter fun g => g.cond.isEmpty && (g.route.isNone || g.route == route) && keep g).filterMap fun g =>
        match g.stated with
        | .rel r => some r
        | _ => none
    let near := connected (rels fun g => g.source != FactSource.join)
      (rels fun g => g.source == FactSource.join) Fi.names
    σ.theorySup (near.2 ++ rangeRels σ st (near.1.filter st.isVal)) Fi
  else none

/-- The greatest value the ranges of the types of a form's parts and values
give the form. -/
def partTop (σ : StateSetting) (st : State σ) (F : Lin) : Option Int :=
  F.terms.foldl (fun (acc : Option Int) p =>
    acc.bind fun top => ((typeOf σ.toRelSetting st.tyOf p.1).bind σ.range).map fun (lo, hi) =>
      top + p.2 * (if p.2 > 0 then hi else lo)) (some F.k)

-- spec STATE-4 60b0e5250d981fd1
/-- The bound a join records of a form over parts: the greatest of the
suprema of the inputs it is bounded over, where each of them has one and it
is below what the ranges of the types give the form. -/
def partBound (σ : StateSetting) (T : State σ) (inputs : List (State σ × List (String × String))) (f : PartForm) :
    Option Int :=
  match ((inputs.filter fun s => partInput s.1 s.2 f).map fun s => partSup σ s.1 s.2 f).mapM id with
  | some (c :: cs) =>
    let c := cs.foldl max c
    match partTop σ T f.F with
    | some top => if c < top then some c else none
    | none => some c
  | _ => none

/-- The place of each step of a path among its type's fields as declared. -/
def partRank (σ : StateSetting) : σ.Ty → SPath → List Nat
  | ty, .field f :: rest =>
    match σ.field ty f with
    | some (i, t) => i :: partRank σ t rest
    | none => []
  | _, _ => []

/-- Whether one list of numbers is at or before another, step by step. -/
def rankLe : List Nat → List Nat → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => decide (a < b) || (a == b && rankLe as bs)

-- spec STATE-4 26ca069a9c398377
/-- A part put in its place in the order of the parts, which is that of their
paths. No two measures are one value, so the order between them decides
nothing. -/
def insertPart (σ : StateSetting) (ty : σ.Ty) (k : PartKey) : List PartKey → List PartKey
  | [] => [k]
  | k' :: ks =>
    if rankLe (partRank σ ty k.1) (partRank σ ty k'.1) then k :: k' :: ks else k' :: insertPart σ ty k ks

/-- The parts of a joined version that some input's nodes name, of those the
join bounds, in order and placed. -/
def verPlaced {σ : StateSetting} (remaining : List (Nat × State σ)) (st : State σ) (ver : JoinedVer σ) :
    State σ × List (PartKey × String) :=
  ((((remaining.flatMap fun p => (ver.2.1[p.1]?.map p.2.partsOfVer).getD []).filter fun k =>
      σ.boundsPart ver.2.2 k.1 k.2).eraseDups).foldr
    (insertPart σ ver.2.2) []).foldl (placePart ver.1) (st, [])

/-- The inputs, each with the values it passes for the placed parts. -/
def verInputs {σ : StateSetting} (remaining : List (Nat × State σ)) (ver : JoinedVer σ)
    (placed : State σ × List (PartKey × String)) : List (State σ × List (String × String)) :=
  remaining.map fun p => (p.2, partEnds placed.1 p.2 ver.2.1 ver.2.2 p.1 placed.2)

/-- Whether a join bounds the part a term reads of the value of a placed part
of a joined version. -/
def placedBounds {σ : StateSetting} (ver : JoinedVer σ) (placed : List (PartKey × String)) (t : Term) : Bool :=
  (t.partOf.bind fun v => placed.find? (·.2 == v)).any fun k =>
    σ.boundsPart ver.2.2 (k.1.1 ++ t.partPath.1) (k.1.2.orElse fun _ => t.partPath.2)

-- spec STATE-4 60b0e5250d981fd1
/-- The bounds of the parts of a joined version. An integer binding is no part
of a value, and has its forms in `joinForms` alone. -/
def verBounds (σ : StateSetting) (fork : State σ) (remaining : List (Nat × State σ)) (ver : JoinedVer σ)
    (placed : State σ × List (PartKey × String)) : List (PartForm × Int) :=
  let whole := placed.2.filterMap fun p => if p.1.2.isSome then some p.2 else none
  let inputs := verInputs remaining ver placed
  (if σ.isInteger ver.2.2 then []
    else oncePart (inputs.flatMap fun s => partForms σ fork s.1 (placedBounds ver placed.2) s.2 whole)).filterMap fun f =>
    (partBound σ placed.1 inputs f).map fun c => (f, c)

/-- The state with one bound of a part. -/
def addPart {σ : StateSetting} (ver : String) (st : State σ) (b : (PartForm × Int) × Nat) : State σ :=
  st.addRead s!"{ver} parts {b.2}" [] (.rel (.cmp .le b.1.1.F.toTerm (.lit 128 true b.1.2))) .join b.1.1.route

-- spec STATE-4 5260c867e79e3c33
-- spec STATE-4 60b0e5250d981fd1
/-- The state with the bounds of the parts of one joined version, a payload's
under the variant that has it. Where there are none the parts are not
read. -/
def verParts (σ : StateSetting) (fork : State σ) (remaining : List (Nat × State σ)) (st : State σ)
    (ver : JoinedVer σ) : State σ :=
  if (verBounds σ fork remaining ver (verPlaced remaining st ver)).isEmpty then st
  else (verBounds σ fork remaining ver (verPlaced remaining st ver)).zipIdx.foldl (addPart ver.1)
    (verPlaced remaining st ver).1

-- spec STATE-4 73dcbbad95f56c9a
-- spec STATE-4 5260c867e79e3c33
/-- The state at a join `j`, any point other than a loop header that two or
more edges reach: the joined versions and values with their bounds
(`joinWhole`), and then the bounds of the parts of the joined values. -/
def join (σ : StateSetting) (j : String) (fork : State σ) (inputs : List (State σ)) : State σ :=
  (joinedVers j (joinWhole σ j fork inputs)).foldl (verParts σ fork (joinRemaining σ inputs))
    (joinWhole σ j fork inputs)

/-- Whether two relations are written identically. -/
def Rel.same : Rel → Rel → Bool
  | .truth1 k a, .truth1 k' a' => k == k' && Rel.same a a'
  | .truth2 k a b, .truth2 k' a' b' => k == k' && Rel.same a a' && Rel.same b b'
  | .cmp op a b, .cmp op' a' b' => op == op' && a.beq a' && b.beq b'
  | .defined q a b, .defined q' a' b' => q == q' && a.beq a' && b.beq b'
  | .isV t n v, .isV t' n' v' => t.beq t' && n == n' && v == v'
  | .paired a b, .paired a' b' => a.beq a' && b.beq b'
  | .unchanged t, .unchanged t' => t.beq t'
  | .bare t, .bare t' => t.beq t'
  | _, _ => false

def FormalReads.same (a b : FormalReads) : Bool :=
  a.parameter == b.parameter && a.capture == b.capture && a.mode == b.mode && a.params == b.params &&
    a.byValue == b.byValue && a.result == b.result && a.reads == b.reads && a.writes == b.writes &&
    State.listSame ReadUse.same a.requirements b.requirements &&
    State.listSame ReadUse.same a.postconditions b.postconditions

def State.sameFormals {σ : StateSetting} (a b : State σ) : Bool :=
  State.listSame (fun (x y : String × FormalReads) => x.1 == y.1 && x.2.same y.2) a.known b.known

/-- Whether two clauses are written identically. -/
def Stated.same : Stated → Stated → Bool
  | .rel r, .rel r' => r.same r'
  | .range c, .range c' =>
    c.name == c'.name &&
      State.listSame (fun (b b' : Binder) => b.var == b'.var && b.lo.beq b'.lo && b.hi.beq b'.hi) c.binders c'.binders &&
      State.listSame Rel.same c.guards c'.guards && State.listSame Rel.same c.concl c'.concl
  | _, _ => false

/-- Whether two facts are one. -/
def Fact.same (f g : Fact) : Bool :=
  f.id == g.id && f.cond == g.cond && f.stated.same g.stated && f.source == g.source && f.route == g.route

/-- Whether two nodes are one: one name, one form and one type. -/
def SNode.same {σ : StateSetting} (n m : SNode σ) : Bool :=
  n.name == m.name && n.kind == m.kind && σ.sameTy n.ty m.ty

/-- Whether a condition names a join. -/
def condNamesJoin (c : Cond) (j : String) : Bool :=
  c.any (·.join == j)

/-- Whether a node names a join: as a joined version's join, or in the
condition of a conditional version, of a reference's path or of the path of a
table row's operand. -/
def SNode.namesJoin {σ : StateSetting} (n : SNode σ) (j : String) : Bool :=
  match n.kind with
  | .ver (.joined j' _) => j' == j
  | .ver (.cond c _ _ _) => condNamesJoin c j
  | .val (.refRead reads selection) =>
    selection.namesJoin j || reads.any fun r => condNamesJoin r.target.cond j
  | .val (.guarded ts _) | .val (.summary ts) | .val (.ref ts) => ts.any fun t => condNamesJoin t.cond j
  | .val (.handed call) => call.targets.any fun t => condNamesJoin t.target.cond j
  | .ver (.stored _ call _ t) =>
    condNamesJoin t.target.cond j || call.targets.any fun t => condNamesJoin t.target.cond j
  | _ => false

namespace State

variable {σ : StateSetting}

/-- Whether a state names a join: in a join it records, in a condition of a
join, a fact or a node, or as a joined version's join. -/
def namesJoin (st : State σ) (j : String) : Bool :=
  st.joins.any (fun e => e.2.1 == j || condNamesJoin e.1 j) || st.facts.any (fun f => condNamesJoin f.cond j) ||
    st.nodes.any fun n => n.namesJoin j

end State

-- spec STATE-4 73dcbbad95f56c9a
/-- Whether a join's inputs are formed for it: there is an input; each
input extends the fork's nodes and retains its facts, carried forms and
join choices. Nodes, facts, joins, aliases and carried
forms of one name in two inputs are one; two inputs give a root they share versions of one
type; no input names the join, in a join, a condition or a joined version;
no input has a node, a fact or a carried form of a name the join gives what it
makes, each of which begins with the join's name; no node of the fork is an
alias there, as in a well-formed state, so that the value it gives a place is
a node; what an input has beyond the fork names no root's version at the
function's entry, which would start a comparison with the entry store that
the input taken does not make; each measure an input names is a `u64`
[MSR-1], the type the join gives a joined measure; and no input names the
whole value of a version of a root a range formal projects, or a measure of a
read of it, as `readInto` reads such a root only at an element, by its
capture. The join of no inputs is the fork, while STATE-4's join is a point
two or more edges reach; one input is enough for every statement of part
L8. -/
def joinFormed {σ : StateSetting} (j : String) (fork : State σ) (inputs : List (State σ)) : Bool :=
  !inputs.isEmpty && !State.madeByTransfer (j ++ " ") &&
    fork.aliases.all (fun a => !fork.has a.1) &&
    inputs.all (fun s => s.sameFormals fork && noRepeat (s.roots.map (·.1)) &&
      s.aliases.all (fun a => !a.1.startsWith (j ++ " "))) &&
    inputs.all (fun s => fork.facts.all (fun f => s.facts.any (Fact.same f)) &&
      fork.carried.all (fun c => s.carried.any fun d => c.id == d.id && c.rel.same d.rel) &&
      fork.joins.all (fun e => s.joins.contains e)) &&
    inputs.all (fun s => State.listSame SNode.same (s.nodes.drop (s.nodes.length - fork.nodes.length)) fork.nodes) &&
    inputs.all (fun s => inputs.all fun t =>
      (s.nodes.take (s.nodes.length - fork.nodes.length)).all (fun n => (t.node? n.name).all (SNode.same n)) &&
      s.facts.all (fun f => (t.facts.find? (·.id == f.id)).all (Fact.same f)) &&
      s.joins.all (fun e => (t.joins.find? (·.2.1 == e.2.1)).all (· == e)) &&
      s.aliases.all (fun p => !t.has p.1 && (t.aliases.lookup p.1).all (· == p.2)) &&
      s.carried.all (fun c => (t.carried.find? (·.id == c.id)).all fun d => d.rel.same c.rel) &&
      s.roots.all (fun p => (t.rootVer p.1).all fun ver' =>
        s.isVer p.2 && t.isVer ver' &&
        match s.tyOf p.2, t.tyOf ver' with
        | some a, some b => σ.sameTy a b
        | _, _ => false)) &&
    inputs.all (fun s => !s.namesJoin j && s.nodes.all fun n => !n.name.startsWith (j ++ " ")) &&
    inputs.all (fun s => s.facts.all (fun f => !f.id.startsWith (j ++ " ")) &&
      s.carried.all (fun c => !c.id.startsWith (j ++ " "))) &&
    inputs.all (fun s => (s.nodes.take (s.nodes.length - fork.nodes.length)).all fun n =>
      !n.name.startsWith (entryVerName "")) &&
    inputs.all (fun s => s.nodes.all fun n =>
      match n.kind with
      | .val (.measure _ _) => σ.sameTy n.ty (σ.int 64 false)
      | _ => true) &&
    inputs.all (fun s => s.roots.all fun (r, ver) =>
      (s.projectionOf r).isNone || ((s.valueOf ver).isNone && (s.measuresOfVer ver).isEmpty))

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

-- spec STATE-5 a081006d90c43c8e
/-- What a loop's header is given: its name, each root and the place a step
on some path from the header to a next-header input may change, the next
inputs being the end of the loop's body and each edge that continues this
loop, and a step only on paths that leave the loop and reach no next-header
input changing nothing here; each reference root's summary [REF-1]; its
counted binder; and its invariants in written order. -/
structure HeaderInfo where
  name : String
  writes : List (String × ChangedPlace)
  summaries : List (String × List RefTarget) := []
  counted : Option Counted := none
  invariants : List HeaderInvariant := []

/-- The summary value is distinct from the version that holds it. -/
def HeaderInfo.summaryName (h : HeaderInfo) (r : String) : String :=
  h.name ++ " " ++ r ++ " summary"

/-- What a header invariant states. -/
def HeaderInvariant.stated : HeaderInvariant → Stated
  | .rel _ r => .rel r
  | .range c => .range c

/-- A summarized binding gets its version from the summary, including
when the write list also records the rebinding. -/
def HeaderInfo.overlayRoots (h : HeaderInfo) : List String :=
  (h.writes.map (·.1)).eraseDups.filter fun r => !h.summaries.any (·.1 == r)

/-- The step appended by a range formation, as in StepR.tag. A formal
starts at its own referent root. No endpoint or binding name enters this key. -/
def Capture.steps : Capture → List RangeStep
  | .interval .. => [.range]
  | .page .. => [.page]
  | .segment .. => [.segment]
  | .all => [.segAll]
  | .formal _ | .plain | .element .. => []

def RangeStep.key : RangeStep → String
  | .range => "@range"
  | .page => "@page"
  | .segment => "@segment"
  | .segAll => "@segAll"
  | .cover => "@**"

/-- Process older nodes first, sharing each parent's distinct paths
across all its uses. A join unions already resolved paths. Only an
interval can extend a parent, so each path consists of a stored prefix
and at most one additional range step per node. -/
def State.selectorPaths {σ : StateSetting} (st : State σ)
    (holds : Cond → Bool) (take : RefTarget → Bool) : List (String × List (List RangeStep)) :=
  st.nodes.foldr (fun node (memo : List (String × List (List RangeStep))) =>
    let get := fun x => (memo.lookup (st.canon x)).getD []
    let extend := fun (t : RefTarget) =>
      if t.capture.mode?.isNone || !take t then [] else
      let prefixes := match t.parentSteps, t.capture.parent? with
        | some steps, _ => [steps]
        | none, some parent => get parent
        | none, none => [[]]
      prefixes.map fun pre => pre ++ t.capture.steps
    let paths := State.targetInputs node.kind (fun ts => ts.flatMap extend)
      (fun c x => if holds c then get x else [])
    if paths.isEmpty then memo else (node.name, paths.eraseDups) :: memo) []

/-- Resolve a batch with one parent table. Static allocation keeps
all alternatives. At an arrival, check both join inputs and enclosing
header choices on the source and every parent. Keep an empty group
for each unresolved source so formation checks every description. -/
def State.summaryGroups {σ : StateSetting} (st : State σ) (ts : List RefTarget)
    (arrival : Option (SValuation × List (String × Option Held)) := none) :
    List (List RefTarget) :=
  let holds := fun c => arrival.all fun (v, _) => v.holds c
  let take := fun t => arrival.all fun (v, memo) => RefTarget.selected v memo t
  let sources := ts.filter take
  let paths :=
    if sources.any (fun t => t.parentSteps.isNone && t.capture.parent?.isSome) then
      st.selectorPaths holds take
    else []
  sources.map fun t =>
    let t := { t with
      path := t.path.canonical st.canon
      capture := t.capture.canonical st.canon
      projection := t.projection.map st.canon
      choice := none }
    match t.parentSteps, t.capture.parent? with
    | none, some parent =>
      ((paths.lookup parent).getD []).map fun steps =>
        { t with parentSteps := some steps }
    | _, _ => [t]

/-- A live source uses the choices in the memo of its own state. -/
def State.summaryTargets {σ : StateSetting} (st : State σ) (ts : List RefTarget)
    (v : SValuation) (memo : List (String × Option Held)) : List RefTarget :=
  (st.summaryGroups ts (some (v, memo))).flatten

/-- REF-1 keys an ordinary captured index by its position in the shape.
Field and payload steps distinguish positions, earlier index values do not. -/
def HeaderInfo.indexPath (h : HeaderInfo) (r root : String) (path : SPath) : SPath :=
  let key := h.name ++ " index " ++ readComponent r ++ "@" ++ readComponent root
  (path.foldl (fun (acc : String × List SStep) step =>
    match step with
    | .index _ =>
      let k := acc.1 ++ "[]"
      (k, .index k :: acc.2)
    | s => (acc.1 ++ s.key, s :: acc.2)) (key, [])).2.reverse

def HeaderInfo.indices (h : HeaderInfo) : List String :=
  (h.summaries.flatMap fun (r, ts) => ts.flatMap fun t =>
    (h.indexPath r t.root t.path).subscripts).eraseDups

/-- A path below an element, each subscript named by its position after
`key`. -/
def SPath.indexed (key : String) (p : SPath) : SPath :=
  p.zipIdx.map fun (step, i) => match step with
    | .index _ => .index (key ++ " index " ++ toString i)
    | s => s

/-- Path to the final selector with all earlier indices converted. A place
below an element of a run has the steps to the run, then those from the
element, whose offsets are no part of its shape. -/
def HeaderInfo.pathKey (h : HeaderInfo) (r : String) (t : RefTarget) : String :=
  readComponent r ++ "@" ++ readComponent t.root ++
    "@" ++ readComponent (h.indexPath r t.root t.path).key ++
    String.join ((t.parentSteps.getD []).map RangeStep.key) ++
    (match t.capture with
     | .element _ below => "@" ++ readComponent (SPath.key (below.canonical fun _ => ""))
     | _ => "")

def HeaderInfo.selectorKey (h : HeaderInfo) (r : String) (t : RefTarget) : String :=
  h.name ++ " selector " ++ h.pathKey r t

def HeaderInfo.intervalAt (h : HeaderInfo) (r : String) (t : RefTarget)
    (mode : RangeMode) (parent : Bool) : Capture :=
  let key := h.selectorKey r t
  .interval mode (key ++ " range 0") (key ++ " range 1")
    (if parent then some (key ++ " parent") else none)

/-- Like StepR.atHeader, identify a terminal selector by its position
and give the two ends of a range different names. An incoming subrange
also supplies its earlier ordered capture, and an incoming element the capture
of the run it was selected through. -/
def HeaderInfo.captureAt (h : HeaderInfo) (r : String) (t : RefTarget) : Capture :=
  let key := h.selectorKey r t
  match t.capture with
  | .interval mode _ _ parent => h.intervalAt r t mode parent.isSome
  | .page _ => .page (key ++ " page 0")
  | .segment _ => .segment (key ++ " segment 0")
  | .element _ below => .element (key ++ " parent") (below.indexed key)
  | c => c

/-- Like Loc.atHeader, taking another cover keeps only the known
prefix. No projection below an earlier cover creates a nested one. -/
def RefTarget.rangeAnchor (t : RefTarget) : List RangeStep :=
  (t.parentSteps.getD [] ++ t.capture.steps).takeWhile (· != .cover)

def RefTarget.coverSteps (t : RefTarget) : List RangeStep := t.rangeAnchor ++ [.cover]

/-- A settled REF-1 cover includes its anchor. Reserve a separate
position for the final slice below it, irrespective of how many
intermediate slices an edge carries. Its parent and both endpoints
are inputs from this edge. -/
def HeaderInfo.expandShapes (h : HeaderInfo) (r : String) (sources : List RefTarget) : List RefTarget :=
  sources.flatMap fun source =>
    let t := { source with coversSlices := false }
    match source.coversSlices, t.capture.mode? with
    | true, some mode =>
      let tail := { t with parentSteps := some t.coverSteps }
      [t, { tail with capture := h.intervalAt r tail mode true }]
    | _, _ => [t]

/-- Reserve the shapes of every source, before choosing an arrival. -/
def HeaderInfo.shapes {σ : StateSetting} (h : HeaderInfo) (entering : State σ)
    (r : String) (ts : List RefTarget) : List RefTarget :=
  h.expandShapes r (entering.summaryGroups ts).flatten

/-- Numeric inputs and parent captures have different types. -/
def HeaderInfo.selectorNames {σ : StateSetting} (h : HeaderInfo) (entering : State σ)
    (r : String) (ts : List RefTarget) :
    List String × List String :=
  let cs := (h.shapes entering r ts).map (h.captureAt r)
  ((cs.flatMap Capture.positions).eraseDups, (cs.filterMap Capture.parent?).eraseDups)

/-- The type of a parent capture a header names: that of the reference an
incoming element was selected through, and that of the binding, `own`, for the
earlier selection of a slice. -/
def HeaderInfo.parentTy {σ : StateSetting} (h : HeaderInfo) (entering : State σ) (r : String) (ts : List RefTarget)
    (own : σ.Ty) (key : String) : σ.Ty :=
  ((h.shapes entering r ts).findSome? fun t => match t.capture with
    | .element parent _ => if (h.captureAt r t).parent? == some key then entering.tyOf parent else none
    | _ => none).getD own

/-- The source names of the operands and the order of the alternatives
are irrelevant to matching the incoming shape. -/
def Capture.key : Capture → String
  | .plain => "plain"
  | .formal .contiguous => "formal"
  | .formal .run => "formal run"
  | .interval mode _ _ parent =>
    (if mode == .run then "run" else "interval") ++ (if parent.isSome then " slice" else "")
  | .page .. => "page"
  | .segment .. => "segment"
  | .all => "all"
  | .element .. => "element"

def HeaderInfo.choiceName (h : HeaderInfo) (r : String) (t : RefTarget) : String :=
  h.name ++ " choice " ++ h.pathKey r t ++ "@" ++ t.capture.key ++
    (t.projection.map fun x => " projection " ++ readComponent x).getD ""

/-- Among enabled sources, prefer the exact static position. A further
re-slice can use only a cover whose range is a prefix of the incoming parent.
Only the identity is folded. The operands still name the incoming
nodes, including the immediate parent capture. -/
def HeaderInfo.arriving (h : HeaderInfo) (r : String) (enabledSources : List RefTarget)
    (t : RefTarget) : List RefTarget :=
  if enabledSources.any (fun s => h.choiceName r s == h.choiceName r t) then [t] else
  match t.capture.parent?, t.parentSteps with
  | some _, some steps =>
    let tails := enabledSources.filterMap fun s =>
      if s.coversSlices && s.root == t.root && s.capture.mode? == t.capture.mode? &&
          h.indexPath r s.root s.path == h.indexPath r t.root t.path &&
          s.projection == t.projection && s.rangeAnchor.isPrefixOf steps then
        some { t with parentSteps := some s.coverSteps }
      else none
    if tails.isEmpty then [t] else tails
  | _, _ => [t]

/-- Check the disjunction of the original guards when installing and
checking the choice. Publish one alternative per converted target. -/
def HeaderInfo.targets {σ : StateSetting} (h : HeaderInfo) (entering bases : State σ)
    (r : String) (ts : List RefTarget) : List RefTarget :=
  ((h.shapes entering r ts).map fun t =>
    { t with
      cond := []
      choice := some (h.choiceName r t)
      capture := h.captureAt r t
      path := h.indexPath r t.root t.path
      ver := (bases.rootVer t.root).getD t.ver }).eraseDups

def HeaderInfo.choiceNames {σ : StateSetting} (h : HeaderInfo) (entering : State σ)
    (r : String) (ts : List RefTarget) : List String :=
  ((h.shapes entering r ts).map (h.choiceName r)).eraseDups

def HeaderInfo.summaryInputNames {σ : StateSetting} (h : HeaderInfo) (entering : State σ)
    (r : String) (ts : List RefTarget) : List String :=
  let (positions, parents) := h.selectorNames entering r ts
  positions ++ parents ++ h.choiceNames entering r ts

/-- What a loop's invariants state, in written order. -/
def HeaderInfo.stated (h : HeaderInfo) : List Stated :=
  h.invariants.map HeaderInvariant.stated

/-- The names that read a counted loop's endpoints, which the header reads. -/
def HeaderInfo.endpoints (h : HeaderInfo) : List String :=
  h.counted.toList.flatMap fun b => [b.lower, b.upper]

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

-- spec STATE-5 3d121cdac1098a25
-- spec STATE-5 42c5538b0272151b
-- spec STATE-5 7249828fa74b2fcc
-- spec STATE-5 37e67becdcb3b070
-- spec STATE-5 3f713fde3b9ba3ad
/-- Make the backing versions before resolving any reference. A header
index is an opaque input, with no fact inherited from the entering index. -/
def headerBases {σ : StateSetting} (entering : State σ) (h : HeaderInfo) : State σ :=
  let written := h.overlayRoots
  let st := written.foldl (fun (st : State σ) r =>
    match st.rootVer r with
    | some ev =>
      match st.tyOf ev with
      | some ty =>
        let hv := h.name ++ " " ++ r
        let pats := (h.writes.filter (·.1 == r)).map (·.2)
        (st.addNode hv (.ver (.header ev pats (entering.projectionOf r).isSome)) ty).setRoot r hv
      | none => st
    | none => st) entering
  let addIndex := fun (s : State σ) key => s.addNode key (.val .own) (σ.int 64 false)
  h.summaries.foldl (fun st (r, ts) =>
    let (positions, parents) := h.selectorNames entering r ts
    let st := positions.foldl addIndex st
    match entering.versionType r [] with
    | none => st
    | some ty => parents.foldl (fun s key => s.addNode key (.val .own) (h.parentTy entering r ts ty key)) st)
    (h.indices.foldl addIndex st)

/-- The same nodes serve publication and the agreement judgment. -/
def headerSummaries {σ : StateSetting} (entering : State σ) (h : HeaderInfo) : State σ :=
  let bases := headerBases entering h
  h.summaries.foldl (fun (st : State σ) (r, ts) =>
    match (st.rootVer r).bind st.tyOf with
    | some ty =>
      let hv := h.name ++ " " ++ r
      let targets := h.targets entering bases r ts
      let st := (h.choiceNames entering r ts).foldl (fun st key => st.addNode key (.val .own) ty) st
      let st := st.addValue (h.summaryName r) (.summary targets) ty
      (st.addNode hv (.ver (.value (h.summaryName r))) ty).setRoot r hv
    | none => st) bases

-- spec STATE-5 4f714efee0dcc223
-- spec STATE-2 6948ca64e9bcc652
/-- A header combines the entering state, per-iteration versions and
summaries, and the counted binder and its endpoint facts. No fact of
a next-header input enters it. -/
def headerValues (σ : StateSetting) (derives : State σ → Obligation → Bool) (entering : State σ)
    (h : HeaderInfo) : State σ :=
  let st := headerSummaries entering h
  let st := match h.counted with
    | some b =>
      let (st, m) := st.valuesFor [b.lower, b.upper] (requests := some [])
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
  st

/-- Once the base batch is derived, publish its invariants over the
header's values. The loop's exits join as STATE-4 states. -/
def header (σ : StateSetting) (derives : State σ → Obligation → Bool) (entering : State σ)
    (h : HeaderInfo) : State σ :=
  let st := headerValues σ derives entering h
  if h.batch.all (derives (baseBatchState entering h)) then
    let ss := h.invariants.map HeaderInvariant.stated
    let (st, m) := st.valuesFor (ss.flatMap Stated.names).eraseDups (requests := some (ss.flatMap Stated.readUses))
    ss.zipIdx.foldl (fun st (s, i) => st.addMapped s!"{h.name} invariant {i}" s m .header) st
  else st

/-- Whether a loop's header is formed for the state on entering the loop and
its next-header inputs: the roots it writes are roots of the entering state or
its counted binder's, the roots it summarizes are roots of the entering state
and no formal's referent, each summary's targets read its roots, versions and
values, and its counted binder's endpoints are names in scope there whose roots
have one integer type, which the root of the binder's next value, no formal's
referent, has in each next-header input; the binder's root is no formal's
referent root, whose observations the state protects and no name reads
(`State.WellFormed`), and where the entering state does not have that root it
has no version at entry of it either, which the entry store would be compared
with, while where it has the root, its version there has the endpoints' type,
which the header's version of it has, so a name that reads the root keeps its
type; the binder's value and version are new to it, and no node of it has a
name the header gives what it makes, each of which begins with the header's
name; each next-header input gives each root of the entering state a version of
the type it has there; the loop's invariants read, in each next-header
input, the roots they read on entering the loop; and the entering state has
the root of each parameter a formal takes its capture or a position from, no
formal's referent, and each next-header input has that parameter's version at
entry where the entering state has it, at one type, so both observe the
referent at the same places. -/
def HeaderInfo.formedIn {σ : StateSetting} (h : HeaderInfo) (entering : State σ) (nexts : List (State σ)) :
    Bool :=
  let reads := ((h.invariants.flatMap fun i => i.stated.names).eraseDups).filter fun x =>
    (h.counted.map (·.name != x)).getD true
  let names := (h.stated.flatMap Stated.names).eraseDups
  let written := h.overlayRoots
  let versions := (written ++ h.summaries.map (·.1)).map fun r => h.name ++ " " ++ r
  let bases := headerBases entering h
  let captures := h.summaries.flatMap fun (r, ts) => h.summaryInputNames entering r ts
  let batch := versions ++ h.indices ++ captures ++ h.summaries.map (fun p => h.summaryName p.1) ++
    h.counted.toList.flatMap (fun b => [b.value, b.ver])
  noRepeat batch && batch.all entering.fresh &&
    h.counted.all (fun b => entering.known.all (·.1 != b.root)) &&
    entering.bindingsApart h.endpoints &&
    (baseBatchState entering h).bindingsApart names &&
    nexts.all (fun s => s.sameFormals entering && (nextBatchState s h).bindingsApart names &&
      (nextBatchState s h).bindingsApart h.endpoints) &&
    h.writes.all (fun w => (entering.versionType w.1 w.2.path).isSome ||
      ((entering.rootVer w.1).isNone && h.counted.any (·.root == w.1))) &&
    h.summaries.all (fun (r, ts) => ((entering.versionType r []).bind σ.referent).isSome &&
      (entering.formal? r).isNone && !ts.isEmpty && (entering.summaryGroups ts).all fun resolved =>
        !resolved.isEmpty && resolved.all fun t =>
          (!t.coversSlices || t.capture.mode?.isSome) &&
          (entering.versionType t.root t.path).isSome && entering.isVer t.ver &&
          t.path.subscripts.all entering.isVal && t.operands.all entering.isVal &&
          (t.capture.isRun || t.projection == entering.projectionOf t.root)) &&
    h.summaries.all (fun (r, ts) => (h.targets entering bases r ts).all fun t =>
      bases.rootVer t.root == some t.ver && bases.isVer t.ver && bases.capturePath t.root t.path &&
        t.capture.operands.all bases.isVal && (t.capture.isRun ||
          (entering.versionType r []).any fun ref => bases.placeFormed t ref)) &&
    (match h.counted with
     | some b =>
       ((entering.rootVer b.root).isSome || !entering.has (entryVerName b.root)) &&
       (match (entering.names.lookup b.lower).bind (entering.versionType · []),
         (entering.names.lookup b.upper).bind (entering.versionType · []) with
       | some lo, some hi => (σ.range lo).isSome && σ.sameTy lo hi &&
         (entering.versionType b.root []).all (σ.sameTy lo) &&
         nexts.all fun s => (s.formal? b.next).isNone && (s.versionType b.next []).any (σ.sameTy lo)
       | _, _ => false)
     | none => true) &&
    entering.nodes.all (fun n => !n.name.startsWith (h.name ++ " ")) &&
    nexts.all (fun s => entering.roots.all fun (r, ver) =>
      match s.rootVer r, entering.tyOf ver with
      | some ver', some ty => entering.isVer ver && s.isVer ver' && (s.tyOf ver').any (σ.sameTy ty)
      | _, _ => false) &&
    nexts.all (fun s => reads.all fun x => s.names.lookup x == entering.names.lookup x) &&
    entering.known.all (fun (_, d) => (d.parameter :: d.params).all fun x =>
      (entering.rootVer x).isSome && (entering.formal? x).isNone &&
        nexts.all fun s => match entering.tyOf (entryVerName x), s.tyOf (entryVerName x) with
          | some a, some b => σ.sameTy a b
          | none, none => true
          | _, _ => false)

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
