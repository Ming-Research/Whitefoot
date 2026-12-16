import Whitefoot.State

/-!
# The sources of facts and the entry state (STATE-2, STATE-3, STATE-6)

A fact enters the state only from a row of STATE-2's table: each definition
here forms one row's fact where that row says it enters, and `Act` is every
step of a state a program point's symbolic code may take, each by one of
them. A relation written over the names a point reads (a requirement, a
postcondition, an invariant) becomes a fact over the state's values by
`Stated.toValues`, each name standing for the value its root holds there.
The facts of a join, a loop header and a call are `StateJoin.lean`'s and
`StateCall.lean`'s.
-/

namespace Kernel

-- spec STATE-2 6cf37f4ca4a68aec
/-- STATE-2's type row: wherever a value is read, it lies in its type's
range: an integer from the type's least to its greatest value, and a value
whose type has variants holds one of them. -/
def typeFacts (σ : StateSetting) (x : String) (ty : σ.Ty) : List Stated :=
  match σ.range ty, σ.variants ty with
  | some (lo, hi), _ =>
    [.rel (.cmp .le (.lit 128 true lo) (.name x)), .rel (.cmp .le (.name x) (.lit 128 true hi))]
  | none, some (v :: vs) =>
    [.rel (vs.foldl (fun r w => .truth2 .bor r (.isV (.name x) false w)) (.isV (.name x) false v))]
  | _, _ => []

namespace State

variable {σ : StateSetting}

-- spec STATE-2 6cf37f4ca4a68aec
/-- A value enters the state where it is read, with its type's facts. -/
def addValue (st : State σ) (name : String) (v : SVal) (ty : σ.Ty) : State σ :=
  if st.has name then st
  else
    let st := st.addNode name (.val v) ty
    (typeFacts σ name ty).zipIdx.foldl (fun st (s, i) => st.addFact s!"{name}:type{i}" [] s .type) st

/-- The offsets a path captures are values [STATE-3]. A repeated read may
give an offset a new name without adding a node for it. -/
def canonPath (st : State σ) (path : SPath) : SPath :=
  path.map fun
    | .index i => .index (st.canon i)
    | s => s

-- spec STATE-3 18d539ec46601c5f
-- spec STATE-3 9527736e58931a98
/-- The read of a version along a path, named `name`. The read of a whole
version that holds a written value is that value, and the read of one
version along one path is one value, so `name` then names the older value
again; a new read, being a read, gets its type's facts [STATE-2]. -/
def readVer (st : State σ) (name ver : String) (path : SPath) : State σ :=
  let path := st.canonPath path
  match path, st.node? ver with
  | [], some ⟨_, .ver (.value x), _⟩ => st.alias name x
  | _, some n =>
    let same := st.nodes.find? fun m =>
      match m.kind with
      | .val (.read u q) => u == ver && q == path
      | _ => false
    match same with
    | some m => st.alias name m.name
    | none =>
      match pathTy σ n.ty path with
      | some ty => st.addValue name (.read ver path) ty
      | none => st
  | _, none => st

-- spec STATE-3 18d539ec46601c5f
/-- The value of a place, named `name`: the read of its root's version along
its path. -/
def readInto (st : State σ) (name root : String) (path : SPath) : State σ :=
  match st.rootVer root with
  | some ver => st.readVer name ver path
  | none => st

-- spec STATE-2 b9a36ec5455ea8a4
-- spec STATE-3 9527736e58931a98
/-- An application of an operation table row, its result named `name`, at
the step that applies it: the row's result facts at its operands. The
result of one row at operands that are one is one value, so `name` then
names the older result. -/
def applyRow (st : State σ) (name r : String) (args : List String) (ty : σ.Ty) : State σ :=
  let args := args.map st.canon
  let same := st.nodes.find? fun m =>
    match m.kind with
    | .val (.row s ys) => s == r && ys == args
    | _ => false
  match same with
  | some m => st.alias name m.name
  | none =>
    let st := st.addValue name (.row r args) ty
    (σ.rowFacts r (args.map st.termOf) (.name name)).zipIdx.foldl
      (fun st (f, i) => st.addFact s!"{name}:row{i}" [] (.rel f) .row) st

-- spec STATE-2 c14eb6946a052f7a
/-- A read of a measure of a value, named `name`: what the measure's
Measures cell states of it in every state. -/
def measureRead (st : State σ) (name x m : String) : State σ :=
  let x := st.canon x
  match st.tyOf x with
  | some ty =>
    let st := st.addValue name (.measure x m) (σ.int 64 false)
    (σ.measureFacts ty m (st.termOf x) (.name name)).zipIdx.foldl
      (fun st (f, i) => st.addFact s!"{name}:measure{i}" [] (.rel f) .measure) st
  | none => st

/-- The root of a named constant. -/
def constRootName (c : String) : String := "const " ++ c

-- spec STATE-3 07da4b4908c7ca6a
/-- A constant's root holds at every point the one version its declaration
gives, a version with no cases whose content is the constant's value. -/
def constRoot (st : State σ) (c : String) : State σ :=
  let r := constRootName c
  match st.rootVer r, σ.constant c with
  | none, some (ty, _) => (st.addNode ("K " ++ c) (.ver .base) ty).setRoot r ("K " ++ c)
  | _, _ => st

-- spec STATE-2 3c91f8b15918dd0d
/-- A read of a constant, named `name`: the read of its root's one version,
and that it lies between the least and the greatest integer its declaration
gives at the positions the read may select. -/
def constRead (st : State σ) (name c : String) : State σ :=
  let st := (st.constRoot c).readInto name (constRootName c) []
  match σ.constBounds c with
  | some (lo, hi) =>
    let x := st.canon name
    let st := st.addFact s!"{name}:const0" [] (.rel (.cmp .le (.lit 128 true lo) (.name x))) .constant
    st.addFact s!"{name}:const1" [] (.rel (.cmp .le (.name x) (.lit 128 true hi))) .constant
  | none => st

-- spec STATE-2 bbc481745a3eb4c7
/-- A reference's formation, its value named `name`: the path of a root's
current version, and, where the formation captures an extent, that the
length of the reference it forms is that extent. -/
def formRef (st : State σ) (name root : String) (path : SPath) (ty : σ.Ty) (extent : Option Term) :
    State σ :=
  match st.rootVer root with
  | some ver =>
    let st := st.addValue name (.ref [{ cond := [], root, ver, path := st.canonPath path }]) ty
    match extent with
    | some e => st.addFact s!"{name}:formation" [] (.rel (.cmp .eq (.measure (.deref (.name name)) "len") e)) .formation
    | none => st
  | none => st

-- spec STATE-3 711c05229c6e3288
/-- The referent of a payload binder that a selection binds through a
reference: the read of the scrutinee's version along the scrutinee's path
followed by the arm's payload step, as each path of the scrutinee
reference names it. -/
def payloadRef (st : State σ) (name scrutinee variant field : String) (ty : σ.Ty) : State σ :=
  let ts := (st.targetsOf st.nodes.length scrutinee).filterMap fun t =>
    (st.rootVer t.root).map fun ver => { t with ver := ver, path := t.path ++ [.payload variant field] }
  st.addValue name (.ref ts) ty

-- spec STATE-6 30cea2195227b9a9
-- spec STATE-3 9ef9f2b965b23e35
/-- A root of its own: `root` gets the version `ver`, of type `ty`, a version
with no cases, which no fact names, known only along the paths `known`
records, its read along any other path being a value of its own. A
reference parameter's referent is one at a function's entry (`entryRoots`),
and the state of an atomic statement's object at each arrival at the
statement (`atomicEntry`), known along no path, so no fact from before the
arrival is about this version. -/
def freshRoot (st : State σ) (root ver : String) (ty : σ.Ty) (known : List SPath) : State σ :=
  let st := (st.addNode ver (.ver .base) ty).setRoot root ver
  { st with known := (root, known) :: st.known }

/-- A binding comes to exist holding a value: its root, named `root`, gets
the version `ver` whose content is the value, and the name `x` reads it. -/
def declare (st : State σ) (x root v ver : String) : State σ :=
  let v := st.canon v
  match st.tyOf v with
  | some ty => { (st.addNode ver (.ver (.value v)) ty).setRoot root ver with names := (x, root) :: st.names }
  | none => st

/-- The relation a value states as a branch condition: the result of a
comparison row its comparison, of a domain query row its domain atom, of a
truth row that row's combination of the relations its operands state, and
any other value the variant atom that it holds the true variant. -/
def statedBy (st : State σ) : Nat → String → Rel
  | 0, c => .isV (.name (st.canon c)) false "True"
  | n + 1, c =>
    let c := st.canon c
    match st.node? c with
    | some ⟨_, .val (.row r args), _⟩ =>
      match σ.rowCmp r, σ.rowTruth r, args with
      | some op, _, [a, b] => .cmp op (st.termOf a) (st.termOf b)
      | _, some .bnot, [a] => .truth1 .bnot (st.statedBy n a)
      | _, some t, [a, b] => .truth2 t (st.statedBy n a) (st.statedBy n b)
      | _, _, _ =>
        if σ.rowQuery r then
          .bare (.row r [] (args.foldr (fun a acc => .cons (st.termOf a) acc) .nil))
        else .isV (.name c) false "True"
    | _ => .isV (.name c) false "True"

-- spec STATE-2 ae6cf9d0f467785a
/-- A branch's condition, on the edge it takes: on the edge its value
selects as true, the relation that value states, and on the other edge
that relation's negation. -/
def branch (st : State σ) (c : String) (truth : Bool) (site : String) : State σ :=
  let r := st.statedBy st.nodes.length c
  st.addFact site [] (.rel (if truth then r else .truth1 .bnot r)) .branch

end State

/-- What an arm of a selection names: a variant, a literal, or neither. -/
inductive ArmPattern where
  | variant (v : String)
  | literal (t : Term)
  | other

namespace State

variable {σ : StateSetting}

-- spec STATE-2 c31e6f871be07292
/-- A selection's arm `k`, on the edge that enters it: its scrutinee's value
holds the arm's variant or equals the arm's literal; for an arm that names
neither, it holds no variant and equals no literal that an earlier arm
names. -/
def arm (st : State σ) (s : String) (arms : List ArmPattern) (k : Nat) (site : String) : State σ :=
  let x := Term.name (st.canon s)
  match arms[k]? with
  | some (.variant v) => st.addFact site [] (.rel (.isV x false v)) .arm
  | some (.literal t) => st.addFact site [] (.rel (.cmp .eq x t)) .arm
  | some .other =>
    (arms.take k).zipIdx.foldl (fun st (p, i) =>
      match p with
      | .variant v => st.addFact s!"{site}:{i}" [] (.rel (.isV x true v)) .arm
      | .literal t => st.addFact s!"{site}:{i}" [] (.rel (.cmp .ne x t)) .arm
      | .other => st) st
  | none => st

end State

/-- What a relation's reads at a point stand for in the state: a name read
whole, a reference's referent, and a reference's referent at the function's
entry, each a value the state names. -/
structure ReadMap where
  name : String → Option String := fun _ => none
  deref : String → Option String := fun _ => none
  entryDeref : String → Option String := fun _ => none

mutual
/-- A term over the names a point reads as a term over the state's values:
each name a bound variable does not take reads the value it stands for, and
a referent selection of a reference name, at entry or at the point, reads
the referent's value. The term is in the form formation gives it, with the
entry former at the root of each read. -/
def Term.toValues (m : ReadMap) (bound : List String) : Term → Term
  | .lit b s z => .lit b s z
  | .name x => if bound.contains x then .name x else ((m.name x).map Term.name).getD (.name x)
  | .deref (.name x) => ((m.deref x).map Term.name).getD (.deref (.name x))
  | .deref (.entry (.name x)) => ((m.entryDeref x).map Term.name).getD (.deref (.entry (.name x)))
  | .deref t => .deref (Term.toValues m bound t)
  | .entry t => .entry (Term.toValues m bound t)
  | .field t f => .field (Term.toValues m bound t) f
  | .payload t v f => .payload (Term.toValues m bound t) v f
  | .index t i => .index (Term.toValues m bound t) (Term.toValues m bound i)
  | .measure t k => .measure (Term.toValues m bound t) k
  | .row r tys args => .row r tys (Terms.toValues m bound args)
  | .add a b => .add (Term.toValues m bound a) (Term.toValues m bound b)
  | .sub a b => .sub (Term.toValues m bound a) (Term.toValues m bound b)
  | .mul a b => .mul (Term.toValues m bound a) (Term.toValues m bound b)

/-- The operands of a row as terms over the state's values. -/
def Terms.toValues (m : ReadMap) (bound : List String) : Terms → Terms
  | .nil => .nil
  | .cons t r => .cons (Term.toValues m bound t) (Terms.toValues m bound r)
end

/-- A relation over the names a point reads as a relation over the state's
values. `P unchanged` compares the two values it reads, at the exit and at
entry. -/
def Rel.toValues (m : ReadMap) (bound : List String) : Rel → Rel
  | .truth1 k a => .truth1 k (Rel.toValues m bound a)
  | .truth2 k a b => .truth2 k (Rel.toValues m bound a) (Rel.toValues m bound b)
  | .cmp op a b => .cmp op (Term.toValues m bound a.norm) (Term.toValues m bound b.norm)
  | .defined q a b => .defined q (Term.toValues m bound a.norm) (Term.toValues m bound b.norm)
  | .isV t neg v => .isV (Term.toValues m bound t.norm) neg v
  | .unchanged t =>
    .cmp .eq (Term.toValues m bound t.norm) (Term.toValues m bound (Term.entry t).norm)
  | .bare t => .bare (Term.toValues m bound t.norm)

/-- What a clause states, over the state's values; a range clause's bound
variables stay its own. -/
def Stated.toValues (m : ReadMap) : Stated → Stated
  | .rel r => .rel (r.toValues m [])
  | .range c =>
    let bound := c.binders.map (·.var)
    .range { c with
      binders := c.binders.map fun b =>
        { b with lo := Term.toValues m bound b.lo.norm, hi := Term.toValues m bound b.hi.norm },
      guards := c.guards.map (·.toValues m bound),
      concl := c.concl.map (·.toValues m bound) }

/-- The names a clause reads, its bound variables left out. -/
def Stated.names : Stated → List String
  | .rel r => r.names
  | .range c =>
    let bound := c.binders.map (·.var)
    ((c.binders.flatMap fun b => b.lo.names ++ b.hi.names) ++ c.guards.flatMap Rel.names ++
      c.concl.flatMap Rel.names).eraseDups.filter (!bound.contains ·)

namespace State

variable {σ : StateSetting}

/-- A reference value's one path, where it has one. -/
def singleTarget (st : State σ) (x : String) : Option RefTarget :=
  match st.targetsOf st.nodes.length x with
  | [t] => some t
  | _ => none

/-- The values the names a relation reads stand for at the point: each name
in scope read whole from its root's version, and the referent of a
reference with one path read from its root's version along that path, at the
point and, by `entryVers`, at the function's entry. A referent of several
paths is no one value, so a relation that selects it stays unread. -/
def valuesFor (st : State σ) (xs : List String) (entryVers : String → Option String := fun _ => none) :
    State σ × ReadMap :=
  let (st, ns, ds, es) := xs.foldl (fun (acc : State σ × List (String × String) ×
      List (String × String) × List (String × String)) x =>
    let (st, ns, ds, es) := acc
    match st.names.lookup x with
    | some r =>
      match st.rootVer r with
      | some ver =>
        let vName := "v " ++ ver
        let st := st.readInto vName r []
        let ns := (x, st.canon vName) :: ns
        match st.singleTarget vName with
        | some t =>
          match st.rootVer t.root with
          | some tv =>
            let dName := "v " ++ tv ++ SPath.key t.path
            let st := st.readInto dName t.root t.path
            let ds := (x, st.canon dName) :: ds
            match entryVers t.root with
            | some ev =>
              let eName := "v " ++ ev ++ SPath.key t.path
              let st := st.readVer eName ev t.path
              (st, ns, ds, (x, st.canon eName) :: es)
            | none => (st, ns, ds, (x, st.canon dName) :: es)
          | none => (st, ns, ds, es)
        | none => (st, ns, ds, es)
      | none => (st, ns, ds, es)
    | none => (st, ns, ds, es)) (st, [], [], [])
  (st, { name := fun y => ns.lookup y, deref := fun y => ds.lookup y, entryDeref := fun y => es.lookup y })

end State

/-- What chapters 9 and 10 give a function's entry: its name, its parameters,
each with its type and whether it is a reference parameter, its contract,
and the place context REL-3's rows read, from which the type invariants its
parameters carry come (`invariantPositions`). -/
structure EntrySig (σ : StateSetting) where
  fn : String
  params : List (String × σ.Ty × Bool)
  contract : Contract
  ctx : PlaceCtx σ.toRelSetting

/-- The path below a reference parameter's referent that a read names, each
subscript standing for any value. -/
def Term.pathBelow (x : String) : Term → Option SPath
  | .deref (.name y) => if y == x then some [] else none
  | .deref (.entry (.name y)) => if y == x then some [] else none
  | .field t f => (Term.pathBelow x t).map (· ++ [.field f])
  | .payload t v f => (Term.pathBelow x t).map (· ++ [.payload v f])
  | .index t _ => (Term.pathBelow x t).map (· ++ [.index "*"])
  | .measure t _ => Term.pathBelow x t
  | _ => none

/-- The reads a clause makes. -/
def Stated.reads : Stated → List Term
  | .rel r => r.reads
  | .range c => (c.binders.flatMap fun b => b.lo.reads ++ b.hi.reads) ++ c.guards.flatMap Rel.reads ++
      c.concl.flatMap Rel.reads

/-- The reads a read steps from: its proper prefixes. -/
def Term.prefixes : Term → List Term
  | .field t _ => t :: Term.prefixes t
  | .payload t _ _ => t :: Term.prefixes t
  | .deref t => t :: Term.prefixes t
  | .index t _ => t :: Term.prefixes t
  | .measure t _ => t :: Term.prefixes t
  | _ => []

/-- The reads of a clause that it names, each read it forms only as a
prefix of a longer one left out. -/
def Stated.namedReads (s : Stated) : List Term :=
  let rs := s.reads
  rs.filter fun t => !rs.any fun u => (Term.prefixes u).any (·.beq t)

/-- The paths at or below a reference parameter's referent that a function's
effect row and its relations name [STATE-6]. -/
def knownPaths (σ : StateSetting) (sig : EntrySig σ) (x : String) : List SPath :=
  (σ.rowPaths sig.fn x ++
    (sig.contract.requires ++ sig.contract.ensures.map (·.body)).flatMap fun s =>
      s.namedReads.filterMap (Term.pathBelow x)).eraseDups

/-- The name of a parameter's root at entry, and of its version there. -/
def entryVerName (x : String) : String := "entry " ++ x

/-- The referent root of a reference parameter. -/
def referentName (x : String) : String := x ++ "^"

-- spec STATE-6 30cea2195227b9a9
-- spec STATE-6 b0d407e45d9e845c
/-- The roots at a function's entry: each parameter holds the value its
argument gave, a version with no cases; the referent of each reference
parameter is a root of its own, `x^`, whose version has no cases, and which
only the reference's one path names, so a write through one reference
parameter gives a new version to its own referent alone; and `known`
records the paths at or below it that the function's effect row and its
relations name, the only paths its entry facts read. Its read along any
other path is a value no fact names: a value of its own. -/
def entryRoots (σ : StateSetting) (sig : EntrySig σ) : State σ :=
  sig.params.foldl (fun (st : State σ) (x, ty, isRef) =>
    if isRef then
      match σ.referent ty with
      | some rty =>
        let r := referentName x
        let st := st.freshRoot r (entryVerName r) rty (knownPaths σ sig x)
        let st := st.addValue ("&" ++ x) (.ref [{ cond := [], root := r, ver := entryVerName r, path := [] }]) ty
        let st := (st.addNode (entryVerName x) (.ver (.value ("&" ++ x))) ty).setRoot x (entryVerName x)
        { st with names := (x, x) :: st.names }
      | none => st
    else
      let st := (st.addNode (entryVerName x) (.ver .base) ty).setRoot x (entryVerName x)
      { st with names := (x, x) :: st.names }) {}

-- spec STATE-2 2e69ebb8d6348bde
-- spec STATE-6 30cea2195227b9a9
/-- The state at a function's entry: its roots, and, at the body's entry,
each requirement of the function, then each type invariant its parameters
carry, in the order REL-3's rows give, as facts over the parameters' values
there. A parameter's type invariant reads the parameter, a reference
parameter's the referent. -/
def stateAtEntry (σ : StateSetting) (sig : EntrySig σ) : State σ :=
  let st := entryRoots σ sig
  let reqs := sig.contract.requires
  let invs := (invariantPositions σ.toRelSetting sig.ctx).filter (·.2.2 == .requirement)
  let invClauses := invs.map fun (x, c, _) =>
    let (binder, s) := σ.carriedClause c
    let isRef := sig.params.any fun (y, _, r) => y == x && r
    (x, isRef, binder, s)
  let names := (reqs.flatMap Stated.names ++ invClauses.map (·.1)).eraseDups
  let (st, m) := st.valuesFor names
  let st := reqs.zipIdx.foldl (fun st (s, i) =>
    st.addFact s!"entry requirement {i}" [] (s.toValues m) .entry) st
  invClauses.zipIdx.foldl (fun st ((x, isRef, binder, s), i) =>
    let value := if isRef then m.deref x else m.name x
    match value with
    | some v => st.addFact s!"entry invariant {i}" [] (s.toValues { name := fun y => if y == binder then some v else none }) .entry
    | none => st) st

namespace State

variable {σ : StateSetting}

-- spec STATE-5 7249828fa74b2fcc
/-- A counted loop's binder `x` on an edge leaving its header: the edge that
enters the body adds that its value is below the upper endpoint's value,
which the name `upper` reads, and the edge that leaves the header adds that
it is at or above it. -/
def binderEdge (st : State σ) (x upper : String) (inside : Bool) (site : String) : State σ :=
  let (st, m) := st.valuesFor [x, upper]
  match m.name x, m.name upper with
  | some b, some u =>
    st.addFact site [] (.rel (if inside then .cmp .lt (st.termOf b) (st.termOf u) else .cmp .ge (st.termOf b) (st.termOf u))) .header
  | _, _ => st

-- spec STATE-2 5ee7726ee894be6a
-- spec STATE-3 9ef9f2b965b23e35
/-- The entry of an atomic statement's block, the statement's object's state
being the root `root` of type `ty`: at each arrival the state is a root of
its own, `ver`, known along no path (`freshRoot`), so a fact from before the
statement, one about an earlier statement on that object among them, stays
a fact about the values it names and none about this version; and each
invariant the state's type carries is a fact over its whole read. The
guard's relation enters as a branch's condition on its true edge, by the
`Act.branch` that follows the guard's own acts. -/
def atomicEntry (st : State σ) (root ver : String) (ty : σ.Ty) (site : String) : State σ :=
  let st := st.freshRoot root ver ty []
  let vName := "v " ++ ver
  let st := st.readInto vName root []
  let value := st.canon vName
  (σ.carries ty).zipIdx.foldl (fun st (c, i) =>
    let (binder, s) := σ.carriedClause c
    st.addFact s!"{site} invariant {i}" []
      (s.toValues { name := fun y => if y == binder then some value else none }) .atomic) st

-- spec STATE-3 c439e6559372cdb0
/-- A root that leaves scope [REF-2]: from then on the state gives it no
version, and no name reads it. Its versions and values stay nodes, and every
fact about them stays, since facts name values and not places. -/
def leave (st : State σ) (root : String) : State σ :=
  { st with roots := st.roots.filter (·.1 != root), known := st.known.filter (·.1 != root),
            names := st.names.filter (·.2 != root) }

-- spec STATE-2 639220da223d1438
/-- A local invariant at its point, once its relation is derived [REL-6]:
its relation alone, its certificate's steps adding nothing [PRF-1]. -/
def localInvariant (derives : State σ → Obligation → Bool) (st : State σ) (inv : LocalInvariant)
    (site : String) : State σ :=
  if (owedAtInvariant inv).all (derives st) then
    let s := Stated.rel inv.rel
    let (st, m) := st.valuesFor s.names
    st.addFact site [] (s.toValues m) .invariant
  else st

end State

/-- A step of a program point's symbolic code, each a transfer of STATE-3 or
a source of STATE-2: a literal, the read of a place, a row's application, a
measure's read, a constant's read and a value of its own enter as values;
a reference's formation, a payload binder's referent, a binding's coming to
exist, a write of a place and a write through a reference change roots; a
branch's edge and a selection's arm add their facts; the entry of an
atomic statement's block gives the statement's state a root of its own, with
the invariants its type carries; and a root that leaves scope leaves the
state. Each names what it makes, so a point's states name the same values
every time. -/
inductive Act (σ : StateSetting) where
  | lit (name : String) (v : Owned) (ty : σ.Ty)
  | read (name root : String) (path : SPath)
  | row (name r : String) (args : List String) (ty : σ.Ty)
  | measure (name x m : String)
  | constant (name c : String)
  | own (name : String) (ty : σ.Ty)
  | form (name root : String) (path : SPath) (ty : σ.Ty) (extent : Option Term)
  | payloadRef (name scrutinee variant field : String) (ty : σ.Ty)
  | declare (x root v ver : String)
  | write (root : String) (place : SPath) (w : WriteKind) (ver : String)
  | through (ref : String) (place : SPath) (w : WriteKind) (ver : String)
  | branch (c : String) (truth : Bool) (site : String)
  | arm (s : String) (arms : List ArmPattern) (k : Nat) (site : String)
  | atomic (root ver : String) (ty : σ.Ty) (site : String)
  | binder (x upper : String) (inside : Bool) (site : String)
  | leave (root : String)

namespace State

variable {σ : StateSetting}

/-- A write's kind with its value's name resolved. -/
def canonWrite (st : State σ) : WriteKind → WriteKind
  | .value x => .value (st.canon x)
  | w => w

-- spec STATE-2 a4926a6a26dc2751
/-- A step's transfer. A fact enters only by one of STATE-2's rows, at the
point or on the edge it names and under the condition of the branches taken
to reach it, which along one path is none: a join adds its inputs'
conditions [STATE-4]. No written relation, annotation or record enters
otherwise. -/
def perform (st : State σ) : Act σ → State σ
  | .lit name w ty => st.addValue name (.lit w) ty
  | .read name root path => st.readInto name root path
  | .row name r args ty => st.applyRow name r args ty
  | .measure name x m => st.measureRead name x m
  | .constant name c => st.constRead name c
  | .own name ty => st.addValue name .own ty
  | .form name root path ty extent => st.formRef name root path ty extent
  | .payloadRef name s v f ty => st.payloadRef name s v f ty
  | .declare x root v ver => st.declare x root v ver
  | .write root place w ver => st.write root (st.canonPath place) (st.canonWrite w) ver
  | .through ref place w ver =>
    st.writeThrough (st.targetsOf st.nodes.length ref) (st.canonPath place) (st.canonWrite w) ver
  | .branch c truth site => st.branch c truth site
  | .arm s arms k site => st.arm s arms k site
  | .atomic root ver ty site => st.atomicEntry root ver ty site
  | .binder x upper inside site => st.binderEdge x upper inside site
  | .leave root => st.leave root

/-- Steps' transfers, in order. -/
def applyAll (st : State σ) (acts : List (Act σ)) : State σ :=
  acts.foldl State.perform st

end State

end Kernel
