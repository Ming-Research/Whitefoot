import Whitefoot.ObligationProblem.Theory
import Whitefoot.ObligationProblem.Leaf

/-!
# A state and an obligation as a problem of the derivation (parts L8 and L9)

The state names values and versions and holds relations over them; a problem
of part L9 has numbered atoms, literals over them, versions read along paths,
and joins. `Env` holds the numbers: the labels of paths, the versions, the
atoms and the domain predicates, each by its place in a list. A translation
(`Tr`) reads an `Env` and names what is not in it (`Miss`), so that the lists
are filled by translating again until nothing is missing (`settle`), and the
problem is one last translation under the filled lists. A soundness proof
speaks of that last one and of any lists.

A name of a relation is read at one of two versions. `VerKey.node x` is the
value the state's node gives, which the definitions of versions connect to the
values it is made of. `VerKey.raw x` is what the frame binds the name to,
which for a value of a branch not taken is its type's least value: a fact
reads it where no type fact under its own condition says that the value
exists there.

What has no translation is left out where it is a fact and refuses the
obligation where it is the goal: a comparison of two values neither of which
is known to be an integer, a selection of a reference's referent, and
`unchanged`.
-/

namespace Kernel.ObligationProblem

open Der (Affine Lit VerDef WVal Schema BVar TruthDef Goal Problem)

/-- A version of a problem: a node's value or content, what the frame binds a
value's name to, and a construction with its first `k` fields left out, from
which the construction is written field by field. -/
inductive VerKey where
  | node (x : String)
  | raw (x : String)
  | part (x : String) (k : Nat)
  deriving DecidableEq, Repr

/-- An atom: a read of a version, a term read as the integer it is, the
selector of a join, and the selector of a conditional version. -/
inductive Key where
  | read (ver : Nat) (path : List Der.Step)
  | term (t : Term)
  | join (j : String)
  | select (x : String)

def Key.same : Key → Key → Bool
  | .read v p, .read v' p' => v == v' && p == p'
  | .term t, .term t' => t.beq t'
  | .join j, .join j' => j == j'
  | .select x, .select x' => x == x'
  | _, _ => false

def sameTys (σ : StateSetting) : List σ.Ty → List σ.Ty → Bool
  | [], [] => true
  | a :: as, b :: bs => σ.sameTy a b && sameTys σ as bs
  | _, _ => false

/-- A domain predicate: a query row at its type arguments and its operands'
types. `made` asks whether the row gives a truth value, instead of whether it
gives `True`. -/
structure DomKey (σ : StateSetting) where
  row : String
  tys : List σ.Ty
  ats : List σ.Ty
  made : Bool

def DomKey.same {σ : StateSetting} (a b : DomKey σ) : Bool :=
  a.row == b.row && a.made == b.made && sameTys σ a.tys b.tys && sameTys σ a.ats b.ats

/-- What a translation did not find: something the lists lack, a read of a
range clause's own (`loc`), or a form with no translation. -/
inductive Miss (σ : StateSetting) where
  | label (l : Label)
  | ver (k : VerKey)
  | key (k : Key)
  | dom (d : DomKey σ)
  | loc (ver : Nat) (path : List Der.Step)
  | none

abbrev Tr (σ : StateSetting) (α : Type) := Except (Miss σ) α

/-- The state a problem is made from, the names known to hold a value of
their type, and the lists that number a problem's parts. -/
structure Env (σ : StateSetting) where
  st : State σ
  typed : List String
  labels : Labels := []
  vers : List VerKey := []
  keys : List Key := []
  doms : List (DomKey σ) := []

/-- The first number of a range clause's own atoms, above every atom a list
numbers. -/
def localBase : Nat := 1000000

/-- Where a term is read: the condition of its fact, the bound variables with
their atoms, a clause's own reads, the names whose reads are known to have
been evaluated (every one, where there is no list), and whether the literals
that make each read defined are asked for. -/
structure Ctx where
  cond : Cond := []
  bound : List (String × Der.Atom) := []
  locals : List Der.Read := []
  read : Option (List String) := some []
  needs : Bool := false

variable {σ : StateSetting}

def Env.label (E : Env σ) (l : Label) : Tr σ Nat :=
  match labelAt E.labels l with
  | some n => .ok n
  | none => .error (.label l)

def Env.ver (E : Env σ) (k : VerKey) : Tr σ Nat :=
  match findAt (· == ·) E.vers k with
  | some n => .ok n
  | none => .error (.ver k)

def Env.key (E : Env σ) (k : Key) : Tr σ Der.Atom :=
  match findAt Key.same E.keys k with
  | some n => .ok n
  | none => .error (.key k)

def Env.dom (E : Env σ) (d : DomKey σ) : Tr σ Nat :=
  match findAt DomKey.same E.doms d with
  | some n => .ok n
  | none => .error (.dom d)

/-- Whether an atom is a bound variable or a read of the clause. -/
def Ctx.isLocal (C : Ctx) (a : Der.Atom) : Bool :=
  C.bound.any (·.2 == a) || C.locals.any (·.atom == a)

/-- The atom of a version's read: the clause's own where a subscript names
one of the clause's atoms. -/
def Env.readAt (E : Env σ) (C : Ctx) (ver : Nat) (path : List Der.Step) : Tr σ Der.Atom :=
  if (Der.pathAtoms path).any C.isLocal then
    match C.locals.find? (fun r => r.ver == ver && r.path == path) with
    | some r => .ok r.atom
    | none => .error (.loc ver path)
  else E.key (.read ver path)

/-- The atom of a label's read at the end of a path. -/
def Env.endAt (E : Env σ) (C : Ctx) (ver : Nat) (path : List Der.Step) (l : Label) : Tr σ Der.Atom := do
  let n ← E.label l
  E.readAt C ver (path ++ [.sel n])

/-- Whether a type fact whose condition is part of `c` names a value, or it is
known to hold a value of its type. -/
def Env.valued (E : Env σ) (c : Cond) (x : String) : Bool :=
  E.typed.contains x ||
    E.st.facts.any fun f => f.source == .type && f.cond.all c.contains && f.stated.names.contains x

/-- The version a name is read at, its type, and whether it is known to hold a
value of its type. A value of a type with neither range nor variants is bound
only where it has a content, so one read there has it. -/
def Env.nameAt (E : Env σ) (C : Ctx) (x : String) : Option (VerKey × σ.Ty × Bool) :=
  match E.st.node? x with
  | some ⟨_, .val _, ty⟩ =>
    let known := E.valued C.cond x || ((defaultHeld σ ty).isNone && C.read.all (·.contains x))
    some (if known then .node x else .raw x, ty, E.typed.contains x)
  | _ => none

/-- The type of a name a term reads. -/
def Env.typeName (E : Env σ) (C : Ctx) (x : String) : Option σ.Ty :=
  match C.bound.lookup x with
  | some _ => some (σ.int 64 true)
  | none =>
    match E.nameAt C x with
    | some (_, ty, _) => some ty
    | none => (σ.constant x).map (·.1)

/-- What a term is: an integer over the atoms, or the part of a version at a
path. -/
inductive Shape (σ : StateSetting) where
  | num (e : Affine)
  | at (ver : Nat) (path : List Der.Step) (ty : σ.Ty)

/-- A term's translation. `sure` says it is an integer wherever it has a
value; `typed` that the version read is known to hold a value of its type;
`need` are literals under which the term has a value, none where none are
known; and `facts` are literals that hold wherever the version is a value of
its type. -/
structure Res (σ : StateSetting) where
  shape : Shape σ
  sure : Bool
  typed : Bool := true
  need : Option (List Lit) := some []
  facts : List Lit := []

def isOne (a : Der.Atom) : Lit := .eq (Affine.var a - Affine.ofConst 1)

/-- A literal that holds where some premise does not or the conclusion
does. -/
def under (ps : List Lit) (l : Lit) : Lit := Der.borAll (ps.map Lit.neg ++ [l])

/-- Both terms' literals. -/
def both (a b : Option (List Lit)) : Option (List Lit) :=
  match a, b with
  | some x, some y => some (x ++ y)
  | _, _ => none

/-- A term's translation as the integer it is. -/
def Res.num (E : Env σ) (C : Ctx) (r : Res σ) : Tr σ Affine :=
  match r.shape with
  | .num e => .ok e
  | .at v p _ => (E.readAt C v p).map Affine.var

/-- A selection's translation: the part of type `ty` at the path `p` of the
version `r` reads, which needs `conds` where that version is known to hold a
value of its type, and otherwise that the path reaches a value. -/
def Res.step (E : Env σ) (C : Ctx) (r : Res σ) (v : Nat) (p : List Der.Step) (ty : σ.Ty)
    (conds : Tr σ (List Lit)) (inner : Option (List Lit)) : Tr σ (Res σ) :=
  let ranged := (σ.range ty).isSome
  if !C.needs then .ok ⟨.at v p ty, ranged && r.typed, r.typed, none, []⟩
  else if r.typed then do
    let cs ← conds
    let need := (both r.need inner).map (· ++ cs)
    let facts ← match need, labelAt E.labels .present with
      | some ds, some _ => do
        let a ← E.endAt C v p .present
        pure [under ds (isOne a)]
      | _, _ => pure []
    return ⟨.at v p ty, ranged, true, need, r.facts ++ facts⟩
  else do
    let a ← E.endAt C v p .present
    return ⟨.at v p ty, ranged, false, (both r.need inner).map (· ++ [isOne a]), r.facts⟩

/-- A term no part of which has another translation, as one atom; a term
under a bound variable has none. -/
def opaqueTerm (E : Env σ) (C : Ctx) (t : Term) : Tr σ Affine :=
  if t.names.any fun x => (C.bound.lookup x).isSome then .error .none
  else (E.key (.term t)).map Affine.var

/-- The translation of a term over the state's values. -/
def termTr (E : Env σ) (C : Ctx) : Term → Tr σ (Res σ)
  | .lit _ _ z => .ok { shape := .num (Affine.ofConst z), sure := true }
  | .name x =>
    match C.bound.lookup x with
    | some a => .ok { shape := .num (Affine.var a), sure := true }
    | none =>
      match E.nameAt C x with
      | some (k, ty, typed) => do
        let v ← E.ver k
        let need ← if typed || (defaultHeld σ ty).isSome || !C.needs then pure [] else do
          let a ← E.endAt C v [] .present
          pure [isOne a]
        return { shape := .at v [] ty, sure := (σ.range ty).isSome, typed, need := some need }
      | none =>
        match σ.constant x with
        | some (_, some z) => .ok { shape := .num (Affine.ofConst z), sure := true }
        | _ => .error .none
  | .field t f => do
    let r ← termTr E C t
    match r.shape with
    | .at v p ty =>
      match σ.field ty f with
      | some (_, ty') => do
        let l ← E.label (.field f)
        r.step E C v (p ++ [.sel l]) ty' (pure []) (some [])
      | none => .error .none
    | _ => .error .none
  | .payload t vn f => do
    let r ← termTr E C t
    match r.shape with
    | .at v p ty =>
      match (σ.variants ty).bind (indexIn vn), σ.payloadField ty vn f with
      | some n, some (_, ty') => do
        let l ← E.label (.payload vn f)
        r.step E C v (p ++ [.sel l]) ty' (do
          let a ← E.endAt C v p .tag
          return [Der.variantLit a n true]) (some [])
      | _, _ => .error .none
    | _ => .error .none
  | .index t i => do
    let r ← termTr E C t
    let ri ← termTr E C i
    match r.shape with
    | .at v p ty =>
      match σ.element ty with
      | some ty' => do
        let e ← ri.num E C
        r.step E C v (p ++ [.sub e]) ty' (do
          let a ← E.endAt C v p (.measure "len")
          return [.le (0 - e), .le (e - Affine.var a + 1)]) (if ri.sure then ri.need else none)
      | none => .error .none
    | _ => .error .none
  | .measure t m => do
    let r ← termTr E C t
    match r.shape with
    | .at v p ty => do
      let a ← E.endAt C v p (.measure m)
      let need ← if !C.needs then pure none
        else if r.typed then pure (if σ.hasMeasure ty m then r.need else none)
        else do
          let b ← E.endAt C v p (.measured m)
          pure (r.need.map (· ++ [isOne b]))
      return ⟨.num (Affine.var a), true, r.typed, need, r.facts⟩
    | _ => .error .none
  | .add a b => do
    let x ← termTr E C a
    let y ← termTr E C b
    return ⟨.num ((← x.num E C) + (← y.num E C)), true, true,
      if x.sure && y.sure then both x.need y.need else none, x.facts ++ y.facts⟩
  | .sub a b => do
    let x ← termTr E C a
    let y ← termTr E C b
    return ⟨.num ((← x.num E C) - (← y.num E C)), true, true,
      if x.sure && y.sure then both x.need y.need else none, x.facts ++ y.facts⟩
  | .mul a b => do
    let x ← termTr E C a
    let y ← termTr E C b
    let e ← x.num E C
    let e' ← y.num E C
    let r ← if e.isConst then pure (Affine.scale e.const e')
      else if e'.isConst then pure (Affine.scale e'.const e)
      else opaqueTerm E C (.mul a b)
    return ⟨.num r, true, true, if x.sure && y.sure then both x.need y.need else none, x.facts ++ y.facts⟩
  | .row r tys args => do
    return ⟨.num (← opaqueTerm E C (.row r tys args)), false, true, none, []⟩
  | .entry _ | .deref _ => .error .none

/-- A relation's translation: its literal, the literals under which it has a
truth value, those that hold wherever its terms' versions are values of their
types, and those that hold wherever it has a truth value. -/
structure RelRes where
  lit : Lit
  need : Option (List Lit) := none
  facts : List Lit := []
  made : List Lit := []

/-- The operands of a domain atom, each an integer. -/
def operandsTr (E : Env σ) (C : Ctx) : List Term → Tr σ (List Affine × Option (List Lit) × List Lit)
  | [] => .ok ([], some [], [])
  | t :: ts => do
    let r ← termTr E C t
    if !r.sure then .error .none
    else do
      let e ← r.num E C
      let (es, need, facts) ← operandsTr E C ts
      return (e :: es, both r.need need, r.facts ++ facts)

/-- A domain atom's translation. -/
def domainTr (E : Env σ) (C : Ctx) (q : String) (tys : List σ.Ty) (args : List Term) (ats : List σ.Ty) :
    Tr σ RelRes := do
  let (es, need, facts) ← operandsTr E C args
  let k ← E.dom ⟨q, tys, ats, false⟩
  let m ← E.dom ⟨q, tys, ats, true⟩
  let made := Lit.dom m es true
  return { lit := .dom k es true, need := need.map (· ++ [made]), facts, made := [made] }

/-- The translation of a relation over the state's values. -/
def relTr (E : Env σ) (C : Ctx) : Rel → Tr σ RelRes
  | .truth1 .bnot a => do
    let r ← relTr E C a
    return { r with lit := .bnot r.lit }
  | .truth2 k a b => do
    let x ← relTr E C a
    let y ← relTr E C b
    let l ← match k with
      | .band => pure (Lit.band x.lit y.lit)
      | .bor => pure (Lit.bor x.lit y.lit)
      | .bxor => pure (Lit.bxor x.lit y.lit)
      | .bnot => .error .none
    return ⟨l, both x.need y.need, x.facts ++ y.facts, x.made ++ y.made⟩
  | .cmp op a b => do
    let x ← termTr E C a
    let y ← termTr E C b
    if !ordered op && !(x.sure || y.sure) then .error .none
    else return ⟨cmpLit op (← x.num E C) (← y.num E C),
      if x.sure && y.sure then both x.need y.need else none, x.facts ++ y.facts, []⟩
  | .paired a b => do
    let x ← termTr E C a
    let y ← termTr E C b
    if a.beq b then return ⟨Lit.top, x.need, x.facts, []⟩
    else if !(x.sure && y.sure) then .error .none
    else return ⟨.eq ((← x.num E C) - (← y.num E C)), both x.need y.need, x.facts ++ y.facts, []⟩
  | .isV t neg vn => do
    let r ← termTr E C t
    match r.shape with
    | .at v p ty =>
      match (σ.variants ty).bind (indexIn vn), σ.range ty with
      | some n, none => do
        let a ← E.endAt C v p .tag
        return ⟨Der.variantLit a n (!neg), if C.needs then r.need else none, r.facts, []⟩
      | _, _ => .error .none
    | _ => .error .none
  | .defined q a b =>
    match typesOf σ.toRelSetting (E.typeName C) (.cons a (.cons b .nil)) with
    | some [ta, tb] => domainTr E C q [ta] [a, b] [ta, tb]
    | _ => .error .none
  | .bare (.row q tys args) =>
    match tys.mapM σ.named, typesOf σ.toRelSetting (E.typeName C) args with
    | some ts, some ats => if σ.rowQuery q then domainTr E C q ts args.toList ats else .error .none
    | _, _ => .error .none
  | _ => .error .none

/-! ## Measures a relation reads

STATE-2's row for a read of a measure states the facts of its Measures cell of
it in every state, so they hold of a measure a relation reads as of one a step
reads. -/

/-- The measures a list of reads names, each with the term it measures. -/
def measuresIn (ts : List Term) : List (Term × String) :=
  ts.filterMap fun t => match t with
    | .measure u m => some (u, m)
    | _ => none

/-- What the Measures cell states of a measure of a term. -/
def measureRels (σ : StateSetting) (tyOf : String → Option σ.Ty) (p : Term × String) : List Rel :=
  match typeOf σ.toRelSetting tyOf p.1 with
  | some ty => σ.measureFacts ty p.2 p.1 (.measure p.1 p.2)
  | none => []

/-- The measures reached from `todo`: each, and those the relations its cell
states read, until no new one appears. -/
def measureClosure (σ : StateSetting) (tyOf : String → Option σ.Ty) :
    Nat → List (Term × String) → List (Term × String) → List (Term × String)
  | 0, seen, _ => seen
  | _, seen, [] => seen
  | n + 1, seen, p :: todo =>
    if seen.any fun q => q.1.beq p.1 && q.2 == p.2 then measureClosure σ tyOf n seen todo
    else measureClosure σ tyOf n (seen ++ [p]) (todo ++ measuresIn ((measureRels σ tyOf p).flatMap Rel.reads))

/-- The measures the relations read, with those their cells name. -/
def measuresOf (σ : StateSetting) (tyOf : String → Option σ.Ty) (rs : List Rel) : List (Term × String) :=
  measureClosure σ tyOf 256 [] (measuresIn (rs.flatMap Rel.reads))

/-- A form with no translation is left out. -/
def skip {α : Type} : Tr σ α → Tr σ (Option α)
  | .ok a => .ok (some a)
  | .error .none => .ok none
  | .error m => .error m

def skipAll {α β : Type} (f : α → Tr σ β) : List α → Tr σ (List β)
  | [] => .ok []
  | x :: xs => do
    let y ← skip (f x)
    let ys ← skipAll f xs
    return y.toList ++ ys

/-! ## Facts -/

/-- The cases of a join: an input's each, and one for a path that passes the
join by. -/
def Env.arity (E : Env σ) (j : String) : Nat :=
  let ins := E.st.nodes.foldl (fun n m => match m.kind with
    | .ver (.joined i vs) => if i == j then max n vs.length else n
    | _ => n) 0
  E.st.joins.foldl (fun n e => if e.2.1 == j then e.2.2.foldl (fun k i => max k (i + 1)) n else n) ins

/-- An input taken, as a selector equality. -/
def tookTr (E : Env σ) (t : Took) : Tr σ Lit :=
  (E.key (.join t.join)).map fun a => .eq (Affine.var a - Affine.ofConst (t.input : Int))

/-- A condition as selector equalities, each of an input of its join. -/
def condTr (E : Env σ) (c : Cond) : Tr σ (List Lit) :=
  if c.all fun t => decide (t.input < E.arity t.join) then c.mapM (tookTr E) else .error .none

/-- The literal of a route's test. A value of a type with variants and no
range holds one of them in every frame, so the test has a truth value. -/
def routeTr (E : Env σ) (c : Cond) : Option (String × String) → Tr σ (Option Lit)
  | none => .ok none
  | some (x, v) =>
    match (E.st.tyOf x).map (defaultHeld σ) with
    | some (some (.owned (.agg ..))) => do
      let r ← relTr E { cond := c, read := none } (.isV (.name x) false v)
      return some r.lit
    | _ => .error .none

/-- The facts a relation gives with no clause: its literal, those of its
domain atoms, and what the Measures cells state of the measures it reads. -/
def relFacts (E : Env σ) (C : Ctx) (r : Rel) : Tr σ (List Lit) := do
  let x ← relTr E C r
  let ms ← skipAll (relTr E C) ((measuresOf σ E.st.tyOf [r]).flatMap (measureRels σ E.st.tyOf))
  return x.lit :: x.made ++ ms.map (·.lit)

/-- A fact's condition and what it states under it, a relation alone. -/
def factTr (E : Env σ) (f : Fact) : Tr σ (List Lit × List Lit) :=
  match f.stated with
  | .rel r => do
    let c ← condTr E f.cond
    let route ← routeTr E f.cond f.route
    let ls ← relFacts E { cond := f.cond, read := none } r
    return (c, ls.map (under route.toList))
  | .range _ => .error .none

/-! ## Range clauses -/

/-- The bound variables of a clause, each range read with the variables before
it bound. For a goal each range has a value wherever the names do. -/
def bindersTr (E : Env σ) (C : Ctx) (goal : Bool) (n : Nat) : List Binder → Tr σ (List BVar × Ctx)
  | [] => .ok ([], C)
  | b :: bs => do
    let lo ← termTr E C b.lo
    let hi ← termTr E C b.hi
    if goal && !(lo.sure && hi.sure && (both lo.need hi.need).any List.isEmpty) then .error .none
    else do
      let l ← lo.num E C
      let h ← hi.num E C
      let a := localBase + n
      let (vs, C') ← bindersTr E { C with bound := (b.var, a) :: C.bound } goal (n + 1) bs
      return ({ atom := a, lo := l, hi := some h } :: vs, C')

/-- A fact's conclusion holds where its reads and the guards' are defined. A
goal's is shown with its reads defined. -/
def conclTr (E : Env σ) (C : Ctx) (goal : Bool) (guards : List Lit) (r : Rel) : Tr σ (Lit × List Lit) := do
  let x ← relTr E { C with needs := true } r
  match x.need with
  | some ds => return if goal then (Der.bandAll (ds ++ [x.lit]), x.facts) else (x.lit, guards ++ ds)
  | none => .error .none

def needOf (r : RelRes) : Tr σ (List Lit) :=
  match r.need with
  | some ds => .ok ds
  | none => .error .none

/-- A range clause over the clause's own reads `locals`. -/
def clauseWith (E : Env σ) (goal : Bool) (route : List Lit) (c : RangeClause) (locals : List Der.Read) :
    Tr σ Schema := do
  let ends := match c.binders with
    | b :: _ => b.lo.names ++ b.hi.names
    | [] => []
  let (vars, C) ← bindersTr E { locals, read := some ends, needs := goal } goal 0 c.binders
  let gs ← c.guards.mapM (relTr E { C with needs := !goal })
  let ds ← if goal then pure [] else gs.mapM needOf
  let concls ← if goal then c.concl.mapM (conclTr E C goal ds.flatten)
    else skipAll (conclTr E C goal ds.flatten) c.concl
  return { vars, guards := route ++ gs.map (·.lit), concls, reads := locals }

/-- A range clause, its own reads added one by one as they are met. -/
def clauseTr (E : Env σ) (goal : Bool) (route : List Lit) (c : RangeClause) : Nat → List Der.Read → Tr σ Schema
  | 0, _ => .error .none
  | n + 1, locals =>
    match clauseWith E goal route c locals with
    | .error (.loc v p) =>
      clauseTr E goal route c n (locals ++ [⟨localBase + c.binders.length + locals.length, v, p⟩])
    | r => r

/-- A clause's reads name only its bound variables and its earlier reads of
the numbers that are a clause's own. -/
def readsOrdered (s : Schema) : Bool :=
  s.reads.zipIdx.all fun (r, i) => (Der.pathAtoms r.path).all fun a =>
    decide (a < localBase) || s.vars.any (·.atom == a) || (s.reads.take i).any (·.atom == a)

/-- A range fact: one whose condition asks nothing of the branches taken. -/
def schemaTr (E : Env σ) (f : Fact) : Tr σ Schema :=
  match f.stated with
  | .range c =>
    if f.cond.isEmpty then do
      let route ← routeTr E [] f.route
      let s ← clauseTr E false route.toList c 64 []
      if readsOrdered s then return s else .error .none
    else .error .none
  | .rel _ => .error .none

/-! ## Versions -/

/-- A symbolic path, each subscript the value it names. -/
def pathTr (E : Env σ) (p : SPath) : Tr σ (List Der.Step) :=
  p.mapM fun s => match s with
    | .index x => do
      let v ← E.ver (.node x)
      return .sub (Affine.var (← E.key (.read v [])))
    | .field f => return .sel (← E.label (.field f))
    | .payload v f => return .sel (← E.label (.payload v f))

/-- Whether a version along a path has the type of a node. -/
def Env.reaches (E : Env σ) (ver : String) (path : SPath) (ty : σ.Ty) : Bool :=
  ((E.st.tyOf ver).bind fun t => pathTy σ t path).any (σ.sameTy ty)

/-- The place and the type of the part a field of a construction of a type and
a tag gives. -/
def fieldPart (σ : StateSetting) (ty : σ.Ty) (tag : Nat) : SStep → Option (Nat × σ.Ty)
  | .field f => if tag == 0 then σ.field ty f else none
  | .payload v f => if (σ.variants ty).bind (indexIn v) == some tag then σ.payloadField ty v f else none
  | .index _ => none

/-- Whether each field of a construction is the part its step selects, and no
step is given twice. -/
def Env.builds (E : Env σ) (ty : σ.Ty) (tag : Nat) (fields : List (SStep × String)) : Bool :=
  noRepeat (fields.map (·.1)) &&
    fields.zipIdx.all fun (f, i) =>
      match fieldPart σ ty tag f.1 with
      | some (k, el) => k == i && (E.st.tyOf f.2).any (σ.sameTy el)
      | none => false

/-- The version of a construction with its first `k` fields left out, the
construction itself where `k` is 0. -/
def partKey (x : String) (k : Nat) : VerKey := if k == 0 then .node x else .part x k

/-- A construction written field by field, from the last. -/
def fieldsTr (E : Env σ) (x : String) : Nat → List (SStep × String) → Tr σ (List (Nat × VerDef))
  | _, [] => .ok []
  | k, (s, y) :: rest => do
    let v ← E.ver (partKey x k)
    let old ← E.ver (partKey x (k + 1))
    let w ← E.ver (.node y)
    let p ← pathTr E [s]
    let ds ← fieldsTr E x (k + 1) rest
    return (v, .write old p (.read w [])) :: ds

/-- The ways a conditional version is made: under its condition, and each way
it keeps the old content, which is another case of a join its condition names,
and, where it also asks for an active target, one no literal says anything
of. -/
def Env.selectCases (E : Env σ) (x : String) : List Cond :=
  match E.st.node? x with
  | some ⟨_, .ver (.cond c choice _ _), _⟩ =>
    c :: ((c.flatMap fun t => (List.range (E.arity t.join + 1)).filterMap fun i =>
      if i == t.input then none else some [⟨t.join, i⟩]) ++ (if choice.isSome then [[]] else []))
  | _ => []

/-- What a node's definition says of its content, where that has a form of a
version's definition of the problem. -/
def verTr (E : Env σ) (n : SNode σ) : Tr σ (List (Nat × VerDef)) := do
  let self ← E.ver (.node n.name)
  let copy := fun (ver : String) (path : SPath) =>
    if E.reaches ver path n.ty then do
      return [(self, VerDef.write self [] (.read (← E.ver (.node ver)) (← pathTr E path)))]
    else (.error .none : Tr σ (List (Nat × VerDef)))
  match n.kind with
  | .val (.read ver path) => copy ver path
  | .val (.guarded [] (some x)) => copy x []
  | .val (.construct tag fields) =>
    if E.builds n.ty tag fields then fieldsTr E n.name 0 fields else .error .none
  | .ver (.value x) => copy x []
  | .ver (.write old place w) =>
    if (E.st.tyOf old).any (σ.sameTy n.ty) then do
      let p ← pathTr E place
      let o ← E.ver (.node old)
      let w ← match w with
        | .value y =>
          if (pathTy σ n.ty place).any fun t => (E.st.tyOf y).any (σ.sameTy t) then do
            pure (WVal.read (← E.ver (.node y)) [])
          else pure WVal.own
        | _ => pure WVal.own
      return [(self, .write o p w)]
    else .error .none
  | .ver (.joined j ins) =>
    if ins.all fun y => (E.st.tyOf y).any (σ.sameTy n.ty) then do
      let a ← E.key (.join j)
      return [(self, .joined a ((← ins.mapM fun y => E.ver (.node y)).map some))]
    else .error .none
  | .ver (.cond c _ chosen other) =>
    if (c.all fun t => decide (t.input < E.arity t.join)) &&
        [chosen, other].all fun y => (E.st.tyOf y).any (σ.sameTy n.ty) then do
      let a ← E.key (.select n.name)
      let new ← E.ver (.node chosen)
      let o ← E.ver (.node other)
      return [(self, .joined a (some new :: List.replicate ((E.selectCases n.name).length - 1) (some o)))]
    else .error .none
  | _ => return []

/-! ## Facts of nodes -/

/-- What a node's definition says of its integers with no version written: a
literal's value, a measure's, and the tag of a construction. -/
def nodeFacts (E : Env σ) (n : SNode σ) : Tr σ (List Lit) :=
  match n.kind with
  | .val (.lit (.int b s z)) =>
    if inTypeRange σ (.owned (.int b s z)) n.ty then do
      let v ← E.ver (.node n.name)
      let a ← E.key (.read v [])
      return [.eq (Affine.var a - Affine.ofConst z)]
    else .ok []
  | .val (.measure x m) => do
    let v ← E.ver (.node n.name)
    let w ← E.ver (.node x)
    let a ← E.key (.read v [])
    let b ← E.endAt {} w [] (.measure m)
    return [.eq (Affine.var a - Affine.var b)]
  | .val (.construct tag _) =>
    if (labelAt E.labels .tag).isSome then do
      let v ← E.ver (.node n.name)
      let a ← E.endAt {} v [] .tag
      return [.eq (Affine.var a - Affine.ofConst (tag : Int))]
    else .ok []
  | _ => .ok []

/-- A computed truth value, valued with no condition: the result of a
comparison row and the comparison it states [STATE-2]. -/
def truthTr (E : Env σ) (n : SNode σ) : Tr σ (List TruthDef) :=
  match n.kind with
  | .val (.row r [a, b]) =>
    match σ.rowCmp r with
    | some op =>
      if E.valued [] n.name && (labelAt E.labels .tag).isSome then do
        let v ← E.ver (.node n.name)
        let tag ← E.endAt {} v [] .tag
        let r ← relTr E { read := none } (.cmp op (E.st.termOf a) (E.st.termOf b))
        return [{ tag, yes := 1, no := 0, stated := r.lit }]
      else .ok []
    | none => .ok []
  | _ => .ok []

/-- A type fact says that the values it names exist under its condition. -/
def presentTr (E : Env σ) (f : Fact) : Tr σ (List Lit × List Lit) := do
  let c ← condTr E f.cond
  if f.source == .type && (labelAt E.labels .present).isSome then
    let ls ← f.stated.names.mapM fun x =>
      match findAt (· == ·) E.vers (.node x) with
      | some v => if E.st.isVal x then (E.endAt {} v [] .present).map fun a => [isOne a] else pure []
      | none => pure []
    return (c, ls.flatten)
  else return ([], [])

/-! ## The obligation -/

/-- What the types of the names known to hold values of theirs state. -/
def typedFacts (E : Env σ) : Tr σ (List Lit) := do
  let rs := E.typed.flatMap fun x => match E.st.node? x with
    | some ⟨_, .val _, ty⟩ => (typeFacts σ x ty).filterMap fun s => match s with
      | .rel r => some r
      | .range _ => none
    | _ => []
  return (← skipAll (relTr E { read := none }) rs).map (·.lit)

/-- What the Measures cells and a measure's type state of the measures of
`todo` and those reached from them, each where the measure has a value. -/
def measureFactsTr (E : Env σ) (todo : List (Term × String)) : Tr σ (List Lit) := do
  let ls ← skipAll (fun p => do
    let r ← termTr E { needs := true } (.measure p.1 p.2)
    let e ← r.num E {}
    match r.need with
    | none => .error .none
    | some ds => do
      let rs ← skipAll (relTr E { read := none }) (measureRels σ E.st.tyOf p)
      let ends := match σ.range (σ.int 64 false) with
        | some (lo, hi) => if r.typed then [Lit.le (Affine.ofConst lo - e), Lit.le (e - Affine.ofConst hi)] else []
        | none => []
      return (ends ++ rs.map (·.lit)).map (under ds)) (measureClosure σ E.st.tyOf 256 [] todo)
  return ls.flatten

/-- The reads of a clause that name none of its bound variables. -/
def closedReads (c : RangeClause) : List Term :=
  ((c.binders.flatMap fun b => b.lo.reads ++ b.hi.reads) ++ (c.guards ++ c.concl).flatMap Rel.reads).filter
    fun t => t.names.all fun x => !c.binders.any (·.var == x)

/-- An obligation as a goal, with the facts it brings. -/
def goalTr (E : Env σ) : Stated → Tr σ (Goal × List Lit)
  | .rel r => do
    let x ← relTr E { needs := true } r
    let ds ← needOf x
    let ms ← measureFactsTr E (measuresIn r.reads)
    return (.rel (Der.bandAll (ds ++ [x.lit])), x.facts ++ ms)
  | .range c => do
    let s ← clauseTr E true [] c 64 []
    let ms ← measureFactsTr E (measuresIn (closedReads c))
    if readsOrdered s then return (.clause s, ms) else .error .none

/-! ## The problem -/

/-- The join an atom selects a case of. A join's own cases ask nothing, and one
left out where the join's condition asks nothing of the branches holds no
values; a conditional version's are its ways to be made. -/
def joinTr (E : Env σ) (facts : List (List Lit × Lit)) (a : Nat) : Key → Tr σ (Option Der.Join)
  | .join j =>
    let live := (E.st.joins.filter fun e => e.1.isEmpty && e.2.1 == j).map (·.2.2)
    .ok (some {
      id := a, sel := a,
      cases := (List.range (E.arity j + 1)).map fun i => if live.all (·.contains i) then [] else [Lit.bot],
      names := facts.flatMap fun f => if (f.1.flatMap Lit.atoms).contains a then f.2.atoms else [] })
  | .select x => do
    let cases ← (E.selectCases x).mapM fun c => c.mapM (tookTr E)
    return some { id := a, sel := a, cases }
  | _ => .ok none

def Env.add (E : Env σ) : Miss σ → Env σ
  | .label l => { E with labels := E.labels ++ [l] }
  | .ver k => { E with vers := E.vers ++ [k] }
  | .key k => { E with keys := E.keys ++ [k] }
  | .dom d => { E with doms := E.doms ++ [d] }
  | .loc .. | .none => E

/-- The lists with all that a translation misses added. -/
def settle {α : Type} (tr : Env σ → Tr σ α) : Nat → Env σ → Env σ
  | 0, E => E
  | n + 1, E =>
    match tr E with
    | .ok _ | .error .none | .error (.loc ..) => E
    | .error m => settle tr n (E.add m)

def settleEach {α β : Type} (tr : Env σ → α → Tr σ β) (xs : List α) (E : Env σ) : Env σ :=
  xs.foldl (fun E x => settle (tr · x) 4096 E) E

/-- The nodes whose contents the problem's versions are made of, newest
first. -/
def Env.reached (E : Env σ) : List (SNode σ) :=
  let seeds := E.vers.filterMap fun k => match k with
    | .node x | .part x _ => some x
    | .raw _ => none
  (E.st.nodes.foldl (fun (acc : List String × List (SNode σ)) n =>
    if acc.1.contains n.name then (acc.1 ++ n.reads, acc.2 ++ [n]) else acc) (seeds, [])).2

/-- One round of filling the lists. A label a later translation adds can give
an earlier one more to say, so there are several. -/
def Env.fill (facts : List Fact) (goal : Stated) (E : Env σ) : Env σ :=
  let E := settle (goalTr · goal) 4096 E
  let E := settle typedFacts 4096 E
  let E := settleEach factTr facts E
  let E := settleEach schemaTr facts E
  let ns := E.reached
  let E := settleEach verTr ns E
  let E := settleEach nodeFacts ns E
  let E := settleEach truthTr ns E
  let E := settleEach presentTr E.st.facts E
  settleEach (fun E k => joinTr E [] 0 k) E.keys E

/-- What a translation gives, an empty list where it gives nothing. -/
def orNone {α : Type} : Tr σ (List α) → List α
  | .ok l => l
  | .error _ => []

/-- Whether each read's path names only atoms before it. -/
def keysOrdered (ks : List Key) : Bool :=
  ks.zipIdx.all fun (k, i) => match k with
    | .read _ p => (Der.pathAtoms p).all (· < i)
    | _ => true

/-- The facts of a problem, each with its condition. -/
def Env.facts (E : Env σ) (facts : List Fact) (more : List Lit) : List (List Lit × Lit) :=
  let ns := E.reached
  Der.dedup (((facts.filterMap fun f => (factTr E f).toOption) ++
      (E.st.facts.filterMap fun f => (presentTr E f).toOption)).flatMap (fun f => f.2.map (f.1, ·)) ++
    (more ++ orNone (typedFacts E) ++ ns.flatMap fun n => orNone (nodeFacts E n)).map ([], ·))

/-- The problem of a goal in a state, under filled lists. -/
def Env.problem (E : Env σ) (facts : List Fact) (goal : Goal) (more : List Lit) : Problem :=
  let ns := E.reached
  let fs := E.facts facts more
  { facts := fs,
    schemas := facts.filterMap fun f => (schemaTr E f).toOption,
    reads := E.keys.zipIdx.filterMap fun (k, i) => match k with
      | .read v p => some ⟨i, v, p⟩
      | _ => none,
    vers := ns.flatMap fun n => orNone (verTr E n),
    truths := ns.flatMap fun n => orNone (truthTr E n),
    joins := E.keys.zipIdx.filterMap fun (k, i) => ((joinTr E fs i k).toOption).join,
    goal, next := localBase + 4096 }

/-- A clause as a fact with no condition. -/
def premise (s : Stated) : Fact := { id := "", cond := [], stated := s, source := .call }

/-- The environment of a problem and whether its lists number each thing
once. -/
def Env.sound (E : Env σ) : Bool :=
  noRepeat E.labels && keysOrdered E.keys && decide (E.keys.length ≤ localBase)

def envOf (st : State σ) (typed : List String) (facts : List Fact) (goal : Stated) : Env σ :=
  let E : Env σ := { st, typed }
  ((E.fill facts goal).fill facts goal).fill facts goal

/-- The problem of a relation over the values of a state, under premises. -/
def problemOf (st : State σ) (typed : List String) (ps : List Stated) (goal : Stated) : Option Problem :=
  let facts := st.facts ++ ps.map premise
  let E := envOf st typed facts goal
  match goalTr E goal with
  | .ok (g, more) => if E.sound then some (E.problem facts g more) else none
  | .error _ => none

/-- Whether the one derivation derives, in a state, a clause over its values,
from premises over them, where `typed` are names known to hold values of
their types. -/
def derivesValues (st : State σ) (typed : List String) (ps : List Stated) (goal : Stated) : Bool :=
  match problemOf st typed ps goal with
  | some p => decide p.WellFormed && decide (Der.deriveCanon p = .proved)
  | none => false

end Kernel.ObligationProblem
