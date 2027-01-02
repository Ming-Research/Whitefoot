module

public import Std.Data.HashMap
public import Whitefoot.StateListed
public import Whitefoot.ObligationProblem.Theory
public import Whitefoot.ObligationProblem.Leaf
public import Whitefoot.DerivationProof.Evaluate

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
exists there. A value of a type with neither range nor variants has no such
stand-in: a relation that reads it says nothing where it does not exist, and
`Key.ex` is the atom that says whether it does.

What has no translation is left out where it is a fact and refuses the
obligation where it is the goal. The equality of two values known to be of
their type is the comparison of all their parts (`compareTr`), as a fact and
as the goal. Another equality of two values, and `unchanged`, give as a fact
the equalities of the integers both hold, and as the goal are refused.
-/

@[expose] public section


namespace Kernel.ObligationProblem

open Der (Affine Lit VerDef WVal Schema BVar TruthDef Goal Problem EqShape)

/-- A version of a problem: a node's value or content, what the frame binds a
value's name to, a construction with its first `k` fields left out, from
which the construction is written field by field, what the alternative `i` of
a read through a reference gives, what a conditional version holds where its
condition does, and the results of the operation table row that the domain
predicate `i` names, read along its operands' values. -/
inductive VerKey where
  | node (x : String)
  | raw (x : String)
  | part (x : String) (k : Nat)
  | alt (x : String) (i : Nat)
  | taken (x : String)
  | app (i : Nat)
  deriving DecidableEq, Repr

mutual
/-- A row as one atom is known by: each integer it reads is the expression that
read is translated to, so that the same row over one part of one version has
one atom however its reads are written. What is no such integer is known by
its spelling. -/
inductive Spelled where
  | term (t : Term)
  | int (bits : Nat) (signed : Bool) (e : Affine)
  | row (r : String) (tys : List String) (args : SpelledArgs)
  | add (a b : Spelled)
  | sub (a b : Spelled)
  | mul (a b : Spelled)

/-- The operands of a row. -/
inductive SpelledArgs where
  | nil
  | cons (s : Spelled) (rest : SpelledArgs)
end

mutual
def Spelled.same : Spelled → Spelled → Bool
  | .term t, .term t' => t.beq t'
  | .int b s e, .int b' s' e' => b == b' && s == s' && decide (e = e')
  | .row r tys args, .row r' tys' args' => r == r' && tys == tys' && SpelledArgs.same args args'
  | .add a b, .add a' b' | .sub a b, .sub a' b' | .mul a b, .mul a' b' => Spelled.same a a' && Spelled.same b b'
  | _, _ => false

def SpelledArgs.same : SpelledArgs → SpelledArgs → Bool
  | .nil, .nil => true
  | .cons s r, .cons s' r' => Spelled.same s s' && SpelledArgs.same r r'
  | _, _ => false
end

mutual
/-- The term with each expression the literal it is under the atoms' values. -/
def Spelled.fill (val : Der.Atom → Int) : Spelled → Term
  | .term t => t
  | .int b s e => .lit b s (e.eval val)
  | .row r tys args => .row r tys (SpelledArgs.fill val args)
  | .add a b => .add (Spelled.fill val a) (Spelled.fill val b)
  | .sub a b => .sub (Spelled.fill val a) (Spelled.fill val b)
  | .mul a b => .mul (Spelled.fill val a) (Spelled.fill val b)

def SpelledArgs.fill (val : Der.Atom → Int) : SpelledArgs → Terms
  | .nil => .nil
  | .cons s r => .cons (Spelled.fill val s) (SpelledArgs.fill val r)
end

mutual
/-- Whether each expression names only atoms below a number. -/
def Spelled.atomsBelow (i : Nat) : Spelled → Bool
  | .term _ => true
  | .int _ _ e => e.atoms.all (· < i)
  | .row _ _ args => SpelledArgs.atomsBelow i args
  | .add a b | .sub a b | .mul a b => Spelled.atomsBelow i a && Spelled.atomsBelow i b

def SpelledArgs.atomsBelow (i : Nat) : SpelledArgs → Bool
  | .nil => true
  | .cons s r => Spelled.atomsBelow i s && SpelledArgs.atomsBelow i r
end

/-- An atom: a read of a version, a term read as the integer it is, whether a
term is an integer, as 1 or 0, the selector of a join, the selector of a conditional version, whether a node
holds an owned value, as 1 or 0, whether a literal over the atoms before it
holds, as 1 or 0, and whether a condition over the branches taken holds, as 1 or 0. -/
inductive Key where
  | read (ver : Nat) (path : List Der.Step)
  | term (s : Spelled)
  | made (s : Spelled)
  | join (j : String)
  | select (x : String)
  | ex (x : String)
  | holds (l : Lit)
  | cond (c : Cond)

def Key.same : Key → Key → Bool
  | .read v p, .read v' p' => v == v' && p == p'
  | .term s, .term s' => s.same s'
  | .made s, .made s' => s.same s'
  | .join j, .join j' => j == j'
  | .select x, .select x' => x == x'
  | .ex x, .ex x' => x == x'
  | .holds l, .holds l' => decide (l = l')
  | .cond c, .cond c' => decide (c = c')
  | _, _ => false

def sameTys (σ : StateSetting) : List σ.Ty → List σ.Ty → Bool
  | [], [] => true
  | a :: as, b :: bs => σ.sameTy a b && sameTys σ as bs
  | _, _ => false

/-- A domain predicate: a query row at its type arguments and its operands'
types. With `made` false it also names the row whose results a version holds
(`VerKey.app`). `made` asks whether the row gives a truth value, instead of whether it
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
their type, those known to hold some owned value, and the lists that number a
problem's parts. -/
structure Env (σ : StateSetting) where
  st : State σ
  typed : List String
  made : List String := []
  labels : Labels := []
  vers : List VerKey := []
  keys : List Key := []
  doms : List (DomKey σ) := []
  /-- Measures read by the premises of this obligation. -/
  premiseMeasures : List (Term × String) := []
  /-- Size of the largest relation whose applications can be matched. -/
  relationSize : Nat := 0

/-- The first number of a range clause's own atoms, above every atom a list
numbers. -/
def localBase : Nat := 1000000

/-- Where a term is read: the condition of its fact, the bound variables with
their atoms, a clause's own reads, the names known to have a value, and
whether the literals that make each read defined are asked for. -/
structure Ctx where
  cond : Cond := []
  bound : List (String × Der.Atom) := []
  locals : List Der.Read := []
  read : List String := []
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
known to hold a value. -/
def Env.valued (E : Env σ) (c : Cond) (x : String) : Bool :=
  E.typed.contains x || E.made.contains x ||
    E.st.facts.any fun f => f.source == .type && f.cond.all c.contains && f.stated.names.contains x

/-- The node whose content a node has whole, whatever that is: the value of a
version that is one, and the version a value is the whole of, where the
value's type leaves no content out. -/
def _root_.Kernel.SNode.whole (n : SNode σ) : Option String :=
  match n.kind with
  | .ver (.value y) => some y
  | .val (.read y []) => if (σ.range n.ty).isNone && (σ.variants n.ty).isNone then some y else none
  | _ => none

def Env.wholeOf (E : Env σ) : Nat → String → String
  | 0, x => x
  | n + 1, x =>
    match (E.st.node? x).bind SNode.whole with
    | some y => E.wholeOf n y
    | none => x

/-- The oldest node that has a node's content whole, so that one atom says of
all of them whether they hold a value. -/
def Env.holder (E : Env σ) (x : String) : String := E.wholeOf E.st.nodes.length x

/-- The atom that says whether a node holds a value. -/
def Env.exAt (E : Env σ) (x : String) : Tr σ Der.Atom := E.key (.ex (E.holder x))

/-- The version a name is read at, its type, and whether it is known to hold a
value of its type. A value of a type with neither range nor variants is bound
only where it has a content, so one that is read has it. -/
def Env.nameAt (E : Env σ) (C : Ctx) (x : String) : Option (VerKey × σ.Ty × Bool) :=
  match E.st.node? x with
  | some ⟨_, .val _, ty⟩ =>
    some (if E.valued C.cond x || (defaultHeld σ ty).isNone then .node x else .raw x, ty, E.typed.contains x)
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

/-- A symbolic path, each subscript the value it names. -/
def pathTr (E : Env σ) (p : SPath) : Tr σ (List Der.Step) :=
  p.mapM fun s => match s with
    | .index x => do
      let v ← E.ver (.node x)
      let a ← E.key (.read v [])
      return .sub (Affine.var a)
    | .field f => return .sel (← E.label (.field f))
    | .payload v f => return .sel (← E.label (.payload v f))

/-- Whether a version along a path has the type of a node. -/
def Env.reaches (E : Env σ) (ver : String) (path : SPath) (ty : σ.Ty) : Bool :=
  ((E.st.tyOf ver).bind fun t => pathTy σ t path).any (σ.sameTy ty)

/-- The part a node is a copy of: a read, a value that is another where it
exists, and a version that is a value. -/
def Env.copyOf (E : Env σ) (n : SNode σ) : Option (String × SPath) :=
  (match n.kind with
    | .val (.read ver path) => some (ver, path)
    | .val (.guarded [] (some x)) | .ver (.value x) => some (x, [])
    | _ => none).filter fun c => E.reaches c.1 c.2 n.ty

/-- A symbolic path, each subscript read where `g` says its value is. -/
def originPath (E : Env σ) (g : String → Tr σ (Nat × List Der.Step)) (p : SPath) : Tr σ (List Der.Step) :=
  p.mapM fun s => match s with
    | .index x => do
      let o ← g x
      let a ← E.key (.read o.1 o.2)
      return .sub (Affine.var a)
    | .field f => return .sel (← E.label (.field f))
    | .payload v f => return .sel (← E.label (.payload v f))

/-- The version a node's parts are read at, and the path there: that of what it
is a copy of, so that two reads of one place name one version. A subscript on
the way is read where its own value is, as a term's subscript is. -/
def Env.origin (E : Env σ) : Nat → String → Tr σ (Nat × List Der.Step)
  | 0, x => (E.ver (.node x)).map (·, [])
  | n + 1, x =>
    match (E.st.node? x).bind E.copyOf with
    | some c => do
      let o ← E.origin n c.1
      let p ← originPath E (E.origin n) c.2
      return (o.1, o.2 ++ p)
    | none => (E.ver (.node x)).map (·, [])

/-- A projection and a slot below it are different observations. Both
depend on the captured source and the version supplying its contents. -/
def runRead (n : SNode σ) : Option (String × RangeSource × Option SPath) :=
  match n.kind with
  | .val (.projection ver src) => some (ver, src, none)
  | .val (.slot ver src path) => some (ver, src, some path)
  | _ => none

/-- Read identical range observations at one version, keeping private
observations and reads of a changed version distinct [STATE-3, STATE-6]. -/
def Env.runTwin (E : Env σ) (x : String) : Option String :=
  match E.st.node? x with
  | some n =>
    match runRead n with
    | some key => (E.st.nodes.find? fun m => runRead m == some key && σ.sameTy n.ty m.ty).map (·.name)
    | none => none
  | none => none

def Env.runName (E : Env σ) (x : String) : String := (E.runTwin x).getD x

def Env.nameVer (E : Env σ) : VerKey → Tr σ (Nat × List Der.Step)
  -- A name that stays is passed on as it is. As the result of a lookup it would
  -- keep the whole environment in the key, which the kernel then walks.
  | .node x =>
    match E.runTwin x with
    | some y => E.origin E.st.nodes.length y
    | none => E.origin E.st.nodes.length x
  | .raw x =>
    match E.runTwin x with
    | some y => (E.ver (.raw y)).map (·, [])
    | none => (E.ver (.raw x)).map (·, [])
  | k => (E.ver k).map (·, [])

def isOne (a : Der.Atom) : Lit := .eq (Affine.var a - Affine.ofConst 1)

/-- That a node holds a value, by its atom. -/
def exists_ (a : Der.Atom) : Lit := .le (Affine.ofConst 1 - Affine.var a)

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

/-- What a part's range, or the numbers of its variants, state of it where it
holds a value of its type, for the labels the problem has. A type with no
variant states nothing [STATE-2]. -/
def rangeFacts (E : Env σ) (C : Ctx) (v : Nat) (p : List Der.Step) (ty : σ.Ty) : Tr σ (List Lit) :=
  match σ.range ty, σ.variants ty with
  | some (lo, hi), _ => do
    let a ← E.readAt C v p
    return [.le (Affine.ofConst lo - Affine.var a), .le (Affine.var a - Affine.ofConst hi)]
  | none, some vs =>
    if !vs.isEmpty && (labelAt E.labels .tag).isSome then do
      let a ← E.endAt C v p .tag
      return [.le (Affine.ofConst 0 - Affine.var a), .le (Affine.var a - Affine.ofConst ((vs.length : Int) - 1))]
    else .ok []
  | none, none => .ok []

/-- That a part is present, where some read of the problem asks it. -/
def presentFacts (E : Env σ) (C : Ctx) (v : Nat) (p : List Der.Step) (ty : σ.Ty) : Tr σ (List Lit) :=
  if (labelAt E.labels .present).isSome then do
    let a ← E.endAt C v p .present
    match σ.floatOf ty with
    | some n =>
      if (labelAt E.labels (.floatAt n)).isSome then
        return [isOne a, isOne (← E.endAt C v p (.floatAt n))]
      else return [isOne a]
    | none => return [isOne a]
  else .ok []

/-- What holds of a part that needs `need` to hold a value of its type. -/
def partFacts (E : Env σ) (C : Ctx) (v : Nat) (p : List Der.Step) (ty : σ.Ty) :
    Option (List Lit) → Tr σ (List Lit)
  | some ds => do
    let rs ← rangeFacts E C v p ty
    let ps ← presentFacts E C v p ty
    return (rs ++ ps).map (under ds)
  | none => .ok []

/-- A selection's translation: the part of type `ty` at the path `p` of the
version `r` reads, which needs `conds` where that version is known to hold a
value of its type, and otherwise that the path reaches a value. -/
def Res.step (E : Env σ) (C : Ctx) (r : Res σ) (v : Nat) (p : List Der.Step) (ty : σ.Ty)
    (conds : Tr σ (List Lit)) (inner : Option (List Lit)) : Tr σ (Res σ) :=
  let sure := (σ.range ty).isSome && r.typed
  if !C.needs then .ok ⟨.at v p ty, sure, r.typed, none, []⟩
  else if r.typed then do
    let cs ← conds
    let fs ← partFacts E C v p ty ((both r.need inner).map (· ++ cs))
    return ⟨.at v p ty, sure, true, (both r.need inner).map (· ++ cs), r.facts ++ fs⟩
  else do
    let a ← E.endAt C v p .present
    return ⟨.at v p ty, sure, false, (both r.need inner).map (· ++ [isOne a]), r.facts⟩

/-- The point supplied the checked observation itself. This does not
give the selected version the type or content of that observation. -/
def Env.madeChecked (E : Env σ) (x : String) : Bool :=
  E.made.contains x && match E.st.node? x with
    | some ⟨_, .val (.checkedMeasure ..), _⟩ => true
    | _ => false

/-- What a name needs to have a value: nothing where it is known to have one or
its type gives it a stand-in, and otherwise that its node holds one. -/
def nameNeed (E : Env σ) (C : Ctx) (x : String) (ty : σ.Ty) (typed : Bool) : Tr σ (List Lit) :=
  if typed || (defaultHeld σ ty).isSome || C.read.contains x || E.madeChecked x || !C.needs then .ok []
  else (E.exAt x).map fun a => [exists_ a]

/-- The observation's presence and the matched measure's presence
coincide on a checked base with no frame default. -/
def Env.checkedSource (E : Env σ) (m : String) : Term → Option String
  | .name x => if E.st.scalarBase x m = x then none else some x
  | _ => none

/-- What a measure of a part needs to have a value. -/
def measureNeed (E : Env σ) (C : Ctx) (t : Term) (r : Res σ) (v : Nat) (p : List Der.Step) (ty : σ.Ty) (m : String) :
    Tr σ (Option (List Lit)) :=
  if !C.needs then .ok none
  else if r.typed then .ok (if σ.hasMeasure ty m then r.need else none)
  -- A supplied check already witnesses existence. Use the same
  -- availability atom as the direct read. Otherwise keep the check's
  -- own existence condition, including for partial projections.
  else if let some x := E.checkedSource m t then
    if E.madeChecked x then do
      let selected := E.st.scalarBase x m
      let o ← E.nameVer (.node selected)
      -- madeHere can restate the direct read only if both keys exist.
      let a ← E.exAt selected
      (E.endAt C o.1 o.2 (.measured m)).map fun b => r.need.map (· ++ [exists_ a, isOne b])
    else .ok r.need
  else (E.endAt C v p (.measured m)).map fun b => r.need.map (· ++ [isOne b])

/-- That a measure whose needs are known has a value where they hold, stated
where some read of the problem asks it. The version read holds a value of its
type (`typed`), which has the measure. -/
def measuredFacts (E : Env σ) (C : Ctx) (v : Nat) (p : List Der.Step) (m : String) (typed : Bool) :
    Option (List Lit) → Tr σ (List Lit)
  | some ds =>
    if typed && (labelAt E.labels (.measured m)).isSome then
      (E.endAt C v p (.measured m)).map fun b => [under ds (isOne b)]
    else .ok []
  | none => .ok []

mutual
/-- The names that have a value wherever a term has one. -/
def evaluated : Term → List String
  | .name x => [x]
  | .field t _ | .payload t _ _ | .measure t _ => evaluated t
  | .index t i | .add t i | .sub t i | .mul t i => evaluated t ++ evaluated i
  | .row _ _ args => evaluatedEach args
  | .lit .. | .flt .. | .entry _ | .deref _ => []

def evaluatedEach : Terms → List String
  | .nil => []
  | .cons t r => evaluated t ++ evaluatedEach r
end

/-- That an atom is 1, where the problem has it. -/
def madeAtom : Tr σ Der.Atom → List Lit
  | .ok a => [isOne a]
  | .error _ => []

/-- What a translation gives, an empty list where it gives nothing. -/
def orNone {α : Type} : Tr σ (List α) → List α
  | .ok l => l
  | .error _ => []

/-- The width and the sign of an integer type. -/
def intForm (σ : StateSetting) (ty : σ.Ty) : Option (Nat × Bool) :=
  ([8, 16, 32, 64].flatMap fun b => [(b, false), (b, true)]).find? fun w => σ.sameTy (σ.int w.1 w.2) ty

/-- Whether a name is read at one version under every condition. -/
def Env.settled (E : Env σ) (x : String) : Bool :=
  match E.st.node? x with
  | some ⟨_, .val _, ty⟩ => E.valued [] x || (defaultHeld σ ty).isNone
  | _ => true

/-- An operand as its row's atom is known by it, with the literals under which
its reads have their values. -/
abbrev Operand := Spelled × Option (List Lit)

/-- Whether a value is a read of a place, which every node that states it has
alike. -/
def readsPlace : SVal → Bool
  | .read .. | .slot .. | .projection .. => true
  | _ => false

/-- The one name of a read: a state may have a node for each time a place is
read, and the first of the same read and type stands for them all. -/
def Env.alike (E : Env σ) (x : String) : String :=
  match E.st.node? x with
  | some ⟨_, .val sv, ty⟩ =>
    if readsPlace sv then
      match E.st.nodes.find? fun n => decide (n.kind = .val sv) && σ.sameTy n.ty ty with
      | some n => n.name
      | none => x
    else x
  | _ => x

/-- The one name of a read, where neither name is a bound variable. -/
def Env.oneName (E : Env σ) (C : Ctx) (x : String) : String :=
  if (C.bound.lookup x).isNone && (C.bound.lookup (E.alike x)).isNone then E.alike x else x

/-- A read with each name it reads the one name of its read. -/
def Env.renamed (E : Env σ) (C : Ctx) : Term → Term
  | .name x => .name (E.oneName C x)
  | .field t f => .field (E.renamed C t) f
  | .payload t v f => .payload (E.renamed C t) v f
  | .index t i => .index (E.renamed C t) (E.renamed C i)
  | .measure t m => .measure (E.renamed C t) m
  | t => t

/-- An operand known by its spelling. -/
def Env.spelling (E : Env σ) (C : Ctx) (t : Term) : Operand := (.term (E.renamed C t), some [])

/-- The translation of a name. -/
def nameTr (E : Env σ) (C : Ctx) (x : String) : Tr σ (Res σ) :=
  match C.bound.lookup x with
  | some a => .ok { shape := .num (Affine.var a), sure := true }
  | none =>
    match E.nameAt C x with
    | some (k, ty, typed) => do
      let v ← E.nameVer k
      let need ← nameNeed E C x ty typed
      return { shape := .at v.1 v.2 ty, sure := (σ.range ty).isSome, typed, need := some need }
    | none =>
      match σ.constant x with
      | some (_, some z) => .ok { shape := .num (Affine.ofConst z), sure := true }
      | _ => .error .none

/-- An operand that `tr` translates: its expression, where that is an integer
wherever the operand has a value. -/
def readOperand (E : Env σ) (C : Ctx) (t : Term) (tr : Tr σ (Res σ)) : Tr σ Operand :=
  match (typeOf σ.toRelSetting (E.typeName C) t).bind (intForm σ) with
  | some w =>
    match tr with
    | .ok r => if r.sure then (r.num E C).map fun e => (.int w.1 w.2 e, r.need) else .ok (E.spelling C t)
    | .error .none => .ok (E.spelling C t)
    | .error m => .error m
  | none => .ok (E.spelling C t)

/-- An operand that is no row and no arithmetic, `tr` its translation. A name is
read as one that has its value under every condition, by the one name of its
read. -/
def sharedRead (E : Env σ) (C : Ctx) (t : Term) (tr : Tr σ (Res σ)) : Tr σ Operand :=
  match t with
  | .name x =>
    readOperand E C (.name x) (nameTr E { C with cond := [] } (E.oneName C x))
  | t => if (evaluated t).all E.settled then readOperand E C t tr else .ok (E.spelling C t)

/-- A term no part of which has another translation, as one atom; a term
under a bound variable has none. -/
def opaqueTerm (E : Env σ) (C : Ctx) (t : Term) (s : Spelled) : Tr σ Affine :=
  if (t.names ++ (s.fill fun _ => 0).names).any fun x => (C.bound.lookup x).isSome then .error .none
  else (E.key (.term s)).map Affine.var

/-- What a row needs to be an integer: that it is one of its operands' values,
by its atom, and what its operands need to have them. -/
def opaqueNeed (E : Env σ) (C : Ctx) (x : Operand) : Tr σ (Option (List Lit)) :=
  if C.needs then (E.key (.made x.1)).map fun a => x.2.map (isOne a :: ·)
  else .ok none

/-- A product: affine where a factor is a constant. -/
def mulTr (E : Env σ) (C : Ctx) (a b : Term) (e e' : Affine) : Tr σ Affine :=
  if e.isConst then .ok (Affine.scale e.const e')
  else if e'.isConst then .ok (Affine.scale e'.const e)
  else opaqueTerm E C (.mul a b) (.mul (.int 64 true e) (.int 64 true e'))

/-- The version a supplied observation was checked against for its length, where
the part at a path of a version is that observation. -/
def Env.lengthOf (E : Env σ) (v : Nat) (p : List Der.Step) : Option String :=
  E.made.findSome? fun c => match E.st.node? c with
    | some ⟨_, .val (.checkedMeasure x _ m), ty⟩ =>
      if m = "len" ∧ E.st.scalarBase c m ≠ c ∧ (E.st.tyOf x).any (σ.sameTy ty) = true then
        match E.nameVer (.node x) with
        | .ok o => if o.1 == v && o.2 == p then some (E.st.scalarBase c m) else none
        | .error _ => none
      else none
    | _ => none

/-- The length that bounds a subscript: of a checked observation, its version's,
which a clause beside it reads as well. -/
def Env.lengthAt (E : Env σ) (C : Ctx) (v : Nat) (p : List Der.Step) : Tr σ Der.Atom :=
  match E.lengthOf v p with
  | some y => do
    let o ← E.nameVer (.node y)
    E.endAt C o.1 o.2 (.measure "len")
  | none => E.endAt C v p (.measure "len")

/-- What a subscript of a value of type `ty` needs to select a slot. A
subscript that selects a segment selects none: `1 <= 0`. -/
def slotConds (E : Env σ) (C : Ctx) (v : Nat) (p : List Der.Step) (ty : σ.Ty) (e : Affine) : Tr σ (List Lit) := do
  let a ← E.lengthAt C v p
  return (if σ.selectsElement ty then [] else [.le (Affine.ofConst 1)]) ++
    [.le (Affine.ofConst 0 - e), .le (e - Affine.var a + Affine.ofConst 1)]

/-- What a payload field needs to be selected: that its variant is held. -/
def tagConds (E : Env σ) (C : Ctx) (v : Nat) (p : List Der.Step) (n : Nat) : Tr σ (List Lit) := do
  let a ← E.endAt C v p .tag
  return [Der.variantLit a n true]

/-- Whether a term is an integer where its needs hold, which give the part it
reads a value in its type's range. -/
def Res.ints (r : Res σ) : Bool :=
  r.sure || match r.shape with
    | .num _ => true
    | .at _ _ ty => (σ.range ty).isSome

/-- What two operands need, where each is an integer then. -/
def Res.needs (x y : Res σ) : Option (List Lit) :=
  if x.ints && y.ints then both x.need y.need else none

/-- Only the numerical leaf follows the selected version. The need
for the original observation still belongs to the term being measured. -/
def Env.measureAt (E : Env σ) (C : Ctx) (t : Term) (v : Nat) (p : List Der.Step) (m : String) :
    Tr σ Der.Atom :=
  match t with
  | .name x =>
    if E.st.scalarBase x m = x then E.endAt C v p (.measure m)
    else do
      let o ← E.nameVer (.node (E.st.scalarBase x m))
      E.endAt C o.1 o.2 (.measure m)
  | _ => E.endAt C v p (.measure m)

mutual
/-- The translation of a term over the state's values. -/
def termTr (E : Env σ) (C : Ctx) : Term → Tr σ (Res σ)
  | .lit _ _ z => .ok { shape := .num (Affine.ofConst z), sure := true }
  | .name x => nameTr E C x
  | .field t f => do
    let r ← termTr E C t
    match r.shape with
    | .at v p ty =>
      match σ.field ty f with
      | some (_, ty') => do
        let l ← E.label (.field f)
        r.step E C v (p ++ [.sel l]) ty' (.ok []) (some [])
      | none => .error .none
    | _ => .error .none
  | .payload t vn f => do
    let r ← termTr E C t
    match r.shape with
    | .at v p ty =>
      match (σ.variants ty).bind (indexIn vn), σ.payloadField ty vn f with
      | some n, some (_, ty') => do
        let l ← E.label (.payload vn f)
        r.step E C v (p ++ [.sel l]) ty' (tagConds E C v p n) (some [])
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
        let x ← r.step E C v (p ++ [.sub e]) ty' (slotConds E C v p ty e) (if ri.ints then ri.need else none)
        return { x with facts := ri.facts ++ x.facts }
      | none => .error .none
    | _ => .error .none
  | .measure t m => do
    let r ← termTr E C t
    match r.shape with
    | .at v p ty => do
      let a ← E.measureAt C t v p m
      let need ← measureNeed E C t r v p ty m
      let has ← measuredFacts E C v p m r.typed need
      return ⟨.num (Affine.var a), true, r.typed, need, r.facts ++ has⟩
    | _ => .error .none
  | .add a b => do
    let x ← termTr E C a
    let y ← termTr E C b
    let e ← x.num E C
    let e' ← y.num E C
    return ⟨.num (e + e'), true, true, x.needs y, x.facts ++ y.facts⟩
  | .sub a b => do
    let x ← termTr E C a
    let y ← termTr E C b
    let e ← x.num E C
    let e' ← y.num E C
    return ⟨.num (e - e'), true, true, x.needs y, x.facts ++ y.facts⟩
  | .mul a b => do
    let x ← termTr E C a
    let y ← termTr E C b
    let e ← x.num E C
    let e' ← y.num E C
    let r ← mulTr E C a b e e'
    return ⟨.num r, true, true, x.needs y, x.facts ++ y.facts⟩
  | .row r tys args => do
    let x ← spellArgs E C args
    let e ← opaqueTerm E C (.row r tys args) (.row r tys x.1)
    let need ← opaqueNeed E C (.row r tys x.1, x.2)
    return ⟨.num e, false, true, need, []⟩
  | .flt .. | .entry _ | .deref _ => .error .none

/-- A row or arithmetic among the operands of a row; none for a read. -/
def spellTr (E : Env σ) (C : Ctx) : Term → Option (Tr σ Operand)
  | .row r tys args => some do
    let x ← spellArgs E C args
    return (.row r tys x.1, x.2)
  | .add a b => some do
    let x ← (match spellTr E C a with
      | some x => x
      | none => sharedRead E C a (termTr E C a))
    let y ← (match spellTr E C b with
      | some x => x
      | none => sharedRead E C b (termTr E C b))
    return (.add x.1 y.1, both x.2 y.2)
  | .sub a b => some do
    let x ← (match spellTr E C a with
      | some x => x
      | none => sharedRead E C a (termTr E C a))
    let y ← (match spellTr E C b with
      | some x => x
      | none => sharedRead E C b (termTr E C b))
    return (.sub x.1 y.1, both x.2 y.2)
  | .mul a b => some do
    let x ← (match spellTr E C a with
      | some x => x
      | none => sharedRead E C a (termTr E C a))
    let y ← (match spellTr E C b with
      | some x => x
      | none => sharedRead E C b (termTr E C b))
    return (.mul x.1 y.1, both x.2 y.2)
  | _ => none

def spellArgs (E : Env σ) (C : Ctx) : Terms → Tr σ (SpelledArgs × Option (List Lit))
  | .nil => .ok (.nil, some [])
  | .cons t r => do
    let x ← (match spellTr E C t with
      | some x => x
      | none => sharedRead E C t (termTr E C t))
    let y ← spellArgs E C r
    return (.cons x.1 y.1, both x.2 y.2)
end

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
      let rest ← operandsTr E C ts
      return (e :: rest.1, both r.need rest.2.1, r.facts ++ rest.2.2)

/-- The value of an operand whose integer is `z`: that integer, or the float of
the given width whose bits it is. -/
def operandVal : Option Nat → Int → Val
  | none, z => .int z
  | some n, z => .other (.float n z.toNat)

/-- A query receives the same typed operands as the underlying operation. -/
def DomKey.at (d : DomKey σ) (zs : List Int) : Option Bool :=
  let vs := if d.ats.any (fun t => (σ.floatOf t).isSome) then
    List.zipWith operandVal (d.ats.map σ.floatOf) zs else zs.map Val.int
  match σ.rowValue d.row d.tys d.ats vs with
  | some (.other w) => w.bool?
  | _ => none

/-- Whether a predicate holds at integers: that its row gives `True`, or, for
`made`, that it gives a truth value. -/
def DomKey.holds (d : DomKey σ) (zs : List Int) : Bool :=
  if d.made then (d.at zs).isSome else d.at zs == some true

/-- A domain predicate at its operands: its value where each is constant
[OP-17], and otherwise an atom. -/
def domLit (E : Env σ) (d : DomKey σ) (es : List Affine) : Tr σ Lit :=
  if es.all Affine.isConst then return if d.holds (es.map (·.const)) then Lit.top else Lit.bot
  else do
    let k ← E.dom d
    return .dom k es true

/-- A domain atom's translation. -/
def integerDomainTr (E : Env σ) (C : Ctx) (q : String) (tys : List σ.Ty) (args : List Term) (ats : List σ.Ty) :
    Tr σ RelRes := do
  let x ← operandsTr E C args
  let k ← domLit E ⟨q, tys, ats, false⟩ x.1
  let m ← domLit E ⟨q, tys, ats, true⟩ x.1
  return { lit := k, need := x.2.1.map (· ++ [m]), facts := x.2.2, made := [m] }

/-- A truth row of two literals. -/
def rowLit : TruthRow → Lit → Lit → Tr σ Lit
  | .band, a, b => .ok (.band a b)
  | .bor, a, b => .ok (.bor a b)
  | .bxor, a, b => .ok (.bxor a b)
  | .bnot, _, _ => .error .none

/-- What a reader knows of a value beside that a term has it: nothing, that it
is an integer, or that it holds a variant. -/
inductive MadeAs where
  | value | int | tag
  deriving DecidableEq

/-- That a part that has a value is present: at once where every value lies in
its type's range, and otherwise where the integer or the tag it is known to be
does. -/
def partMade (E : Env σ) (C : Ctx) (k : MadeAs) (v : Nat) (p : List Der.Step) (ty : σ.Ty) : Tr σ (List Lit) := do
  let a ← E.endAt C v p .present
  match σ.range ty with
  | some (lo, hi) =>
    if k = .int then do
      let x ← E.readAt C v p
      return [under [.le (Affine.ofConst lo - Affine.var x), .le (Affine.var x - Affine.ofConst hi)] (isOne a)]
    else return []
  | none =>
    match σ.variants ty with
    | some (_ :: vs) =>
      if k = .tag then do
        let x ← E.endAt C v p .tag
        return [under [.le (Affine.var x - Affine.ofConst (vs.length : Int))] (isOne a)]
      else return []
    | _ => return [isOne a]

/-- `partMade` of the part a translated term reads. Of a version known to hold
a value of its type the parts' own facts say it. -/
def lastMade (E : Env σ) (C : Ctx) (k : MadeAs) (r : Res σ) : Tr σ (List Lit) :=
  if r.typed then .ok []
  else match r.shape with
    | .num _ => .ok []
    | .at v p ty => partMade E C k v p ty

/-! ### Results of rows

Two results of a row at operands that are one value are one value [STATE-3], so
a result is the read of a version of the row's own along its operands' values: a
relation over a row's term and a value the state computed by that row name one
atom where their operands do, a clause's once its bound variables are replaced
[DER-1]. -/

/-- An operand of a row: its value, the width of the float whose bits that is,
where it is a float, and the literals under which the operand has a value. -/
abbrev RowOperand := Affine × Option Nat × List Lit

/-- An operand that is no row's result: an integer, or the bits of a float of a
part known to have its type. -/
def operandRead (E : Env σ) (C : Ctx) (t : Term) : Tr σ RowOperand := do
  let r ← termTr E { C with needs := true } t
  match r.need with
  | none => .error .none
  | some ds => do
    let e ← r.num E { C with needs := true }
    if r.sure then return (e, none, ds)
    else match r.shape with
      | .at v p ty => match σ.floatOf ty with
        | some n =>
          if r.typed then return (e, some n, ds)
          else return (e, some n, isOne (← E.endAt C v p (.floatAt n)) :: ds)
        | none => .error .none
      | .num _ => .error .none

/-- A row's result: the version that holds the row's results, the path of its
operands' values, and the result's type. -/
structure RowRes (σ : StateSetting) where
  ver : Nat
  path : List Der.Step
  ty : σ.Ty

def rowResult (E : Env σ) (C : Ctx) (q : String) (tys : List String) (args : Terms)
    (x : List Affine × List (Option Nat) × List Lit) : Tr σ (RowRes σ) :=
  match tys.mapM σ.named, typesOf σ.toRelSetting (E.typeName C) args with
  | some ts, some ats =>
    match σ.rowType q ts ats with
    | some ty =>
      if x.1.length = ats.length ∧ x.2.1 = ats.map σ.floatOf then do
        let i ← E.dom ⟨q, ts, ats, false⟩
        let v ← E.ver (.app i)
        return ⟨v, x.1.map .sub, ty⟩
      else .error .none
    | none => .error .none
  | _, _ => .error .none

/-- A row's result as an operand, which has a value where the row gives one of
its type. -/
def rowOperand (E : Env σ) (C : Ctx) (r : RowRes σ) (ds : List Lit) : Tr σ RowOperand := do
  let p ← E.endAt C r.ver r.path .present
  let a ← E.readAt C r.ver r.path
  if (σ.range r.ty).isSome then return (Affine.var a, none, ds ++ [isOne p])
  else match σ.floatOf r.ty with
    | some n => return (Affine.var a, some n, ds ++ [isOne p])
    | none => .error .none

/-- Arithmetic combines only integer operands. Each result read keeps
the conditions under which it supplied an integer. -/
def arithOperand (op : Affine → Affine → Tr σ Affine) (left right : Tr σ RowOperand) : Tr σ RowOperand := do
  let x ← left
  let y ← right
  if x.2.1 = none ∧ y.2.1 = none then do
    let e ← op x.1 y.1
    return (e, none, x.2.2 ++ y.2.2)
  else .error .none

mutual
/-- An operand of a row. -/
def operandTr (E : Env σ) (C : Ctx) : Term → Tr σ RowOperand
  | .flt w b => .ok (Affine.ofConst (b : Int), some w, [])
  | .row q tys args => do
    let x ← rowOperands E C args
    let r ← rowResult E C q tys args x
    rowOperand E C r x.2.2
  | .add a b => arithOperand (fun x y => .ok (x + y)) (operandTr E C a) (operandTr E C b)
  | .sub a b => arithOperand (fun x y => .ok (x - y)) (operandTr E C a) (operandTr E C b)
  | .mul a b => arithOperand (mulTr E C a b) (operandTr E C a) (operandTr E C b)
  | t => operandRead E C t

/-- The operands of a row, in order. -/
def rowOperands (E : Env σ) (C : Ctx) : Terms → Tr σ (List Affine × List (Option Nat) × List Lit)
  | .nil => .ok ([], [], [])
  | .cons t ts => do
    let x ← operandTr E C t
    let y ← rowOperands E C ts
    return (x.1 :: y.1, x.2.1 :: y.2.1, x.2.2 ++ y.2.2)
end

/-- Float bits travel with their widths. Outside a context that checks
needs, only unconditional operands can be used directly. -/
def domainTr (E : Env σ) (C : Ctx) (q : String) (tys : List σ.Ty) (args : Terms) (ats : List σ.Ty) :
    Tr σ RelRes :=
  if ats.any (fun t => (σ.floatOf t).isSome) then do
    let x ← rowOperands E C args
    if x.2.1 = ats.map σ.floatOf ∧ (C.needs = true ∨ x.2.2 = []) then do
      let k ← domLit E ⟨q, tys, ats, false⟩ x.1
      let m ← domLit E ⟨q, tys, ats, true⟩ x.1
      return { lit := k, need := some (x.2.2 ++ [m]), made := [m] }
    else .error .none
  else integerDomainTr E C q tys args.toList ats

/-- That a row's result holds a variant: its literal, the literals under which
the operands have values, and the one that says that the row gives a value
then. -/
structure RowTruth where
  lit : Lit
  seen : List Lit
  present : Lit

/-- A known query supplies both its truth and its production condition
when its operands are available, including after binder substitution. -/
def floatQueryFact (E : Env σ) (C : Ctx) (q : String) (tys : List String) (args : Terms) : Tr σ RowTruth :=
  match tys.mapM σ.named, typesOf σ.toRelSetting (E.typeName C) args with
  | some ts, some ats => do
    let y ← rowOperands E C args
    if σ.rowQuery q = true ∧ ats.any (fun t => (σ.floatOf t).isSome) = true ∧ y.2.1 = ats.map σ.floatOf then do
      let k ← domLit E ⟨q, ts, ats, false⟩ y.1
      let m ← domLit E ⟨q, ts, ats, true⟩ y.1
      return ⟨k, y.2.2, m⟩
    else .error .none
  | _, _ => .error .none

def rowIsV (E : Env σ) (C : Ctx) (q : String) (tys : List String) (args : Terms) (neg : Bool) (vn : String) :
    Tr σ RowTruth := do
  let x ← rowOperands E C args
  let r ← rowResult E C q tys args x
  match (σ.variants r.ty).bind (indexIn vn), σ.range r.ty, σ.floatOf r.ty with
  | some n, none, none => do
    let a ← E.endAt C r.ver r.path .tag
    let p ← E.endAt C r.ver r.path .present
    return ⟨Der.variantLit a n (!neg), x.2.2, isOne p⟩
  | _, _, _ => .error .none

/-- What a measure of a checked observation says where it has a value: that the
observation has one, and that the selected version has the measure. Each is
said where the problem has its atom, as a goal may ask for one alone. -/
def Env.checkedMade (E : Env σ) (C : Ctx) (y m : String) : List Lit :=
  madeAtom (E.exAt y) ++ madeAtom (do
    let o ← E.nameVer (.node (E.st.scalarBase y m))
    E.endAt C o.1 o.2 (.measured m))

/-- What holds wherever a term has a value: that its name does, and that each
part along it is present or measured. It is what the term's needs ask where
its version is not known to hold a value of its type. -/
def madeTr (E : Env σ) (C : Ctx) : MadeAs → Term → Tr σ (List Lit)
  | _, .name x =>
    match C.bound.lookup x with
    | some _ => .ok []
    | none =>
      match E.nameAt C x with
      | some (_, ty, typed) => nameNeed E C x ty typed
      | none => .ok []
  | k, .field t f => do
    let r ← termTr E C (.field t f)
    let x ← madeTr E C .value t
    let y ← lastMade E C k r
    return x ++ y
  | k, .payload t vn f => do
    let r ← termTr E C (.payload t vn f)
    let x ← madeTr E C .tag t
    let y ← lastMade E C k r
    return x ++ y
  | k, .index t i => do
    let r ← termTr E C (.index t i)
    let x ← madeTr E C .value t
    let z ← madeTr E C .int i
    let y ← lastMade E C k r
    return x ++ (z ++ y)
  | _, .measure t m => do
    let r ← termTr E C t
    match r.shape with
    | .at v p _ =>
      if r.typed then madeTr E C .value t
      else match E.checkedSource m t with
        | some y => .ok (E.checkedMade C y m)
        | none => do
          let x ← madeTr E C .value t
          let b ← E.endAt C v p (.measured m)
          return x ++ [isOne b]
    | .num _ => return []
  | _, .lit .. | _, .flt .. | _, .entry _ | _, .deref _ | _, .row .. | _, .add .. | _, .sub .. | _, .mul .. => .ok []

/-- What holds wherever an operand that is a read has a value: what the row's
needs ask of it. -/
def leafMade (E : Env σ) (C : Ctx) (t : Term) : List Lit :=
  match sharedRead E C t (termTr E C t) with
  | .ok (.int .., _) => orNone (madeTr E { C with needs := true } .int t)
  | _ => []

mutual
/-- `leafMade` of each operand that a row or arithmetic reads. -/
def madeParts (E : Env σ) (C : Ctx) : Term → List Lit
  | .row _ _ args => madeEach E C args
  | .add a b | .sub a b | .mul a b => madeParts E C a ++ madeParts E C b
  | t => leafMade E C t

def madeEach (E : Env σ) (C : Ctx) : Terms → List Lit
  | .nil => []
  | .cons t r => madeParts E C t ++ madeEach E C r
end

/-- That a row is an integer, where some read of the problem asks it. -/
def rowMade (E : Env σ) (r : String) (tys : List String) : Tr σ (SpelledArgs × Option (List Lit)) → List Lit
  | .ok x => ((findAt Key.same E.keys (.made (.row r tys x.1))).map isOne).toList
  | .error _ => []

/-- That the rows a term is made of are integers, for those some read of the
problem asks it of, and what their operands say. It holds wherever the term is
one. -/
def madeOf (E : Env σ) (C : Ctx) : Term → List Lit
  | .row r tys args => rowMade E r tys (spellArgs E C args) ++ madeEach E C args
  | .add a b | .sub a b | .mul a b => madeOf E C a ++ madeOf E C b
  | _ => []

/-- `madeTr` where the problem has every atom it names. A goal needs what it
says and states none of it. -/
def madeHere (E : Env σ) (C : Ctx) (k : MadeAs) (t : Term) : List Lit :=
  if C.needs then []
  else match madeTr E { C with needs := true } k t with
    | .ok ls => ls
    | .error _ => []

/-! ## The comparison of two values

The equality of two values compares every part of their type [REL-1], the
parts no read of the problem names included. -/

/-- The parts one step below a value whose type has the variants `vs`, from
the steps to them, `part` giving the shape of each part's type and what is
left of the work a type may take. -/
def Env.shapeSteps (E : Env σ) (part : Nat → σ.Ty → Tr σ (EqShape × Nat)) (vs : Option (List String)) :
    List (SStep × σ.Ty) → Nat → Tr σ (EqShape × Nat)
  | [], left => .ok (.empty, left)
  | (s, u) :: ss, left => do
    let x ← part left u
    let y ← E.shapeSteps part vs ss x.2
    match s with
    | .field f => do
      let n ← E.label (.field f)
      return (.field n x.1 y.1, y.2)
    | .payload vn f =>
      match vs.bind (indexIn vn) with
      | some k => do
        let t ← E.label .tag
        let n ← E.label (.payload vn f)
        return (.payload t k (.field n x.1 .empty) y.1, y.2)
      | none => .error .none
    | .index _ => .error .none

/-- What an equality compares of a type, and what is left of `left`, of which
each node of the type takes one, so that the bound is on all of them and not
only on their depth. A type with a part that fields and payload fields do not
account for has no shape, and neither has one with more nodes than that. -/
def Env.shapeOf (E : Env σ) : Nat → Nat → σ.Ty → Tr σ (EqShape × Nat)
  | 0, _, _ => .error .none
  | depth + 1, left, ty =>
    if left == 0 || !σ.equalityNode ty then .error .none
    else match σ.range ty with
      | some _ => if (σ.partSteps ty).isEmpty then .ok (.int, left - 1) else .error .none
      | none => do
        let r ← E.shapeSteps (E.shapeOf depth) (σ.variants ty) (σ.partSteps ty) (left - 1)
        if (σ.variants ty).isSome then do
          let t ← E.label .tag
          return (.field t .int r.1, r.2)
        else return r

/-- The most nodes of a type its shape is computed for, above the parts an
equality within the atoms' ceiling lists [DER-2]. -/
def shapeMost : Nat := 65536

/-- The atom of a version's read, where the problem has one. -/
def atomOf (E : Env σ) (C : Ctx) (v : Nat) (p : List Der.Step) : Der.Atom :=
  match E.readAt C v p with
  | .ok a => a
  | .error _ => 0

/-- That the problem has an atom for the read at each path below `p`. -/
def allRead (E : Env σ) (C : Ctx) (v : Nat) (p : List Der.Step) : List (List Der.Step) → Tr σ Unit
  | [] => .ok ()
  | q :: qs => do
    let _ ← E.readAt C v (p ++ q)
    allRead E C v p qs

/-- What the type of the part at the path `q` below `p` states of it
[STATE-2]. It holds under `ds`, which give the version a value of type `ty` at
`p`, and where that value holds the variants whose payloads the path enters. -/
def belowFacts (E : Env σ) (C : Ctx) (v : Nat) : List Der.Step → List Der.Step → List Lit → σ.Ty →
    Tr σ (List Lit)
  | [], p, ds, ty => (rangeFacts E C v p ty).map (·.map (under ds))
  | .sel n :: q, p, ds, ty =>
    match E.labels[n]? with
    | some (.field f) =>
      match σ.field ty f with
      | some (_, u) => belowFacts E C v q (p ++ [.sel n]) ds u
      | none => .ok []
    | some (.payload vn f) =>
      match (σ.variants ty).bind (indexIn vn), σ.payloadField ty vn f with
      | some k, some (_, u) => do
        let a ← E.endAt C v p .tag
        belowFacts E C v q (p ++ [.sel n]) (ds ++ [Der.variantLit a k true]) u
      | _, _ => .ok []
    | some .tag => (rangeFacts E C v p ty).map (·.map (under ds))
    | _ => .ok []
  | .sub _ :: _, _, _, _ => .ok []

/-- `belowFacts` at each of the paths, where the operand's needs are asked. -/
def operandFacts (E : Env σ) (C : Ctx) (need : Option (List Lit)) (v : Nat) (p : List Der.Step) (ty : σ.Ty) :
    List (List Der.Step) → Tr σ (List Lit)
  | [] => .ok []
  | q :: qs =>
    match C.needs, need with
    | true, some ds => do
      let ls ← belowFacts E C v q p ds ty
      let rest ← operandFacts E C need v p ty qs
      return ls ++ rest
    | _, _ => .ok []

/-- The comparisons of the parts of two values known to be of one type, and
what the types of the parts state of them. A comparison over the atoms'
ceiling by itself has none [DER-2]. -/
def compareTr (E : Env σ) (C : Ctx) (x y : Res σ) : Tr σ (List Lit × List Lit) :=
  match x.shape, y.shape with
  | .at v p ty, .at v' p' ty' =>
    if x.typed && y.typed && σ.sameTy ty ty' then do
      let s ← E.shapeOf shapeMost shapeMost ty
      if s.1.overCeiling then .error .none
      else do
        let _ ← allRead E C v p (s.1.paths [])
        let _ ← allRead E C v' p' (s.1.paths [])
        let fs ← operandFacts E C x.need v p ty (s.1.paths [])
        let gs ← operandFacts E C y.need v' p' ty (s.1.paths [])
        return (s.1.parts 0 (fun q => atomOf E C v (p ++ q)) (fun q => atomOf E C v' (p' ++ q)) [], fs ++ gs)
    else .error .none
  | _, _ => .error .none

/-- What the types of the parts a relation compares state of them, where the
problem has the atoms this names. -/
def comparedLits (E : Env σ) (C : Ctx) : Rel → List Lit
  | .truth1 _ a => comparedLits E C a
  | .truth2 _ a b => comparedLits E C a ++ comparedLits E C b
  | .cmp op a b =>
    if ordered op then []
    else match termTr E C a, termTr E C b with
      | .ok x, .ok y =>
        if x.sure || y.sure then []
        else match compareTr E C x y with
          | .ok c => c.2
          | .error _ => []
      | _, _ => []
  | _ => []

/-- That what a term reads holds a variant. -/
def readIsV (E : Env σ) (C : Ctx) (t : Term) (neg : Bool) (vn : String) : Tr σ RelRes := do
  let r ← termTr E C t
  match r.shape with
  | .at v p ty =>
    match (σ.variants ty).bind (indexIn vn), σ.range ty with
    | some n, none => do
      let a ← E.endAt C v p .tag
      return ⟨Der.variantLit a n (!neg), if C.needs then r.need else none, r.facts, madeHere E C .tag t⟩
    | _, _ => .error .none
  | _ => .error .none

/-- A comparison may read a computed result through arithmetic [REL-2]. -/
def application : Term → Bool
  | .row .. => true
  | .add a b | .sub a b | .mul a b => application a || application b
  | _ => false

/-- Compare integer applications by the same result reads that occur in
nested operands. The existence of both operands is a separate obligation. -/
def applicationCmp (E : Env σ) (C : Ctx) (op : Cmp) (a b : Term) : Tr σ RelRes := do
  let x ← operandTr E C a
  let y ← operandTr E C b
  if x.2.1 = none ∧ y.2.1 = none then
    return { lit := cmpLit op x.1 y.1, need := some (x.2.2 ++ y.2.2) }
  else .error .none

def plainCmp (E : Env σ) (C : Ctx) (op : Cmp) (a b : Term) : Tr σ RelRes := do
    let x ← termTr E C a
    let y ← termTr E C b
    if !ordered op && !(x.sure || y.sure) && !(C.needs && x.ints && y.ints) then do
      let c ← compareTr E C x y
      return ⟨if op = .ne then (Der.valueEq c.1).neg else Der.valueEq c.1, both x.need y.need,
        x.facts ++ y.facts ++ c.2, []⟩
    else do
      let e ← x.num E C
      let e' ← y.num E C
      return ⟨cmpLit op e e', x.needs y, x.facts ++ y.facts,
        (if C.bound.isEmpty then madeOf E C a ++ madeOf E C b else []) ++
          (madeHere E C .int a ++ madeHere E C .int b)⟩

/-- The translation of a relation over the state's values. A row's result has one
where what it needs is asked for; `rowTrue` says what such a relation states as
a fact. -/
def relTr (E : Env σ) (C : Ctx) : Rel → Tr σ RelRes
  | .truth1 .bnot a => do
    let r ← relTr E C a
    return { r with lit := .bnot r.lit }
  | .truth2 k a b => do
    let x ← relTr E C a
    let y ← relTr E C b
    let l ← rowLit k x.lit y.lit
    return ⟨l, both x.need y.need, x.facts ++ y.facts, x.made ++ y.made⟩
  | .cmp op a b =>
    if C.needs && !C.bound.isEmpty && (application a || application b) then applicationCmp E C op a b
    else plainCmp E C op a b
  | .paired a b => do
    let x ← termTr E C a
    if a.beq b then return ⟨Lit.top, x.need, x.facts, madeHere E C .value a⟩
    else do
      let y ← termTr E C b
      if !(x.sure && y.sure) then .error .none
      else do
        let e ← x.num E C
        let e' ← y.num E C
        return ⟨.eq (e - e'), both x.need y.need, x.facts ++ y.facts, []⟩
  | .isV (.row q tys args) neg vn =>
    if C.needs then (rowIsV E C q tys args neg vn).map fun x => { lit := x.lit, need := some (x.seen ++ [x.present]) }
    else .error .none
  | .isV t neg vn => readIsV E C t neg vn
  | .defined q a b =>
    match typesOf σ.toRelSetting (E.typeName C) (.cons a (.cons b .nil)) with
    | some [ta, tb] => domainTr E C q [ta] (.cons a (.cons b .nil)) [ta, tb]
    | _ => .error .none
  | .bare (.row q tys args) =>
    match tys.mapM σ.named, typesOf σ.toRelSetting (E.typeName C) args with
    | some ts, some ats => if σ.rowQuery q then domainTr E C q ts args ats else .error .none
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

/-- One visit retains the translation for the goal's needs and range.
Its relations both determine the next reads and supply the facts. -/
structure MeasureVisit (σ : StateSetting) where
  result : Option (Res σ)
  rels : List Rel

def measureRels (σ : StateSetting) (tyOf : String → Option σ.Ty) (p : Term × String)
    (linked : Bool) : List Rel :=
  match p.1, typeOf σ.toRelSetting tyOf p.1 with
  | .deref _, _ | .entry _, _ => []
  | t, some ty => σ.readFacts linked ty p.2 t (.measure t p.2)
  | _, none => []

def visitMeasure (E : Env σ) (C : Ctx) (p : Term × String) : Tr σ (MeasureVisit σ) := do
  let r ← skip (termTr E C (.measure p.1 p.2))
  return ⟨r, measureRels σ (E.typeName C) p (r.any (·.typed))⟩

abbrev MeasureKey := Term × String

def MeasureVisit.next (v : MeasureVisit σ) := measuresIn (v.rels.flatMap Rel.reads)

/-- Skip duplicates before asking for a translation. A recoverable miss
returns to settle, which restarts this walk with the extended environment. -/
def measureClosure (visit : MeasureKey → Tr σ (MeasureVisit σ)) :
    Nat → List MeasureKey → List MeasureKey → Tr σ (List (MeasureKey × MeasureVisit σ))
  | 0, _, _ => .ok []
  | _, _, [] => .ok []
  | n + 1, seen, p :: todo =>
    if seen.any fun q => q.1.beq p.1 && q.2 == p.2 then measureClosure visit n seen todo
    else do
      let v ← visit p
      let rest ← measureClosure visit n (p :: seen) (todo ++ v.next)
      return (p, v) :: rest

/-- A relation repeats the base in formation's form, including the
measures in its indices. They need their own cells even if the initial
queue mentions only the outer selection. -/
def measureBases (t : Term) : List Term :=
  t :: t.norm :: (measuresIn t.reads).map Prod.fst

def linkCount : MeasureLink → Nat
  | .none => 0
  | .capacity => 1
  | .pages => 3

/-- Each link comparison repeats the base's reads in both operands. -/
def measureCost (σ : StateSetting) (ty : σ.Ty) (t : Term) (m : String) : Nat :=
  let literal := σ.measureFacts ty m t (.measure t m)
  (measuresIn (literal.flatMap Rel.reads)).length +
    linkCount (σ.measureLink ty m) * 2 * ((measuresIn t.reads).length + 1)

/-- Reserve the reads of each declared cell once per distinct base,
independently of which links the current translation can justify. -/
def measureBudget (σ : StateSetting) (baseType : Term → Option σ.Ty) (todo : List MeasureKey) :
    List (MeasureKey × Nat) :=
  let bases := (todo.flatMap fun p => measureBases p.1).foldl (init := ([] : List Term)) fun seen t =>
    if seen.any (·.beq t) then seen else t :: seen
  bases.flatMap fun t =>
    match baseType t with
    | none => []
    | some ty => (σ.partMeasures ty).map fun m => ((t, m), measureCost σ ty t m)

def measureWork (σ : StateSetting) (baseType : Term → Option σ.Ty) (todo : List MeasureKey) : Nat :=
  todo.length + ((measureBudget σ baseType todo).map Prod.snd).sum

def allMeasures (E : Env σ) (C : Ctx) (todo : List MeasureKey) :=
  measureClosure (visitMeasure E C) (measureWork σ (typeOf σ.toRelSetting (E.typeName C)) todo) [] todo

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
      let r ← relTr E { cond := c } (.isV (.name x) false v)
      return some r.lit
    | _ => .error .none

/-- Whether a step of a path selects a field, a payload field or the tag, or
asks whether a part is present: what two values that compare equal share,
their integers equal by value alone. -/
def plainStep (L : Labels) : Der.Step → Bool
  | .sel n => match L[n]? with
    | some (.field _) | some (.payload ..) | some .tag | some .present => true
    | _ => false
  | .sub _ => false

/-- The paths of fields, payload fields and tags along which the problem reads
a version below `p`. -/
def readsBelow (E : Env σ) (v : Nat) (p : List Der.Step) : List (List Der.Step) :=
  E.keys.filterMap fun k => match k with
    | .read u r =>
      if u == v && r.take p.length == p && (r.drop p.length).all (plainStep E.labels) then some (r.drop p.length)
      else none
    | _ => none

/-- An equality of two values neither of which is known to be an integer, as
the equalities of the integers the problem reads of either at the same place
in the other [REL-1, MSR-3]. -/
def equalTr (E : Env σ) (C : Ctx) (a b : Term) : Tr σ (List Lit) := do
  let x ← termTr E C a
  let y ← termTr E C b
  match x.shape, y.shape with
  | .at v p ty, .at v' p' ty' =>
    if σ.sameTy ty ty' then
      ((readsBelow E v p ++ readsBelow E v' p').filter (·.all (plainStep E.labels))).mapM fun q => do
        let i ← E.readAt C v (p ++ q)
        let j ← E.readAt C v' (p' ++ q)
        return .eq (Affine.var i - Affine.var j)
    else .error .none
  | _, _ => .error .none

/-- `equalTr` of two terms neither of which is known to be an integer, nothing
where it has no translation. Beside the comparison of all parts it states the
equalities below a payload with no condition, which that comparison states
under the variant's tag. -/
def besideTr (E : Env σ) (C : Ctx) (a b : Term) : Tr σ (List Lit) := do
  let x ← termTr E C a
  let y ← termTr E C b
  if x.sure || y.sure then return []
  else do
    let ls ← skip (equalTr E C a b)
    return ls.getD []

/-- What holds where a row's result holds a variant: where its operands have
values, its literal, and that the row gives one. -/
def rowTrue (E : Env σ) (C : Ctx) (q : String) (tys : List String) (args : Terms) (neg : Bool) (vn : String) :
    Tr σ (List Lit) :=
  (rowIsV E C q tys args neg vn).map fun x => [under x.seen x.lit, under x.seen x.present]

/-- What holds where a relation is true, as far as it is one: its literal and
those of its domain atoms, of an equality of two values its parts'
equalities, and of a row's result what `rowTrue` says. -/
def wholeTr (E : Env σ) (C : Ctx) (r : Rel) : Tr σ (List Lit) := do
  match ← skip (relTr E C r) with
  | some x =>
    match r with
    | .cmp .eq a b => do
      let ls ← besideTr E C a b
      return x.lit :: x.made ++ ls
    | _ => return x.lit :: x.made
  | none =>
    match r with
    | .cmp .eq a b | .paired a b => equalTr E C a b
    | .isV (.row q tys args) neg vn => rowTrue E C q tys args neg vn
    | .bare (.row q tys args) =>
      (floatQueryFact E C q tys args).map fun x => [under x.seen x.lit, under x.seen x.present]
    | _ => .error .none

/-- What holds where a relation is true: of a conjunction what each part that
has a translation says. -/
def trueTr (E : Env σ) (C : Ctx) : Rel → Tr σ (List Lit)
  | .truth2 .band a b => do
    let x ← skip (trueTr E C a)
    let y ← skip (trueTr E C b)
    return x.getD [] ++ y.getD []
  | r => wholeTr E C r

/-- The facts a relation gives with no clause: what holds where it is true, and
what the Measures cells state of the measures it reads. -/
def relFacts (E : Env σ) (C : Ctx) (r : Rel) : Tr σ (List Lit) := do
  let ls ← trueTr E C r
  let visits ← allMeasures E C (measuresIn ([r].flatMap Rel.reads))
  let ms ← skipAll (relTr E C) (visits.flatMap fun v => v.2.rels)
  return ls ++ ms.map (·.lit)

/-- A fact's condition and what it states under it, a relation alone. -/
def factTr (E : Env σ) (f : Fact) : Tr σ (List Lit × List Lit) :=
  match f.stated with
  | .rel r => do
    let c ← condTr E f.cond
    let route ← routeTr E f.cond f.route
    let ls ← relFacts E { cond := f.cond } r
    return (c, ls.map (under route.toList))
  | .range _ => .error .none

/-! ## Range clauses -/

/-- The bound variables of a clause, each range read with the variables before
it bound. Where `strict` holds each range has a value wherever the names
do. -/
def bindersTr (E : Env σ) (C : Ctx) (strict : Bool) (n : Nat) : List Binder → Tr σ (List BVar × Ctx)
  | [] => .ok ([], C)
  | b :: bs => do
    let lo ← termTr E C b.lo
    let hi ← termTr E C b.hi
    if strict && !(lo.sure && hi.sure && (both lo.need hi.need).any List.isEmpty) then .error .none
    else do
      let l ← lo.num E C
      let h ← hi.num E C
      let a := localBase + n
      let (vs, C') ← bindersTr E { C with bound := (b.var, a) :: C.bound } strict (n + 1) bs
      return ({ atom := a, lo := l, hi := some h } :: vs, C')

/-- A fact's conclusion holds where its reads and the guards' are defined. A
goal's is shown with its reads defined. -/
def readConcl (E : Env σ) (C : Ctx) (goal : Bool) (guards : List Lit) (r : Rel) : Tr σ (Lit × List Lit) := do
  let x ← relTr E { C with needs := true } r
  match x.need with
  | some ds => return if goal then (Der.bandAll (ds ++ [x.lit]), x.facts) else (Der.bandAll (x.lit :: x.facts), guards ++ ds)
  | none => .error .none

/-- The same, where a fact's conclusion over a row's result holds where the
row's operands have values: it says itself that the row gives one [REL-4]. -/
def conclTr (E : Env σ) (C : Ctx) (goal : Bool) (guards : List Lit) (r : Rel) : Tr σ (Lit × List Lit) :=
  match goal, r with
  | false, .isV (.row q tys args) neg vn =>
    (rowIsV E { C with needs := true } q tys args neg vn).map fun x => (Der.bandAll [x.lit, x.present], guards ++ x.seen)
  | false, .bare (.row q tys args) =>
    if (typesOf σ.toRelSetting (E.typeName C) args).any (fun ats => ats.any (fun t => (σ.floatOf t).isSome)) then
      (floatQueryFact E { C with needs := true } q tys args).map fun x => (Der.bandAll [x.lit, x.present], guards ++ x.seen)
    else readConcl E C false guards r
  | _, _ => readConcl E C goal guards r

def needOf (r : RelRes) : Tr σ (List Lit) :=
  match r.need with
  | some ds => .ok ds
  | none => .error .none

/-- Each instance gives the ranges of its guards' reads even before the
guards are settled. Only the original conclusions require the guards. -/
def factConcls (gs : List RelRes) (cs : List (Lit × List Lit)) : List (Lit × List Lit) :=
  (gs.flatMap (·.facts)).map (·, []) ++ cs.map fun c => (c.1, gs.map (·.lit) ++ c.2)


/-- The term a relation says holds one of some variants. -/
def variantOf : Rel → Option Term
  | .isV t false _ => some t
  | .truth2 .bor a (.isV t false _) => if (variantOf a).any (·.beq t) then some t else none
  | _ => none

/-- The bounds of the tag of a term that holds a variant. -/
def tagBounds (E : Env σ) (C : Ctx) (t : Term) : Tr σ (List Lit) := do
  let r ← termTr E C t
  match r.shape with
  | .at v p ty =>
    match σ.variants ty with
    | some (_ :: vs) => do
      let a ← E.endAt C v p .tag
      return [.le (Affine.ofConst 0 - Affine.var a), .le (Affine.var a - Affine.ofConst (vs.length : Int))]
    | _ => .error .none
  | .num _ => .error .none

/-- What a relation known to hold says: an ordered comparison its literal, one of some
variants the bounds of the tag, and each that its reads have values. Unlike
`madeHere` it asks for the atoms that say so. -/
def heldLits (E : Env σ) (C : Ctx) : Rel → Tr σ (List Lit)
  | .cmp op a b =>
    if ordered op then do
      let x ← relTr E C (.cmp op a b)
      let la ← madeTr E { C with needs := true } .int a
      let lb ← madeTr E { C with needs := true } .int b
      return x.lit :: (la ++ lb)
    else .error .none
  | .paired a b => if a.beq b then madeTr E { C with needs := true } .value a else .error .none
  | r =>
    match variantOf r with
    | some t => do
      let bs ← tagBounds E C t
      let ls ← madeTr E { C with needs := true } .tag t
      return bs ++ ls
    | none => .error .none

/-- What a goal's guards, which hold where its conclusions are asked, say of the
reads they make: that those have values (`heldLits`), and what the types of the
values read state of their parts. -/
def guardsMade (E : Env σ) (C : Ctx) (goal : Bool) (gs : List Rel) : Tr σ (List (List Lit)) :=
  if goal then do
    let hs ← skipAll (heldLits E { C with needs := false }) gs
    let ps ← skipAll (fun g => (relTr E { C with needs := true } g).map (·.facts)) gs
    return hs ++ ps
  else .ok []

/-- Whether a literal says, under premises, that one of a part's flags is 1. -/
def saysPresent : Lit → Bool
  | .bor _ b => saysPresent b
  | .eq _ => true
  | _ => false

/-- What the types of the values `parts` reads state of the presence of those
parts, as conclusions of a range fact that reads the same parts of an older
version. -/
def partConcls (E : Env σ) (C : Ctx) (goal : Bool) (parts : List Term) : Tr σ (List (Lit × List Lit)) :=
  if goal then .ok []
  else (skipAll (termTr E { C with needs := true }) parts).map fun rs =>
    ((rs.flatMap (·.facts)).filter saysPresent).map (·, [])

/-- What a fact's guards need to have truth values. A goal's guards are true
where they are used. -/
def guardNeeds (goal : Bool) (gs : List RelRes) : Tr σ (List (List Lit)) :=
  if goal then .ok [] else gs.mapM needOf

/-- A clause's conclusions; one of a fact with no translation is left out. -/
def conclsTr (E : Env σ) (C : Ctx) (goal : Bool) (guards : List Lit) (rs : List Rel) :
    Tr σ (List (Lit × List Lit)) :=
  if goal then rs.mapM (conclTr E C goal guards) else skipAll (conclTr E C goal guards) rs

/-- A range clause under the condition `cond`, over the clause's own reads
`locals`. `shown` says that a goal's ranges are known to have values. -/
def clauseWith (E : Env σ) (cond : Cond) (goal shown : Bool) (route : List Lit) (c : RangeClause) (parts : List Term)
    (locals : List Der.Read) : Tr σ Schema := do
  let ends := match c.binders with
    | b :: _ => evaluated b.lo ++ evaluated b.hi
    | [] => []
  let (vars, C) ← bindersTr E { cond, locals, read := if goal then [] else ends, needs := goal } (goal && !shown) 0 c.binders
  let gs ← c.guards.mapM (relTr E { C with needs := !goal })
  let ds ← guardNeeds goal gs
  let made ← guardsMade E C goal c.guards
  let concls ← conclsTr E C goal ds.flatten c.concl
  let more ← partConcls E C goal parts
  return if goal then { vars, guards := route ++ (gs.map (·.lit) ++ made.flatten), concls := concls ++ more, reads := locals }
    else { vars, guards := route, concls := factConcls gs concls ++ more, reads := locals }

/-- A translation of a clause of `k` binders, the clause's own reads added one
by one as they are met. -/
def ownReads (tr : List Der.Read → Tr σ Schema) (k : Nat) : Nat → List Der.Read → Tr σ Schema
  | 0, _ => .error .none
  | n + 1, locals =>
    match tr locals with
    | .error (.loc v p) => ownReads tr k n (locals ++ [⟨localBase + k + locals.length, v, p⟩])
    | r => r

/-- How often a clause of `k` binders is translated: once more than it can have
reads of its own within the atoms' ceiling [DER-2]. -/
def ownReadsMost (k : Nat) : Nat := 4097 - k

/-- A range clause with its own reads. -/
def clauseTr (E : Env σ) (cond : Cond) (goal shown : Bool) (route : List Lit) (c : RangeClause)
    (parts : List Term := []) : Tr σ Schema :=
  ownReads (clauseWith E cond goal shown route c parts) c.binders.length (ownReadsMost c.binders.length) []

/-- A clause's reads name only its bound variables and its earlier reads of
the numbers that are a clause's own. -/
def readsOrdered (s : Schema) : Bool :=
  s.reads.zipIdx.all fun (r, i) => (Der.pathAtoms r.path).all fun a =>
    decide (a < localBase) || s.vars.any (·.atom == a) || (s.reads.take i).any (·.atom == a)

/-- That a condition over the branches taken holds, by its atom. -/
def givenTr (E : Env σ) (c : Cond) : Tr σ (List Lit) :=
  if c.isEmpty then .ok [] else (E.key (.cond c)).map fun a => [isOne a]

/-- Whether a path parts from a place at a step both select differently, whatever
the subscripts before it are. -/
def partsFrom : List Der.Step → List Der.Step → Bool
  | .sel a :: place, .sel b :: q => if a = b then partsFrom place q else true
  | .sub _ :: place, .sub _ :: q => partsFrom place q
  | .sel _ :: _, .sub _ :: _ | .sub _ :: _, .sel _ :: _ => true
  | _, _ => false

/-- The version that holds the part of the version `v`, by the list `m`. -/
def seenAs (m : List (Nat × Nat)) (v : Nat) : Nat := (m.lookup v).getD v

/-- The older version that holds the part at `q` of a version with this
definition, given what `m` says of the versions the definition names. -/
def leftBy (q : List Der.Step) (m : List (Nat × Nat)) : VerDef → Option Nat
  | .write old place _ => if partsFrom place q then some (seenAs m old) else none
  | .joined _ (some v :: vs) => if vs.all fun w => w.any fun u => seenAs m u == seenAs m v then some (seenAs m v) else none
  | .joined .. => none
  | .kept old changed _ => if changed.any (·.covers (q.map Der.Step.shape)) then none else some (seenAs m old)

/-- For the versions that leave the part at `q` as it was, the oldest that holds
it, in one pass over the definitions. -/
def leftAs (defs : List (Nat × VerDef)) (q : List Der.Step) : List (Nat × Nat) :=
  defs.foldr (fun d m => match leftBy q m d.2 with
    | some u => (d.1, u) :: m
    | none => m) []

/-- The oldest version, and the path there, that holds the part of `v` at `q`,
through versions that are copies too. -/
def leftOrigin (defs : List (Nat × VerDef)) : Nat → Nat → List Der.Step → Nat × List Der.Step
  | 0, v, q => (v, q)
  | n + 1, v, q =>
    match defs.find? (·.1 == seenAs (leftAs defs q) v) with
    | some (_, .write _ [] (.read w p)) => leftOrigin defs n w (p ++ q)
    | _ => (seenAs (leftAs defs q) v, q)

/-- `leftBy` over the version `seen` gives for each. -/
def leftBySeen (q : List Der.Step) (seen : Nat → Nat) : VerDef → Option Nat
  | .write old place _ => if partsFrom place q then some (seen old) else none
  | .joined _ (some v :: vs) => if vs.all fun w => w.any fun u => seen u == seen v then some (seen v) else none
  | .joined .. => none
  | .kept old changed _ => if changed.any (·.covers (q.map Der.Step.shape)) then none else some (seen old)

theorem leftBy_eq_seen (q : List Der.Step) (m : List (Nat × Nat)) (d : VerDef) :
    leftBy q m d = leftBySeen q (seenAs m) d := by
  cases d with
  | write => rfl
  | joined j vs =>
    cases vs with
    | nil => rfl
    | cons v vs => cases v <;> rfl
  | kept => rfl

/-- `leftAs` as a map, so that no definition searches the list of those before it. -/
def leftAsHashed (defs : List (Nat × VerDef)) (q : List Der.Step) : Std.HashMap Nat Nat :=
  defs.foldr (fun d m => match leftBySeen q (fun v => m[v]?.getD v) d.2 with
    | some u => m.insert d.1 u
    | none => m) ∅

theorem leftAsHashed_get (q : List Der.Step) : ∀ (defs : List (Nat × VerDef)) (v : Nat),
    (leftAsHashed defs q)[v]? = (leftAs defs q).lookup v
  | [], v => by simp [leftAsHashed, leftAs]
  | d :: defs, v => by
    have ih := leftAsHashed_get q defs
    have seen : (fun u => (leftAsHashed defs q)[u]?.getD u) = seenAs (leftAs defs q) := funext fun u => by
      show (leftAsHashed defs q)[u]?.getD u = ((leftAs defs q).lookup u).getD u
      rw [ih u]
    have hashed : leftAsHashed (d :: defs) q =
        match leftBySeen q (fun u => (leftAsHashed defs q)[u]?.getD u) d.2 with
        | some u => (leftAsHashed defs q).insert d.1 u
        | none => leftAsHashed defs q := rfl
    have listed : leftAs (d :: defs) q =
        match leftBy q (leftAs defs q) d.2 with
        | some u => (d.1, u) :: leftAs defs q
        | none => leftAs defs q := rfl
    rw [hashed, listed, seen, leftBy_eq_seen]
    cases leftBySeen q (seenAs (leftAs defs q)) d.2 with
    | none => exact ih v
    | some u =>
      show ((leftAsHashed defs q).insert d.1 u)[v]? = ((d.1, u) :: leftAs defs q).lookup v
      rw [Std.HashMap.getElem?_insert]
      cases h : v == d.1 with
      | true =>
        have e : v = d.1 := eq_of_beq h
        subst e
        simp [List.lookup]
      | false =>
        have h' : (d.1 == v) = false := by rw [BEq.comm]; exact h
        simp [List.lookup, h, h', ih v]

/-- `leftOrigin` for compiled code: what the definitions leave of the part is
worked out once for each copy followed, where the search of `leftOrigin` asks it
again of every definition. -/
def leftOriginOnce (defs : List (Nat × VerDef)) : Nat → Nat → List Der.Step → Nat × List Der.Step
  | 0, v, q => (v, q)
  | n + 1, v, q =>
    let u := (leftAsHashed defs q)[v]?.getD v
    match defs.find? (·.1 == u) with
    | some (_, .write _ [] (.read w p)) => leftOriginOnce defs n w (p ++ q)
    | _ => (u, q)

theorem leftOrigin_once (defs : List (Nat × VerDef)) : ∀ (n v : Nat) (q : List Der.Step),
    leftOrigin defs n v q = leftOriginOnce defs n v q
  | 0, _, _ => rfl
  | n + 1, v, q => by
    have e : (leftAsHashed defs q)[v]?.getD v = seenAs (leftAs defs q) v := by
      rw [leftAsHashed_get]
      rfl
    have f : leftOrigin defs n = leftOriginOnce defs n :=
      funext fun w => funext fun p => leftOrigin_once defs n w p
    show (match defs.find? (·.1 == seenAs (leftAs defs q) v) with
        | some (_, .write _ [] (.read w p)) => leftOrigin defs n w (p ++ q)
        | _ => (seenAs (leftAs defs q) v, q)) =
      (match defs.find? (·.1 == (leftAsHashed defs q)[v]?.getD v) with
        | some (_, .write _ [] (.read w p)) => leftOriginOnce defs n w (p ++ q)
        | _ => ((leftAsHashed defs q)[v]?.getD v, q))
    rw [e, f]

@[csimp] theorem leftOrigin_eq_once : @leftOrigin = @leftOriginOnce := by
  funext defs n v q
  exact leftOrigin_once defs n v q

/-- Each of some terms once. -/
def distinctTerms : List Term → (found : List Term := []) → List Term
  | [], found => found
  | t :: ts, found => if found.any (·.beq t) then distinctTerms ts found else distinctTerms ts (found ++ [t])

/-- A read of the same parts of another name. -/
def ofRoot (x : String) : Term → Option Term
  | .name _ => some (.name x)
  | .field t f => (ofRoot x t).map (.field · f)
  | .payload t vn f => (ofRoot x t).map (.payload · vn f)
  | .index t i => (ofRoot x t).map (.index · i)
  | .measure t m => (ofRoot x t).map (.measure · m)
  | _ => none

/-- Whether two terms read one part, by the definitions `defs` of the versions. -/
def Env.samePart (E : Env σ) (C : Ctx) (defs : List (Nat × VerDef)) (a b : Term) : Bool :=
  match termTr E C a, termTr E C b with
  | .ok x, .ok y =>
    match x.shape, y.shape with
    | .at v p _, .at w q _ => decide (leftOrigin defs defs.length v p = leftOrigin defs defs.length w q)
    | _, _ => false
  | _, _ => false

/-- The parts under its bound variables that a clause reads of a value not known
to have its type, read of each value known to have that type that has the same
part [STATE-3]. The type of the later value says of such a part that it is there
where its element is [REL-4]. -/
def Env.laterParts (E : Env σ) (defs : List (Nat × VerDef)) (c : RangeClause) : List Term :=
  match bindersTr E {} false 0 c.binders with
  | .ok (_, C) =>
    let ts := distinctTerms (((c.guards ++ c.concl).flatMap Rel.reads).filter fun t =>
      t.hasStep && t.names.any fun x => c.binders.any (·.var == x))
    E.typed.flatMap fun x => ts.filterMap fun t =>
      match E.st.tyOf x, t.root? with
      | some ty, some z =>
        if !E.typed.contains z && (E.st.tyOf z).any (σ.sameTy ty) then (ofRoot x t).filter (E.samePart C defs t)
        else none
      | _, _ => none
  | .error _ => []

/-- A range fact under its condition: its instances take part once the literals
entail the selector equalities [DER-1]. -/
def schemaTr (E : Env σ) (f : Fact) (defs : List (Nat × VerDef) := []) : Tr σ Schema :=
  match f.stated with
  | .range c =>
    do
      let cond ← condTr E f.cond
      let route ← routeTr E f.cond f.route
      let s ← clauseTr E f.cond false false route.toList c (E.laterParts defs c)
      if readsOrdered s then return { s with cond } else .error .none
  | .rel _ => .error .none

/-- A literal without the premises (`under`) that others state. -/
def discharge (ls : List Lit) : Lit → Lit
  | .bor a b => if ls.any fun m => decide (m.neg = a) then discharge ls b else .bor a (discharge ls b)
  | l => l

/-- A clause whose conclusions hold with their reads defined, wherever its
guards do. A range fact says its conclusion only where its reads are defined
(`conclTr`), so this is what says that they are. -/
def heldWith (E : Env σ) (c : RangeClause) (locals : List Der.Read) : Tr σ Schema := do
  let (vars, C) ← bindersTr E { locals := locals } false 0 c.binders
  let gs ← c.guards.mapM (relTr E { C with needs := true })
  let ds ← gs.mapM needOf
  let ks ← skipAll (heldLits E { C with needs := false }) c.concl
  return { vars, guards := gs.map (·.lit), concls := ks.flatten.map fun l => (discharge ks.flatten l, ds.flatten),
           reads := locals }

/-- What a clause's bound variable `x` is where a subscript of the clause that
adds `x` to values outside the clause, or takes it from them, is `x`: none where
some subscript is `x` alone, or no subscript has that form. A multiple of `x`
has none, as not every integer is one. -/
def moveOf (s : Schema) (x : Der.Atom) : Option Affine :=
  let rs := s.reads.flatMap fun r => r.path.filterMap fun p => match p with
    | .sub e =>
      let up := e - Affine.var x
      let down := e + Affine.var x
      if up.atoms.all (· < localBase) then some (Affine.var x - up)
      else if down.atoms.all (· < localBase) then some (down - Affine.var x) else none
    | _ => none
  if rs.contains (Affine.var x) then none else rs.head?

/-- What each bound variable of a clause is replaced by so that such a
subscript becomes a variable alone. -/
def movesOf (s : Schema) : List (Der.Atom × Affine) :=
  s.vars.filterMap fun w => (moveOf s w.atom).map (w.atom, ·)

/-- The range of a bound variable replaced by `m`. Where that takes the variable
from a sum, the range is taken from the sum and its ends change places. -/
def movedRange (m : List (Der.Atom × Affine)) (w : BVar) : BVar :=
  let sum := Affine.var w.atom + Der.substGet m w.atom
  let by_ := Affine.var w.atom - Der.substGet m w.atom
  let moved : BVar :=
    { w with lo := w.lo.bind (Der.substGet m) + by_, hi := w.hi.map fun h => h.bind (Der.substGet m) + by_ }
  match w.hi with
  | some h =>
    if sum.atoms.contains w.atom then moved
    else { w with lo := sum - h.bind (Der.substGet m) + Affine.ofConst 1,
                  hi := some (sum - w.lo.bind (Der.substGet m) + Affine.ofConst 1) }
  | none => moved

/-- The clause with its variables replaced, each range moved with them. -/
def movedBy (m : List (Der.Atom × Affine)) (s : Schema) : Schema :=
  { s with
    vars := s.vars.map (movedRange m)
    guards := s.guards.map (Lit.subst m)
    concls := s.concls.map fun c => (Lit.subst m c.1, c.2.map (Lit.subst m))
    reads := s.reads.map fun r => { r with path := r.path.map (Der.Step.subst m) } }

/-- The clause is instantiated through its reads whose subscript is a bound
variable alone [DER-1], so its variables are moved to make them so. -/
def heldTr (E : Env σ) : Stated → Tr σ Schema
  | .range c => do
    let s ← ownReads (heldWith E c) c.binders.length (ownReadsMost c.binders.length) []
    let s := movedBy (movesOf s) s
    if readsOrdered s then return s else .error .none
  | .rel _ => .error .none

/-- Under a condition's selector equalities its atom is 1. -/
def condFact (E : Env σ) (c : Cond) : Tr σ (List Lit × List Lit) := do
  let ls ← condTr E c
  return (ls, ← givenTr E c)

/-- Under the selector equalities of the condition under which a join of the
problem took an input, that condition's atom is 1. -/
def joinedFact (E : Env σ) (e : Cond × String × List Nat) : Tr σ (List Lit × List Lit) :=
  if (findAt Key.same E.keys (.join e.2.1)).isSome then condFact E e.1 else .ok ([], [])

/-- That a condition under which a join took another input does not hold. -/
def leftOut (E : Env σ) (c : Cond) : Tr σ Lit :=
  if c.isEmpty then .ok Lit.bot else (E.key (.cond c)).map fun a => .eq (Affine.var a)

/-! ## Versions -/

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

/-- Whether a node has an owned value only where one of the nodes `l` has one: a
value read whole, a version that is a value or a write below a place of one, a
joined version where each input is among them, and a conditional one where both
its versions are. -/
def madeOver (l : List String) (n : SNode σ) : Bool :=
  match n.kind with
  | .val (.read y []) | .ver (.value y) | .ver (.write y (_ :: _) _) => l.contains y
  | .ver (.joined _ ins) => ins.all l.contains
  | .ver (.cond _ _ chosen other) => l.contains chosen && l.contains other
  | _ => false

/-- The names of nodes that have an owned value only where the node `name` has
one: itself, and what is made over it whatever branches are taken. -/
def Env.overs (E : Env σ) (name : String) : List String :=
  E.st.nodes.foldr (fun n l => if n.name = name ∨ madeOver l n = true then n.name :: l else l) []

/-- Whether a read through a reference has an owned value wherever the state
holds, by itself or by a value made over it, and each alternative reads a version
at a path of the read's type. -/
def Env.wholeReads (E : Env σ) (n : SNode σ) (reads : List RefRead) : Bool :=
  ((E.overs n.name).any (fun x => (E.typed.contains x && E.st.isVal x) || E.made.contains x) ||
      (E.valued [] n.name && (defaultHeld σ n.ty).isSome)) &&
    reads.all fun r => r.source.isNone && E.reaches r.version r.path n.ty

/-- Whether a condition names inputs of joins alone. -/
def Env.names (E : Env σ) (c : Cond) : Bool := c.all fun t => decide (t.input < E.arity t.join)

/-- The ways a conditional version is made: under its condition, and each way
it keeps the old content, which is another case of a join its condition names,
and, where it also asks for an active target, one no literal says anything
of. Those of a read through a reference that has a value are its alternatives;
the choice of a loop's head is in no literal. There are none where a condition
names what is no input of a join. -/
def Env.selectCases (E : Env σ) (x : String) : List Cond :=
  match E.st.node? x with
  | some ⟨name, .val (.refRead reads selection), ty⟩ =>
    if E.wholeReads ⟨name, .val (.refRead reads selection), ty⟩ reads && reads.all fun r => E.names r.target.cond then
      reads.map (·.target.cond)
    else []
  | some ⟨_, .ver (.cond c choice _ _), _⟩ =>
    if !E.names c then [] else
    c :: ((c.flatMap fun t => (List.range (E.arity t.join + 1)).filterMap fun i =>
      if i == t.input then none else some [⟨t.join, i⟩]) ++ (if choice.isSome then [[]] else []))
  | _ => []

/-- What a write puts at a place of a version of a type: a node's content where
the node has the place's type, and otherwise a value nothing is said of. -/
def writtenTr (E : Env σ) (ty : σ.Ty) (place : SPath) : WriteKind → Tr σ WVal
  | .value y =>
    if (pathTy σ ty place).any fun t => (E.st.tyOf y).any (σ.sameTy t) then do
      let v ← E.ver (.node y)
      return .read v []
    else .ok .own
  | _ => .ok .own

def isField : SStep → Bool
  | .field _ => true
  | _ => false

/-- The fields a path selects before any other step. -/
def fieldSteps : SPath → List String
  | .field f :: rest => f :: fieldSteps rest
  | _ => []

/-- The place and the type of the part fields of a type select. They are the
same in every value of the type. -/
def fieldsAt (σ : StateSetting) : σ.Ty → List String → Option (Path × σ.Ty)
  | ty, [] => some ([], ty)
  | ty, f :: fs =>
    match σ.field ty f with
    | some (i, el) => (fieldsAt σ el fs).map fun r => (i :: r.1, r.2)
    | none => none

/-- The path every place of an effect row lies at or below. -/
def rowSteps (row : RowRegion) : SPath :=
  match row.selection with
  | .whole => row.path ++ row.suffix
  | _ => row.path

/-- Whether the path `path` of a root still leads to the part it led to after a
change at or below the place `place` of the same root: the change is beside the
path, or below the last part the path takes by the content the part has. The
part a field selects is the same in every content. -/
def leadsPast : SPath → SPath → Bool
  | [], _ => true
  | s :: path, [] => (s :: path).all isField
  | .field f :: path, .field g :: place => if f == g then leadsPast path place else true
  | .payload u f :: path, .payload v g :: place =>
    if u == v then (if f == g then leadsPast path place else true) else false
  | .index _ :: path, .index _ :: place => leadsPast path place
  | _ :: _, _ :: _ => false

/-- Whether the path `path` of a root still leads to the part it led to after a
change of the length of the container at the place `place` of the same root. The
length moves no element [WIN-1], but the last one the path takes may be past
it, so the path goes on by fields alone from there. -/
def lenPast : SPath → SPath → Bool
  | [], _ => true
  | .index _ :: path, [] => path.all isField
  | s :: path, [] => (s :: path).all isField
  | .field f :: path, .field g :: place => if f == g then lenPast path place else true
  | .payload u f :: path, .payload v g :: place =>
    if u == v then (if f == g then lenPast path place else true) else false
  | .index _ :: path, .index _ :: place => lenPast path place
  | _ :: _, _ :: _ => false

/-- The same of a place a loop's body changes. -/
def changePast (path : SPath) (c : ChangedPlace) : Bool :=
  leadsPast path c.known || (c.above.isNone && c.word == some "len" && lenPast path c.path)

/-- The one target a reference has where the condition `c` holds. What a
reference bound again in a loop has at the loop's head is chosen by an input,
and no condition gives it (`Env.headTarget`). -/
def Env.targetAt (E : Env σ) (c : Cond) : Nat → String → Option RefTarget
  | 0, _ => none
  | n + 1, x =>
    match E.st.node? (E.holder x) with
    | some ⟨_, .ver (.joined j ins), _⟩ =>
      (c.find? (·.join == j)).bind fun t => (ins[t.input]?).bind fun y => E.targetAt c n y
    | some ⟨_, .val (.ref ts), _⟩ =>
      match ts.filter fun t => !t.cond.any fun a => c.any fun b => a.join == b.join && a.input != b.input with
      | [t] => if t.capture == .plain && t.projection.isNone then some t else none
      | _ => none
    | _ => none

/-- The target of a plain reference to a place of a root of type `ty`, and the
path from the root that all of the place `more` below it lies at or below: the
target's, followed by the fields `more` starts with. -/
def Env.rowPlace (E : Env σ) (c : Cond) (src : RangeSource) (ty : σ.Ty) (more : SPath) : Option (RefTarget × SPath) :=
  (E.targetAt c E.st.nodes.length src.ref).bind fun t =>
    if src.projection.isNone && t.root == src.root && (E.st.tyOf t.ver).any (σ.sameTy ty) then
      some (t, t.path ++
        if ((E.st.tyOf src.ref).bind σ.referent).any fun r =>
            (pathTy σ ty t.path).any (σ.sameTy r) && (fieldsAt σ r (fieldSteps more)).isSome then
          (fieldSteps more).map .field
        else [])
    else none

/-- The version a version a call leaves is made from, and the place the call
changes, under the condition `c`: what an effect row writes, or what an
operation table row leaves in a window. -/
def Env.rowAt (E : Env σ) (c : Cond) (n : SNode σ) : Option (String × RefTarget × SPath) :=
  match n.kind with
  | .ver (.region old _ src row) => (E.rowPlace c src n.ty (rowSteps row)).map (old, ·)
  | .ver (.stored old _ _ t) => (E.rowPlace t.target.cond t.src n.ty []).map (old, ·)
  | _ => none

/-- Whether a type with elements keeps them beside its descriptor. -/
def slotsBeside (σ : StateSetting) (ty : σ.Ty) : Bool := (σ.element ty).isNone || !(σ.slotsPath ty).isEmpty

/-- The path of a plain reference's target in a root of type `ty`, where the
reference is to the type the path leads to. -/
def Env.placeOf (E : Env σ) (c : Cond) (src : RangeSource) (ty : σ.Ty) : Option SPath :=
  (E.targetAt c E.st.nodes.length src.ref).bind fun t =>
    if src.projection.isNone && t.root == src.root && (E.st.tyOf t.ver).any (σ.sameTy ty) &&
        ((E.st.tyOf src.ref).bind σ.referent).any fun r =>
          (pathTy σ ty t.path).any (σ.sameTy r) && slotsBeside σ r then some t.path
    else none

/-- The same where fields alone lead to the target, which are the same in every
content. -/
def Env.fieldsTo (E : Env σ) (c : Cond) (src : RangeSource) (ty : σ.Ty) : Option (List String) :=
  (E.placeOf c src ty).bind fun P => if P.all isField then some (fieldSteps P) else none

/-- What an effect row's entry writes of the window its parameter names: a
word, or some elements that no argument selects. -/
def writesPart (row : RowRegion) : Bool :=
  row.path.isEmpty && row.suffix.isEmpty && row.selection != .whole && row.positions.isEmpty

/-- An entry of a call's effect row, with the reference it goes through and the
place of the window that names. -/
structure RowLink where
  place : List String
  src : RangeSource
  row : RowRegion

/-- The entries that make the version `x` of a root from the version `before`
the call, where each writes a part of a window fields alone lead to. -/
def Env.rowLinks (E : Env σ) (ty : σ.Ty) (before : String) : Nat → String → Option (List RowLink)
  | 0, _ => none
  | n + 1, x =>
    if x == before then some [] else
    match E.st.node? x with
    | some ⟨_, .ver (.region old b src row), ty'⟩ =>
      if b == before && σ.sameTy ty' ty && writesPart row then
        (E.fieldsTo [] src ty).bind fun P => (E.rowLinks ty before n old).map (⟨P, src, row⟩ :: ·)
      else none
    -- the version of a write through a reference of one target
    | some ⟨_, .ver (.cond [] none chosen _), ty'⟩ =>
      if σ.sameTy ty' ty && (E.st.tyOf chosen).any (σ.sameTy ty) then E.rowLinks ty before n chosen else none
    | _ => none

/-- What the effect row of an operation table row's record writes of the window
that the call's `k`-th reference operand names by the one target `t`. -/
def windowWrites (σ : StateSetting) (call : TableCall) (k : Nat) (t : TableTarget) : Option (List RowRegion) :=
  (σ.rowRefs call.callee)[k]?.bind fun r =>
    if σ.rowOp call.callee == some call.op && call.operands[r.2]? == some (.ref [t]) then
      some (σ.writesOf call.callee r.1)
    else none

/-- Whether the entries `ls` have each entry the call's effect row writes of the
window. -/
def linked (σ : StateSetting) (call : TableCall) (k : Nat) (t : TableTarget) (P : List String) (ls : List RowLink) : Bool :=
  (windowWrites σ call k t).any fun rows => !rows.isEmpty && rows.all fun r =>
    ls.any fun l => l.place == P && l.src == t.src && l.row == r

/-- The same through the versions an operation table row leaves its windows in,
which follow those of its record's effect row (`callValued`). -/
def Env.callLinks (E : Env σ) (ty : σ.Ty) (before : String) : Nat → String → Option (List RowLink)
  | 0, _ => none
  | n + 1, x =>
    match E.st.node? x with
    | some ⟨_, .ver (.stored old call k t), ty'⟩ =>
      if t.before == before && σ.sameTy ty' ty then
        (E.fieldsTo t.target.cond t.src ty).bind fun P => (E.callLinks ty before n old).bind fun ls =>
          if linked σ call k t P ls then some ls else none
      else none
    | _ => E.rowLinks ty before E.st.nodes.length x

/-- Whether a path takes one element of the container some fields lead to and
goes on by fields. -/
def elementOf (P : List String) (path : SPath) : Bool :=
  (P.map .field).isPrefixOf path && match path.drop P.length with
    | .index _ :: rest => rest.all isField
    | _ => false

/-- Whether an entry writes elements or the length, which find no element. -/
def movesNone (row : RowRegion) : Bool :=
  match row.selection with
  | .measure m => m == "len"
  | _ => true

/-- Whether a call leaves the path `path` leading where it led, given the
versions `m` in which it does, though the call writes parts of a container the
path goes through: its length or its elements, and no other word. -/
def Env.partKeepsLead (E : Env σ) (path : SPath) (m : List String) (c : Cond) (n : SNode σ) : Bool :=
  match n.kind with
  | .ver (.region old _ src row) => m.contains old && row.path.all isField &&
    (E.placeOf c src n.ty).any fun P => (match row.selection with
      | .whole => false
      | .measure k => k == "len" && lenPast path (P ++ row.path)
      | _ => leadsPast path (P ++ row.path ++ [.index ""]))
  | .ver (.stored old call k t) => m.contains old && m.contains t.before && slotsBeside σ n.ty &&
    (E.fieldsTo t.target.cond t.src n.ty).any (elementOf · path) &&
    (E.callLinks n.ty t.before E.st.nodes.length n.name).isSome &&
    (windowWrites σ call k t).any (·.all movesNone)
  | _ => false

/-- Whether a call leaves the path `path` leading where it led, given the
versions `m` in which it does. -/
def Env.rowKeepsLead (E : Env σ) (ty : σ.Ty) (path : SPath) (m : List String) (c : Cond) (n : SNode σ) : Bool :=
  σ.sameTy n.ty ty && ((E.rowAt c n).any (fun k => m.contains k.1 && leadsPast path k.2.2) || E.partKeepsLead path m c n)

/-- Whether two conditions do not hold together, as they name two inputs of one
join. -/
def apart (c d : Cond) : Bool := c.any fun a => d.any fun b => a.join == b.join && a.input != b.input

/-- The one input of a join `j` with the inputs `ins` that the condition `d`
takes. -/
def inputTaken (d : Cond) (j : String) (ins : List String) : Option String :=
  (d.find? (·.join == j)).bind fun t => ins[t.input]?

/-- Whether the path `path` leads in a version where it led in the older
versions `m`, wherever the condition `d` holds. A version made where `d` does
not hold is none of them. -/
def Env.keepsLead (E : Env σ) (d : Cond) (ty : σ.Ty) (path : SPath) (m : List String) (n : SNode σ) : Bool :=
  match n.kind with
  | .ver (.write old place _) => σ.sameTy n.ty ty && m.contains old && leadsPast path place
  | .ver (.cond c _ chosen other) => σ.sameTy n.ty ty && m.contains other &&
      (apart c d || m.contains chosen || (E.st.node? chosen).any (E.rowKeepsLead ty path m c))
  | .ver (.joined j ins) => σ.sameTy n.ty ty && ((inputTaken d j ins).any m.contains || ins.all fun y => m.contains y)
  | .ver (.header entering pats false) => σ.sameTy n.ty ty && m.contains entering &&
      ((σ.element ty).isNone || !(σ.slotsPath ty).isEmpty) &&
      pats.all (changePast path)
  | _ => E.rowKeepsLead ty path m d n

/-- The versions of a root in which a path leads where it leads in the version
`base` wherever the condition `d` holds, in one pass from the oldest. A place a subscript selects is found by the
content of its container, so a reference's path says nothing of a version in
which that may be another. The length only bounds the subscripts [WIN-1], so in
such a version the element may be past it. -/
def Env.leads (E : Env σ) (d : Cond) (ty : σ.Ty) (path : SPath) (base : String) : List String :=
  E.st.nodes.foldr (fun n m => if n.name == base || E.keepsLead d ty path m n then n.name :: m else m) []

/-- An indexed effect selects in the version before the call. Use its
argument and subsequent fields when that version is still the input to
this write and fields alone lead to the reference. -/
def Env.indexedPath (E : Env σ) (c : Cond) (n : SNode σ) : Option (String × SPath) :=
  match n.kind with
  | .ver (.region old before src ⟨.index x :: rest, sel, suffix⟩) =>
    let fs := fieldSteps (rowSteps ⟨rest, sel, suffix⟩)
    (E.fieldsTo c src n.ty).bind fun P =>
      if old == before && (((E.st.tyOf src.ref).bind σ.referent).bind σ.element).any
          (fun el => (fieldsAt σ el fs).isSome) then
        some (old, P.map .field ++ (.index x :: fs.map .field))
      else none
  | _ => none

/-- Whether a path of the type leads to one place whatever the value holds: a
field has one, and so has an element whose offset is its slot. An alternative's
field has one only where that alternative is the value's. -/
def steady (σ : StateSetting) : σ.Ty → SPath → Bool
  | _, [] => true
  | ty, .field f :: rest =>
    match σ.field ty f with
    | some e => steady σ e.2 rest
    | none => true
  | _, .payload _ _ :: _ => false
  | ty, .index _ :: rest => slotIsOffset σ ty &&
    match σ.element ty with
    | some el => steady σ el rest
    | none => true

/-- The entries that make the version `x` of a root from the version `before`
the call, where each goes through the reference `src`. -/
def Env.entriesOf (E : Env σ) (ty : σ.Ty) (src : RangeSource) (before : String) : Nat → String → Option (List RowRegion)
  | 0, _ => none
  | n + 1, x =>
    if x == before then some [] else
    match E.st.node? x with
    | some ⟨_, .ver (.region old b s row), ty'⟩ =>
      if b == before && s == src && σ.sameTy ty' ty && row.positions.isEmpty then
        (E.entriesOf ty src before n old).map (row :: ·)
      else none
    | some ⟨_, .ver (.cond [] none chosen _), ty'⟩ =>
      if σ.sameTy ty' ty && (E.st.tyOf chosen).any (σ.sameTy ty) then E.entriesOf ty src before n chosen else none
    | _ => none

/-- The version before a call of an operation table row that changes less than
its record's effect row writes, the path of the one window the call changes, and
what it changes there [STATE-3, OP-17]. Growth is such a row: its effect row
writes the cell whole, and the row's facts say that each element is the same.
The path has one place in every version, through fields and elements. -/
def Env.growth (E : Env σ) (n : SNode σ) : Option (String × SPath × List ChangedPlace) :=
  match n.kind with
  | .ver (.stored old call k t) =>
    ((σ.rowRefs call.callee)[k]?).bind fun r => (E.placeOf [] t.src n.ty).bind fun P =>
    (E.entriesOf n.ty t.src t.before E.st.nodes.length old).bind fun rows =>
      if steady σ n.ty P && slotsBeside σ n.ty && (E.st.tyOf t.before).any (σ.sameTy n.ty) && !rows.isEmpty &&
          σ.changesLess call.callee && !t.src.locs.isEmpty && t.target.cond.isEmpty && t.target.choice.isNone &&
          (windowWrites σ call k t).any (·.any fun row => !writesPart row) &&
          (σ.changesOf call.callee r.1).all fun c => c.above.isNone && c.path.all isField then
        some (t.before, P, σ.changesOf call.callee r.1)
      else none
  | _ => none

/-- Ordinary whole writes use their complete typed path. A later entry
can still use the capture when its layout is fixed or preserved. -/
def Env.effectPath (E : Env σ) (c : Cond) (n : SNode σ) : Option (String × SPath) :=
  match n.kind with
  | .ver (.region old before src ⟨path, .whole, suffix⟩) =>
    (E.fieldsTo c src n.ty).bind fun P =>
      let S := P.map SStep.field ++ (path ++ suffix)
      if S.any (fun step => match step with | .index _ => true | _ => false) &&
          (pathTy σ n.ty S).isSome && (E.st.tyOf before).any (σ.sameTy n.ty) &&
          (steady σ n.ty S || (E.leads c n.ty S before).contains old) then some (old, S)
      else none
  | _ => none

def Env.capturedPath (E : Env σ) (c : Cond) (n : SNode σ) : Option (String × SPath) :=
  match E.effectPath c n with
  | some k => some k
  | none => E.indexedPath c n

/-- The version a version a call leaves has the content of but at and below a
place, and the place: the one the call changes where the reference's path leads
there in that version, and the fields the path starts with elsewhere. -/
def Env.keptPath (E : Env σ) (c : Cond) (n : SNode σ) : Option (String × SPath) :=
  (match E.capturedPath c n with
   | some k => some k
   | none => (E.rowAt c n).map fun (k : String × RefTarget × SPath) =>
     (k.1, if steady σ n.ty k.2.1.path || (E.leads c n.ty k.2.1.path k.2.1.ver).contains k.1 then k.2.2
       else (fieldSteps k.2.1.path).map .field)).filter fun k =>
    (E.st.tyOf k.1).any (σ.sameTy n.ty) && !k.2.isEmpty && (E.growth n).isNone && slotsBeside σ n.ty

/-- The place a call through a reference of several targets changes in the
version `other`, where it selects the target whose new version is `chosen`. -/
def Env.chosenPath (E : Env σ) (c : Cond) (chosen other : String) : Option SPath :=
  (E.st.node? chosen).bind fun m =>
    if (E.keptPath [] m).isSome then none
    else (E.keptPath c m).bind fun k => if k.1 == other then some k.2 else none

/-- Whether what a conditional version of a type is made of has its type and
its condition names inputs of joins alone. -/
def Env.splits (E : Env σ) (c : Cond) (chosen other : String) (ty : σ.Ty) : Bool :=
  E.names c && [chosen, other].all fun y => (E.st.tyOf y).any (σ.sameTy ty)

/-- The version whose content a version has where the condition `d` holds, past
each conditional version whose condition `d` rules out and each join `d` takes
an input of. Two targets of a reference in one root make one conditional version
of the other, and a case that left the first for the second to decide would say
nothing of the root's other parts. -/
def Env.past (E : Env σ) (d : Cond) : Nat → String → String
  | 0, x => x
  | n + 1, x =>
    match E.st.node? x with
    | some ⟨_, .ver (.cond c _ chosen other), ty⟩ =>
      if E.splits c chosen other ty && apart c d then E.past d n other else x
    | some ⟨_, .ver (.joined j ins), ty⟩ =>
      match inputTaken d j ins with
      | some y => if (E.st.tyOf y).any (σ.sameTy ty) then E.past d n y else x
      | none => x
    | _ => x

/-- `Env.past`, and where that is a conditional version whose condition `d`
includes, the version it holds then. -/
def Env.along (E : Env σ) (d : Cond) (x : String) : VerKey :=
  let y := E.past d E.st.nodes.length x
  match E.st.node? y with
  | some ⟨_, .ver (.cond c none chosen other), ty⟩ =>
    if E.splits c chosen other ty && c.all d.contains then
      if (E.chosenPath c chosen other).isSome then .taken y else .node chosen
    else .node y
  | _ => .node y

/-- What a conditional version holds in each way it keeps the old content. -/
def Env.kept (E : Env σ) (x other : String) : Tr σ (List Nat) :=
  (E.selectCases x).tail.mapM fun d => E.ver (E.along d other)

/-- What the alternatives of a read through a reference give, each as a version
that is the read of its own: of the content the root has where the alternative
is taken. The root's own version may be a choice too, and one choice says
nothing through another [DER-1]. -/
def altsTr (E : Env σ) (x : String) (reads : List RefRead) : Tr σ (List (Nat × VerDef)) :=
  reads.zipIdx.mapM fun (r, i) => do
    let w ← E.ver (.alt x i)
    let v ← E.ver (E.along r.target.cond r.version)
    let p ← pathTr E r.path
    return (w, .write w [] (.read v p))

/-- The shape of a symbolic path. A step no path of the problem makes has a
number no label has. -/
def shapeOf (L : Labels) (p : SPath) : Der.Shape :=
  p.map fun s => match s with
    | .index _ => none
    | s => some (((Label.ofStep s).bind (labelAt L)).getD L.length)

/-- What of a value reads the word that stores the measure `m`: an element,
and a measure or whether there is one, each where the type's lookup may read
the word, and in a value of a type not known, each. -/
def wordReaders (σ : StateSetting) (L : Labels) (ty : Option σ.Ty) (m : String) : Der.Shape :=
  let reads := fun k => ty.all fun t => σ.lookupReads t k m
  (if reads none then [none] else []) ++ L.zipIdx.filterMap fun (l, n) => match l with
    | .measure m' | .measured m' => if reads (some m') then some (some n) else none
    | _ => none

/-- The paths a changed place of a root of type `ty` changes the integers of:
those at and below the place, and for a measure's word those that read it.
What type a value below an unknown tail has is not known. -/
def changedShapes (σ : StateSetting) (L : Labels) (ty : σ.Ty) (c : ChangedPlace) : List Der.ChangedShape :=
  let ends : List Der.Shape := match c.word with
    | none => [[]]
    | some m => (wordReaders σ L (if c.above.isNone then pathTy σ ty c.path else none) m).map ([·])
  ends.map fun e => { above := c.above.map (shapeOf L), path := shapeOf L c.path ++ e }

/-- The version a loop header's version keeps the content of, and the places
where it does not [STATE-5]. A version of a changed root keeps nothing, and a
captured range's slots are not those its type's lookups find. -/
def Env.headerKept (E : Env σ) (n : SNode σ) : Option (String × List Der.ChangedShape) :=
  match n.kind with
  | .ver (.header entering pats false) =>
    if !pats.any (·.whole) && (E.st.tyOf entering).any (σ.sameTy n.ty) &&
        ((σ.element n.ty).isNone || !(σ.slotsPath n.ty).isEmpty) then
      some (entering, pats.flatMap (changedShapes σ E.labels n.ty))
    else none
  | _ => none

/-! ### The places a write or a call through a range changes -/

/-- An offset of an element: a constant, the integers some values are, and the
length of the window a path of a version leads to. -/
structure ZBound where
  names : List String := []
  off : Int := 0
  len : Option (String × SPath) := none
  deriving DecidableEq

def ZBound.plus (b : ZBound) (x : String) : ZBound := { b with names := x :: b.names }

def ZBound.next (b : ZBound) : ZBound := { b with off := b.off + 1 }

/-- A step of a changed place: a field, any element, or the elements of some
offsets. -/
inductive ZoneStep where
  | field (f : String)
  | any
  | span (lo : ZBound) (hi : Option ZBound)

def ZoneStep.exactly (b : ZBound) : ZoneStep := .span b (some b.next)

/-- What a step may change of a version's root: what lies at and below the
place the steps lead to, or the word of a measure of the value there. A new
length bears on the elements from the offsets given on, which one of the two
lengths does not admit. -/
structure Zone where
  steps : List ZoneStep
  word : Option (String × Option (List ZBound)) := none

/-- Where the elements of a run lie: the container a path of the version `ver`
leads to, and the offsets there, from the first bound up to the second, where
the state says them. -/
structure RunAt where
  root : String
  ver : String
  path : SPath
  span : Option (ZBound × ZBound)
  whole : Bool := false
  segment : Option Nat := none

/-- Whether a target's condition has no input another than the one the condition
`c` has of the same join. -/
def _root_.Kernel.RefTarget.mayHold (c : Cond) (t : RefTarget) : Bool :=
  !t.cond.any fun a => c.any fun b => a.join == b.join && a.input != b.input

/-- The plain targets a reference may have where the condition `c` holds. -/
def Env.basesOf (E : Env σ) (c : Cond) : Nat → String → Option (List RefTarget)
  | 0, _ => none
  | n + 1, x =>
    match E.st.node? (E.holder x) with
    | some ⟨_, .ver (.joined j ins), _⟩ =>
      match inputTaken c j ins with
      | some y => E.basesOf c n y
      | none => (ins.mapM fun y => E.basesOf c n y).map List.flatten
    | some ⟨_, .val (.ref ts), _⟩ =>
      if (ts.filter (RefTarget.mayHold c)).all fun t => t.capture == .plain && t.projection.isNone then
        some (ts.filter (RefTarget.mayHold c))
      else none
    | _ => none

/-- A page begins at its captured index times its size. The last page
can be short, so the upper bound need not be attained. -/
def Env.pageSpan (E : Env σ) (t : RefTarget) (i : String) : Option (ZBound × ZBound) := do
  let tc ← σ.rangeCells
  let ty ← (E.st.tyOf t.ver).bind fun rt => pathTy σ rt t.path
  let z ← E.st.litIndex i
  let start := z.toNat * tc.pageSize ty
  return ({ off := Int.ofNat start }, { off := Int.ofNat (start + tc.pageSize ty) })

/-- The runs a range reference may refer to where the condition `c` holds. The
offsets of an interval are its endpoints', from the start of the run it is taken
of where it is taken of one. Only comparisons between captures use page spans. A page and an
ordinary element still overlap [OWN-7]. -/
def Env.runsOf (E : Env σ) (pages : Bool) (c : Cond) : Nat → String → Option (List RunAt)
  | 0, _ => none
  | n + 1, x =>
    match E.st.node? (E.holder x) with
    | some ⟨_, .ver (.joined j ins), _⟩ =>
      match inputTaken c j ins with
      | some y => E.runsOf pages c n y
      | none => (ins.mapM fun y => E.runsOf pages c n y).map List.flatten
    | some ⟨_, .val (.ref ts), _⟩ => ((ts.filter (RefTarget.mayHold c)).mapM fun (t : RefTarget) =>
        (match t.capture, t.projection with
        | .interval _ l h none, none =>
          some [{ root := t.root, ver := t.ver, path := t.path, span := some ({ names := [l] }, { names := [h] }) }]
        | .interval _ l h (some r), none =>
          match E.runsOf pages c n r with
          | some us => some (us.map fun (u : RunAt) => { u with whole := false, segment := none, span := u.span.map fun b => (b.1.plus l, b.1.plus h) })
          | none => (E.basesOf c n r).bind fun bs => bs.mapM fun (b : RefTarget) =>
              if ((E.st.tyOf b.ver).bind fun ty => pathTy σ ty b.path).any fun ty => σ.slotsPath ty == [Layout.slots] then
                some { root := b.root, ver := b.ver, path := b.path, span := some ({ names := [l] }, { names := [h] }) }
              else none
        | .page i, none =>
          some [{ root := t.root, ver := t.ver, path := t.path, span := if pages then E.pageSpan t i else none }]
        | .all, none =>
          some [{ root := t.root, ver := t.ver, path := t.path, span := none, whole := true }]
        | .segment i, none =>
          let segment := if t.ownedRoot ∧ t.path = [] then (E.st.litIndex i).map Int.toNat else none
          some [{ root := t.root, ver := t.ver, path := t.path, span := none, segment }]
        | _, _ => none : Option (List RunAt))).map List.flatten
    | _ => none

/-- A part of an element of a run: the run, the offset there, the path below the
element, and the element's type. -/
structure ElementAt (σ : StateSetting) where
  run : RunAt
  index : String
  below : SPath
  ty : Option σ.Ty

/-- The parts of elements of runs a reference to one place may refer to where the
condition `c` holds, where it was formed through a range reference. -/
def Env.elementsOf (E : Env σ) (c : Cond) : Nat → String → Option (List (ElementAt σ))
  | 0, _ => none
  | n + 1, x =>
    match E.st.node? (E.holder x) with
    | some ⟨_, .ver (.joined j ins), _⟩ =>
      match inputTaken c j ins with
      | some y => E.elementsOf c n y
      | none => (ins.mapM fun y => E.elementsOf c n y).map List.flatten
    | some ⟨_, .val (.ref ts), _⟩ => ((ts.filter (RefTarget.mayHold c)).mapM fun (t : RefTarget) =>
        (match t.capture, t.projection with
        | .element r (.index k :: rest), none => (E.runsOf false c n r).map fun (us : List RunAt) =>
            us.map fun u => { run := u, index := k, below := rest, ty := ((E.st.tyOf r).bind σ.referent).bind σ.element }
        | _, _ => none : Option (List (ElementAt σ)))).map List.flatten
    | _ => none

/-- The steps of a path, `tail` those of the value it leads to. The element a
subscript selects lies at its offset in each type a range is formed of. In
another, as in a ring, it does where the path leads where it led when it was
taken (`led`), since two offsets one content admits have two slots; and it is
any where the content may have moved it. What a variant's field leads to is the
whole value, whose variant may be another. -/
def runSteps (σ : StateSetting) (led : Bool) (tail : σ.Ty → List ZoneStep) : σ.Ty → SPath → List ZoneStep
  | ty, [] => tail ty
  | ty, .field f :: rest =>
    match σ.field ty f with
    | some e => .field f :: runSteps σ led tail e.2 rest
    | none => []
  | _, .payload _ _ :: _ => []
  | ty, .index x :: rest =>
    match σ.element ty with
    | some el => (if slotIsOffset σ ty || led then ZoneStep.exactly { names := [x] } else .any) :: runSteps σ led tail el rest
    | none => []

/-- The fields `more` starts with, below a value of type `ty`, where that is
the type `r` they are read at. -/
def fieldsBelow (σ : StateSetting) (ty : σ.Ty) (r : Option σ.Ty) (more : SPath) : List ZoneStep :=
  if r.any (fun t => σ.sameTy t ty) && (fieldsAt σ ty (fieldSteps more)).isSome then (fieldSteps more).map .field else []

/-- The part of a run at the offset `k`, or all of it, and the fields below, in
its container, of type `cty`. It is any element of the container where the
offsets are not said. -/
def RunAt.tail (u : RunAt) (σ : StateSetting) (el : Option σ.Ty) (k : Option String) (more : SPath) (cty : σ.Ty) :
    List ZoneStep :=
  match σ.element cty with
  | some e =>
    (match if slotIsOffset σ cty then u.span else none with
    | some (lo, hi) =>
      match k with
      | some x => ZoneStep.exactly (lo.plus x)
      | none => .span lo (some hi)
    | none => .any) :: fieldsBelow σ e el more
  | none => []

/-- The same from the root. -/
def RunAt.zone (u : RunAt) (σ : StateSetting) (led : Bool) (ty : σ.Ty) (el : Option σ.Ty) (k : Option String)
    (more : SPath) : Zone :=
  { steps := runSteps σ led (u.tail σ el k more) ty u.path }

/-- Whether the path to a run's container leads, in the version `old`, where it
led when the run was taken, as `Env.keptPath` asks of a plain reference. A path
with one place in every content needs no such version. -/
def Env.ledTo (E : Env σ) (c : Cond) (ty : σ.Ty) (u : RunAt) (old : String) : Bool :=
  !steady σ ty u.path && (E.leads c ty u.path u.ver).contains old

/-- The version a write or a call through a range makes its own from, the
reference, the offset in the run where the step names one, and the path below
the element. -/
def runWrite (n : SNode σ) : Option (String × RangeSource × Option String × SPath) :=
  match n.kind with
  | .ver (.slots old src (.index k :: rest) _) => some (old, src, some k, rest)
  | .ver (.region old _ src ⟨.index k :: rest, sel, suffix⟩) => some (old, src, some k, rowSteps ⟨rest, sel, suffix⟩)
  | .ver (.region old _ src _) => some (old, src, none, [])
  | _ => none

/-- The version such a step's version keeps the content of, and the places
where it does not, where the condition `c` holds [STATE-3]. -/
def Env.runZones (E : Env σ) (c : Cond) (n : SNode σ) : Option (String × List Zone) :=
  (runWrite n).bind fun w =>
    if w.2.1.projection.isNone && (E.st.tyOf w.1).any (σ.sameTy n.ty) &&
        ((σ.element n.ty).isNone || !(σ.slotsPath n.ty).isEmpty) then
      (E.runsOf false c E.st.nodes.length w.2.1.ref).bind fun us =>
        if us.all fun u => u.root == w.2.1.root && (E.st.tyOf u.ver).any (σ.sameTy n.ty) then
          some (w.1, us.map fun u =>
            u.zone σ (E.ledTo c n.ty u w.1) n.ty (((E.st.tyOf w.2.1.ref).bind σ.referent).bind σ.element) w.2.2.1 w.2.2.2)
        else none
    else none

/-! ### The parts of a window a call changes -/

/-- The length a node holds at the container a path leads to. -/
def lenAlong (x : String) (P : SPath) : ZBound := { len := some (x, P) }

/-- The length a node holds at the container some fields lead to. -/
def lenAt (x : String) (P : List String) : ZBound := lenAlong x (P.map .field)

/-- The part of a container of type `ty` that an entry of an effect row writes,
as the steps from the container and the word it is. `len` is the length the
container had where the entry selects its part, where that is known: `next` and
`free` lie from it on, and `last` just below it [WIN-2]. A new length bears on
the elements that one of the lengths `ends`, the older and the new one, does not
admit. -/
def rowPart (σ : StateSetting) (ty : σ.Ty) (len : Option ZBound) (ends : List ZBound) (row : RowRegion) : Zone :=
  match row.selection with
  | .whole => { steps := [] }
  | .measure m => { steps := [], word := some (m, if m == "len" then some ends else none) }
  | sel =>
    { steps := (match len, sel with
        | some b, .window part =>
          if part == "next" || part == "free" then .span b none
          else if part == "last" then .span { b with off := b.off - 1 } none
          else .any
        | _, _ => .any) :: match σ.element ty with
          | some el => fieldsBelow σ el (some el) row.suffix
          | none => [] }

/-- A changed place below some fields. -/
def Zone.under (fs : List String) (z : Zone) : Zone := { z with steps := fs.map .field ++ z.steps }

/-- What some fields lead to and other fields do too, or neither within the
other. -/
def fieldsApart : List String → List String → Bool
  | f :: P, g :: Q => f != g || fieldsApart P Q
  | _, _ => false

/-- The steps of a path that leads to one place whatever a version holds. -/
def prefixSteps (P : SPath) : List ZoneStep :=
  P.map fun s => match s with
    | .field f => .field f
    | .index x => .exactly { names := [x] }
    | .payload _ _ => .any

/-- A changed place below such a path. -/
def Zone.below (P : SPath) (z : Zone) : Zone := { z with steps := prefixSteps P ++ z.steps }

/-- A changed place whose path is fields, as the steps from the value it is of
and the word it is. -/
def placeZone (c : ChangedPlace) : Zone :=
  { steps := c.path.map (fun s => match s with
      | .field f => .field f
      | _ => .any)
    word := c.word.map (·, none) }

/-- The version before a call of an operation table row that changes one window
of a root, and the parts of the window the entries of the call write. The window
is where a path leads that has one place in every version, through fields and
elements. -/
def Env.windowZones (E : Env σ) (n : SNode σ) : Option (String × List Zone) :=
  match n.kind with
  | .ver (.stored old call k t) =>
    (E.placeOf [] t.src n.ty).bind fun P => ((E.st.tyOf t.src.ref).bind σ.referent).bind fun el =>
    (E.entriesOf n.ty t.src t.before E.st.nodes.length old).bind fun rows =>
      if steady σ n.ty P && slotsBeside σ n.ty && (E.st.tyOf t.before).any (σ.sameTy n.ty) && !rows.isEmpty &&
          rows.all writesPart && (windowWrites σ call k t).any (·.all fun row => rows.any (· == row)) then
        some (t.before, rows.map fun row =>
          (rowPart σ el (some (lenAlong t.before P)) [lenAlong t.before P, lenAlong n.name P] row).below P)
      else none
  | _ => none

/-- The version before a call of an operation table row whose windows fields
lead to, and the parts of the windows the entries of the whole call write. -/
def Env.fieldZones (E : Env σ) (n : SNode σ) (t : TableTarget) : Option (String × List Zone) :=
  (E.callLinks n.ty t.before E.st.nodes.length n.name).bind fun ls =>
    if slotsBeside σ n.ty && (E.st.tyOf t.before).any (σ.sameTy n.ty) &&
        ls.all fun l => ls.all fun l' => l.place == l'.place || fieldsApart l.place l'.place then
      (ls.mapM fun l => (fieldsAt σ n.ty l.place).map fun e =>
        (rowPart σ e.2 (some (lenAt t.before l.place)) [lenAt t.before l.place, lenAt n.name l.place] l.row).under
          l.place).map (t.before, ·)
    else none

/-- The version a version a call leaves keeps the content of, and the parts of
the windows it changes. An entry of the effect row changes its part of the
version before it; what an operation table row leaves in its windows is read
from the version before the call, at the parts the entries of the whole call
write. -/
def Env.partZones (E : Env σ) (n : SNode σ) : Option (String × List Zone) :=
  match n.kind with
  | .ver (.region old before src row) =>
    (E.fieldsTo [] src n.ty).bind fun P =>
      let fs := P ++ fieldSteps row.path
      (fieldsAt σ n.ty fs).bind fun e =>
        if row.path.all isField && row.selection != .whole && slotsBeside σ n.ty &&
            (E.st.tyOf old).any (σ.sameTy n.ty) && (E.st.tyOf before).any (σ.sameTy n.ty) &&
            (old == before || match row.selection with
              | .measure m => m == "len"
              | _ => true) then
          let same := old == before || (E.leads [] n.ty (fs.map .field ++ [.index ""]) before).contains old
          some (old, [(rowPart σ e.2 (if same then some (lenAt before fs) else none)
            [lenAt old fs, lenAt n.name fs] row).under fs])
        else none
  | .ver (.stored _ _ _ t) =>
    match E.growth n with
    | some g => some (g.1, g.2.2.map fun c => (placeZone c).below g.2.1)
    | none =>
      match E.fieldZones n t with
      | some k => some k
      | none => E.windowZones n
  | _ => none

/-- The target the choice `ch` of a loop's head gives a reference the loop binds
again, where the condition `c` holds. -/
def Env.headTarget (E : Env σ) (c : Cond) (ch : TargetChoice) : Nat → String → Option RefTarget
  | 0, _ => none
  | n + 1, x =>
    match E.st.node? (E.holder x) with
    | some ⟨_, .ver (.joined j ins), _⟩ =>
      (c.find? (·.join == j)).bind fun t => (ins[t.input]?).bind fun y => E.headTarget c ch n y
    | some ⟨_, .val (.summary ts), _⟩ =>
      ts.find? fun t => t.choice == some ch && t.cond.isEmpty && t.projection.isNone &&
        (t.capture == .plain || t.capture.isSaved)
    | _ => none

/-- Where what such a target gives lies, in a root of type `ty`: the fields
`more` below the place its path names where that is the place of the reference,
of type `r`, any element there for a run, and otherwise all at and below it. -/
def _root_.Kernel.RefTarget.headZone (t : RefTarget) (σ : StateSetting) (ty : σ.Ty) (r : Option σ.Ty) (more : SPath) :
    Zone :=
  { steps := runSteps σ false (fun e =>
      if t.capture == .plain then fieldsBelow σ e r more
      else if t.capture.isRun && (σ.element e).isSome then [.any] else []) ty t.path }

/-- The version a write or a call through a reference makes its own from, the
reference, and the path below its place. -/
def headWrite (n : SNode σ) : Option (String × RangeSource × SPath) :=
  match n.kind with
  | .ver (.region old _ src row) => some (old, src, rowSteps row)
  | .ver (.slots old src path _) => some (old, src, path)
  | _ => none

/-- The place a write or a call changes in the version `other` through a
reference bound again in a loop, where the choice `ch` of the loop's head
selects the target whose new version is `chosen`. -/
def Env.headKept (E : Env σ) (c : Cond) (ch : Option TargetChoice) (chosen other : String) : Option Zone :=
  (E.st.node? chosen).bind fun m => (headWrite m).bind fun w => ch.bind fun k =>
    (E.headTarget c k E.st.nodes.length w.2.1.ref).bind fun t =>
      if w.1 == other && w.2.1.projection.isNone && t.root == w.2.1.root && (E.st.tyOf t.ver).any (σ.sameTy m.ty) &&
          ((σ.element m.ty).isNone || !(σ.slotsPath m.ty).isEmpty) then
        some (t.headZone σ m.ty ((E.st.tyOf w.2.1.ref).bind σ.referent) w.2.2)
      else none

/-- The fields below a part of an element that a write or a call through a
reference of type `r` to it starts with. -/
def ElementAt.fields (e : ElementAt σ) (r : Option σ.Ty) (more : SPath) : SPath :=
  if e.below.all isField && r.any fun r =>
      (e.ty.bind fun t => pathTy σ t e.below).any (σ.sameTy r) && (fieldsAt σ r (fieldSteps more)).isSome then
    (fieldSteps more).map .field
  else []

/-- The version a write or a call through a reference to an element of a run, or
to a part of one, keeps the content of, and the places where it does not, where
the condition `c` holds [STATE-3]. -/
def Env.elementZones (E : Env σ) (c : Cond) (n : SNode σ) : Option (String × List Zone) :=
  (headWrite n).bind fun w =>
    if w.2.1.projection.isNone && (E.st.tyOf w.1).any (σ.sameTy n.ty) &&
        ((σ.element n.ty).isNone || !(σ.slotsPath n.ty).isEmpty) then
      (E.elementsOf c E.st.nodes.length w.2.1.ref).bind fun es =>
        if es.all fun e => e.run.root == w.2.1.root && (E.st.tyOf e.run.ver).any (σ.sameTy n.ty) then
          some (w.1, es.map fun e => e.run.zone σ (E.ledTo c n.ty e.run w.1) n.ty e.ty (some e.index)
            (e.below ++ e.fields ((E.st.tyOf w.2.1.ref).bind σ.referent) w.2.2))
        else none
    else none

/-- The places a write or a call through a reference changes in the version
`other`, where the condition `c` and the choice `ch` hold, which select the
target whose new version is `chosen`. Where the new version has a definition
under no condition, that one is used. -/
def Env.chosenZones (E : Env σ) (c : Cond) (ch : Option TargetChoice) (chosen other : String) : Option (List Zone) :=
  match E.headKept c ch chosen other with
  | some z => some [z]
  | none => (E.st.node? chosen).bind fun m =>
    if (E.partZones m).isSome || (E.runZones [] m).isSome || (E.elementZones [] m).isSome then none
    else
      match E.runZones c m with
      | some k => if k.1 == other then some k.2 else none
      | none => (E.elementZones c m).bind fun k => if k.1 == other then some k.2 else none

/-- Whether a name's node is a value that has a content of its own. -/
def Env.holdsValue (E : Env σ) (y : String) : Bool :=
  match E.st.node? y with
  | some ⟨_, .val _, ty⟩ =>
    E.typed.contains y || E.made.contains y || (E.valued [] y && (defaultHeld σ ty).isSome)
  | _ => false

/-- The value a write through a range puts at its place, and the number of
steps to it, where that is a part of an element fields alone lead to. That the
element the run has at an offset is one the container admits is no fact of the
state, so a read at the place is the old one or that value. -/
def Env.runPut (E : Env σ) (n : SNode σ) : Option (String × Nat) :=
  match n.kind with
  | .ver (.slots _ src (.index _ :: rest) (.value y)) =>
    (E.runsOf false [] E.st.nodes.length src.ref).bind fun us => us.head?.bind fun u0 =>
      if rest.all isField && E.holdsValue y && us.all (fun u => u.path.length == u0.path.length &&
          u.path.all (fun s => match s with | .payload _ _ => false | _ => true) &&
          (((E.st.tyOf src.ref).bind σ.referent).bind σ.element).any fun e =>
            ((pathTy σ n.ty u.path).bind σ.element).any (σ.sameTy e) &&
              (pathTy σ e rest).any fun t => (E.st.tyOf y).any (σ.sameTy t)) then
        some (y, u0.path.length + 1 + rest.length)
      else none
  | _ => none

def putTr (E : Env σ) : Option (String × Nat) → Tr σ (Option Der.PutValue)
  | none => .ok none
  | some w => do
    let v ← E.ver (.node w.1)
    return some { ver := v, path := [], depth := w.2 }

def lenTr (E : Env σ) : Option (String × SPath) → Tr σ Affine
  | none => .ok (Affine.ofConst 0)
  | some e => do
    let v ← E.ver (.node e.1)
    let p ← pathTr E e.2
    let n ← E.label (.measure "len")
    let a ← E.key (.read v (p ++ [.sel n]))
    return Affine.var a

/-- An offset over the problem's atoms. -/
def boundTr (E : Env σ) (b : ZBound) : Tr σ Affine := do
  let l ← lenTr E b.len
  let as ← b.names.mapM fun x => do
    let v ← E.ver (.node x)
    E.key (.read v [])
  return as.foldr (fun a e => Affine.var a + e) (l + Affine.ofConst b.off)

def ZoneStep.shape (L : Labels) : ZoneStep → Option Nat
  | .field f => some ((labelAt L (.field f)).getD L.length)
  | _ => none

def upperTr (E : Env σ) : Option ZBound → Tr σ (Option Affine)
  | none => .ok none
  | some h => (boundTr E h).map some

/-- The ranges of a place's subscripts, the first step at the position `i`. -/
def rangesTr (E : Env σ) : Nat → List ZoneStep → Tr σ (List Der.SubscriptRange)
  | _, [] => .ok []
  | i, .span lo hi :: S => do
    let l ← boundTr E lo
    let h ← upperTr E hi
    let rs ← rangesTr E (i + 1) S
    return { position := i, lo := l, hi := h } :: rs
  | i, _ :: S => rangesTr E (i + 1) S

/-- The type of the value the steps of a place lead to. -/
def zoneTy (σ : StateSetting) : σ.Ty → List ZoneStep → Option σ.Ty
  | ty, [] => some ty
  | ty, .field f :: S => (σ.field ty f).bind fun e => zoneTy σ e.2 S
  | ty, _ :: S => (σ.element ty).bind fun e => zoneTy σ e S

/-- The places a changed place changes the integers of. -/
def zoneTr (E : Env σ) (ty : σ.Ty) (z : Zone) : Tr σ (List Der.ChangedShape) := do
  let path := z.steps.map (ZoneStep.shape E.labels)
  let rs ← rangesTr E 0 z.steps
  match z.word with
  | none => return [{ path, ranges := rs }]
  | some w => do
    let ls ← (w.2.getD []).mapM (boundTr E)
    return (wordReaders σ E.labels (zoneTy σ ty z.steps) w.1).flatMap fun e =>
      if e.isNone && w.2.isSome then
        ls.map fun l => { path := path ++ [e], ranges := rs ++ [{ position := path.length, lo := l }] }
      else [{ path := path ++ [e], ranges := rs }]

/-- What a node's definition says of its content, where that has a form of a
version's definition of the problem. -/
def verTr (E : Env σ) (n : SNode σ) : Tr σ (List (Nat × VerDef)) := do
  let self ← E.ver (.node n.name)
  match E.copyOf n with
  | some c => do
    let v ← E.ver (.node c.1)
    let p ← pathTr E c.2
    return [(self, .write self [] (.read v p))]
  | none =>
  match n.kind with
  | .val (.construct tag fields) =>
    if E.builds n.ty tag fields then fieldsTr E n.name 0 fields else .error .none
  | .ver (.write old place w) =>
    if (E.st.tyOf old).any (σ.sameTy n.ty) then do
      let p ← pathTr E place
      let o ← E.ver (.node old)
      let w ← writtenTr E n.ty place w
      return [(self, .write o p w)]
    else .error .none
  | .ver (.joined j ins) =>
    if ins.all fun y => (E.st.tyOf y).any (σ.sameTy n.ty) then do
      let a ← E.key (.join j)
      return [(self, .joined a ((← ins.mapM fun y => E.ver (.node y)).map some))]
    else .error .none
  | .ver (.cond c choice chosen other) =>
    if !(E.selectCases n.name).isEmpty &&
        [chosen, other].all fun y => (E.st.tyOf y).any (σ.sameTy n.ty) then do
      let a ← E.key (.select n.name)
      let os ← E.kept n.name other
      match E.chosenPath c chosen other with
      | some place => do
        let o ← E.ver (E.along c other)
        let new ← E.ver (.taken n.name)
        let p ← pathTr E place
        return [(self, .joined a ((new :: os).map some)), (new, .write o p .own)]
      | none =>
        match E.chosenZones c choice chosen other with
        | some zs => do
          let o ← E.ver (E.along c other)
          let new ← E.ver (.taken n.name)
          let cs ← zs.mapM (zoneTr E n.ty)
          return [(self, .joined a ((new :: os).map some)), (new, .kept o cs.flatten)]
        | none => do
          let new ← E.ver (.node chosen)
          return [(self, .joined a ((new :: os).map some))]
    else .error .none
  | .val (.refRead reads _) =>
    if (E.selectCases n.name).isEmpty then return [] else do
      let a ← E.key (.select n.name)
      let ds ← altsTr E n.name reads
      return (self, .joined a (ds.map (some ·.1))) :: ds
  | .ver (.header ..) =>
    match E.headerKept n with
    | some k => do
      let o ← E.ver (.node k.1)
      return [(self, .kept o k.2)]
    | none => return []
  | _ =>
    match E.partZones n with
    | some k => do
      let o ← E.ver (.node k.1)
      let cs ← k.2.mapM (zoneTr E n.ty)
      return [(self, .kept o cs.flatten)]
    | none =>
    match E.keptPath [] n with
    | some k => do
      let p ← pathTr E k.2
      let o ← E.ver (.node k.1)
      return [(self, .write o p .own)]
    | none =>
      match E.runZones [] n with
      | some k => do
        let o ← E.ver (.node k.1)
        let cs ← k.2.mapM (zoneTr E n.ty)
        let w ← putTr E (E.runPut n)
        return [(self, .kept o cs.flatten w)]
      | none =>
        match E.elementZones [] n with
        | some k => do
          let o ← E.ver (.node k.1)
          let cs ← k.2.mapM (zoneTr E n.ty)
          return [(self, .kept o cs.flatten)]
        | none => return []

/-! ## Facts of nodes -/

/-- Whether a node is a truth value a comparison, a truth row or a domain
query computes, which states a relation (`State.statedBy`), and tags are asked
for. -/
def Env.opens (E : Env σ) (n : SNode σ) : Bool :=
  (labelAt E.labels .tag).isSome && σ.sameTy n.ty σ.truth && match n.kind with
    | .val (.row r args) =>
      ((σ.rowCmp r).isSome && args.length == 2) || (σ.rowTruth r).isSome || σ.rowQuery r
    | _ => false

/-- Each way the computed value is available. One unconditional witness
covers every path. Otherwise each type fact supplies its own conjunction. -/
def Env.openedAt (E : Env σ) (n : SNode σ) : List Cond :=
  if !E.opens n then []
  else if E.valued [] n.name then [[]]
  else ((E.st.facts.filter fun f => f.source == .type && f.stated.names.contains n.name).map (·.cond)).eraseDups

/-- The relation such a value states. -/
def Env.states (E : Env σ) (n : SNode σ) : Rel := E.st.statedBy E.st.nodes.length n.name

/-- Whether two nodes are one element count: of one reference, or of one
reference through one choice of a loop head. -/
def Env.sameCount (E : Env σ) (a b : SNode σ) : Bool :=
  σ.sameTy a.ty b.ty && match a.kind, b.kind with
  | .val (.extent x), .val (.extent y) => x == y
  | .val (.guarded ts (some x)), .val (.guarded us (some y)) =>
    !ts.isEmpty && decide (ts = us) && match E.st.node? x, E.st.node? y with
      | some ⟨_, .val (.extent r), t⟩, some ⟨_, .val (.extent s), u⟩ => r == s && σ.sameTy t u
      | _, _ => false
  | _, _ => false

/-- The version an unconditional read of a node has (`Env.nameAt`). -/
def Env.countKey (E : Env σ) (n : SNode σ) : VerKey :=
  if E.valued [] n.name then .node n.name else .raw n.name

/-- A selection through a choice of a loop head adds a guarded copy of the
reference's element count. Each count is the oldest that counts the same. -/
def countFacts (E : Env σ) (n : SNode σ) : Tr σ (List Lit) :=
  match E.st.nodes.reverse.find? (E.sameCount n) with
  | some m =>
    if m.name == n.name || !(defaultHeld σ n.ty).isSome then .ok [] else do
      let v ← E.ver (E.countKey n)
      let w ← E.ver (E.countKey m)
      let a ← E.key (.read v [])
      let b ← E.key (.read w [])
      return [.eq (Affine.var a - Affine.var b)]
  | none => .ok []

/-- Where a guarded length holds a value, its reference has a selected
target, so the value is the reference's element count. -/
def guardedTr (E : Env σ) (n : SNode σ) : Tr σ (List (List Lit × Lit)) :=
  match n.kind with
  | .val (.guarded _ (some y)) =>
    match E.st.node? y with
    | some ⟨x, .val (.extent r), ty⟩ =>
      if σ.sameTy n.ty ty && (defaultHeld σ n.ty).isSome && E.valued [] n.name then do
        let v ← E.ver (E.countKey n)
        let w ← E.ver (E.countKey ⟨x, .val (.extent r), ty⟩)
        let a ← E.key (.read v [])
        let b ← E.key (.read w [])
        return [([], .eq (Affine.var a - Affine.var b))]
      else .ok []
    | _ => .ok []
  | _ => .ok []

/-- Compare shared endpoints or fixed offsets within the same storage. -/
def ZBound.atMost (a b : ZBound) : Bool :=
  decide (a = b ∨ (a.names = [] ∧ b.names = [] ∧ a.len = none ∧ b.len = none ∧ a.off ≤ b.off))

def separatedRuns (root : String) (a b : RunAt) : Bool :=
  match a.span, b.span with
  | some (l, h), some (i, j) =>
    decide (a.root = root ∧ b.root = root ∧ a.path = [] ∧ b.path = [] ∧
      a.ver = b.ver ∧ (h.atMost i = true ∨ j.atMost l = true))
  | _, _ => false

def separatedSegments (root : String) (a b : RunAt) : Bool :=
  match a.segment, b.segment with
  | some i, some j => decide (a.root = root ∧ b.root = root ∧ a.path = [] ∧ b.path = [] ∧
      a.ver = b.ver ∧ i ≠ j)
  | _, _ => false

/-- Two captures of all elements of one version have the same relative
offsets. In that case skip a write only for a different offset. -/
def Env.besideRun (E : Env σ) (src target : RangeSource) (x : String) (at_ : Option Nat) : Bool :=
  match E.runsOf true [] E.st.nodes.length src.ref, E.runsOf true [] E.st.nodes.length target.ref with
  | some us, some ws =>
    decide (src.projection = none ∧ target.projection = none ∧ src.root = target.root) &&
      us.all fun a => ws.all fun b => (separatedRuns src.root a b || separatedSegments src.root a b) ||
        (decide (a.root = src.root ∧ b.root = src.root ∧ a.path = [] ∧ b.path = [] ∧
          a.ver = b.ver ∧ a.whole = true ∧ b.whole = true ∧ src.ref ≠ target.ref) &&
          (E.st.litIndex x).any fun z => at_ != some z.toNat)
  | _, _ => false

/-- Find a candidate write, then check the intervening assignments at
the candidate's own offset before reporting any equality. -/
def Env.projectionBase (E : Env σ) (src : RangeSource) (at_ : Option Nat) : Nat → String → String
  | 0, ver => ver
  | fuel + 1, ver =>
    match E.st.node? ver with
    | some ⟨_, .ver (.cond [] none chosen _), _⟩ =>
      match E.st.node? chosen with
      | some ⟨_, .ver (.slots old target [.index x] (.value _)), _⟩ =>
        if E.besideRun src target x at_ then E.projectionBase src at_ fuel old else ver
      | _ => ver
    | _ => ver

/-- A whole-element assignment observed through the capture used to
write it. Its locations constrain the write, not the order of the run. -/
def projectionFacts (E : Env σ) (name ver : String) (src : RangeSource) (ty : σ.Ty) : Tr σ (List Lit) :=
  match E.st.node? (E.projectionBase src none E.st.nodes.length ver) with
  | some ⟨_, .ver (.cond [] none chosen _), _⟩ =>
    match E.st.node? chosen with
    | some ⟨_, .ver (.slots _ target [.index x] (.value y)), _⟩ =>
      match E.st.litIndex x, (E.st.tyOf src.ref).bind σ.referent with
      | some z, some arr =>
        if E.projectionBase src (some z.toNat) E.st.nodes.length ver = E.projectionBase src none E.st.nodes.length ver ∧
            src.root = target.root ∧ src.ref = target.ref ∧ src.projection = target.projection ∧
            (σ.element arr).isSome = true ∧ σ.sameTy ty (σ.projectionTy arr) = true then do
          let r ← E.ver (.node name)
          let t ← E.ver (.node y)
          let p := [Der.Step.sub (Affine.ofConst z)]
          let a ← E.key (.read r p)
          let b ← E.key (.read t [])
          let ok ← E.endAt {} r p .present
          return [under [isOne ok] (.eq (Affine.var a - Affine.var b))]
        else .ok []
      | _, _ => .ok []
    | _ => .ok []
  | _ => .ok []

/-- What a node's definition says of its integers with no version written: a
literal's value, a measure's, the tag of a construction, and an element
count's. -/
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
  | .val (.projection ver src) => projectionFacts E n.name ver src n.ty
  | .val (.extent _) | .val (.guarded _ (some _)) => countFacts E n
  | _ => .ok []

/-- The relation a computed truth value states [STATE-2], with the atom that is
the tag a `Bool` has in this model, 1 where the relation holds and 0 where it
does not (`Owned.bool`). DER-1 numbers a truth value's true variant 0, so in the
problem the atom is the truth value of the relation's negation, as every tag the
problem reads from a `Bool` is. The atom has a value whether or not the truth
value was computed, so its definition has no condition. -/
def truthTr (E : Env σ) (n : SNode σ) : Tr σ (List TruthDef) :=
  (E.openedAt n).mapM fun c => do
    let r ← relTr E { cond := c } (E.states n)
    let tag ← E.key (.holds r.lit)
    return { tag, stated := r.lit.neg }

/-- Different guards can translate to the same atom and relation. Keep
one definition in that case. Each tag link still needs its own guard. -/
def distinctTruths (ts : List TruthDef) : List TruthDef :=
  ((ts.map fun t => (t.tag, t.stated)).eraseDups).map fun (tag, stated) => ⟨tag, stated⟩

/-- A computed truth value has the tag of its relation's atom wherever it was computed. -/
def tagTr (E : Env σ) (n : SNode σ) : Tr σ (List (List Lit × Lit)) :=
  (E.openedAt n).mapM fun c => do
    let ls ← condTr E c
    let v ← E.ver (.node n.name)
    let a ← E.endAt {} v [] .tag
    let r ← relTr E { cond := c } (E.states n)
    return (ls, .eq (Affine.var a - Affine.var (← E.key (.holds r.lit))))

/-- Build one operand from already named results. A larger application
than every written relation cannot occur as a subterm of one. Such a result
keeps its state name, with the link to its own operands in its row fact. -/
def Env.operandStep (E : Env σ) (prior : String → Term) (x : String) : Term :=
  let t := match E.st.node? (E.st.canon x) with
    | some ⟨_, .val (.lit (.float w b)), _⟩ => Term.flt w b
    | some ⟨_, .val (.row r args), _⟩ =>
      match σ.rowKey r with
      | some (q, tys) =>
        let app := Term.row q tys (args.foldr (fun a acc => .cons (prior a) acc) .nil)
        if app.size ≤ E.relationSize then app else E.st.termOf x
      | none => E.st.termOf x
    | _ => E.st.termOf x
  if (typeOf σ.toRelSetting (E.typeName { needs := true }) t).any fun ty => (E.st.tyOf (E.st.canon x)).any (σ.sameTy ty)
  then t else E.st.termOf x

/-- Cache immediate results oldest first. Repeated arguments retrieve the
same term. Even the size and type walks see at most the written relation
size per cached argument, independently of the depth of the state graph. -/
def Env.operandTable (E : Env σ) (ns : List (SNode σ)) : String → Term :=
  ns.foldr (fun n prior =>
    let t := E.operandStep prior n.name
    fun x => if x == n.name then t else prior x) E.st.termOf

def Env.operandTerm (E : Env σ) : String → Term := E.operandTable E.st.nodes

/-- Whether the problem reads a result of a row. -/
def Env.readsRow (E : Env σ) (q : String) : Bool :=
  E.vers.any fun k => match k with
    | .app i => (E.doms[i]?).any (·.row == q)
    | _ => false

/-- Whether two values may be one by what computed them: reads along one path of
versions of a root, measures of such reads, or results of one row at such
operands [STATE-3]. The definitions of the versions say where they are. -/
abbrev ComparedOperands := List ((String × String) × Bool)

/-- Compare each pair once, including unsuccessful comparisons. For a
commutative row, prepare both orders before consulting the row's equality. -/
def Env.compareOperands (E : Env σ) : Nat → String → String → ComparedOperands → ComparedOperands
  | 0, _, _, seen => seen
  | n + 1, a, b, seen =>
    if a == b || (seen.lookup (a, b)).isSome then seen
    else
      let finish (m : ComparedOperands) (same : Bool) := ((a, b), same) :: m
      let same (m : ComparedOperands) (x y : String) := x == y || (m.lookup (x, y)).getD false
      match E.st.node? a, E.st.node? b with
      | some ⟨_, .val (.read _ p), _⟩, some ⟨_, .val (.read _ q), _⟩ => finish seen (p == q)
      | some ⟨_, .val (.measure x m), _⟩, some ⟨_, .val (.measure y m'), _⟩ =>
        if m != m' then finish seen false else
          let next := E.compareOperands n x y seen
          finish next (same next x y)
      | some ⟨_, .val (.row r xs), _⟩, some ⟨_, .val (.row s ys), _⟩ =>
        if r != s || xs.length != ys.length then finish seen false else
          let pairs := xs.zip ys ++ (if σ.commutes r && xs.length == 2 then xs.zip ys.reverse else [])
          let next := pairs.foldl (fun m p => E.compareOperands n p.1 p.2 m) seen
          finish next (σ.sameOperands (same next) r xs ys)
      | _, _ => finish seen false

def Env.similarOperands (E : Env σ) (a b : String) : Bool :=
  a == b || ((E.compareOperands E.st.nodes.length a b []).lookup (a, b)).getD false

/-- Whether the problem has another value that the row `r` computed of operands
that may be those of the value `name`. A row whose result its operands define,
by a fact or as the truth of a relation, needs no such comparison. -/
def Env.repeats (E : Env σ) (name r : String) (args : List String) : Bool :=
  (σ.rowFacts r (args.map E.st.termOf) (.name name)).isEmpty && (σ.rowCmp r).isNone && (σ.rowTruth r).isNone &&
    !σ.rowQuery r && E.st.nodes.any fun m => m.name != name && E.vers.contains (.node m.name) &&
      match m.kind with
      | .val (.row s ys) => r == s && σ.sameOperands E.similarOperands r args ys
      | _ => false

/-- The operands of the value `name` in the order they are compared in: of a row
whose two operands may stand in either, that of an older result where it alone
has the other order [STATE-3]. -/
def Env.rowArgs (E : Env σ) (name r : String) (args : List String) : List String :=
  match args with
  | [a, b] =>
    if σ.commutes r && ((E.st.nodes.dropWhile (·.name != name)).drop 1).any fun m =>
        match m.kind with
        | .val (.row s [c, d]) => r == s && E.similarOperands a d && E.similarOperands b c && !(E.similarOperands a c && E.similarOperands b d)
        | _ => false then [b, a]
    else [a, b]
  | _ => args

/-- A value a row computed is the row's result at its operands [STATE-3], where
the problem reads results of that row or has two that may be one: the two have
one integer and one tag, and a value of its type says that the row gives one. -/
def rowTr (E : Env σ) (n : SNode σ) : Tr σ (List Lit) :=
  match n.kind with
  | .val (.row r args) =>
    match σ.rowKey r with
    | some (q, tys) =>
      if E.readsRow q || E.repeats n.name r args then do
        let C : Ctx := { needs := true }
        let operands := E.operandTerm
        let ts := (E.rowArgs n.name r args).foldr (fun a acc => Terms.cons (operands a) acc) .nil
        let x ← rowOperands E C ts
        let a ← rowResult E C q tys ts x
        let typed := E.typed.contains n.name
        let given ← (if typed then .ok [] else (E.exAt n.name).map fun e => [exists_ e])
        let v ← E.nameVer (.node n.name)
        let p ← E.endAt C a.ver a.path .present
        let same ← (if (σ.range a.ty).isSome || (σ.floatOf a.ty).isSome then do
            pure (← E.readAt C v.1 v.2, ← E.readAt C a.ver a.path)
          else do
            pure (← E.endAt C v.1 v.2 .tag, ← E.endAt C a.ver a.path .tag))
        if σ.sameTy a.ty n.ty && ((σ.range a.ty).isSome || (σ.floatOf a.ty).isSome || (σ.variants a.ty).isSome) then
          return (.eq (Affine.var same.1 - Affine.var same.2) :: if typed then [isOne p] else []).map
            (under (given ++ x.2.2))
        else .error .none
      else .ok []
    | none => .ok []
  | _ => .ok []

/-- Whether some read asks whether a node holds a value. -/
def Env.asksEx (E : Env σ) : Bool :=
  E.keys.any fun k => match k with
    | .ex _ => true
    | _ => false

/-- That one node holds a value only where another does. -/
def exLe (E : Env σ) (x y : String) : Tr σ Lit := do
  return .le (Affine.var (← E.exAt x) - Affine.var (← E.exAt y))

/-- The nodes that hold a value wherever a node does, each under the case of
a join or of a conditional version that takes it. -/
def exTr (E : Env σ) (n : SNode σ) : Tr σ (List (List Lit × Lit)) :=
  let all := fun ys => ys.mapM fun y => (exLe E n.name y).map (([] : List Lit), ·)
  if !E.asksEx then .ok [] else
  match n.kind with
  | .val (.read y _) | .val (.guarded _ (some y)) | .val (.measure y _) | .ver (.value y) => all [y]
  | .val (.construct _ fields) => all (fields.map (·.2))
  | .ver (.write old place w) =>
    all ((if place.isEmpty then [] else [old]) ++ match w with
      | .value y => [y]
      | _ => [])
  | .ver (.joined j ins) =>
    if ins.length ≤ E.arity j then
      ins.zipIdx.mapM fun (y, i) => do
        return ([.eq (Affine.var (← E.key (.join j)) - Affine.ofConst (i : Int))], ← exLe E n.name y)
    else .error .none
  | .ver (.cond _ _ chosen other) =>
    (List.range (E.selectCases n.name).length).mapM fun (i : Nat) => do
      return ([.eq (Affine.var (← E.key (.select n.name)) - Affine.ofConst (i : Int))],
        ← exLe E n.name (if i == 0 then chosen else other))
  | _ => .ok []

/-- A node and those it is a copy of a part of, one through another. -/
def Env.copied (E : Env σ) : Nat → String → List String
  | 0, x => [x]
  | n + 1, x =>
    x :: match (E.st.node? x).bind E.copyOf with
      | some c => E.copied n c.1
      | none => []

/-- A type fact says that the values it names exist under its condition, and
with each the nodes it is read from, as a part exists only in a whole that
does. -/
def presentTr (E : Env σ) (f : Fact) : Tr σ (List Lit × List Lit) :=
  if f.source == .type && E.asksEx then do
    let c ← condTr E f.cond
    return (c, f.stated.names.flatMap fun x =>
      if E.st.isVal x && ((E.st.tyOf x).bind (defaultHeld σ)).isSome then
        (E.copied E.st.nodes.length x).filterMap fun y =>
          (findAt Key.same E.keys (.ex (E.holder y))).map exists_
      else [])
  else return ([], [])

/-- A type fact says, under its condition, that a part whose copy it names is
present, where some read of the problem asks that of a part. -/
def copiedTr (E : Env σ) (f : Fact) : Tr σ (List Lit × List Lit) :=
  if f.source == .type && (labelAt E.labels .present).isSome then do
    let c ← condTr E f.cond
    let ls ← f.stated.names.mapM fun x =>
      if E.st.isVal x && ((E.st.tyOf x).bind (defaultHeld σ)).isSome then do
        let o ← E.nameVer (.node x)
        if o.2.isEmpty then return [] else return [isOne (← E.endAt {} o.1 o.2 .present)]
      else return []
    return (c, ls.flatten)
  else return ([], [])

/-! ## The obligation -/

/-- The reads of a clause that name none of its bound variables. -/
def closedReads (c : RangeClause) : List Term :=
  ((c.binders.flatMap fun b => b.lo.reads ++ b.hi.reads) ++ (c.guards ++ c.concl).flatMap Rel.reads).filter
    fun t => t.names.all fun x => !c.binders.any (·.var == x)

def premiseReads : Stated → List Term
  | .rel r => r.reads
  | .range c => closedReads c

/-- The parts that the facts read of a value not known to have its type, read of
each value of that type that is known to. A version made after others in branches
has its type where the obligation reads it, and the definitions of the versions
carry what that says of a part back to the version a fact reads it of [STATE-4]. -/
def Env.earlierReads (E : Env σ) : List Term :=
  let ts := distinctTerms ((E.st.facts.filter (·.source != .type)).flatMap fun f => premiseReads f.stated)
  distinctTerms (E.typed.flatMap fun x => ts.filterMap fun t =>
    match E.st.tyOf x, t.root? with
    | some ty, some z =>
      if t.hasStep && !E.typed.contains z && (E.st.tyOf z).any (σ.sameTy ty) then ofRoot x t else none
    | _, _ => none)

/-- A name known to hold a value of its type that is a copy of a part says that
the part is present, where some read of the problem asks that of a part. A name
the problem does not read says nothing. -/
def typedCopies (E : Env σ) : Tr σ (List Lit) :=
  if (labelAt E.labels .present).isSome then do
    let ls ← (E.typed.filter E.st.isVal).mapM fun x =>
      match E.nameVer (.node x) with
      | .ok o =>
        if o.2.isEmpty then .ok []
        else match E.st.tyOf x with
          | some ty => presentFacts E {} o.1 o.2 ty
          | none => .ok []
      | .error _ => .ok []
    return ls.flatten
  else return []

/-- What the types of the names known to hold values state, and that they hold
one; and what the types of the names read as the frame binds them
state, since what it binds one to lies in its type's range whether or not the
value exists; and what the types of the parts of `earlierReads` do, and what
`typedCopies` says. -/
def typedFacts (E : Env σ) : Tr σ (List Lit) := do
  let raws := E.vers.filterMap fun k => match k with
    | .raw x => some x
    | _ => none
  let rs := (E.typed ++ E.made ++ raws).flatMap fun x => match E.st.node? x with
    | some ⟨_, .val _, ty⟩ => (typeFacts σ x ty).filterMap fun s => match s with
      | .rel r => some r
      | .range _ => none
    | _ => []
  let exs := ((E.typed ++ E.made).filter E.st.isVal).filterMap fun x => (findAt Key.same E.keys (.ex (E.holder x))).map exists_
  let own ← skipAll (relTr E {}) rs
  let earlier ← skipAll (termTr E { needs := true }) E.earlierReads
  let copies ← typedCopies E
  return own.map (·.lit) ++ exs ++ earlier.flatMap (·.facts) ++ copies

/-- What the Measures cells and a measure's type state of the measures of
`todo` and those reached from them, each where the measure has a value. -/
def measureFactsTr (E : Env σ) (todo : List (Term × String)) : Tr σ (List Lit) := do
  let visits ← allMeasures E { needs := true } todo
  let ls ← skipAll (fun p => do
    let r ← match p.2.result with
      | some r => (Except.ok r : Tr σ (Res σ))
      | none => .error .none
    let e ← r.num E {}
    match r.need with
    | none => .error .none
    | some ds => do
      let rs ← skipAll (relTr E {}) p.2.rels
      let ends := match σ.range (σ.int 64 false) with
        | some (lo, hi) => if r.typed then [Lit.le (Affine.ofConst lo - e), Lit.le (e - Affine.ofConst hi)] else []
        | none => []
      return (ends ++ rs.map (·.lit)).map (under ds)) visits
  return ls.flatten

/-- The definedness of a subscript reads the base length even when
the written term has no measure selection. In a premise these facts
remain conditional on the measured term being defined, just as for
the goal (`measureFactsTr`). -/
def neededMeasures (ts : List Term) : List (Term × String) :=
  measuresIn ts ++ ts.filterMap fun
    | .index t _ => some (t, "len")
    | _ => none

/-- An obligation as a goal, with the facts it brings. `shown` says that a
clause's ranges are known to have values. -/
def goalTr (E : Env σ) (shown : Bool) : Stated → Tr σ (Goal × List Lit)
  | .rel r => do
    let x ← relTr E { needs := true } r
    let ds ← needOf x
    let ms ← measureFactsTr E (neededMeasures r.reads ++ E.premiseMeasures)
    return (.rel (Der.bandAll (ds ++ [x.lit])), x.facts ++ ms)
  | .range c => do
    let s ← clauseTr E [] true shown [] c
    let ms ← measureFactsTr E (neededMeasures (closedReads c) ++ E.premiseMeasures)
    if readsOrdered s then return (.clause s, ms) else .error .none

/-! ## The problem -/

/-- What the case `i` of the join `j`, whose selector is `a`, says beside that the
join took that input: each fact of the problem whose condition is that and no
more, which holds where the case is taken [DER-1]. -/
def caseTr (E : Env σ) (stated : List (List Lit × Lit)) (j : String) (a : Nat) (i : Nat) : Tr σ (List Lit) := do
  let out ← (E.st.joins.filter fun e => e.2.1 == j && !e.2.2.contains i).mapM fun e => leftOut E e.1
  return out ++ (stated.filter fun l => decide (l.1 = [.eq (Affine.var a - Affine.ofConst (i : Int))])).map (·.2)

/-- The join an atom selects a case of. A join's case says what the facts under
that input alone do (`stated`), a branch's condition among them, and that no
condition holds under which the join took another input. So the last case, the bypass, is
contradictory wherever the join was reached. A conditional version's are its
ways to be made, each with what the cases it takes say. A choice is probed by
its cases alone and is no item [DER-1], so what a case says is written in it.
`facts` gives each fact and range fact of the problem by its condition and the
values it names. -/
def joinTr (E : Env σ) (facts : List (List Lit × List Der.Atom)) (stated : List (List Lit × Lit)) (a : Nat) :
    Key → Tr σ (Option Der.Join)
  | .join j => do
    let cases ← (List.range (E.arity j + 1)).mapM (caseTr E stated j a)
    return some {
      id := a, sel := a, cases,
      names := facts.flatMap fun f => if (f.1.flatMap Lit.atoms).contains a then f.2 else [] }
  | .select x => do
    let cases ← (E.selectCases x).mapM fun c => do
      let ls ← c.mapM (tookTr E)
      let more ← c.mapM fun t => do caseTr E stated t.join (← E.key (.join t.join)) t.input
      return ls ++ more.flatten
    return if cases.isEmpty then none else some { id := a, sel := a, cases }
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
    | .node x | .part x _ | .alt x _ | .taken x => some x
    | .raw x => match E.st.node? x with
      | some ⟨_, .val (.guarded (_ :: _) (some y)), _⟩ => match E.st.node? y with
        | some ⟨_, .val (.extent _), _⟩ => some x
        | _ => none
      | _ => none
    | .app _ => none
  -- Origin lookup can replace a typed operand by a path before the read
  -- itself is visited. Its existence still witnesses that of its base.
  let roots := if E.asksEx then E.typed ++ seeds else seeds
  (E.st.nodes.foldl (fun (acc : List String × List (SNode σ)) n =>
    if acc.1.contains n.name then (acc.1 ++ n.reads, acc.2 ++ [n]) else acc) (roots, [])).2

/-! ### Parts that versions leave as they were

A step leaves each part of a root beside the place it changes, and versions that
all pass one value to a join give it that value, whatever condition each was made
under [STATE-3, STATE-4]. The definition of a conditional or a joined version says
so of one choice at a time, and one choice says nothing through another [DER-1].
So the problem states of each part it reads that it is the same part of the older
version that holds it, found from the versions' definitions alone. -/

/-- The definitions of the problem's versions, a node's before those of the nodes
it reads. -/
def Env.defs (E : Env σ) : List (Nat × VerDef) := E.reached.flatMap fun n => orNone (verTr E n)

/-- A conditional slot write leaves the common predecessor intact outside
all the locations of the capture. Keep this evidence separate from the
definition that opens the write, which can also describe the new value. -/
def slotFrame (E : Env σ) (n : SNode σ) : Tr σ (List (Nat × VerDef)) :=
  match n.kind with
  | .ver (.cond _ _ chosen other) =>
    match E.st.node? chosen with
    | some ⟨_, .ver (.slots old src path _), _⟩ =>
      if old = other ∧ src.projection = none ∧ slotsBeside σ n.ty = true ∧
          ([chosen, other].all fun y => (E.st.tyOf y).any (σ.sameTy n.ty)) = true then
        match src.changes { path } with
        | some cs =>
          if cs.any ChangedPlace.everyValue then .ok [] else do
            let self ← E.ver (.node n.name)
            let prior ← E.ver (.node other)
            return [(self, .kept prior (cs.flatMap (changedShapes σ E.labels n.ty)))]
        | none => .ok []
      else .ok []
    | _ => .ok []
  | _ => .ok []

/-- The fold visits older nodes first. For an untouched path the frame
therefore supplies the first lookup even for a single-case choice. -/
def Env.originDefs (E : Env σ) : List (Nat × VerDef) :=
  E.reached.flatMap fun n => orNone (slotFrame E n) ++ orNone (verTr E n)

/-- The parts a read of `v` along `q` depends on: itself, and where a choice is
left open, what each of its cases passes. -/
def leftSources (defs : List (Nat × VerDef)) (v : Nat) (q : List Der.Step) : List (Nat × List Der.Step) :=
  let x := leftOrigin defs defs.length v q
  (v, q) :: match defs.find? (fun d => d.1 == x.1 && match d.2 with
      | .joined .. => true
      | _ => false) with
    | some (_, .joined _ vs) => vs.filterMap fun w => w.map fun w =>
      match defs.find? (·.1 == w) with
      | some (_, .write _ [] (.read u p)) => (u, p ++ x.2)
      | _ => (w, x.2)
    | _ => []

/-- Each of these parts with the one it is, where the definitions `plain`, those
of the versions that are no choice, do not lead there. -/
def leftPairs (defs plain : List (Nat × VerDef)) (v : Nat) (q : List Der.Step) :
    List ((Nat × List Der.Step) × (Nat × List Der.Step)) :=
  (leftSources defs v q).filterMap fun y =>
    let z := leftOrigin defs defs.length y.1 y.2
    if z = y ∨ z = leftOrigin plain plain.length y.1 y.2 then none else some (y, z)

/-- The versions that are no choice. -/
def plainDefs (defs : List (Nat × VerDef)) : List (Nat × VerDef) :=
  defs.filter fun d => match d.2 with
    | .joined .. => false
    | _ => true

/-- That what an atom reads is what the older version holds. -/
def leftTr (E : Env σ) (defs plain : List (Nat × VerDef)) : Key → Tr σ (List Lit)
  | .read v p => (leftPairs defs plain v p).mapM fun e => do
    let a ← E.key (.read e.1.1 e.1.2)
    let b ← E.key (.read e.2.1 e.2.2)
    return .eq (Affine.var a - Affine.var b)
  | _ => .ok []

/-- An operand that reads an unchanged part has the value of the read
at its origin. Use only origins already named in the problem. -/
def Env.operandOrigin (E : Env σ) (defs : List (Nat × VerDef)) (a : Der.Atom) : Affine :=
  match E.keys[a]? with
  | some (.read v p) =>
    let o := leftOrigin defs defs.length v p
    match E.key (.read o.1 o.2) with
    | .ok b => Affine.var b
    | .error _ => Affine.var a
  | _ => Affine.var a

def Env.isApplication (E : Env σ) (v : Nat) : Bool :=
  E.vers[v]? matches some (.app _)

/-- The same application at the older names of its operands [STATE-3].
Applications remain outside the derivation's storage comparisons. -/
def applicationTr (E : Env σ) (defs : List (Nat × VerDef)) : Key → Tr σ (List Lit)
  | .read v p =>
    if !E.isApplication v then .ok []
    else
      let q := p.map (Der.Step.mapSub (Affine.bind (E.operandOrigin defs)))
      if p == q then .ok []
      else do
        let a ← E.key (.read v p)
        let b ← E.key (.read v q)
        return [.eq (Affine.var a - Affine.var b)]
  | _ => .ok []

/-- These equalities for each read of the problem. -/
def Env.leftFacts (E : Env σ) : List Lit :=
  let ds := E.originDefs
  let ps := plainDefs E.defs
  E.keys.flatMap fun k => orNone (leftTr E ds ps k) ++ orNone (applicationTr E ds k)

/-- A read of a clause taken at the oldest version that holds its part. -/
def originRead (defs : List (Nat × VerDef)) (r : Der.Read) : Der.Read :=
  let o := leftOrigin defs defs.length r.ver r.path
  ⟨r.atom, o.1, o.2⟩

/-- A clause with each of its reads taken there. A read under a binder is no atom
of the problem, so `leftFacts` says nothing of it, and a clause over the newest
version and one over an older would name one part by two reads. -/
def originSchema (defs : List (Nat × VerDef)) (s : Schema) : Schema :=
  if s.vars.all (fun w => decide (localBase ≤ w.atom)) && s.reads.all fun r => decide (localBase ≤ r.atom) then
    { s with reads := s.reads.map (originRead defs) }
  else s

/-- That a part a clause reads under its bound variables, or that a choice it
reads passes, is the part of the older version, for every value of the variables.
`leftFacts` says so of the parts the problem reads by atoms of its own. -/
def leftSchema (r : Der.Read) (e : (Nat × List Der.Step) × (Nat × List Der.Step)) : Schema :=
  { vars := (Der.dedup ((Der.pathAtoms r.path).filter (localBase ≤ ·))).map fun a =>
      { atom := a, lo := Affine.ofConst 0, hi := none }
    concls := [(.eq (Affine.var (localBase + 4000) - Affine.var (localBase + 4001)), [])]
    reads := [⟨localBase + 4000, e.1.1, e.1.2⟩, ⟨localBase + 4001, e.2.1, e.2.2⟩] }

/-- These equalities for the reads of some clauses that name a bound variable
and no read of the clause. -/
def leftSchemas (defs : List (Nat × VerDef)) (ss : List Schema) : List Schema :=
  let plain := plainDefs defs
  let rs := Der.dedup (ss.flatMap fun s => (s.reads.filter fun r =>
    (Der.pathAtoms r.path).any (localBase ≤ ·) &&
      (Der.pathAtoms r.path).all fun a => decide (a < localBase) || s.vars.any (·.atom == a)).map
        fun r => (r.ver, r.path))
  (rs.flatMap fun r => (leftPairs defs plain r.1 r.2).map (leftSchema ⟨0, r.1, r.2⟩)).filter readsOrdered

/-- `originSchema` of a goal. -/
def originGoal (defs : List (Nat × VerDef)) : Goal → Goal
  | .rel l => .rel l
  | .clause s => .clause (originSchema defs s)

/-- The clause of a goal, if it is one. -/
def goalClauses : Goal → List Schema
  | .rel _ => []
  | .clause s => [s]

/-- One round of filling the lists. A label a later translation adds can give
an earlier one more to say, so there are several. -/
def Env.fill (facts : List Fact) (held : List Stated) (shown : Bool) (goal : Stated) (E : Env σ) : Env σ :=
  let E := settle (goalTr · shown goal) 4096 E
  let E := settle typedFacts 4096 E
  let E := settleEach factTr facts E
  let ds := E.defs
  let E := settleEach (schemaTr · · ds) facts E
  let E := settleEach heldTr held E
  let ns := E.reached
  let E := settleEach verTr ns E
  let E := settleEach slotFrame ns E
  let E := settleEach nodeFacts ns E
  let E := settleEach truthTr ns E
  let E := settleEach tagTr ns E
  let E := settleEach guardedTr ns E
  let E := settleEach rowTr ns E
  let E := settleEach exTr ns E
  let E := settleEach presentTr E.st.facts E
  let E := settleEach copiedTr E.st.facts E
  let E := settleEach joinedFact E.st.joins E
  let ds := E.originDefs
  let ps := plainDefs E.defs
  let E := settleEach (leftTr · ds ps) E.keys E
  let E := settleEach (applicationTr · ds) E.keys E
  settleEach (fun E k => joinTr E [] [] 0 k) E.keys E

/-- Whether a read's path, a row's operands or a literal name only atoms below a
number. -/
def Key.below (i : Nat) : Key → Bool
  | .read _ p => (Der.pathAtoms p).all (· < i)
  | .term s | .made s => s.atomsBelow i
  | .holds l => l.atoms.all (· < i)
  | _ => true

/-- Whether each key names only atoms before it. -/
def keysOrdered (ks : List Key) : Bool := ks.zipIdx.all fun e => e.1.below e.2

/-- What ties the computed truth values to the relations they state, and the
lengths read through joined references to those references' element counts. -/
def Env.links (E : Env σ) : List (List Lit × Lit) :=
  E.reached.flatMap fun n => orNone (tagTr E n) ++ orNone (guardedTr E n)

/-! What a value's type and a join's record say with no condition are no facts
of the problem: DER-1 keeps the type ranges and the join bounds apart, and a
join's choice is not near through them. A problem has no place for one that
holds under a condition, so such a one stays a fact. -/

/-- A range as its two bounds. -/
def rangeLits (r : Der.Atom × Int × Int) : List Lit :=
  [.le (Affine.ofConst r.2.1 - Affine.var r.1), .le (Affine.var r.1 - Affine.ofConst r.2.2)]

/-- That a tag is one of the numbers 0 to `n`, as the type fact of a value with
those variants states it (`typeFacts`). -/
def anyVariant (a : Der.Atom) : Nat → Lit
  | 0 => Der.variantLit a 0 true
  | n + 1 => .bor (anyVariant a n) (Der.variantLit a (n + 1) true)

/-- The number of the last variant where a literal is an `anyVariant`. -/
def lastVariant : Lit → Nat
  | .bor a _ => lastVariant a + 1
  | _ => 0

/-- The constants of the bounds among some literals. -/
def boundConsts (ls : List Lit) : List Int :=
  ls.filterMap fun l => match l with
    | .le e => some e.const
    | _ => none

/-- The least value some literals give an atom. -/
def leastOf (ls : List Lit) (a : Der.Atom) : Option Int :=
  (boundConsts ls).find? fun k => decide (Lit.le (Affine.ofConst k - Affine.var a) ∈ ls)

/-- The greatest value some literals give an atom. -/
def greatestOf (ls : List Lit) (a : Der.Atom) : Option Int :=
  ((boundConsts ls).map (- ·)).find? fun k => decide (Lit.le (Affine.var a - Affine.ofConst k) ∈ ls)

/-- The last variant where some literals say that an atom is a variant's
number. -/
def variantsOf (ls : List Lit) (a : Der.Atom) : Option Nat :=
  (ls.map lastVariant).find? fun n => decide (anyVariant a n ∈ ls)

/-- The range a list of literals gives an atom: its two bounds, or the numbers
of its variants. -/
def rangeOf (ls : List Lit) (a : Der.Atom) : Option (Int × Int) :=
  match leastOf ls a, greatestOf ls a with
  | some lo, some hi => some (lo, hi)
  | _, _ => (variantsOf ls a).map fun n => (0, Int.ofNat n)

/-- What a type fact with no condition states. -/
def Env.typeSaid (E : Env σ) (f : Fact) : List Lit :=
  if f.source == .type then
    match factTr E f with
    | .ok ([], ls) => ls
    | _ => []
  else []

/-- The comparisons of a relation that name none of the variables `bound`. -/
def closedComparisons (bound : List Binder) : Rel → List Rel
  | .truth1 _ a => closedComparisons bound a
  | .truth2 _ a b => closedComparisons bound a ++ closedComparisons bound b
  | .cmp op a b => if (a.names ++ b.names).all fun x => !bound.any (·.var == x) then [.cmp op a b] else []
  | _ => []

/-- What the types of the parts a clause reads or compares state of them
(`rangeFacts`), where the part is of a value known to have its type and the
problem has the atoms this names, as it has those of its goal. In a range
clause, a read or a comparison that names a bound variable is left out. -/
def Env.partLits (E : Env σ) (s : Stated) : List Lit :=
  ((match s with
    | .rel r => [r]
    | .range c => (c.guards ++ c.concl).flatMap (closedComparisons c.binders)).flatMap
      (comparedLits E { needs := true })) ++
  (match s with
    | .rel r => r.reads
    | .range c => closedReads c).flatMap fun t =>
  match termTr E { needs := true } t with
  | .ok r => r.facts
  | .error _ => []

/-- What the types of what a problem reads state with no condition: the type
facts, what the types of the names known to hold values state, the ranges of
the parts that the obligation `asked` and the facts read, those of the parts that
a computed truth value compares, and the range of each
measure a goal brings (`measureFactsTr`). A measure's other facts are no type's
range. -/
def Env.typeLits (E : Env σ) (facts : List Fact) (asked : Stated) (more : List Lit) : List Lit :=
  facts.flatMap E.typeSaid ++ orNone (typedFacts E) ++ (asked :: facts.map (·.stated)).flatMap E.partLits ++
    ((E.reached.filter E.opens).flatMap fun n => comparedLits E { needs := true } (E.states n)) ++
    match σ.range (σ.int 64 false) with
    | some r => more.filter fun l => l.atoms.any fun a => decide (l ∈ rangeLits (a, r))
    | none => []

/-- The type ranges of a problem's atoms, and 0 to 1 for the truth of a
relation. The atoms of the range 0 to 1 are DER-1's truth values. -/
def Env.ranges (E : Env σ) (ls : List Lit) : List (Der.Atom × Int × Int) :=
  E.keys.zipIdx.filterMap fun e => match e.1 with
    | .holds _ => some (e.2, 0, 1)
    | .read _ _ => (rangeOf (ls.filter fun l => l.atoms.contains e.2) e.2).map fun r => (e.2, r)
    | _ => none

/-- Whether a literal is what one of the ranges states. -/
def inRanges (rs : List (Der.Atom × Int × Int)) (l : Lit) : Bool :=
  rs.any fun r => decide (l ∈ rangeLits r) ||
    (r.2.1 == 0 && r.2.2 == (lastVariant l : Int) && decide (l = anyVariant r.1 (lastVariant l)))

/-- The literal of the relation a fact states. -/
def Env.statedLit (E : Env σ) (f : Fact) : Option Lit :=
  match f.stated with
  | .rel r => (relTr E { cond := f.cond } r).toOption.map (·.lit)
  | .range _ => none

def isBound : Lit → Bool
  | .le _ => true
  | _ => false

/-- The bound a join recorded with no condition [STATE-4]. -/
def Env.joinBound (E : Env σ) (f : Fact) : List Lit :=
  if f.source == .join && f.route.isNone then
    match factTr E f with
    | .ok ([], ls) => ls.filter fun l => isBound l && decide (E.statedLit f = some l)
    | _ => []
  else []

/-- What a fact states but for the ranges and the join bounds of the problem. -/
def Env.saidTr (E : Env σ) (rs : List (Der.Atom × Int × Int)) (f : Fact) : Tr σ (List Lit × List Lit) :=
  match factTr E f with
  | .ok (c, ls) =>
    .ok (c, if f.source == .type && c.isEmpty then ls.filter (!inRanges rs ·)
      else ls.filter fun l => decide (l ∉ E.joinBound f))
  | .error m => .error m

/-- The facts of a problem with the ranges `rs`, each with its condition. -/
def Env.facts (E : Env σ) (rs : List (Der.Atom × Int × Int)) (facts : List Fact) (more : List Lit) :
    List (List Lit × Lit) :=
  let ns := E.reached
  Der.dedup (((facts.filterMap fun f => (E.saidTr rs f).toOption) ++
      (E.st.facts.filterMap fun f => (presentTr E f).toOption) ++
      (E.st.facts.filterMap fun f => (copiedTr E f).toOption) ++
      (E.st.joins.filterMap fun e => (joinedFact E e).toOption)).flatMap (fun f => f.2.map (f.1, ·)) ++
    (ns.flatMap fun n => orNone (exTr E n)) ++ E.links ++
    ((more ++ orNone (typedFacts E) ++ E.leftFacts ++ ns.flatMap fun n => orNone (nodeFacts E n) ++ orNone (rowTr E n)).filter (!inRanges rs ·)).map ([], ·))

/-- The values each fact and each range fact names, with its condition. What a
range fact says of the presence of its own parts names none. -/
def namedUnder (fs : List (List Lit × Lit)) (ss : List Schema) : List (List Lit × List Der.Atom) :=
  (fs.map fun f => (f.1, f.2.atoms)) ++ ss.map fun s =>
    (s.cond, ({ s with concls := s.concls.filter fun c => !(saysPresent c.1 && c.2.isEmpty) } : Schema).atoms.filter
      (· < localBase))

/-- The problem of a goal in a state, under filled lists. `asked` is the
obligation the goal is made from, and `held` are clauses that hold with their
reads defined. -/
def Env.problem (E : Env σ) (facts : List Fact) (held : List Stated) (asked : Stated) (goal : Goal) (more : List Lit) : Problem :=
  let ns := E.reached
  let rs := E.ranges (E.typeLits facts asked more)
  let fs := E.facts rs facts more
  let ds := E.defs
  let ss := ((facts.filterMap fun f => (schemaTr E f ds).toOption) ++
    held.filterMap fun s => (heldTr E s).toOption).map (originSchema ds)
  let named := namedUnder fs ss
  { facts := fs, bounds := Der.dedup (facts.flatMap E.joinBound), ranges := rs,
    schemas := ss ++ leftSchemas ds (ss ++ goalClauses (originGoal ds goal)),
    reads := E.keys.zipIdx.filterMap fun (k, i) => match k with
      | .read v p => some ⟨i, v, p⟩
      | _ => none,
    vers := ds,
    truths := ns.flatMap fun n => distinctTruths (orNone (truthTr E n)),
    joins := E.keys.zipIdx.filterMap fun (k, i) => ((joinTr E named fs i k).toOption).join,
    goal := originGoal ds goal, next := localBase + 4096,
    domains := E.doms.map fun d zs => some (d.holds zs),
    rows := E.vers.zipIdx.filterMap fun (k, i) => match k with
      | .app _ => some i
      | _ => none }

/-- A clause as a fact with no condition. -/
def premise (s : Stated) : Fact := { id := "", cond := [], stated := s, source := .call }

/-- The environment of a problem and whether its lists number each thing
once. -/
def Env.sound (E : Env σ) : Bool :=
  noRepeat E.labels && keysOrdered E.keys && decide (E.keys.length ≤ localBase)

def relationSizeOf : Stated → Nat
  | .rel r => r.size
  | .range c => (c.guards ++ c.concl).foldl (fun n r => max n r.size) 0

def envOf (st : State σ) (typed made : List String) (facts : List Fact) (held : List Stated) (shown : Bool)
    (goal : Stated) : Env σ :=
  let ps := (facts.drop st.facts.length).map (·.stated) ++ held
  let relationSize := (goal :: facts.map (·.stated) ++ held).foldl (fun n s => max n (relationSizeOf s)) 0
  let E : Env σ := { st, typed, made, relationSize, premiseMeasures := neededMeasures (ps.flatMap premiseReads) }
  ((E.fill facts held shown goal).fill facts held shown goal).fill facts held shown goal

def _root_.Kernel.Stated.isRel : Stated → Bool
  | .rel _ => true
  | .range _ => false

/-- The problem of a clause over the values of a state, under premises and
clauses that hold with their reads defined. A relation that holds has its reads
defined, so one of those is a premise. -/
def problemOf (st : State σ) (typed : List String) (ps : List Stated) (shown : Bool) (goal : Stated)
    (held : List Stated := []) (made : List String := []) : Option Problem :=
  let facts := st.facts ++ (ps ++ held.filter Stated.isRel).map premise
  let E := envOf st typed made facts held shown goal
  match goalTr E shown goal with
  | .ok (g, more) => if E.sound then some (E.problem facts held goal g more) else none
  | .error _ => none

/-- Whether a problem is formed and the one derivation proves it. -/
def proves (p : Problem) : Bool := decide p.WellFormed && Der.provedBy p

/-- That the range of a clause's bound variable `k` has integers for its ends
wherever the variables before it lie in theirs: each end compared with
itself. -/
def rangeOwed (c : RangeClause) (k : Nat) : Stated :=
  .range { name := "", binders := c.binders.take k, guards := [],
           concl := match c.binders[k]? with
             | some b => [.cmp .le b.lo b.lo, .cmp .le b.hi b.hi]
             | none => [] }

/-- Whether the one derivation derives, in a state, a clause over its values,
from premises over them, where `typed` are names known to hold values of
their types, `made` names known to hold some, and `held` clauses that hold with
their reads defined. A clause one of whose ranges need not have a value owes
that each has one under the ranges before it [REL-4], and is then derived with
that known. -/
def derivesValues (st : State σ) (typed : List String) (ps : List Stated) (goal : Stated)
    (held : List Stated := []) (made : List String := []) : Bool :=
  match problemOf st typed ps false goal held made with
  | some p => proves p
  | none =>
    match goal with
    | .range c =>
      ((List.range c.binders.length).all fun k => (problemOf st typed ps true (rangeOwed c k) held made).any proves) &&
        (problemOf st typed ps true (.range c) held made).any proves
    | .rel _ => false

end Kernel.ObligationProblem
