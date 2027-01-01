module

public import Whitefoot.State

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

@[expose] public section


namespace Kernel

-- spec STATE-2 9a18167327358c30
/-- STATE-2's type row: wherever a value is read, it lies in its type's
range: an integer from the type's least to its greatest value, and a value
whose type has one or more variants holds one of them; a type with none gives
no fact. -/
def typeFacts (σ : StateSetting) (x : String) (ty : σ.Ty) : List Stated :=
  match σ.range ty, σ.variants ty with
  | some (lo, hi), _ =>
    [.rel (.cmp .le (.lit 128 true lo) (.name x)), .rel (.cmp .le (.name x) (.lit 128 true hi))]
  | none, some (v :: vs) =>
    [.rel (vs.foldl (fun r w => .truth2 .bor r (.isV (.name x) false w)) (.isV (.name x) false v))]
  | _, _ => []

namespace State

variable {σ : StateSetting}

-- spec STATE-2 9a18167327358c30
/-- Publish the type facts at this read, which may name an older value. -/
def addTypeFacts (st : State σ) (site value : String) (ty : σ.Ty) : State σ :=
  (typeFacts σ value ty).zipIdx.foldl (fun st (s, i) => st.addFact s!"{site}:type{i}" [] s .type) st

/-- A value enters the state where it is read, with its type's facts. -/
def addValue (st : State σ) (name : String) (v : SVal) (ty : σ.Ty) : State σ :=
  if st.has name then st
  else (st.addNode name (.val v) ty).addTypeFacts name name ty

/-- The older value that holds the read of the version `ver` along `path` by
its own name: the value written to the whole version, or a read of the same
version along the same path. -/
def olderAt (st : State σ) (ver : String) (path : SPath) (ty : σ.Ty) : Option String :=
  (match path, st.node? ver with
    | [], some ⟨_, .ver (.value x), _⟩ => if (st.tyOf x).any (σ.sameTy ty) then some x else none
    | _, _ => none) <|> (st.nodes.find? fun m =>
      match m.kind with
      | .val (.read u q) => u == ver && q == path && σ.sameTy ty m.ty
      | _ => false).map (·.name)

/-- Whether a join finds the read of a path at a type by the version and the
path it names [STATE-4]: a part of the version along fields alone
(`partsOfVer`), or a value that has a measure (`measuresOfVer`). -/
def joinReads (σ : StateSetting) (ty : σ.Ty) (path : SPath) : Bool :=
  path.all (fun | .field _ => true | _ => false) || !(σ.partMeasures ty).isEmpty

-- spec STATE-3 615ddf22e2e33a95
/-- `olderAt`, through the writes whose case the steps alone settle
[STATE-3]: along a path a write leaves, the older version's; at or below the
place it wrote, the written value, or the read the written value is, along
the rest of the path. A write of a call's row, one through an element of a
run and the parts of a value written to a whole root are not followed, nor
is any write for a read that a join looks for by its version and path
(`joinReads`), whose bounds would be lost under the older name. So a state
may keep two names for a value that `State.oneValue` says is one. -/
def olderRead (st : State σ) (ty : σ.Ty) : Nat → String → SPath → Option String
  | 0, ver, path => st.olderAt ver path ty
  | n + 1, ver, path =>
    st.olderAt ver path ty <|>
      if joinReads σ ty path then none
      else match st.unwritten ver path with
        | some old => st.olderRead ty n old path
        | none =>
          match st.writtenAt ver path with
          | none => none
          | some (x, rest) =>
            match st.node? x with
            | some ⟨_, .val sv, t⟩ =>
              if rest.isEmpty then (if σ.sameTy ty t then some x else none)
              else match sv with
                | .read u q => st.olderRead ty n u (q ++ rest)
                | _ => none
            | _ => none

-- spec STATE-3 18d539ec46601c5f
-- spec STATE-3 615ddf22e2e33a95
/-- The read of a version along a path, named `name`. The read of a whole
version that holds a written value is that value, the read of one version
along one path is one value, and so is the read of a written version and the
value its case gives where the steps of the two paths settle the case, so
`name` then names the older value again. Each read publishes its type's facts
[STATE-2]. -/
def readVer (st : State σ) (name ver : String) (path : SPath) : State σ :=
  let path := path.canonical st.canon
  match (st.tyOf ver).bind (fun t => pathTy σ t path) with
  | none => st
  | some ty =>
    match st.olderRead ty st.nodes.length ver path with
    | some x => (st.alias name x).addTypeFacts name x ty
    | none => st.addValue name (.read ver path) ty

-- spec STATE-3 615ddf22e2e33a95
/-- A value that its operands determine, named `name`: where an older node has
the same definition and type the two are one value, so `name` then names the
older one again, with its type's facts. -/
def addSame (st : State σ) (name : String) (sv : SVal) (ty : σ.Ty) : State σ :=
  match st.nodes.find? fun m => decide (m.kind = .val sv) && σ.sameTy ty m.ty with
  | some m => (st.alias name m.name).addTypeFacts name m.name ty
  | none => st.addValue name sv ty

-- spec STATE-3 18d539ec46601c5f
/-- The value of a place, named `name`: the read of its root's version along
its path. -/
def readInto (st : State σ) (name root : String) (path : SPath) : State σ :=
  match st.rootVer root with
  | some ver =>
    match st.projectionOf root with
    | none => st.readVer name ver path
    | some ref =>
      match (st.tyOf ver).bind (fun ty => pathTy σ ty path) with
      | some ty => st.addValue name (.slot ver (st.rangeSource root ref) (path.canonical st.canon)) ty
      | none => st
  | none => st

-- spec STATE-2 b9a36ec5455ea8a4
-- spec STATE-3 615ddf22e2e33a95
/-- An application of an operation table row, its result named `name`, at
the step that applies it: the row's result facts at its operands. The
result of one row at operands that are one, which for the exact
multiplication row may stand in either order, is one value
(`StateSetting.sameOperands`), so where an older result of that row and those
operands has the same type, `name` names it. The row, its written type
arguments and its operands' types fix the type of its result [OP-17], so a
reading that gives two is of no program. -/
def applyRow (st : State σ) (name r : String) (args : List String) (ty : σ.Ty) : State σ :=
  let args := args.map st.canon
  let same := st.nodes.find? fun m =>
    match m.kind with
    | .val (.row s ys) => s == r && σ.sameOperands (· == ·) r ys args && σ.sameTy ty m.ty
    | _ => false
  match same with
  | some m => st.alias name m.name
  | none =>
    let st := st.addValue name (.row r args) ty
    (σ.rowFacts r (args.map st.termOf) (.name name)).zipIdx.foldl
      (fun st (f, i) => st.addFact s!"{name}:row{i}" [] (.rel f) .row) st

-- spec STATE-2 d7ebf074b0e86428
/-- A read of a measure of a value, named `name`: what the measure's
Measures cell states of it in every state. -/
def measureRead (st : State σ) (name x m : String) (linked := true) (scalarBase : String := st.canon x) : State σ :=
  let x := st.canon x
  match st.tyOf x with
  | some ty =>
    let st := st.addValue name (.measure scalarBase m) (σ.int 64 false)
    (σ.readFacts linked ty m (.name x) (.name name)).zipIdx.foldl
      (fun st (f, i) => st.addFact s!"{name}:measure{i}" [] (.rel f) .measure) st
  | none => st

-- spec STATE-2 d7ebf074b0e86428
-- spec STATE-3 615ddf22e2e33a95
/-- A program's read of a measure of the value `x`, named `name`: one value
with an older read of that measure, with what the measure's Measures cell
states of it. -/
def measureOf (st : State σ) (name x m : String) : State σ :=
  let x := st.canon x
  match st.tyOf x with
  | some ty =>
    let st := st.addSame name (.measure x m) (σ.int 64 false)
    (σ.fullMeasureFacts ty m (.name x) (.name (st.canon name))).zipIdx.foldl
      (fun st (f, i) => st.addFact s!"{name}:measure{i}" [] (.rel f) .measure) st
  | none => st

/-- The version at a constant's root is fixed by its declaration. -/
def constVersion (c : String) : String := "K " ++ c

-- spec STATE-3 07da4b4908c7ca6a
/-- A constant's root holds at every point the one version its declaration
gives, a version with no cases whose content is the constant's value. -/
def constRoot (st : State σ) (c : String) : State σ :=
  let r := constRootName c
  match st.rootVer r, σ.constant c with
  | none, some (ty, _) => (st.addNode (constVersion c) (.ver .base) ty).setRoot r (constVersion c)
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

/-- Reserve each synthetic name against all earlier allocations, including
aliases for reads the state had already made. -/
def unused (st : State σ) (base : String) (extra : List String := []) : String :=
  freshName (extra ++ st.nodes.map (·.name) ++ st.aliases.map (·.1) ++
    st.roots.map (·.1) ++ st.facts.map (·.id)) base

/-- The length of the reference value `ref` to a run of elements, a property
of its capture alone [REF-4]: the older node of it, or a new one. Each read of
the length then names one value. -/
def lengthNode (st : State σ) (ref : String) : State σ × String :=
  let sv := SVal.extent (st.canon ref)
  match st.nodes.find? fun m => decide (m.kind = .val sv) && σ.sameTy (σ.int 64 false) m.ty with
  | some m => (st, m.name)
  | none =>
    let z := st.unused ("length " ++ ref)
    (st.addNode z (.val sv) (σ.int 64 false), z)

/-- The selector and its operands belong to the reference's formation.
The length is that of the capture, which later selections read even if a
descriptor changes. -/
def formRange (st : State σ) (name length root : String) (path : SPath)
    (ty : σ.Ty) (selector : Capture) (extent : Term) : State σ :=
  match st.rootVer root with
  | none => st
  | some ver =>
    let path := path.canonical st.canon
    let target : RefTarget :=
      { cond := [], root, ver, path, capture := selector.canonical st.canon, projection := st.projectionOf root }
    let st := st.addValue name (.ref [target]) ty
    let st := st.addValue length (.extent name) (σ.int 64 false)
    st.addFact s!"{name}:formation" [] (.rel (.cmp .eq (.name length) extent)) .formation

/-- The run of the elements from `lo` up to `hi` of the run, or of the one
place, one target `t` of the reference value `ref` refers to, in the version its
root holds now. -/
def sliceTarget (st : State σ) (ref : String) (mode : RangeMode) (lo hi : String) (t : RefTarget) :
    Option RefTarget :=
  (st.rootVer t.root).map fun ver =>
    { t with ver, capture := .interval mode lo hi (some ref), projection := st.projectionOf t.root }

/-- A reference to the elements from `lo` up to `hi` of the run or the place
the reference value `ref` refers to, each of whose paths it keeps, with its
length [REF-1, REF-4]. -/
def slice (st : State σ) (name length ref : String) (mode : RangeMode) (lo hi : String) (ty : σ.Ty)
    (extent : Term) : State σ :=
  let ts := (st.targetsOf st.nodes.length ref).filterMap
    (st.sliceTarget (st.canon ref) mode (st.canon lo) (st.canon hi))
  let st := st.addValue name (.ref ts) ty
  let st := st.addValue length (.extent name) (σ.int 64 false)
  st.addFact s!"{name}:formation" [] (.rel (.cmp .eq (.name length) extent)) .formation

/-- The entries of the map one target `t` of the reference value `map` refers to
that the set `set` refers to selects, in the version its root holds now. -/
def entriesTarget (st : State σ) (map set : String) (t : RefTarget) : Option RefTarget :=
  (st.rootVer t.root).map fun ver => { t with ver, capture := .entries map set, projection := none }

/-- A reference to the entries that the keys of the set `set` refers to select in
the map `map` refers to, with their number [PRE-1, REF-1]. The number is a value
already read, so a later write of the set leaves the fact as it is. -/
def selectEntries (st : State σ) (name length map set : String) (ty : σ.Ty) (extent : Term) : State σ :=
  let ts := (st.targetsOf st.nodes.length map).filterMap (st.entriesTarget (st.canon map) (st.canon set))
  let st := st.addValue name (.ref ts) ty
  let st := st.addValue length (.extent name) (σ.int 64 false)
  st.addFact s!"{name}:formation" [] (.rel (.cmp .eq (.name length) extent)) .formation

/-- The place `path` below one target `t` of the reference value `ref`, in the
version its root holds now. -/
def partTarget (st : State σ) (ref : String) (path : SPath) (t : RefTarget) : Option RefTarget :=
  (st.rootVer t.root).map fun ver =>
    match t.capture with
    | .plain => { t with ver, path := t.path ++ path }
    | .element parent below => { t with ver, capture := .element parent (below ++ path) }
    | _ =>
      let entriesLength := (t.entriesLength && path.isEmpty) || t.capture.isRun &&
        ((st.tyOf ref).bind σ.referent).any (fun ty => σ.entriesLength ty path)
      { t with ver, capture := .element ref path, projection := st.projectionOf t.root, entriesLength }

-- spec STATE-3 711c05229c6e3288
/-- A reference to the place `path` below what the reference value `ref`
refers to, each of whose paths it extends [REF-1]. Below a reference to a run
the path starts with the offset of an element, which it takes among those that
reference captured [REF-4]. The referent of a payload
binder that a selection binds through a reference is one: the read of the
scrutinee's version along the scrutinee's path followed by the arm's payload
step [STATE-3]. -/
def refPart (st : State σ) (name ref : String) (path : SPath) (ty : σ.Ty) : State σ :=
  let ts := (st.targetsOf st.nodes.length ref).filterMap (st.partTarget (st.canon ref) (path.canonical st.canon))
  st.addValue name (.ref ts) ty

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

-- spec STATE-2 7dca3751925befcc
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

/-- Whether two lists are the same, element by element. -/
def listSame {α : Type} (eq : α → α → Bool) : List α → List α → Bool
  | [], [] => true
  | a :: as, b :: bs => eq a b && listSame eq as bs
  | _, _ => false

end State

def ReadUse.same (a b : ReadUse) : Bool :=
  a.root == b.root && a.selection == b.selection && a.term.beq b.term &&
    State.listSame (fun (x y : Binder) => x.var == y.var && x.lo.beq y.lo && x.hi.beq y.hi) a.scope b.scope

/-- A fresh input belongs to the source frame and to one store of
that frame. In particular a forwarded entry read uses the callee's
entry frame, even if the caller's version number has not changed. -/
structure ReadInput where
  name : String
  root : String
  atEntry : Bool

def ReadInput.content (σ : StateSetting) (f : RelFrame σ.toRelSetting)
    (i : ReadInput) : Option Held := do
  let e ← f.lookup i.root
  guard (σ.refValid f.history e.root)
  let _ ← σ.referent e.ty
  let w ← captureContents (if i.atEntry then f.entry else f.now) e.held
  return .owned w

/-- What a relation's reads at a point stand for in the state: a name read
whole, a reference's referent, and a reference's referent at the function's
entry, each a value the state names. -/
structure ReadMap where
  name : String → Option String := fun _ => none
  deref : String → Option String := fun _ => none
  entryDeref : String → Option String := fun _ => none
  shadowed : String → Bool := fun _ => false
  length : String → Option String := fun _ => none
  requests : Option (List ReadUse) := none
  inputs : List ReadInput := []

/-- One private input for a family of indexed reads under its binders.
The batch may be installed before the new nodes are evaluated. -/
def ReadMap.batch (σ : StateSetting) (f : RelFrame σ.toRelSetting) (m : ReadMap) :
    List (String × Option Held) :=
  m.inputs.map fun i => (i.name, i.content σ f)

def ReadMap.requested (m : ReadMap) (x : String) (atEntry : Bool) : Option (List ReadUse) :=
  m.requests.map fun us => us.filter fun u => u.root == x && u.selection == some atEntry

mutual
/-- A term over the names a point reads as a term over the state's values:
each name a bound variable does not take reads the value it stands for, and
a referent selection of a reference name, at entry or at the point, reads
the referent's value. The term is in the form formation gives it, with the
entry former at the root of each read. -/
def Term.toValues (m : ReadMap) (bound : List String) : Term → Term
  | .lit b s z => .lit b s z
  | .flt b p => .flt b p
  | .name x => if bound.contains x then .name x else ((m.name x).map Term.name).getD (.name x)
  | .deref (.name x) => ((m.deref x).map Term.name).getD (.deref (.name x))
  | .deref (.entry (.name x)) => ((m.entryDeref x).map Term.name).getD (.deref (.entry (.name x)))
  | .deref t => .deref (Term.toValues m bound t)
  | .entry t => .entry (Term.toValues m bound t)
  | .field t f => .field (Term.toValues m bound t) f
  | .payload t v f => .payload (Term.toValues m bound t) v f
  | .index t i => .index (Term.toValues m bound t) (Term.toValues m bound i)
  | .measure (.deref (.name x)) "len" =>
    ((m.length x).map Term.name).getD
      (.measure (((m.deref x).map Term.name).getD (.deref (.name x))) "len")
  | .measure (.deref (.entry (.name x))) "len" =>
    ((m.length x).map Term.name).getD
      (.measure (((m.entryDeref x).map Term.name).getD (.deref (.entry (.name x)))) "len")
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
    .paired (Term.toValues m bound (t.normAt false)) (Term.toValues m bound (t.normAt true))
  | .paired a b => .paired (Term.toValues m bound a.norm) (Term.toValues m bound b.norm)
  | .bare t => .bare (Term.toValues m bound t.norm)

mutual
/-- Follow a normalized spine once. An index is itself a new expression. -/
def Term.usesIn (bs : List Binder) (whole : Term) : Term → List ReadUse
  | .lit .. => []
  | .flt .. => []
  | .name x =>
    if bs.any (·.var == x) then [] else [⟨bs, x, whole, none⟩]
  | .deref (.name x) => [⟨bs, x, whole, some false⟩]
  | .deref (.entry (.name x)) => [⟨bs, x, whole, some true⟩]
  | .entry t | .field t _ | .payload t _ _ | .measure t _ | .deref t => Term.usesIn bs whole t
  | .index t i => Term.usesIn bs whole t ++ Term.usesIn bs i i
  | .row _ _ args => Terms.usesIn bs args
  | .add a b | .sub a b | .mul a b => Term.usesIn bs a a ++ Term.usesIn bs b b

def Terms.usesIn (bs : List Binder) : Terms → List ReadUse
  | .nil => []
  | .cons t ts => Term.usesIn bs t t ++ Terms.usesIn bs ts
end

def Term.readUses (bs : List Binder) (t : Term) : List ReadUse :=
  Term.usesIn bs t.norm t.norm

def Rel.readUses (bs : List Binder) : Rel → List ReadUse
  | .truth1 _ a => a.readUses bs
  | .truth2 _ a b => a.readUses bs ++ b.readUses bs
  | .cmp _ a b | .defined _ a b | .paired a b => a.readUses bs ++ b.readUses bs
  | .isV t _ _ | .bare t => t.readUses bs
  | .unchanged t => t.readUses bs ++ (Term.entry t).readUses bs

def binderUses (bs : List Binder) : List Binder → List ReadUse
  | [] => []
  | b :: rest => b.lo.readUses bs ++ b.hi.readUses bs ++ binderUses (bs ++ [b]) rest

def Stated.readUses : Stated → List ReadUse
  | .rel r => r.readUses []
  | .range c =>
    binderUses [] c.binders ++ (c.guards ++ c.concl).flatMap (Rel.readUses c.binders)

/-- The names a clause's reads begin at, a variable its binders bound left out. -/
def Stated.readNames (s : Stated) : List String :=
  (s.readUses.filter fun u => u.scope.all (·.var != u.root)).map (·.root)

/-- Only the first index can consume the range itself. All later
steps, including a measure, are operations on the selected element. -/
def Term.belowSlot : Term → Bool
  | .index (.deref _) _ => true
  | .index t _ | .field t _ | .payload t _ _ | .measure t _ => t.belowSlot
  | _ => false

def ReadUse.mapped (m : ReadMap) (u : ReadUse) : Option String := do
  match u.selection with
  | none => m.name u.root
  | some atEntry =>
    guard (m.requests.all fun us => us.any (ReadUse.same u))
    let y ← if atEntry then m.entryDeref u.root else m.deref u.root
    match m.length u.root, u.term with
    | none, _ => some y
    | some n, .measure (.deref _) "len" => some n
    | some _, t => if t.belowSlot then some y else none

/-- Read each endpoint before binding the variable it introduces. -/
def bindersToValues (m : ReadMap) (bound : List String) : List Binder → List Binder
  | [] => []
  | b :: bs =>
    { b with lo := Term.toValues m bound b.lo.norm, hi := Term.toValues m bound b.hi.norm } ::
      bindersToValues m (b.var :: bound) bs

/-- Capture-avoiding replacement. A producer checks availability at the
original occurrences with checkedValues before using the result. -/
def Stated.toValues (m : ReadMap) (s : Stated) (avoid : List String := []) : Stated :=
  match s with
  | .rel r => .rel (r.toValues m [])
  | .range c =>
    let c := c.renameApart (avoid ++ s.readUses.filterMap (ReadUse.mapped m))
    let bound := c.binders.map (·.var)
    .range { c with
      binders := bindersToValues m [] c.binders,
      guards := c.guards.map (·.toValues m bound),
      concl := c.concl.map (·.toValues m bound) }

mutual
/-- A retained value expression never follows a reference into a live store. -/
def Term.stable : Term → Bool
  | .lit .. | .flt .. | .name _ => true
  | .deref _ => false
  | .entry t | .field t _ | .payload t _ _ | .measure t _ => t.stable
  | .index a b | .add a b | .sub a b | .mul a b => a.stable && b.stable
  | .row _ _ ts => ts.stable

def Terms.stable : Terms → Bool
  | .nil => true
  | .cons t ts => t.stable && ts.stable
end

def Rel.stable : Rel → Bool
  | .truth1 _ a => a.stable
  | .truth2 _ a b => a.stable && b.stable
  | .cmp _ a b | .defined _ a b | .paired a b => a.stable && b.stable
  | .isV t _ _ | .bare t => t.stable
  | .unchanged _ => false

def Stated.stable : Stated → Bool
  | .rel r => r.stable
  | .range c =>
    c.binders.all (fun b => b.lo.stable && b.hi.stable) &&
      c.guards.all Rel.stable && c.concl.all Rel.stable

/-- Whether each binder's range reads, of a range clause's bound variables
`vars`, only those bound by the binders before it (`bound`), which hold
values when it is read. -/
def scopedFrom (vars : List String) : List String → List Binder → Bool
  | _, [] => true
  | bound, b :: bs =>
    (b.lo.names ++ b.hi.names).all (fun y => !vars.contains y || bound.contains y) &&
      scopedFrom vars (b.var :: bound) bs

/-- Whether a clause reads each of its bound variables only where a binder
before the read binds it: a range clause's binder reads no bound variable of
its own binder or of a later one. -/
def Stated.scoped : Stated → Bool
  | .rel _ => true
  | .range c => scopedFrom (c.binders.map (·.var)) [] c.binders

/-- A missing selection is never supplied by a same-spelled constant
or value. An ordinary free constant may stay in the clause. -/
def Stated.checkedValues (σ : StateSetting) (m : ReadMap) (s : Stated)
    (avoid : List String := []) : Option Stated := do
  guard s.scoped
  guard (s.readUses.all fun u => (u.mapped m).isSome ||
    (u.selection.isNone && !m.shadowed u.root && (σ.constant u.root).isSome))
  let body := s.toValues m avoid
  guard (body.stable && body.scoped)
  return body

namespace State

variable {σ : StateSetting}

-- spec STATE-1 59f4085a10290ab4
/-- Whether each name a clause reads is a value of the state, or a named
const that names no node: the names a fact may read, besides a range
clause's own bound variables. -/
def readsValues (st : State σ) (s : Stated) : Bool :=
  s.names.all fun x => st.isVal x || ((σ.constant x).isSome && !st.has x)

def routeReads (st : State σ) : Option (String × String) → Bool
  | none => true
  | some (x, v) => st.isVal x && st.readsValues (routeTest x v)

/-- The state with a clause over its values as a fact, where each name the
clause reads is one a fact may read and each range reads only the variables
of the binders before it: a clause one of whose reads has no value in the
state, such as the referent of a reference of several paths, adds no fact.
REL-1 puts a bound variable in scope only in the ranges after its own, so
no written clause reads one before (`Stated.scoped`). -/
def addRead (st : State σ) (id : String) (c : Cond) (s : Stated) (src : FactSource)
    (route : Option (String × String) := none) : State σ :=
  if st.readsValues s && s.scoped && s.stable && route.all (fun p => st.isVal p.1) then
    st.addFact id c s src route
  else st

def addMapped (st : State σ) (id : String) (s : Stated) (m : ReadMap) (src : FactSource)
    (route : Option (String × String) := none) : State σ :=
  match s.checkedValues σ m (route.toList.map Prod.fst) with
  | some body => st.addRead id [] body src route
  | none => st

/-- A reference value's one path, where it has one. -/
def singleTarget (st : State σ) (x : String) : Option RefTarget :=
  match st.targetsOf st.nodes.length x with
  | [t] => some t
  | _ => none

/-- Whether a target of the reference a name holds lies in a formal's
referent, whose version agrees with the store at its observations alone
[STATE-6]. -/
def selectsFormal (st : State σ) (x : String) : Bool :=
  match (st.names.lookup x).bind st.rootVer with
  | some ver => (st.targetsOf st.nodes.length ver).any fun t => (st.formal? t.root).isSome
  | none => false

/-- Compare an index with a fixed argument or literal at its original
value. A later binding with the same spelling does not match, and neither
does a constant's name, at which an observation reads the constant. -/
def positionMatches (st : State σ) (actual : String) (expected : Term) : Bool :=
  match st.node? (st.canon actual), expected with
  | some ⟨_, .val (.lit (.int _ _ i)), _⟩, .lit _ _ j => i == j
  | some ⟨_, .val (.read v []), _⟩, .name x => v == entryVerName x && (σ.constant x).isNone
  | _, _ => false

/-- The written steps needed to reach a selection. Keep the final
operation, so that a measure never grants the whole aggregate. A position
matches only where it is `kept`: a widened one is observed at the offsets
below the length alone. -/
def pathNames (st : State σ) (kept : Term → Bool) (path : SPath) (t : Term) : Bool :=
  let rec matchesSteps : Term → List SStep → Bool
    | .deref (.name _), [] => true
    | .field b f, .field g :: tail => f == g && matchesSteps b tail
    | .payload b v f, .payload u g :: tail => v == u && f == g && matchesSteps b tail
    | .index b i, .index x :: tail => kept i && st.positionMatches x i && matchesSteps b tail
    | _, _ => false
  matchesSteps t path.reverse

def rowCovers (st : State σ) : SPath → SPath → Bool
  | [], _ => true
  | .index x :: rest, .index y :: more =>
    st.positionMatches y (.name x) && st.rowCovers rest more
  | s :: rest, t :: more => s == t && st.rowCovers rest more
  | _, [] => false

/-- Only the source occurrence or a covering row entry gives a version
read. The larger EFF-5 footprint is deliberately absent here. -/
def versionRead (st : State σ) (root : String) (path : SPath) : Bool :=
  match st.formal? root with
  | none => true
  | some d =>
    (d.rows.any fun row => row.selection == .whole && st.rowCovers (row.path ++ row.suffix) path) ||
      let names := fun (req : Bool) (u : ReadUse) =>
        u.selection == some false && st.pathNames (u.keepPosition σ d req) path u.term
      d.requirements.any (names true) || d.postconditions.any (names false)

/-- Whether the measure `m` of a place is a version read: a row entry that
names the measure at that place, or a contract's read of it, protects the word
that stores it, and nothing else of the place [EFF-1]. -/
def measureKnown (st : State σ) (root : String) (path : SPath) (m : String) : Bool :=
  match st.formal? root with
  | none => true
  | some d =>
    (d.rows.any fun row => row.selection == .measure m && row.suffix.isEmpty && row.path.length == path.length &&
        st.rowCovers row.path path) ||
      let names := fun (req : Bool) (u : ReadUse) =>
        u.selection == some false && (match u.term with
          | .measure t k => k == m && st.pathNames (u.keepPosition σ d req) path t
          | _ => false)
      d.requirements.any (names true) || d.postconditions.any (names false)

/-- What a position frozen by EFF-5 asks of a read in its subscript. The
position depends on the versions read there, including the target of each
dereference. The entry version of a target agrees with the store at what its own
formal observes alone, so that formal must observe the read, at the type the
reference reads, and freeze its positions over the same parameters. -/
def depKept (st : State σ) (d : FormalReads) (dep : ReadUse) : Bool :=
  if !d.params.contains dep.root then (st.names.lookup dep.root).isNone && (σ.constant dep.root).isSome
  else (st.names.lookup dep.root).bind st.rootVer == some (entryVerName dep.root) &&
    (dep.selection != some false || st.known.any fun (r, desc) =>
      desc.parameter == dep.root && st.rootVer r == some (entryVerName r) && desc.params == d.params &&
        ((st.tyOf (entryVerName dep.root)).bind σ.referent).any (fun ty =>
          (st.tyOf (entryVerName r)).any (σ.sameTy ty)) &&
        (desc.requirements.any dep.same || desc.postconditions.any dep.same))

/-- Whether the place the read `u` takes by its term is one the read `a` of a
formal's clause observes by its own. A widened position of `a` is observed at
every offset below the length, so any subscript of `u` is one of them. A frozen
one is observed at its value at the entry, which the same subscript has at the
point where the reads in it are `kept`. -/
def observes (σ : StateSetting) (d : FormalReads) (req : Bool) (kept : ReadUse → Bool)
    (a u : ReadUse) : Term → Term → Bool
  | .deref t, .deref t' => t.beq t'
  | .field t f, .field t' g => f == g && observes σ d req kept a u t t'
  | .payload t v f, .payload t' w g => (v == w && f == g) && observes σ d req kept a u t t'
  | .measure t m, .measure t' k => m == k && observes σ d req kept a u t t'
  | .index t i, .index t' j => observes σ d req kept a u t t' &&
      (!a.keepPosition σ d req i || (i.beq j && u.keepPosition σ d req j && (j.readUses u.scope).all kept))
  | _, _ => false

/-- A read as a clause makes it, and, where its term names none of its
binders, the same read outside them. -/
def _root_.Kernel.ReadUse.forms (u : ReadUse) : List ReadUse :=
  if u.term.names.any fun x => u.scope.any (·.var == x) then [u] else [u, { u with scope := [] }]

/-- A contract occurrence can reuse its own activation's descriptor
only while its frozen arguments still denote their entry values.
When passing a subrange or forwarding a reference under a different
name, only a covering row or the complete path can justify reuse. A read below a
binder its term does not name is the read the descriptor has outside it, and one
of an element is among those a clause reads under a binder. -/
def knownSelection (st : State σ) (m : ReadMap) (x ref : String) (t : RefTarget)
    (atEntry activation : Bool) (ver : String) : Bool :=
  match st.formal? t.root with
  | none => true
  | some d =>
    if atEntry && activation && ver == entryVerName t.root then true
    else if st.versionRead t.root t.path then true
    else (t.capture == .plain || t.capture.isRun) && activation && d.parameter == x && d.capture == st.canon ref && t.path.isEmpty &&
      (m.requested x atEntry).any fun us => us.all fun u =>
        let matchesUse := fun (req : Bool) (a : ReadUse) =>
          a.root == u.root && a.selection == u.selection &&
            u.forms.any fun w => observes σ d req (st.depKept d) a w a.term w.term
        d.requirements.any (matchesUse true) || d.postconditions.any (matchesUse false)

/-- An alias can occupy the canonical spelling without being a node.
Use a separate reserved prefix for the fresh name in that case.
In particular a header allocates endpoint aliases before its binder. -/
def alternateReadName (key : String) := "read " ++ key

def readKey (st : State σ) (ver : String) (p : SPath) : String :=
  let key := versionReadName ver (p.canonical st.canon)
  if (st.aliases.lookup key).isSome then st.unused (alternateReadName key) else key

/-- The type of the one place a target names, `base` being a version of its
root: that at the end of its path, or below an element of the run its parent
refers to. -/
def placeTy (st : State σ) (base : String) (t : RefTarget) : Option σ.Ty :=
  match t.capture with
  | .element parent below => ((st.tyOf parent).bind σ.referent).bind fun ty =>
    if σ.entriesLength ty below then some (σ.int 64 false) else pathTy σ ty below
  | _ => (st.tyOf base).bind fun ty => pathTy σ ty t.path

/-- Materialize one requested store version. An independent observation
has a fresh name even when another observation used this same root
version. Private vectors and proper selections give no whole-value
type fact. Their clients see only the requested occurrences. -/
def mapLeg (st : State σ) (m : ReadMap) (x ref : String) (t : RefTarget)
    (target : σ.Ty) (atEntry activation : Bool) (ver name : String) :
    State σ × ReadMap × Option String :=
  let us := m.requested x atEntry
  let isRange := t.capture.isRun
  let ty := if isRange then σ.projectionTy target else target
  if us.any List.isEmpty || !st.isVer ver then (st, m, none)
  else if isRange && us.any (fun reads => reads.all fun u => match u.term with
    | .measure (.deref _) "len" => true
    | _ => false) then (st, m, some ref)
  -- A call's clause reads the actual scalar as an independent input.
  -- A map number has no slot in the version of a projected formal.
  else if t.entriesLength || !st.knownSelection m x ref t atEntry activation ver ||
      (!isRange && !t.capture.isSaved && !(st.placeTy ver t).any (σ.sameTy target)) then
    let fresh := st.unused ("observation " ++ name)
    let i : ReadInput := ⟨fresh, x, atEntry⟩
    (st.addNode fresh (.val .own) ty, { m with inputs := i :: m.inputs }, some fresh)
  else if isRange then
    let fresh := st.unused ("projection " ++ name)
    let val := SVal.projection ver (st.rangeSource t.root ref)
    (st.addNode fresh (.val val) ty, m, some fresh)
  else if t.capture != .plain then
    let fresh := st.unused ("slot " ++ name)
    let val := SVal.slot ver (st.rangeSource t.root (t.capture.source ref)) t.capture.below
    (st.addNode fresh (.val val) ty, m, some fresh)
  else if let some base := st.projectionOf t.root then
    let fresh := st.unused ("slot " ++ name)
    let val := SVal.slot ver (st.rangeSource t.root base) t.path
    (st.addNode fresh (.val val) ty, m, some fresh)
  else if (st.formal? t.root).isSome && !st.versionRead t.root t.path then
    let fresh := st.unused ("selection " ++ name)
    (st.addNode fresh (.val (.read ver t.path)) ty, m, some fresh)
  else
    let key := if activation then st.readKey ver t.path else st.unused name
    let st := st.readVer key ver t.path
    (st, m, some (st.canon key))

/-- A header binding may still have its old contents after invalidation.
Expose a read only while the binding has a selected target. -/
def guardRead (st : State σ) (ts : List RefTarget) (src : Option String) : State σ × Option String :=
  match ts, src.bind st.tyOf with
  | [], _ => (st, src)
  | _, none => (st, none)
  | _, some ty =>
    let key := st.unused ("guarded " ++ src.getD "")
    (st.addNode key (.val (.guarded ts src)) ty, some key)

/-- The two legs are independent. Only an explicit entry version
can authorize an entry read. The length belongs to the capture. -/
def mapSelections (st : State σ) (m : ReadMap) (x ref : String) (t : RefTarget)
    (entry : Option (String × String)) (name : String) (activation : Bool) : State σ × ReadMap :=
  match st.rootVer t.root, (st.tyOf (st.canon ref)).bind σ.referent with
  | some ver, some target =>
    let (st, m, current) := st.mapLeg m x ref t target false activation ver name
    let (st, m, initial) := match entry with
      | none => (st, m, none)
      | some (ev, en) => st.mapLeg m x ref t target true activation ev en
    let (st, len) := if !t.capture.isRun || (current.isNone && initial.isNone) then (st, none)
      else
        let (st, z) := st.lengthNode ref
        (st.addTypeFacts z z (σ.int 64 false), some z)
    let guards := if t.choice.isNone && t.cond.isEmpty then [] else [t]
    let (st, current) := st.guardRead guards current
    let (st, initial) := st.guardRead guards initial
    let (st, len) := st.guardRead guards len
    (st, { m with
      deref := fun y => if y == x then current else m.deref y
      entryDeref := fun y => if y == x then initial else m.entryDeref y
      length := fun y => if y == x then len else m.length y })
  | _, _ => (st, m)

/-- Several paths can name different root versions.
Only what selects one of them at an arrival, a join's input or a header's
choice, permits a frame observation in that case, and only
where the paths are all of one kind, single places or runs: the type of the
observation and whether it has a length do not depend on the path taken. -/
def hasAlternatives (st : State σ) (ref : String) : Bool :=
  match st.targetsOf st.nodes.length ref with
  | t :: u :: ts => (t :: u :: ts).all fun a =>
    (a.choice.isSome || !a.cond.isEmpty) && a.capture.isRun == t.capture.isRun
  | _ => false

def readsTarget (st : State σ) (ref : String) : Bool :=
  (st.singleTarget ref).isSome || st.hasAlternatives ref

/-- The read of each alternative from its root's version, where every
alternative is one place of the referent's type that the version shows. -/
def alternativeReads (st : State σ) (ts : List RefTarget) (version : String → Option String) (ty : σ.Ty) :
    Option (List RefRead) :=
  if ts.all fun t => t.capture == .plain && (st.projectionOf t.root).isNone && st.versionRead t.root t.path &&
      (version t.root).any fun ver => (st.placeTy ver t).any (σ.sameTy ty) then
    some (ts.map fun t => ⟨t, (version t.root).getD "", t.path, "", none⟩)
  else none

/-- What a read through alternatives holds: what the selected one gives, or an
observation of the store where one of them is not known. -/
def alternativeVal (st : State σ) (ts : List RefTarget) (version : String → Option String) (ty : σ.Ty) : SVal :=
  match st.alternativeReads ts version ty with
  | some reads => .refRead reads { root := "" }
  | none => .guarded ts none

/-- A read through alternatives that are not all known uses the same private
input as an independent observation. The two stores supply separate inputs. -/
def mapAlternatives (st : State σ) (m : ReadMap) (x ref : String)
    (entryVers : String → Option String) : State σ × ReadMap :=
  if !st.hasAlternatives ref then (st, m) else
  match (st.tyOf (st.canon ref)).bind σ.referent with
  | none => (st, m)
  | some ty =>
    let ts := st.targetsOf st.nodes.length ref
    let isRange := ts.all (·.capture.isRun)
    let ty := if isRange then σ.projectionTy ty else ty
    let (s, m) := [false, true].foldl (fun (acc : State σ × ReadMap) atEntry =>
      let (s, m) := acc
      let version := if atEntry then entryVers else st.rootVer
      if (m.requested x atEntry).any List.isEmpty ||
          !ts.all (fun t => (version t.root).any st.isVer) then acc
      else
        let name := s.unused ("observation " ++ ref)
        let m := { m with
          inputs := if (st.alternativeReads ts version ty).isSome then m.inputs else ⟨name, x, atEntry⟩ :: m.inputs }
        let m := if atEntry then
            { m with entryDeref := fun y => if y == x then some name else m.entryDeref y }
          else { m with deref := fun y => if y == x then some name else m.deref y }
        (s.addNode name (.val (st.alternativeVal ts version ty)) ty, m)) (st, m)
    if !isRange || ((m.deref x).isNone && (m.entryDeref x).isNone) then (s, m)
    else
      let (s, z) := s.lengthNode ref
      let (s, len) := s.guardRead ts (some z)
      (s, { m with length := fun y => if y == x then len else m.length y })

/-- Read a single target from its version, or a choice between
the paths of a header or of a join from the requested store of the frame. -/
def valuesFor (st : State σ) (xs : List String) (entryVers : String → Option String := fun _ => none)
    (requests : Option (List ReadUse) := none) : State σ × ReadMap :=
  let m : ReadMap := { requests, shadowed := fun y => (st.names.lookup y).isSome }
  xs.eraseDups.foldl (fun (acc : State σ × ReadMap) x =>
    let (st, m) := acc
    match st.names.lookup x with
    | some r =>
      match st.rootVer r with
      | some ver => if !st.isVer ver then acc else
        let vName := st.readKey ver []
        let st := st.readInto vName r []
        let ref := st.canon vName
        let m := { m with name := fun y => if y == x then some ref else m.name y }
        match st.singleTarget ref with
        | some t =>
          match st.rootVer t.root with
          | some tv =>
            let initial := (entryVers t.root).map fun ev => (ev, versionReadName ev t.path)
            st.mapSelections m x ref t initial (versionReadName tv t.path) true
          | none => (st, m)
        | none => st.mapAlternatives m x ref entryVers
      | none => acc
    | none => acc) (st, m)

end State

namespace ObligationProblem

variable {σ : StateSetting}

/-- A root's version at the function's entry, where the state has it at the
type of the root's version now. -/
def entryVersion (st : State σ) (r : String) : Option String :=
  let e := entryVerName r
  if st.isVer e && match st.rootVer r with
      | some cur =>
        match st.tyOf e, st.tyOf cur with
        | some a, some b => σ.sameTy a b
        | _, _ => false
      | none => true
  then some e else none

/-- Resolve both the referent leg of the requested version and its
extent. This is the domain check of a range's prefix, outside every binder
and below one, whatever read follows it. It does not compare a range value. -/
def rangeReferent (st : State σ) (t : Term) : Bool :=
  let made (x : String) (pick : ReadMap → String → Option String) : Bool :=
    let (_, m) := st.valuesFor [x] (entryVersion st) (some (t.readUses []))
    (m.length x).isSome && (pick m x).isSome
  match t with
  | .deref (.name x) => made x ReadMap.deref
  | .deref (.entry (.name x)) => made x ReadMap.entryDeref
  | _ => false

end ObligationProblem

/-- What chapters 9 and 10 give a function's entry: its name, its parameters,
each with its type and whether it is a reference parameter, its contract,
and the place context REL-3's rows read, from which the type invariants its
parameters carry come (`invariantPositions`). -/
structure EntrySig (σ : StateSetting) where
  fn : String
  params : List (String × σ.Ty × Bool)
  contract : Contract
  ctx : PlaceCtx σ.toRelSetting
  ranges : List (String × RangeMode) := []

/-- The reads a clause makes. -/
def Stated.reads : Stated → List Term
  | .rel r => r.reads
  | .range c => (c.binders.flatMap fun b => b.lo.reads ++ b.hi.reads) ++ c.guards.flatMap Rel.reads ++
      c.concl.flatMap Rel.reads

/-- The name a read of a root reads, where it is one: a name, a name's value
at the function's entry, or the referent a name selects at the point or at
entry. -/
def Term.rootName? : Term → Option String
  | .name x => some x
  | .entry (.name x) => some x
  | .deref (.name x) => some x
  | .deref (.entry (.name x)) => some x
  | _ => none

/-- The reads of a list that read a root, of a name `bound` does not hold. -/
def rootReadsOf (bound : List String) (ts : List Term) : List Term :=
  ts.filter fun t => (t.rootName?.map fun x => !bound.contains x).getD false

/-- Check a binder's endpoints before extending scope by its variable.
The same traversal collects the free dependencies of a clause and of
an individual read of a later endpoint. -/
def scopedRoots (bound : List String) (leaf : List Term) : List Binder → List Term
  | [] => rootReadsOf bound leaf
  | b :: bs =>
    rootReadsOf bound (b.lo.reads ++ b.hi.reads) ++ scopedRoots (b.var :: bound) leaf bs

/-- The reads of a root a clause makes: a name, a name's value at entry, or
the referent a name selects at the point or at entry, the name being one the
clause's own binders do not bind. -/
def Stated.rootReads : Stated → List Term
  | .rel r => rootReadsOf [] r.reads
  | .range c => scopedRoots [] (c.guards.flatMap Rel.reads ++ c.concl.flatMap Rel.reads) c.binders

/-- The reads of a root an obligation makes: its clauses', and those of the
term of a `defined` obligation. -/
def Obligation.rootReads : Obligation → List Term
  | .defined _ _ t => rootReadsOf [] t.reads
  | .scopedDefined _ _ bs t => scopedRoots [] t.reads bs
  | .holds _ _ s _ => s.rootReads
  | .routed _ _ s => s.rootReads
  | .entails ps g => ps.flatMap Stated.rootReads ++ g.rootReads

/-- The reads an obligation makes, each with the binders in scope at it: its
clauses', and those of the term of a `defined` obligation. -/
def Obligation.readUses : Obligation → List ReadUse
  | .defined _ _ t => t.readUses []
  | .scopedDefined _ _ bs t => binderUses [] bs ++ t.readUses bs
  | .holds _ _ s _ => s.readUses
  | .routed _ _ s => s.readUses
  | .entails ps g => ps.flatMap Stated.readUses ++ g.readUses

/-- Whether an obligation reads a root at one version only for direct counts: it
has a selection of it there, and *every* one is a direct count. Then the check of
its reads needs the count and not the target. -/
def Obligation.onlyLengths (o : Obligation) (x : String) (early : Bool) : Bool :=
  let uses := o.readUses.filter fun u => u.root == x && u.selection == some early
  !uses.isEmpty && uses.all fun u => u.term.directLength? == some (x, early) &&
    u.scope.all (·.var != x)

namespace State

variable {σ : StateSetting}

/-- The names `valuesFor` reads: each name in scope whose root has a
version. What a clause reads of a name's referent is among the clause's own
reads (`Stated.rootReads`). -/
def valueReads (st : State σ) (xs : List String) : List Term :=
  xs.flatMap fun x =>
    match st.names.lookup x with
    | some r =>
      match st.rootVer r with
      | some _ => [.name x]
      | none => []
    | none => []

/-- Each binding that this conversion reads has a name apart from the setting's
constants: by TYPE-6 where the two compete, and otherwise by the names the
reader gives the constants (`ChapterInput.consts`). An unrelated occurrence of a constant needs no binding. -/
def bindingsApart (st : State σ) (xs : List String) : Bool :=
  (st.valueReads xs).all fun t => match t with
    | .name x => (σ.constant x).isNone
    | _ => true

/-- Whether each of these names in scope stands for a root with a typed version,
and each reference among them has a known place. A clause's read through one
without would speak of the join inputs that have one alone. -/
def namedPlacesKnown (st : State σ) (xs : List String) : Bool :=
  xs.all fun x => (st.names.lookup x).all fun r => (st.rootVer r).any fun ver => (st.tyOf ver).any fun ty =>
    (σ.referent ty).isNone || st.placesKnown ver

/-- The reads a transfer that adds clauses over the names a point reads
makes: the names `valuesFor` reads of those the clauses read, and each
clause's reads of roots, a selected referent's among them. -/
def readsFor (st : State σ) (ss : List Stated) : List Term :=
  st.valueReads (ss.flatMap Stated.names).eraseDups ++ ss.flatMap Stated.rootReads

end State

/-- Whether the names `valuesFor` reads hold values at an arrival, over its
store and no valuation: each name in scope whose root has a version has a
root whose place holds a content. -/
def heldAt (σ : StateSetting) (st : State σ) (a : ArrivalAt σ) (xs : List String) : Bool :=
  xs.all fun x =>
    match st.names.lookup x with
    | some r =>
      match st.rootVer r, a.place r with
      | some _, some p => (a.store.get? p).isSome
      | some _, none => false
      | none, _ => true
    | none => true

/-- The names `valuesFor` reads hold values at an arrival (`heldAt`): a
consumed place is read nowhere [OWN-17], which part L4 gives. -/
def HeldAt (σ : StateSetting) (st : State σ) (a : ArrivalAt σ) (xs : List String) : Prop :=
  heldAt σ st a xs = true

/-- Collect the same normalized selections used by rewriting, including
those inside indices and the two legs of an unchanged conclusion. -/
def formalReads (σ : StateSetting) (sig : EntrySig σ) (x : String) : FormalReads :=
  let invs := invariantPositions σ.toRelSetting sig.ctx
  let collect := fun (ss : List Stated) (k : PlaceKind) =>
    let carried := invs.filterMap fun (y, c, kind) =>
      if y == x && kind == k then
        let (b, s) := σ.carriedClause c
        some (s.substMany [(b, .deref (.name x))])
      else none
    ((ss ++ carried).flatMap Stated.readUses).filter fun u => u.root == x && u.selection.isSome
  { parameter := x, capture := "&" ++ x, mode := sig.ranges.lookup x, params := sig.params.map (·.1),
    byValue := (sig.params.filter fun p => !p.2.2).map (·.1), result := sig.contract.result,
    reads := σ.rowPaths sig.fn x
    writes := (σ.rowWrites sig.fn).filterMap fun (y, p) =>
      if y == x then some p else none
    requirements := collect sig.contract.requires .requirement
    postconditions := collect (sig.contract.ensures.map fun e => (e.atResult sig.contract.result).1) .postcondition }

/-- The referent root of a reference parameter. -/
def referentName (x : String) : String := x ++ "^"

/-- The binding a root reached through a reference is the referent of: the
binding `x` of a root `x^` (`referentName`), a reference parameter or an
atomic statement's binding, which holds the reference. The root of a constant
(`State.constRootName`) is no binding of the activation either, and is given the
constant's name. Every root this gives nothing for is a binding. -/
def referentBinding (r : String) : Option String :=
  match r.toList.reverse with
  | '^' :: rest => some (String.ofList rest.reverse)
  | _ => constantOfRoot r

theorem referentBinding_constant (c : String) : referentBinding (State.constRootName c) = some c := by
  unfold referentBinding
  split
  · next rest ends =>
    rw [constRootName_chars] at ends
    simp at ends
  · exact constantOfRoot_name c

/-- A root that is no binding's is what a binding refers to, or a constant's. -/
theorem referentBinding_some {r x : String} (h : referentBinding r = some x) :
    r = referentName x ∨ r = State.constRootName x := by
  unfold referentBinding at h
  split at h
  · rename_i rest chars
    obtain rfl := Option.some.inj h
    have back := congrArg List.reverse chars
    rw [List.reverse_reverse, List.reverse_cons] at back
    refine .inl (String.toList_injective ?_)
    rw [referentName, String.toList_append, String.toList_ofList, show "^".toList = ['^'] by decide]
    exact back
  · exact .inr (constantOfRoot_some h)

theorem constantOfRoot_own {r : String} (h : referentBinding r = none) : constantOfRoot r = none := by
  unfold referentBinding at h
  split at h
  · cases h
  · exact h

theorem constantOfRoot_referentName (x : String) : constantOfRoot (referentName x) = none :=
  constantOfRoot_last (front := x.toList) (last := '^')
    (by rw [referentName, String.toList_append, show "^".toList = ['^'] by decide]) (by decide)

/-- A carried invariant is rewritten in its own binder frame. Formation
uses the type of that binder and the declaration's constants. -/
def carriedFormed (σ : StateSetting) (ctx : PlaceCtx σ.toRelSetting) (ty : σ.Ty)
    (c : σ.Carried) : Bool :=
  let (b, s) := σ.carriedClause c
  (statedFailure σ.toRelSetting { ctx with binder := some (b, ty) } .typeInvariant s).isNone

/-- Each binding and each private referent has a distinct root.
Only a parameter of reference type can introduce a range projection,
with one kind and an element type supplied by the signature. -/
def EntrySig.formed {σ : StateSetting} (sig : EntrySig σ) : Bool :=
  let names := sig.params.map (·.1)
  let refs := sig.params.filter (·.2.2)
  let privateRoots := refs.map fun p => referentName p.1
  let ctx := { sig.ctx with params := sig.params.map fun (x, ty, _) => (x, ty) }
  let clauses := sig.contract.requires.all fun s =>
    (statedFailure σ.toRelSetting ctx .requirement s).isNone
  let carried := (invariantPositions σ.toRelSetting sig.ctx).all fun (x, c, k) =>
    k != .requirement || sig.params.any fun (y, ty, isRef) =>
      y == x && (if isRef then σ.referent ty else some ty).any fun bt => carriedFormed σ ctx bt c
  clauses && carried && names == sig.contract.params && decide (names ++ privateRoots).Nodup &&
    !names.contains sig.contract.result &&
    sig.params.all (fun (x, ty, isRef) =>
      (σ.constant x).isNone && (σ.referent ty).isSome == isRef) &&
    decide (sig.ranges.map (·.1)).Nodup && sig.ranges.all fun (x, _) =>
      refs.any fun (y, ty, _) => y == x && ((σ.referent ty).bind σ.element).isSome

-- spec STATE-6 64c28dbf5a7c472a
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
        let st := (st.addNode (entryVerName r) (.ver .base) rty).setRoot r (entryVerName r)
        let d := formalReads σ sig x
        let capture := (d.mode.map Capture.formal).getD .plain
        let st := st.addValue d.capture (.ref [{ cond := [], root := r, ver := entryVerName r, path := [], capture }]) ty
        let st := (st.addNode (entryVerName x) (.ver (.value ("&" ++ x))) ty).setRoot x (entryVerName x)
        { st with names := (x, x) :: st.names, known := (r, d) :: st.known }
      | none => st
    else
      let st := (st.addNode (entryVerName x) (.ver .base) ty).setRoot x (entryVerName x)
      { st with names := (x, x) :: st.names }) {}

/-- The type invariants the entry state adds: for each REL-3 gives a parameter
as a requirement, its clause with the binder replaced by the parameter, a
reference parameter's by its referent. The clause is formed where its type
declares it, whatever its size after the replacement. -/
def entryInvariants (σ : StateSetting) (sig : EntrySig σ) : List Stated :=
  ((invariantPositions σ.toRelSetting sig.ctx).filter (·.2.2 == .requirement)).map fun (x, c, _) =>
    (σ.carriedClause c).2.substMany [((σ.carriedClause c).1,
      if sig.params.any fun (y, _, r) => y == x && r then Term.deref (.name x) else .name x)]

-- spec REL-3 4a404f549b5621e9
/-- What a call of the function owes for the type invariants REL-3 gives its
parameters as requirements: each clause the entry state adds
(`entryInvariants`), with the arguments' values before the call for the
parameters as in a written requirement's instance (`owedAtCall`), which these
follow. -/
def invariantsOwedAtCall (σ : StateSetting) (sig : EntrySig σ) (args : List Term) : List Obligation :=
  (entryInvariants σ sig).zipIdx.map fun (s, i) =>
    Obligation.holds .typeInvariant i (s.substMany (sig.contract.params.zip args)) none

/-- The clauses the entry state adds as facts. -/
def entryClauses (σ : StateSetting) (sig : EntrySig σ) : List Stated :=
  sig.contract.requires ++ entryInvariants σ sig

/-- The reads the entry state requests. -/
def entryUses (σ : StateSetting) (sig : EntrySig σ) : List ReadUse :=
  (entryClauses σ sig).flatMap Stated.readUses

-- spec STATE-2 2e69ebb8d6348bde
-- spec STATE-6 64c28dbf5a7c472a
/-- The state at a function's entry: its roots, and, at the body's entry,
each requirement of the function, then each type invariant its parameters
carry, in the order REL-3's rows give, as facts over the parameters' values
there. A parameter's type invariant is its clause with the binder replaced by
the parameter, a reference parameter's by its referent, read as a
requirement is: the reads `valuesFor` gives the clause are the ones it was
asked for, and the names it maps are those the clauses read and the root of
each read requested. A clause that reads what
the state has no value of, such as the referent of a reference of several
paths, adds no fact (`State.addRead`). -/
def stateAtEntry (σ : StateSetting) (sig : EntrySig σ) : State σ :=
  let st := entryRoots σ sig
  let uses := entryUses σ sig
  let names := ((entryClauses σ sig).flatMap Stated.names ++ uses.map (·.root)).eraseDups
  let (st, m) := st.valuesFor names st.rootVer (some uses)
  let st := sig.contract.requires.zipIdx.foldl (fun st (s, i) =>
    st.addMapped s!"entry requirement {i}" s m .entry) st
  (entryInvariants σ sig).zipIdx.foldl (fun st (s, i) =>
    st.addMapped s!"entry invariant {i}" s m .entry) st

namespace State

variable {σ : StateSetting}

-- spec STATE-5 7249828fa74b2fcc
/-- A counted loop's binder `x` on an edge leaving its header: the edge that
enters the body adds that its value is below the upper endpoint's value,
which the name `upper` reads, and the edge that leaves the header adds that
it is at or above it. -/
def binderEdge (st : State σ) (x upper : String) (inside : Bool) (site : String) : State σ :=
  let (st, m) := st.valuesFor [x, upper] (requests := some [])
  match m.name x, m.name upper with
  | some b, some u =>
    st.addFact site [] (.rel (if inside then .cmp .lt (st.termOf b) (st.termOf u) else .cmp .ge (st.termOf b) (st.termOf u))) .header
  | _, _ => st

/-- An atomic invariant is formed in its binder's type with the named
constants the setting resolves. Only the binder maps to the fresh read.
Check the original occurrences and the stability of the rewritten body
before either admitting the act or publishing its facts. -/
def atomicInvariant? (σ : StateSetting) (ty : σ.Ty) (value : String)
    (c : σ.Carried) : Option Stated := do
  let (binder, s) := σ.carriedClause c
  guard (carriedFormed σ { consts := s.names } ty c)
  s.checkedValues σ { name := fun y => if y == binder then some value else none }

-- spec STATE-2 333a951f2f75fcfe
-- spec STATE-3 52421a05c886f5e5
/-- An atomic statement takes hold of its object, before its guard is evaluated,
the object's state being the root `root` of type `ty`: at each arrival the state is a root of
its own, `ver`, a version with no cases whose content the valuation gives,
like a reference parameter's referent at entry, but known along no path: an
ordinary root, compared whole with the store at each arrival, and no formal
(`State.formal?`) whose observations a row protects. So a fact from before
the statement, one about an earlier statement on that object among them,
stays a fact about the values it names and none about this version; and each
invariant the state's type carries is a fact over its whole read. The
guard's relation enters as a branch's condition on its true edge, by the
`Act.branch` that follows the guard's own acts. -/
def atomicEntry (st : State σ) (root ver : String) (ty : σ.Ty) (site : String) : State σ :=
  let st := (st.addNode ver (.ver .base) ty).setRoot root ver
  let st := { st with known := st.known.filter (·.1 != root) }
  let vName := versionReadName ver []
  let st := st.readInto vName root []
  let value := st.canon vName
  (σ.carries ty).zipIdx.foldl (fun st (c, i) =>
    match atomicInvariant? σ ty value c with
    | some body => st.addRead s!"{site} invariant {i}" [] body .atomic
    | none => st) st

-- spec STATE-3 c439e6559372cdb0
/-- A root that leaves scope [REF-2]: from then on the state gives it no
version, and no name reads it. Its versions and values stay nodes, and every
fact about them stays, since facts name values and not places. -/
def leave (st : State σ) (root : String) : State σ :=
  { st with roots := st.roots.filter (·.1 != root), known := st.known.filter (·.1 != root),
            names := st.names.filter (·.2 != root) }

-- spec STATE-2 f43f2f0496e83281
/-- A local invariant at its point, once its relation is derived [REL-6]:
its relation alone, its certificate's steps adding nothing [PRF-1]. -/
def localInvariant (derives : State σ → Obligation → Bool) (st : State σ) (inv : LocalInvariant)
    (site : String) : State σ :=
  if (owedAtInvariant inv).all (derives st) then
    let s := Stated.rel inv.rel
    let (st, m) := st.valuesFor s.names (requests := some s.readUses)
    st.addMapped site s m .invariant
  else st

end State

/-- A step of a program point's symbolic code, each a transfer of STATE-3 or
a source of STATE-2: a literal, the read of a place, a row's application, a
construction from its fields' values, a measure's read of a place or of what
a reference names, a run's length, a constant's read and a value of its own enter as values;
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
  | readThrough (name ref : String) (path : SPath)
  | row (name r : String) (args : List String) (ty : σ.Ty)
  | construct (name : String) (tag : Nat) (fields : List (SStep × String)) (ty : σ.Ty)
  | measureThrough (name ref : String) (path : SPath) (m : String)
  | measureAt (name root : String) (path : SPath) (m : String)
  | lengthOf (name ref : String)
  | constant (name c : String)
  | own (name : String) (ty : σ.Ty)
  | form (name root : String) (path : SPath) (ty : σ.Ty) (extent : Option Term)
  | formRange (name length root : String) (path : SPath) (ty : σ.Ty) (selector : Capture) (extent : Term)
  | refPart (name ref : String) (path : SPath) (ty : σ.Ty)
  | slice (name length ref : String) (mode : RangeMode) (lo hi : String) (ty : σ.Ty) (extent : Term)
  | entries (name length map set : String) (ty : σ.Ty) (extent : Term)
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

/-- A step can read a place outside the known region. That observation
gets its own input, even when the version did not change. -/
def readPlace (st : State σ) (name root : String) (path : SPath) : State σ :=
  if st.versionRead root path then st.readInto name root path
  else
    match ((st.rootVer root).bind st.tyOf).bind (fun ty => pathTy σ ty path) with
    | some ty => st.addValue name .own ty
    | none => st

/-- The value a measure at a place is read of, named `name`: the place's own
value where a read of the place gives one of its version, and otherwise, where
only the measure is a version read, the version's read, a private value that
gets no fact of its type and no name of the program's. Where neither holds the
value is the observation's own. -/
def readMeasured (st : State σ) (name root : String) (path : SPath) (m : String) : State σ :=
  if st.versionRead root path || !st.measureKnown root path m then st.readPlace name root path
  else
    match st.rootVer root with
    | none => st
    | some ver =>
      match (st.tyOf ver).bind (fun ty => pathTy σ ty path) with
      | none => st
      | some ty =>
        let sv := match st.projectionOf root with
          | none => SVal.read ver (path.canonical st.canon)
          | some ref => .slot ver (st.rangeSource root ref) (path.canonical st.canon)
        match st.nodes.find? fun n => decide (n.kind = .val sv) && σ.sameTy ty n.ty with
        | some n => st.alias name n.name
        | none => st.addNode name (.val sv) ty

/-- The name of the value `readMeasured` gives the read `name` of a measure. -/
def measuredName (st : State σ) (name : String) : String :=
  st.unused ("measured " ++ name) [name]

/-- An origin shared by several inputs keeps the conditions that all its
routes imply. The route table retains the choices used at an arrival. -/
def mergeOrigin (origins : List (String × Cond)) (entry : String × Cond) :
    List (String × Cond) :=
  if let some old := origins.lookup entry.1 then
    origins.map fun e => if e.1 == entry.1 then (e.1, old.filter entry.2.contains) else e
  else origins ++ [entry]

/-- Where a reference value's targets are stored: the node or join its name
leads to, and each node that stores targets of it with the conditions every
route to that node has. -/
structure ReadOrigins where
  source : String
  conditions : List (String × Cond)

/-- Each forbidden conjunction pairs a record's guard with an input
excluded by that record. Only choices used by this read are needed. -/
def exclusions (st : State σ) (choices : Cond) : List Cond :=
  st.joins.flatMap fun (g, j, ins) =>
    (choices.filter fun w => w.join == j && !ins.contains w.input).map fun w => w :: g

/-- An edge satisfies its own literal and contradicts other inputs of
the same join. A remaining empty conjunction rules the edge out. -/
def specializeRoute (w : Took) (cs : List Cond) : List Cond :=
  (cs.filter fun c => c.all fun u => u.join != w.join || u.input == w.input).map fun c =>
    c.filter fun u => u.join != w.join

abbrev RouteTable := List (String × List Cond)

/-- Distinguish an unseen source from one reached without restrictions.
Two guards can leave the same restriction after different choices. -/
def addRoute (table : RouteTable) (x : String) (cs : List Cond) : RouteTable :=
  if cs.any List.isEmpty then table else
    let common := match table.lookup x with
      | none => cs
      | some old => old.filter fun c => cs.any fun d => d.all c.contains && c.all d.contains
    (x, common) :: table

def routeStep (table : RouteTable) (e : String × RefJoin) : RouteTable :=
  match table.lookup e.1 with
  | none => table
  | some cs => e.2.inputs.foldl (fun t input =>
      addRoute t input.2 (specializeRoute ⟨e.2.choice, input.1⟩ cs)) table

/-- Propagate from this read's root in the order used by RefSelection.origin.
Each edge contributes once, including when several inputs share a child. -/
def routeTable (st : State σ) (s : RefSelection) (targets : List (String × RefTarget)) : RouteTable :=
  let choices := (s.joins.flatMap fun e => e.2.inputs.map fun i => (⟨e.2.choice, i.1⟩ : Took)) ++
    targets.flatMap fun t => t.2.cond
  s.joins.foldl routeStep [(s.root, st.exclusions choices.eraseDups)]

def routeAllows (table : RouteTable) (name : String) (c : Cond) : Bool :=
  (table.lookup name).any fun cs => cs.all fun d => !(d.all c.contains)

/-- Resolve each reference value from its older nodes once. Aliases use
the same origin or join, and each join contributes only its incoming
edges. The table at a read contains only the joins reachable from it. -/
def readTargets (st : State σ) (ref : String) : Option (RefSelection × List (String × RefTarget)) := do
  let (memo, joins) := st.nodes.foldr (fun node (acc :
      List (String × ReadOrigins) × List (String × RefJoin)) =>
    let (memo, joins) := acc
    let prior := fun x => memo.lookup (st.canon x)
    match node.kind with
    | .ver (.joined j ins) =>
      let known := st.joins.filter (·.2.1 == j)
      let live := ins.zipIdx.filterMap fun (name, i) => do
        guard (!(known.any fun e => e.1.isEmpty) || known.any (fun e => e.2.2.contains i))
        let source ← prior name
        return (i, source)
      if live.isEmpty then acc else
        let conditions := live.foldl (fun origins (i, input) =>
          input.conditions.foldl
            (fun origins (source, cond) => mergeOrigin origins (source, ⟨j, i⟩ :: cond)) origins) []
        let inputs := live.map fun (i, input) => (i, input.source)
        ((node.name, { source := node.name, conditions }) :: memo,
          (node.name, { choice := j, inputs }) :: joins)
    | _ =>
      match State.targetInputs node.kind
          (fun ts => if ts.isEmpty then [] else [{ source := node.name, conditions := [(node.name, [])] }])
          (fun _ x => (prior x).toList) with
      | [source] => ((node.name, source) :: memo, joins)
      | _ => acc) ([], [])
  let selected ← memo.lookup (st.canon ref)
  let (_, reachable) := joins.foldl (fun (needed, reachable) (name, j) =>
    if needed.contains name then
      ((needed ++ j.inputs.map (·.2)).eraseDups, (name, j) :: reachable)
    else (needed, reachable)) ([selected.source], [])
  let targets := selected.conditions.flatMap fun (name, cond) =>
    match st.node? name with
    | some node => State.targetInputs node.kind
        (fun ts => ts.map fun t => (name, { t with cond := cond ++ t.cond })) (fun _ _ => [])
    | none => []
  let selection : RefSelection := { root := selected.source, joins := reachable.reverse }
  let routes := st.routeTable selection targets
  let targets := targets.filter fun (name, t) =>
    routeAllows routes name t.cond && st.joins.all fun (whenEntered, j, inputs) =>
      !(whenEntered.all t.cond.contains) ||
        t.cond.all fun choice => choice.join != j || inputs.contains choice.input
  return (selection, targets)

def selectedReadTargets (st : State σ) (ref : String) (v : SValuation)
    (memo : List (String × Option Held)) : List RefTarget :=
  match st.readTargets ref with
  | none => []
  | some (selection, targets) =>
    let origin := selection.origin v.took
    targets.filterMap fun (name, t) =>
      if origin == some name && t.selected v memo then some t else none

/-- Whether a path begins with the offset of an element. -/
def startsAtOffset : SPath → Bool
  | .index _ :: _ => true
  | _ => false

/-- Whether a target selects entries of a map, and not those an `Entries` parameter
was given, whose version holds the entries themselves [PRE-1, REF-4]. A header's
target has the type of the value that chose it. -/
def fromMap (st : State σ) (t : RefTarget) : Bool :=
  let views := fun (ty : σ.Ty) => (σ.entryElement ty).isSome
  match t.capture with
  | .entries .. => true
  | .saved l => ((t.choice.bind st.tyOf).bind σ.referent).any views &&
      (l.cover || !t.path.isEmpty || !((st.rootVer t.root).bind st.tyOf).any views)
  | _ => false

/-- Whether the path begins with the offset of an element the state has a place for.
No path of a version leads through a map (`Owned.partAt`), so the state has none for
an entry selected of one, and an act that uses such an entry is not formed. -/
def offsetHeld (st : State σ) (t : RefTarget) (path : SPath) : Bool :=
  startsAtOffset path && !st.fromMap t

/-- What a read below a target that names one place of `root` takes its offsets from, where
that is not the version `version` itself. The version of an `Entries` parameter lists the
entries alone, without the words a walk by its type reads, so an offset is one of the
parameter's capture. Every other version is walked by its type. -/
def plainSource (st : State σ) (root version : String) : Option RangeSource := do
  let c ← st.projectionOf root
  let ty ← st.tyOf version
  guard (σ.entryElement ty).isSome
  return st.rangeSource root c

/-- The read of a value of type `ty` along `suffix` below one target of the
reference value `ref`, whose targets the node `origin` stores: of the
version the target's root holds now, along the target's path and the suffix.
Below a run the path begins with an element's offset among those the
reference to it captured. The read of the version must then be known for the whole
of the place the run lies in, since that offset is not one of the place. The version
of a run parameter's root holds the run's own elements, so a path of one place
in it begins with an element's offset too. Where the
read is only of the measure `m` of one place, it is enough that the version
is known for that measure. -/
def refReadVersion (st : State σ) (version : String) (ty : σ.Ty) (ref : String) (suffix : SPath) (origin : String) (target : RefTarget)
    (m : Option String := none) : Option RefRead := do
  if target.capture == .plain then
    guard (target.projection.isNone || startsAtOffset (target.path ++ suffix))
    let path := target.path ++ suffix
    guard (st.isVer version && path.subscripts.all st.isVal &&
      (st.versionRead target.root path || m.any (st.measureKnown target.root path)))
    let selected ← (st.tyOf version).bind fun base => pathTy σ base path
    guard (σ.sameTy selected ty)
    return { target, version, path, origin, source := st.plainSource target.root version }
  else
    let path := target.capture.below ++ suffix
    guard ((!target.capture.isRun || st.offsetHeld target suffix) && st.isVer version && path.subscripts.all st.isVal &&
      (st.versionRead target.root target.path ||
        (suffix.isEmpty && m.isNone && target.projection.isSome && target.path.isEmpty &&
          st.measureKnown target.root target.path "len" && target.entriesLength)))
    return { target, version, path, origin, source := some (st.rangeSource target.root (target.capture.source ref)) }

/-- An ordinary read uses the version at the current point. -/
def refReadAt (st : State σ) (ty : σ.Ty) (ref : String) (suffix : SPath) (origin : String) (target : RefTarget)
    (m : Option String := none) : Option RefRead := do
  let version ← st.rootVer target.root
  st.refReadVersion version ty ref suffix origin target m

/-- Resolve a path through the reference as it is now, then pair
each target with the version its root holds at the read, whose whole value
there is read, or only its measure `m`. -/
def refReads (st : State σ) (ref : String) (suffix : SPath) (m : Option String := none) :
    Option (σ.Ty × RefSelection × List RefRead) := do
  let suffix := suffix.canonical st.canon
  let ty ← (st.tyOf (st.canon ref)).bind σ.referent >>= fun ty => pathTy σ ty suffix
  let (selection, targets) ← st.readTargets ref
  guard (!targets.isEmpty)
  let reads ← targets.mapM fun (origin, target) => st.refReadAt ty ref suffix origin target m
  return (ty, selection, reads)

/-- Two reads with the same selection, versions and paths share one value.
Changing a selected root's version leaves the earlier read's facts on it. A
read of one element of a run is no read of its version along a path, since
the offset is one of the run's. -/
def readThrough (st : State σ) (name ref : String) (path : SPath) : State σ :=
  if let some (ty, selection, reads) := st.refReads ref path then Id.run do
    if let [r] := reads then
      if selection.joins.isEmpty && r.target.cond.isEmpty && r.target.choice.isNone && r.source.isNone then
        return st.readVer name r.version r.path
    let sameReads := fun (r s : RefRead) =>
      r.origin == s.origin && r.version == s.version && r.path == s.path && r.source == s.source &&
        r.target.cond == s.target.cond && r.target.choice == s.target.choice && r.target.path == s.target.path
    if let some older := st.nodes.find? (fun n => match n.kind with
      | .val (.refRead rs selected) => selected == selection && listSame sameReads reads rs && σ.sameTy ty n.ty
      | _ => false) then
      return (st.alias name older.name).addTypeFacts name older.name ty
    return st.addValue name (.refRead reads selection) ty
  else st

/-- The value reads through one selection give: the read of a version where
the reference names one place always. -/
def refReadValue (selection : RefSelection) (reads : List RefRead) : SVal :=
  match reads with
  | [r] =>
    if selection.joins.isEmpty && r.target.cond.isEmpty && r.target.choice.isNone && r.source.isNone then
      .read r.version r.path
    else .refRead reads selection
  | _ => .refRead reads selection

/-- A projected plain read without an Entries source uses ordinary
slots. Those slots must follow capture order for this version type. -/
def measureLayout (st : State σ) (r : RefRead) : Bool :=
  if (st.projectionOf r.target.root).isSome && r.source.isNone then
    (st.tyOf r.version).any fun ty => (σ.listedLayout ty).isSome
  else true

/-- Resolve a contract measure at its store, including a call's saved
pre-write versions. Every possible target must describe the read. The
capture's own length is handled separately by the range map. -/
def measureSource (st : State σ) (versions : String → Option String)
    (ref : String) (suffix : SPath) (m : String) : Option (σ.Ty × SVal) := do
  let suffix := suffix.canonical st.canon
  let ty ← (st.tyOf (st.canon ref)).bind σ.referent >>= fun ty => pathTy σ ty suffix
  guard (σ.hasMeasure ty m)
  let (selection, targets) ← st.readTargets ref
  guard (!targets.isEmpty)
  let reads ← targets.mapM fun (origin, target) => do
    let version ← versions target.root
    st.refReadVersion version ty ref suffix origin target (some m)
  guard (reads.all st.measureLayout)
  return (ty, refReadValue selection reads)

/-- A private operand of a contract read. Reusing an identical definition
does not make its base available to source expressions or add type facts. -/
def privateNode (st : State σ) (hint : String) (kind : NodeKind) (ty : σ.Ty) : State σ × String :=
  match st.nodes.find? fun n => decide (n.kind = kind) && σ.sameTy ty n.ty with
  | some n => (st, n.name)
  | none =>
    let name := st.unused hint
    (st.addNode name kind ty, name)

def privateOperand (st : State σ) (hint : String) (sv : SVal) (ty : σ.Ty) : State σ × String :=
  st.privateNode hint (.val sv) ty

/-- The actual observation and the selected version stay separate.
Only the checked base is used for this particular measure. -/
def checkedBase (st : State σ) (versions : String → Option String)
    (ref actual : String) (suffix : SPath) (m : String) : Option (State σ × String) := do
  let (ty, sv) ← st.measureSource versions ref suffix m
  let path := suffix.canonical st.canon
  let base ← st.tyOf actual
  let part ← pathTy σ base path
  guard (σ.sameTy ty part)
  -- Its dependencies must precede even the private snapshot of this observation.
  let (st, y) := st.privateOperand ("selected for " ++ actual) sv ty
  let (st, x) := if path.isEmpty then (st, actual)
    else
      -- A path read starts at a version, even for a private observation.
      let (st, ver) := st.privateNode ("snapshot of " ++ actual) (.ver (.value actual)) base
      st.privateOperand ("part of " ++ actual) (.read ver path) ty
  return st.privateOperand ("checked " ++ m ++ " of " ++ actual) (.checkedMeasure x y m) ty

/-- The value the measure `m` along `path` below what the reference value
`ref` names is read of, named `name`: that of a read through the reference,
or, where only the measure is a version read, a private value as in
`readMeasured`. -/
def readMeasuredThrough (st : State σ) (name ref : String) (path : SPath) (m : String) : State σ :=
  if (st.refReads ref path).isSome then st.readThrough name ref path
  else
    match st.refReads ref path (some m) with
    | none => st
    | some (ty, selection, reads) =>
      match st.nodes.find? fun n => decide (n.kind = .val (refReadValue selection reads)) && σ.sameTy ty n.ty with
      | some n => st.alias name n.name
      | none => st.addNode name (.val (refReadValue selection reads)) ty

/-- The private observation used by both the extent fact and its source check. -/
def formationTarget (st : State σ) (name : String) : String :=
  st.unused ("target " ++ name) [name]

-- spec STATE-2 bbc481745a3eb4c7
/-- A reference's formation, its value named `name`: the path of a root's
current version, and, where the formation captures an extent, that the
length of the reference it forms is that extent. -/
def formRef (st : State σ) (name root : String) (path : SPath) (ty : σ.Ty) (extent : Option Term) :
    State σ :=
  match st.rootVer root with
  | some ver =>
    let target : RefTarget :=
      { cond := [], root, ver, path := path.canonical st.canon, projection := st.projectionOf root }
    let withRef := st.addValue name (.ref [target]) ty
    match extent with
    | some e =>
      let selected := st.formationTarget name
      let st := withRef.readPlace selected root path
      let len := st.unused ("length " ++ name)
      let st := st.measureRead len selected "len"
      st.addFact s!"{name}:formation" [] (.rel (.cmp .eq (.name len) e)) .formation
    | none => withRef
  | none => st

/-- A write's kind with its value's name resolved. -/
def canonWrite (st : State σ) : WriteKind → WriteKind
  | .value x => .value (st.canon x)
  | w => w

/-- A term with each name of a value it reads replaced by the value the name
stands for, an integer literal by its constant. A fact names values and not the
names given them again, and what bounds a fact opens no node [STATE-4]. -/
def canonTerm (st : State σ) (t : Term) : Term :=
  t.substMany (t.names.map fun x => (x, st.termOf x))

-- spec STATE-2 a4926a6a26dc2751
/-- A step's transfer. A fact enters only by one of STATE-2's rows, at the
point or on the edge it names and under the condition of the branches taken
to reach it, which along one path is none: a join adds its inputs'
conditions [STATE-4]. No written relation, annotation or record enters
otherwise. -/
def perform (st : State σ) : Act σ → State σ
  | .lit name w ty => st.addValue name (.lit w) ty
  | .read name root path => st.readPlace name root path
  | .readThrough name ref path => st.readThrough name ref path
  | .row name r args ty => st.applyRow name r args ty
  | .construct name tag fields ty =>
    st.addValue name (.construct tag (fields.map fun (s, x) => (s, st.canon x))) ty
  | .measureThrough name ref path m =>
    (st.readMeasuredThrough (st.measuredName name) ref path m).measureOf name (st.measuredName name) m
  | .measureAt name root path m =>
    (st.readMeasured (st.measuredName name) root path m).measureOf name (st.measuredName name) m
  | .lengthOf name ref => st.addSame name (.extent (st.canon ref)) (σ.int 64 false)
  | .constant name c => st.constRead name c
  | .own name ty => st.addValue name .own ty
  | .form name root path ty extent => st.formRef name root path ty extent
  | .formRange name len root path ty sel e => st.formRange name len root path ty sel (st.canonTerm e)
  | .refPart name ref path ty => st.refPart name ref path ty
  | .slice name len ref mode lo hi ty e => st.slice name len ref mode lo hi ty (st.canonTerm e)
  | .entries name len map set ty e => st.selectEntries name len map set ty (st.canonTerm e)
  | .declare x root v ver => st.declare x root v ver
  | .write root place w ver => st.write root (place.canonical st.canon) (st.canonWrite w) ver
  | .through ref place w ver =>
    st.writeThrough ref (st.targetsOf st.nodes.length ref) (place.canonical st.canon) (st.canonWrite w) ver
      { locs := st.locationsOf }
  | .branch c truth site => st.branch c truth site
  | .arm s arms k site => st.arm s arms k site
  | .atomic root ver ty site => st.atomicEntry root ver ty site
  | .binder x upper inside site => st.binderEdge x upper inside site
  | .leave root => st.leave root

/-- Steps' transfers, in order. -/
def applyAll (st : State σ) (acts : List (Act σ)) : State σ :=
  acts.foldl State.perform st

/-- Whether a name has a form the transfers give what they make by: a
parameter's version at entry (`entryVerName`), a read `valuesFor` makes, a
reference parameter's value at entry, a constant's one version, or a root
or version of an exit's view. -/
def madeByTransfer (x : String) : Bool :=
  x.startsWith "entry " || x.startsWith "v " || x.startsWith (alternateReadName "v ") ||
    x.startsWith "&" || x.startsWith "K " || x.startsWith "exit "

/-- Whether a name is new to a state, of no form a transfer gives what it
makes by, and not the name of a named const, which a fact reads by that
name (`State.WellFormed`). -/
def fresh (st : State σ) (x : String) : Bool :=
  !st.has x && (st.aliases.lookup x).isNone && !madeByTransfer x && (σ.constant x).isNone

/-- Whether a name stands for a value of the state. -/
def readsVal (st : State σ) (x : String) : Bool :=
  st.isVal (st.canon x)

/-- A root spelling is insufficient. The current node has to denote
a version and its type must describe the complete path. -/
def versionType (st : State σ) (root : String) (path : SPath) : Option σ.Ty :=
  match (st.rootVer root).bind st.node? with
  | some ⟨_, .ver _, ty⟩ => pathTy σ ty path
  | _ => none

def capturePath (st : State σ) (root : String) (path : SPath) : Bool :=
  (st.versionType root path).isSome && path.subscripts.all st.readsVal

/-- A constant may have been read on another arm. Its node, if
present, must already be the declaration's typed base version.
An existing root cannot be repaired by allocating a missing node. -/
def constantFormed (st : State σ) (k : String) : Bool :=
  let r := constRootName k
  let ver := constVersion k
  (σ.constant k).any fun (ty, _) =>
    (st.aliases.lookup ver).isNone && !st.has (entryVerName r) &&
      (st.rootVer r).all (· == ver) &&
      match st.node? ver with
      | none => (st.rootVer r).isNone
      | some ⟨_, .ver .base, actual⟩ => σ.sameTy actual ty
      | _ => false

/-- Placing a declaration must neither change an earlier address nor
start an entry-store comparison for a version left by another input. A
constant's root is none a declaration places. -/
def placementFresh (st : State σ) (root : String) : Bool :=
  (st.rootVer root).isNone && !st.has (entryVerName root) &&
    ((st.nodes.all fun n =>
      match n.kind with
      | .val (.summary ts) | .val (.ref ts) => ts.all (·.root != root)
      | .val (.refRead reads _) => reads.all fun r => r.source.all (·.root != root)
      | .val (.slot _ src _) | .val (.projection _ src)
      | .ver (.slots _ src _ _) | .ver (.region _ _ src _) => src.root != root
      | .val (.handed call) => call.targets.all (·.src.root != root)
      | .ver (.stored _ call _ t) => t.src.root != root && call.targets.all (·.src.root != root)
      | _ => true) && (constantOfRoot root).isNone)

def referencePath (st : State σ) (root : String) (path : SPath) (ty : σ.Ty) : Bool :=
  path.subscripts.all st.readsVal && (st.versionType root path).any fun selected =>
    (σ.referent ty).any (σ.sameTy selected)

/-- Whether a target names one place whose type is that of the referent of
`ty`. Below an element of a run the path starts with the element's offset,
and the run is taken of a place of the root [REF-4]. -/
def placeFormed (st : State σ) (t : RefTarget) (ty : σ.Ty) : Bool :=
  match t.capture with
  | .plain => st.referencePath t.root t.path ty
  | .element _ below =>
    below.subscripts.all st.readsVal && (st.versionType t.root t.path).isSome &&
      (st.placeTy t.ver t).any fun selected => (σ.referent ty).any (σ.sameTy selected)
  | _ => false

def referenceRange (st : State σ) (root : String) (path : SPath) (ty : σ.Ty) : Bool :=
  path.subscripts.all st.readsVal && σ.rangeCells.any fun tc =>
    ((st.versionType root path).bind tc.elem).any fun el =>
      ((σ.referent ty).bind σ.element).any (σ.sameTy el)

/-- Whether `ty` is the type of a reference to a run of elements of what the
reference value `ref` names on the path of the target `t`: a part of a run has
that run's own type, and one place's type gives the kind of the run and the
elements [REF-4]. -/
def sliceFormed (st : State σ) (ref : String) (mode : RangeMode) (ty : σ.Ty) (t : RefTarget) : Bool :=
  match t.capture.mode? with
  | some m => m == mode && (st.tyOf (st.canon ref)).any (σ.sameTy ty)
  | none => ((st.tyOf (st.canon ref)).bind σ.referent).any fun base => σ.rangeCells.any fun tc =>
    tc.rangeKind base == some mode &&
      (tc.elem base).any fun el => ((σ.referent ty).bind σ.element).any (σ.sameTy el)

/-- Whether `ty` is the type of a reference to entries of the map the reference
value `map` refers to, and `set` refers to a key set [PRE-1]. -/
def entriesFormed (st : State σ) (map set : String) (ty : σ.Ty) : Bool :=
  σ.rangeCells.any fun tc =>
    ((st.tyOf (st.canon set)).bind σ.referent).any tc.keySet &&
      ((st.tyOf (st.canon map)).bind σ.referent).any fun m => tc.keyed m &&
        (tc.elem m).any fun el => ((σ.referent ty).bind tc.entryView).any (σ.sameTy el)

/-- Whether a term an act carries reads only values of the state. -/
def termReadsValues (st : State σ) (t : Term) : Bool :=
  t.stable && t.names.all st.isVal

/-- Whether a write's value is a value of the state. -/
def writeReads (st : State σ) : WriteKind → Bool
  | .value x => st.readsVal x
  | _ => true

end State

namespace State

variable {σ : StateSetting}

/-- Whether the operands of a truth row are values of the truth type, as the
row's operand types give [OP-17]: what `statedBy` gives an operand that no
row made is that it holds the truth type's variant `True`. -/
def truthOperands (st : State σ) (r : String) (args : List String) : Bool :=
  (σ.rowTruth r).isNone || args.all fun x => (st.tyOf x).any (σ.sameTy σ.truth)

/-- Whether the two operands of a comparison row are of one type: `==` and `!=`
take (T, T), T an equality type [OP-16], and the four integer orders two values
of one integer type [OP-17]. The relation a branch states of the row compares
the numbers alone, which are the row's answer only where the types are one. -/
def comparedOperands (st : State σ) (r : String) (args : List String) : Bool :=
  (σ.rowCmp r).isNone || match args with
    | [a, b] => (st.tyOf a).any fun ty => (st.tyOf b).any (σ.sameTy ty)
    | _ => true

/-- Whether the operands of a row have the types its relation reads them at. -/
def operandTypes (st : State σ) (r : String) (args : List String) : Bool :=
  st.truthOperands r args && st.comparedOperands r args

end State

/-- Whether the parameters that the referents' observations read, those a
referent is captured at among them, are still ordinary roots of the state
and have their versions at entry. An arrival's place of a parameter says
where it was at entry only while the state has the root. -/
def State.formalsRooted {σ : StateSetting} (st : State σ) : Bool :=
  st.roots.all fun (r, _) => (st.formal? r).all fun d => (d.parameter :: d.params).all fun x =>
    (st.rootVer x).isSome && (st.formal? x).isNone && st.has (entryVerName x)

/-- Whether the parameter that a referent root `x^` belongs to has its version at
entry still. A path names the root only where the body assigns `x` no other
reference (`referentPlaceAt`): after such an assignment the binding's validity
would be the other reference's, and say nothing of the root. -/
def State.passedKept {σ : StateSetting} (st : State σ) (root : String) : Bool :=
  (st.formal? root).all fun d => st.rootVer d.parameter == some (entryVerName d.parameter)

/-- Whether an act may write at the root or let it leave scope: a constant is never
written [CONST-2], and is there as long as the program runs. -/
def writableRoot (r : String) : Bool := (constantOfRoot r).isNone

theorem writableRoot_iff {r : String} : writableRoot r = true ↔ constantOfRoot r = none :=
  Option.isNone_iff_eq_none

/-- Whether a write may be made at the root: it is no constant's storage, and the
parameter of a referent has what it was passed (`State.passedKept`). -/
def State.writtenKept {σ : StateSetting} (st : State σ) (root : String) : Bool :=
  st.passedKept root && writableRoot root

theorem State.writtenKept_kept {σ : StateSetting} {st : State σ} {root : String} (h : st.writtenKept root = true) :
    st.passedKept root = true :=
  (Bool.and_eq_true_iff.1 h).1

theorem State.writtenKept_plain {σ : StateSetting} {st : State σ} {root : String} (h : st.writtenKept root = true) :
    constantOfRoot root = none :=
  writableRoot_iff.1 (Bool.and_eq_true_iff.1 h).2

/-- Whether a write through a reference may reach the target: it is no length of
selected entries (`RefTarget.writable`) and lies in no constant's storage. -/
def RefTarget.written (t : RefTarget) : Bool := t.writable && writableRoot t.root

theorem RefTarget.written_writable {t : RefTarget} (h : t.written = true) : t.writable = true :=
  (Bool.and_eq_true_iff.1 h).1

theorem RefTarget.written_plain {t : RefTarget} (h : t.written = true) : constantOfRoot t.root = none :=
  writableRoot_iff.1 (Bool.and_eq_true_iff.1 h).2

/-- Whether an act is formed in a state: each name it makes is new to the
state and of no form a transfer gives what it makes by; each name it reads
(an operand, a written value, a condition, a scrutinee, a reference, a
subscript) stands for a value of the state, each root it reads or writes is
a root of the state and each name in scope it reads is one; each term it
carries (an arm's literal, a formation's extent) reads only values of the
state; each operand of a truth row has the truth type, and the two of a
comparison one type; the names a counted
binder's edge reads are no named constant's [TYPE-6]; a binding's root
is no root of the state; a write's state, and that of a run of a referent's
storage, still has the parameters its referents' observations read
(`State.formalsRooted`); a write below a referent root, and a reference formed
there, are where the parameter still has what it was passed
(`State.passedKept`); no write reaches a constant, and none leaves scope (`writableRoot`); a run of a range formal's root itself is a part of
the run its reference names; and a part of a run is of one whose place every path
gives, and has its type [REF-4], as a slice is. A write through a reference has no
target that may be a length of selected entries (`RefTarget.writable`). No act reads,
writes or refers to one entry selected of a map (`State.offsetHeld`). No transfer checks the
names it is given, so a step's state is only what its acts' formation
makes it. -/
def Act.formedIn {σ : StateSetting} (st : State σ) : Act σ → Bool
  | .lit name _ _ => st.fresh name
  | .read name root path =>
    st.fresh name && st.capturePath root path &&
      (st.formal? root).all fun d => d.mode.isNone || match path with
        | .index _ :: _ => true
        | _ => false
  | .readThrough name ref path => st.fresh name && (st.refReads ref path).isSome && st.placesKnown ref
  | .row name r args _ => st.fresh name && args.all st.readsVal && st.operandTypes r (args.map st.canon)
  | .construct name _ fields _ => st.fresh name && fields.all fun f => st.readsVal f.2
  | .measureThrough name ref path m => st.fresh name && (st.refReads ref path (some m)).isSome && st.placesKnown ref
  | .measureAt name root path _ =>
    st.fresh name && st.capturePath root path &&
      (st.formal? root).all fun d => d.mode.isNone || match path with
        | .index _ :: _ => true
        | _ => false
  | .lengthOf name ref =>
    let targets := st.targetsOf st.nodes.length ref
    st.fresh name && st.readsVal ref && !targets.isEmpty &&
      targets.all (fun t => t.capture.mode?.isSome) && st.placesKnown ref
  | .constant name k => st.fresh name && st.constantFormed k
  | .own name _ => st.fresh name
  | .form name root path ty extent =>
    st.fresh name && st.referencePath root path ty &&
      ((extent.map st.termReadsValues).getD true && st.passedKept root)
  | .formRange name len root path ty sel e =>
    st.fresh name && st.fresh len &&
      name != len && st.referenceRange root path ty &&
      sel.operands.all st.readsVal && st.termReadsValues (st.canonTerm e) &&
      (st.passedKept root && match sel with
      | .plain | .formal _ | .saved _ | .element .. | .entries .. => false
      | .interval mode _ _ (some parent) =>
        let ts := st.targetsOf st.nodes.length parent
        !ts.isEmpty && st.placesKnown parent && (st.tyOf (st.canon parent)).any (σ.sameTy ty) && ts.all fun t =>
          t.root == root && t.path == path.canonical st.canon && t.capture.mode? == some mode &&
            t.cond.isEmpty && t.choice.isNone
      | _ => (st.formal? root).isNone || st.formalsRooted && ((st.projectionOf root).isNone || !path.isEmpty))
  | .refPart name ref path ty =>
    let targets := st.targetsOf st.nodes.length ref
    st.fresh name && st.readsVal ref && path.subscripts.all st.readsVal && !targets.isEmpty && st.placesKnown ref &&
      targets.all fun t => (!t.capture.isRun || st.offsetHeld t path ||
        ((st.tyOf (st.canon ref)).bind σ.referent).any (fun ty => σ.entriesLength ty path)) &&
        (st.partTarget (st.canon ref) path t).any fun part => st.placeFormed part ty
  | .slice name len ref mode lo hi ty e =>
    let targets := st.targetsOf st.nodes.length ref
    st.fresh name && st.fresh len && name != len && st.readsVal ref && [lo, hi].all st.readsVal &&
      st.termReadsValues (st.canonTerm e) && !targets.isEmpty && st.placesKnown ref &&
      targets.all fun t => st.sliceFormed ref mode ty t && (st.rootVer t.root).isSome
  | .entries name len map set ty e =>
    let targets := st.targetsOf st.nodes.length map
    st.fresh name && st.fresh len && name != len && st.readsVal map && st.readsVal set &&
      st.termReadsValues (st.canonTerm e) && !targets.isEmpty && st.placesKnown map &&
      (st.placesKnown set && st.entriesFormed map set ty) &&
      targets.all fun t => !t.capture.isRun && (st.rootVer t.root).isSome
  | .declare _ root v ver => st.fresh ver && st.placementFresh root && st.readsVal v
  | .write root place w ver =>
    st.fresh ver && st.capturePath root place && st.writeReads w &&
      (match place, w with
       | [], .value x => (st.versionType root []).any fun ty => (st.tyOf (st.canon x)).any (σ.sameTy ty)
       | _, _ => true) &&
      (((st.projectionOf root).isNone || (match place with | .index _ :: _ => true | _ => false)) &&
        st.writtenKept root) &&
      st.formalsRooted
  | .through ref place w ver =>
    let targets := st.targetsOf st.nodes.length ref
    st.readsVal ref && !targets.isEmpty && st.writeReads w &&
      targets.all (fun t =>
        (if t.capture == .plain then st.capturePath t.root (t.path ++ place)
         else st.capturePath t.root t.path && (t.capture.below ++ place).subscripts.all st.readsVal &&
          (((st.tyOf (st.canon ref)).bind σ.referent).bind (pathTy σ · place)).isSome) &&
        ((!t.capture.isRun || st.offsetHeld t place) && t.written)) &&
      ((List.range targets.length).all fun i =>
        st.fresh (ver ++ "#" ++ toString i) && st.fresh (ver ++ "?" ++ toString i)) &&
      st.formalsRooted && st.placesKnown ref
  | .branch c _ _ => st.readsVal c
  | .arm s arms _ _ =>
    st.readsVal s && arms.all fun p =>
      match p with
      | .literal t => st.termReadsValues t
      | _ => true
  | .atomic root ver ty _ =>
    let read := versionReadName ver []
    st.fresh ver && st.placementFresh root &&
      !st.has read && (st.aliases.lookup read).isNone &&
      (σ.carries ty).all fun c => (State.atomicInvariant? σ ty read c).isSome
  | .binder x upper _ _ => (st.names.lookup x).isSome && (st.names.lookup upper).isSome && st.bindingsApart [x, upper]
  | .leave root => (st.rootVer root).isSome && writableRoot root

namespace State

variable {σ : StateSetting}

/-- Whether a list of acts is formed, each in the state the acts before it
leave. -/
def actsFormed (st : State σ) : List (Act σ) → Bool
  | [] => true
  | a :: as => a.formedIn st && (st.perform a).actsFormed as

end State

/-- Whether a list has no element twice. -/
def noRepeat {α : Type} [BEq α] : List α → Bool
  | [] => true
  | x :: xs => !xs.contains x && noRepeat xs

/-- Whether each node of a list reads only nodes after it, the older ones. -/
def readsOlder {σ : StateSetting} : List (SNode σ) → Bool
  | [] => true
  | n :: older => n.reads.all (fun y => older.any (·.name == y)) && readsOlder older

/-- Whether a node with a name of the form `valuesFor` gives a read is the
read of a version along a path, named by them. -/
def readNamed {σ : StateSetting} (n : SNode σ) : Bool :=
  !n.name.startsWith "v " ||
    match n.kind with
    | .val (.read ver p) => n.name == versionReadName ver p
    | _ => false

namespace State

variable {σ : StateSetting}

/-- A current version must already exist, since a later allocation of
its name would change the root's content. A branch expands a row's
operands and a whole read reuses a stored value directly. Both can put
these names in facts, so they must name values. The branch states an operand
of a truth row as a relation, so it has the truth type, and a comparison row as
the comparison of its operands, so they have one type. A reusable read, including
one occupying its canonical name, must carry the selected type; that of an
element of a run has the type its reference gives an element. -/
def nodeKinds (st : State σ) : Bool :=
  st.roots.all (fun rv => st.isVer rv.2) &&
    st.nodes.all fun n => match n.kind with
      | .val (.row r args) => args.all st.isVal && st.operandTypes r args
      | .val (.construct _ fields) => fields.all fun f => st.isVal f.2
      | .ver (.value x) => st.isVal x && (st.tyOf x).any (σ.sameTy n.ty)
      | .val (.read ver path) =>
        st.isVer ver && ((st.tyOf ver).bind fun ty => pathTy σ ty path).any fun ty => σ.sameTy ty n.ty
      | .val (.refRead reads _) => reads.all fun r =>
        st.isVer r.version && (r.source.isSome ||
          ((st.tyOf r.version).bind fun ty => pathTy σ ty r.path).any (σ.sameTy n.ty))
      | _ => true

-- spec STATE-1 59f4085a10290ab4
/-- A state is well formed when its nodes' names are distinct, each node
reads only older nodes, roots name versions, row operands, a construction's
fields and the operand of a `.value` version name values, a truth row's operands of the
truth type and a comparison row's of one type (`nodeKinds`), no node
has the name of a named const, each fact
reads only values of the state, named consts and its own bound variables,
each bound variable where a binder before the read binds it
(`Stated.scoped`), a node whose name has the form `valuesFor` gives a
read is that read, and a formal's capture refers to a value of the type its
referent's root has. Every statement of part L8 over a state takes it. A fact
reads a named const by its name, so a node of that name, in this state or
in a later one, would make the fact read the node instead; and a range read
of a bound variable no binder has bound yet reads the root of its name. -/
def WellFormed (st : State σ) : Bool :=
  noRepeat (st.nodes.map (·.name)) && readsOlder st.nodes &&
    st.nodes.all (fun n => (σ.constant n.name).isNone) &&
    st.facts.all (fun f => st.readsValues f.stated && f.stated.scoped) &&
    ((st.nodeKinds && st.nodes.all readNamed && st.facts.all (fun f => st.routeReads f.route &&
      (f.stated.stable && (f.route.isNone || f.source == .call || f.source == .join || f.source == .row)))) &&
      (st.carried.all (fun c => c.rel.stable && st.readsValues (.rel c.rel)) &&
        noRepeat (st.known.map (·.1)) &&
        (st.aliases.all (fun a => !st.has a.1) &&
          st.known.all fun (r, d) => !(st.names.any (·.2 == r)) &&
            st.isVer (entryVerName r) && st.isVal d.capture &&
            ((st.tyOf d.capture).bind σ.referent).any fun ty =>
              (st.tyOf (entryVerName r)).any (σ.sameTy ty))))

end State

end Kernel
