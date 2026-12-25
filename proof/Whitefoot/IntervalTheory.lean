import Whitefoot.StateJoin

/-!
# A stand-in for the one derivation, for part L8's fixtures

Part L8's settings take DER-1's theory step as `theoryContra` and its least
bound as `theorySup`, and its rules ask the one derivation whether a state is
contradictory and whether an obligation is derived (`derives`, part L9's).
Part L9's derivation reads its own literals, and the normalization from part
L7's relations to them is an item of its own
(`research/investigations/spec-redesign/LEAN-L9.md`), so until it exists the
fixtures of part L8 (`States.lean`, `SourceStates.lean`) use this stand-in.
The second whole program (`SecondCaseState.lean`) uses it too, until the
derivation that replaces it exists (#1205).

Its theory step writes each comparison as bounds `e <= 0` (`Rel.asBounds`),
gives each atom the interval its one-atom bounds give, and finds a set
contradictory when an interval is empty or when a bound of several atoms, or
of none, cannot hold anywhere in the box those intervals make. Its least
bound of a form is the least `c` for which `F >= c + 1` is so contradictory,
which `TheorySup` asks of it, found by halving between the form's least and
greatest value over the box. Its derivation derives an obligation when the
state's facts with no condition, bounds common to the versions a read can
select, its literal values' equalities with their constants and its
constructions' fields' with what they were given, the fields the obligation
reads of a version with what was last written there, with the obligation's
premises, are contradictory with the negation of each of the obligation's
conjuncts, or contradictory alone; it derives no `defined` obligation but
that of a measure of a name, or of the referent of a reference parameter,
whose type has that measure, that of an element of an array whose type fixes
its length and that of the referent of a reference parameter. It finds less
than DER-1's derivation. For the limits of the checks and the premises on
reads of named goals, see `research/investigations/spec-redesign/LEAN-L8.md`.
It is removed when the fixtures run part L9's derivation.
-/

namespace IntervalTheory

open Kernel

/-- An atom's interval: its least and its greatest value, where a bound gives
one. -/
structure Interval where
  atom : Term
  lo : Option Int := none
  hi : Option Int := none

/-- `a / b` rounded up, for a positive `b`. -/
def ceilDiv (a b : Int) : Int := -((-a) / b)

/-- The greater of two optional lower bounds. -/
def maxLo : Option Int → Option Int → Option Int
  | some a, some b => some (max a b)
  | some a, none => some a
  | none, b => b

/-- The smaller of two optional upper bounds. -/
def minHi : Option Int → Option Int → Option Int
  | some a, some b => some (min a b)
  | some a, none => some a
  | none, b => b

/-- The box with an atom's interval narrowed. -/
def narrow (box : List Interval) (t : Term) (lo hi : Option Int) : List Interval :=
  if box.any (·.atom.beq t) then
    box.map fun i => if i.atom.beq t then { i with lo := maxLo i.lo lo, hi := minHi i.hi hi } else i
  else box ++ [{ atom := t, lo, hi }]

/-- `c * t + k <= 0` bounds `t` above when `c` is positive and below
when it is negative. -/
private def narrowByBound (box : List Interval) (l : Lin) : List Interval :=
  match l.terms with
  | [(t, c)] =>
    if c > 0 then narrow box t none (some ((-l.k) / c))
    else if c < 0 then narrow box t (some (ceilDiv l.k (-c))) none
    else box
  | _ => box

/-- The box given by the bounds on individual atoms. -/
def boxOf (ls : List Lin) : List Interval :=
  ls.foldl narrowByBound []

/-- The least value of a form over a box, where every atom it needs is
bounded on that side. -/
def minOver (box : List Interval) (l : Lin) : Option Int :=
  l.terms.foldl (fun acc (t, c) =>
    acc.bind fun s =>
      let i := box.find? (·.atom.beq t)
      (if c > 0 then i.bind (·.lo) else i.bind (·.hi)).map fun b => s + c * b) (some l.k)

/-- The greatest value of a form over a box, where every atom it needs is
bounded on that side. -/
def maxOver (box : List Interval) (l : Lin) : Option Int :=
  l.terms.foldl (fun acc (t, c) =>
    acc.bind fun s =>
      let i := box.find? (·.atom.beq t)
      (if c > 0 then i.bind (·.hi) else i.bind (·.lo)).map fun b => s + c * b) (some l.k)

/-- Whether a list of bounds is contradictory: an atom's interval is empty,
or a bound of other than one atom is above 0 everywhere in the box. -/
def contraLins (ls : List Lin) : Bool :=
  let box := boxOf ls
  box.any (fun i =>
    match i.lo, i.hi with
    | some a, some b => decide (a > b)
    | _, _ => false) ||
  ls.any fun l =>
    l.terms.length != 1 &&
      match minOver box l with
      | some m => decide (m > 0)
      | none => false

/-- The stand-in theory step over relations. -/
def contra (σ : RelSetting) (fs : List Rel) : Bool :=
  contraLins (fs.flatMap (Rel.asBounds σ))

/-- The least `c` in `(a, b]` for which `test` holds, `test` being false at
`a`, true at `b` and monotone. -/
def search (test : Int → Bool) : Nat → Int → Int → Int
  | 0, _, b => b
  | n + 1, a, b =>
    if b - a ≤ 1 then b
    else
      let m := (a + b) / 2
      if test m then search test n a m else search test n m b

/-- The stand-in's least bound of a form: none where the relations are
contradictory alone or the form is unbounded over their box. -/
def sup (σ : RelSetting) (fs : List Rel) (F : Term) : Option Int :=
  let ls := fs.flatMap (Rel.asBounds σ)
  if contraLins ls then none
  else
    match Term.lin σ F with
    | none => none
    | some l =>
      let box := boxOf ls
      match minOver box l, maxOver box l with
      | some lo, some hi => some (search (fun c => contra σ (atLeastNext F c :: fs)) 256 (lo - 1) hi)
      | _, _ => none

/-- A comparison's negation, where it is one. -/
def negation : Rel → Option Rel
  | .cmp .lt a b => some (.cmp .ge a b)
  | .cmp .le a b => some (.cmp .gt a b)
  | .cmp .gt a b => some (.cmp .le a b)
  | .cmp .ge a b => some (.cmp .lt a b)
  | .cmp .ne a b => some (.cmp .eq a b)
  | _ => none

/-- Missing inputs leave a premise unavailable. A supported premise
is checked by the same traversal as a published fact. -/
def relsOf (σ : StateSetting) (m : ReadMap) (ss : List Stated) : Option (List Rel) :=
  ss.mapM fun s => do
    let .rel r ← s.checkedValues σ m | none
    return r

/-- Each integer literal value of a state as an equality with its literal:
the derivation reads a literal value as the constant it is
(`State.termOf`). -/
def litRels {σ : StateSetting} (st : State σ) : List Rel :=
  st.nodes.filterMap fun n =>
    match n.kind with
    | .val (.lit (.int b s z)) => some (.cmp .eq (.name n.name) (.lit b s z))
    | _ => none

/-- Each field of a value a construction made as an equality with the value it
was given for the field [TYPE-5]. -/
def fieldRels {σ : StateSetting} (st : State σ) : List Rel :=
  st.nodes.flatMap fun n =>
    match n.kind with
    | .val (.construct _ fields) => fields.filterMap fun
      | (.field f, x) => some (.cmp .eq (.field (.name n.name) f) (st.termOf x))
      | _ => none
    | _ => []

/-- The relations whose conjunction a relation is. -/
def conjuncts : Rel → List Rel
  | .truth2 .band a b => conjuncts a ++ conjuncts b
  | r => [r]

/-- The value a path selects in a value: the value itself, or the one a
construction was given for the path's first field, and on below it. -/
def constructedAt {σ : StateSetting} (st : State σ) : SPath → String → Option String
  | [], x => some x
  | s :: rest, x =>
    match st.node? (st.canon x) with
    | some ⟨_, .val (.construct _ fields), _⟩ => (fields.lookup s).bind (constructedAt st rest)
    | _ => none

/-- Find the value written at the read's path, or below it by a
construction, following version inputs fixed by the selection. At an
unresolved version, use an existing read. -/
def readTerm {σ : StateSetting} (st : State σ) (path : SPath) (cond : Cond)
    (selector : Option TargetChoice) (namedRead : String → Option Term) : Nat → String → Option Term
  | 0, _ => none
  | fuel + 1, version =>
    let follow := readTerm st path cond selector namedRead fuel
    let resolved := match st.node? version with
      | some ⟨_, .ver (.value x), _⟩ => (constructedAt st path x).map st.termOf
      | some ⟨_, .ver (.write _ written (.value x)), _⟩ =>
        if written.isPrefixOf path then (constructedAt st (path.drop written.length) x).map st.termOf else none
      | some ⟨_, .ver (.joined j ins), _⟩ => do
        let choice ← cond.find? (·.join == j)
        (ins[choice.input]?).bind follow
      | some ⟨_, .ver (.cond c choice updated old), _⟩ =>
        if c.all cond.contains && (choice.isNone || choice == selector) then follow updated
        else if c.any fun w => cond.any fun r => w.join == r.join && w.input != r.input then follow old
        else none
      | _ => none
    resolved <|> namedRead version

def namedRead {σ : StateSetting} (st : State σ) (path : SPath) (version : String) : Option Term :=
  st.nodes.findSome? fun n =>
    match n.kind with
    | .val (.read ver p) => if ver == version && p == path then some (.name n.name) else none
    | _ => none

def termBounds (σ : StateSetting) (box : List Interval) (term : Term) : Option (Int × Int) := do
  let affine ← Term.lin σ.toRelSetting term
  return ((← minOver box affine), (← maxOver box affine))

def alternativeBounds (σ : StateSetting) (st : State σ) (box : List Interval)
    (r : RefRead) : Option (Int × Int) := do
  guard r.source.isNone
  let term ← readTerm st r.path r.target.cond r.target.choice (namedRead st r.path) st.nodes.length r.version
  let selected := st.facts.filterMap fun f =>
    if f.cond.isEmpty || f.route.isSome || !(f.cond.all r.target.cond.contains) then none
    else match f.stated with
      | .rel rel => some rel
      | _ => none
  let box := (selected.flatMap (Rel.asBounds σ.toRelSetting)).foldl narrowByBound box
  termBounds σ box term

/-- A read present on all paths is bounded by the interval containing
each alternative's interval. An element of a run has none here, its offset
being one of the run and not of its version. Visit older reads first so a write that
copies a read can use its bound. Keep these bounds local to the query. -/
def readRels (σ : StateSetting) (st : State σ) (facts : List Rel) : List Rel :=
  let initial := boxOf (facts.flatMap (Rel.asBounds σ.toRelSetting))
  let (_, rels) := st.nodes.reverse.foldl (fun acc n =>
    let (box, rels) := acc
    let interval := match n.kind with
      | .val (.read ver path) => do
        guard (st.readPlain n.name)
        let olderRead := fun input => if input == ver then none else namedRead st path input
        let term ← readTerm st path [] none olderRead st.nodes.length ver
        termBounds σ box term
      | .val (.refRead reads _) => do
        guard (st.readPlain n.name)
        let (first :: rest) ← reads.mapM (alternativeBounds σ st box) | none
        return rest.foldl (fun (a, b) (x, y) => (min a x, max b y)) first
      | _ => none
    match interval with
    | some (lo, hi) =>
      let value := Term.name n.name
      let lower := Rel.cmp .le (.lit 128 true lo) value
      let upper := Rel.cmp .le value (.lit 128 true hi)
      (narrow box value (some lo) (some hi), upper :: lower :: rels)
    | none => acc) (initial, [])
  rels.reverse

/-- The name a term selects fields of, with the fields' path. -/
def fieldPath : Term → Option (String × SPath)
  | .name x => some (x, [])
  | .field t f => (fieldPath t).map fun (x, path) => (x, path ++ [.field f])
  | _ => none

/-- Each field a relation reads of a value a version was read for, as an
equality with what was last written there: a write of the field, or of a
constructed value above it, fixes the field and leaves the value read a value
of its own [STATE-3]. -/
def partRels {σ : StateSetting} (st : State σ) (rs : List Rel) : List Rel :=
  (rs.flatMap Rel.reads).filterMap fun t => do
    let (x, below) ← fieldPath t
    guard !below.isEmpty
    let some ⟨_, .val (.read ver path), _⟩ := st.node? (st.canon x) | none
    let written ← readTerm st (path ++ below) [] none (fun _ => none) st.nodes.length ver
    return .cmp .eq t written

/-- Whether the stand-in derives a goal with premises in a state. A state has
no version of a root's entry content to give a read at entry, so such a read
has no value and the goal is not derived; `entryVers` lets a fixture name one. -/
def goal (σ : StateSetting) (st : State σ) (ps : List Stated) (g : Stated)
    (entryVers : String → Option String := fun _ => none) : Bool :=
  let names := (g.names ++ ps.flatMap Stated.names).eraseDups
  let (st', m) := st.valuesFor names (entryVers := entryVers) (requests := some ((g :: ps).flatMap Stated.readUses))
  match relsOf σ m ps, g.checkedValues σ m with
  | some premises, some (.rel r) =>
    -- Independent inputs have DER-1 type ranges, even when no
    -- unconditional fact about the whole referent is published.
    let ranges := rangeRels σ st' (m.inputs.map (·.name))
    let facts := litRels st' ++ fieldRels st' ++ partRels st' (r :: premises) ++ st'.plainRels ++ ranges ++ premises
    let facts := facts ++ readRels σ st' facts
    σ.theoryContra facts || (conjuncts r).all fun r => (negation r).any fun n => σ.theoryContra (n :: facts)
  | _, _ => false

/-- The type of a name in scope or of the referent it selects. -/
def baseTy (σ : StateSetting) (st : State σ) : Term → Option σ.Ty
  | .name x => ((st.names.lookup x).bind st.rootVer).bind st.tyOf
  | .deref (.name x) => (baseTy σ st (.name x)).bind σ.referent
  | _ => none

/-- What the state records of the reference parameter `x` where it still holds
what its argument gave: the referent it was passed is valid through the call. -/
def passedReferent {σ : StateSetting} (st : State σ) (x : String) : Option FormalReads :=
  if (st.names.lookup x).bind st.rootVer == some (entryVerName x) then st.formal? (referentName x) else none

/-- The stand-in derivation. -/
def derives (σ : StateSetting) (st : State σ) : Obligation → Bool
  | .holds _ _ s _ => goal σ st [] s
  | .routed _ _ s => goal σ st [] s
  | .entails ps g => goal σ st ps g
  | .defined _ _ (.measure (.name x) m) =>
    let (st', rm) := st.valuesFor [x]
    match rm.name x with
    | some v => ((st'.tyOf v).map fun ty => σ.hasMeasure ty m).getD false || σ.theoryContra st'.plainRels
    | none => false
  | .defined _ _ (.index base i) =>
    -- An element of a base whose type fixes its length, at an offset that is
    -- a name in scope or a literal.
    let plain := match i with
      | .name _ | .lit .. => true
      | _ => false
    match (baseTy σ st base).bind fun ty => fixedLen σ ty base with
    | some n => plain && goal σ st [] (.rel (.cmp .le (.lit 64 false 0) i)) && goal σ st [] (.rel (.cmp .lt i n))
    | none => false
  | .defined _ _ (.deref (.name x)) =>
    (passedReferent st x).isSome
  | .defined _ _ (.measure (.deref (.name x)) m) =>
    (passedReferent st x).any fun d => (baseTy σ st (.deref (.name x))).any fun ty =>
      σ.hasMeasure (if d.mode.isSome then σ.projectionTy ty else ty) m
  | .defined _ _ _ => false
  | .scopedDefined .. => false

end IntervalTheory
