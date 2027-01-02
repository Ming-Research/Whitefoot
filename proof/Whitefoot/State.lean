module

public import Whitefoot.StateSetting
public import Whitefoot.Places

/-!
# The state and its meaning (STATE-1, STATE-3)

The states and what they describe fill part L7's `Derivation`
(`stateDerivation`).

A state at a program point names its values and versions as nodes, gives
each root a version, says which root each name in scope reads, and holds
facts, each a relation of chapter 10 over the names of values with the
condition over the branches taken under which it holds. Its meaning is a
valuation for each arrival: the content of each version with no cases, each
value of its own, the input each join took, and the place of each root.
Under it each node has one content (`evalAll`), a value's only where it lies
in its type's range; each root holds its version's content, a value of the
version's type, in the arrival's store; and each fact whose condition holds
is true in the frame that binds each value's name to its content, or to the
least value of its type's range where it has none (`frameOf`), read with
part L7's meaning, a fact of a value's type naming a value with a content.
-/

@[expose] public section


namespace Kernel

-- spec STATE-2 c56a9666fae18916
-- spec STATE-2 953d76235c5d08e6
-- spec STATE-2 333a951f2f75fcfe
/-- The rows of STATE-2's table, the sources of facts. Each fact carries the
row it entered by; the definition that forms a row's fact admits it at the
point or on the edge the row's second column names, and nowhere else. -/
inductive FactSource where
  | type
  | measure
  | row
  | branch
  | arm
  | atomic
  | entry
  | formation
  | constant
  | join
  | header
  | call
  | invariant
  deriving DecidableEq, Repr

/-- Every source, in the table's order. -/
def FactSource.all : List FactSource :=
  [.type, .measure, .row, .branch, .arm, .atomic, .entry, .formation, .constant, .join, .header,
   .call, .invariant]

/-- A source as a report names it. -/
def FactSource.text : FactSource → String
  | .type => "a value's type"
  | .measure => "a read of a measure"
  | .row => "an application of an operation table row"
  | .branch => "a branch's condition"
  | .arm => "a selection's arm"
  | .atomic => "an atomic statement"
  | .entry => "a function's entry"
  | .formation => "a reference's formation"
  | .constant => "a read of a constant"
  | .join => "a join"
  | .header => "a loop header"
  | .call => "a call"
  | .invariant => "a local invariant"

/-- The exit length occurrence of a row that places or takes one element at an
end of one window. The target records the original version and capture. The two
mapped window names are values, distinct from the versions used to justify their
selection. `front` says the row works at the front. -/
structure BackExit where
  target : TableTarget
  postVersion : String
  entryName : String
  exitName : String
  result : String
  placed : Option String
  front : Bool := false
  deriving DecidableEq

namespace BackExit

/-- The operation table row the occurrence belongs to. -/
def row (d : BackExit) : String := endRow d.front d.placed.isSome

/-- PRE-1 fixes both the orientation of the equation and the increment. -/
def lengthEquation (d : BackExit) (initial current : Term) : Stated :=
  let before := Term.measure initial "len"
  let after := Term.measure current "len"
  let one := Term.lit 64 false 1
  match d.placed with
  | none => .rel (.cmp .eq (.add after one) before)
  | some _ => .rel (.cmp .eq after (.add before one))

def writtenLength (d : BackExit) (p : String) : Stated :=
  d.lengthEquation (.deref (.entry (.name p))) (.deref (.name p))

def lengthClause (d : BackExit) : Stated :=
  d.lengthEquation (.name d.entryName) (.name d.exitName)

/-- The written postcondition that a row keeps the window's capacity. A front
row's effect row writes the whole window, so this clause says so for it. -/
def keptCapacity (p : String) : Stated :=
  .rel (.cmp .eq (.measure (.deref (.name p)) "cap") (.measure (.deref (.entry (.name p))) "cap"))

end BackExit

-- spec STATE-1 59f4085a10290ab4
/-- A fact: a relation of chapter 10 over the names of the state's values,
the condition over the branches taken under which it holds, and the row of
STATE-2 it entered by. `id` is the fact's own name, by which a join tells a
fact that every input holds from one that one input adds. -/
structure Fact where
  id : String
  cond : Cond
  stated : Stated
  source : FactSource
  /-- Result value and required variant, tested before even the first bound. -/
  route : Option (String × String) := none
  /-- A check on the mapped exit length of this written postcondition. -/
  backExit : Option BackExit := none
  /-- The protected occurrence can only belong to its own written
  return equation. This witness is erased, including at a join. -/
  exitClause : (∀ d, backExit = some d → source = .call ∧ route = none ∧ stated = d.lengthClause) := by
    intro d h
    cases h

theorem Fact.noExit {f : Fact} (other : f.source ≠ .call) : f.backExit = none := by
  cases h : f.backExit with
  | none => rfl
  | some d => exact (other (f.exitClause d h).1).elim

def Fact.plain (f : Fact) : Bool := f.cond.isEmpty && f.route.isNone

def routeTest (x variant : String) : Stated := .rel (.isV (.name x) false variant)

def Fact.Selected (fact : Fact) {σ : RelSetting} (f : RelFrame σ) : Prop :=
  match fact.route with
  | none => True
  | some (x, v) => Holds σ f (routeTest x v)

def Fact.selectedAt (fact : Fact) {σ : RelSetting} (f : RelFrame σ) : Bool :=
  fact.route.all fun (x, v) => decideStated σ f (routeTest x v)

/-- A form a join carries [STATE-4], `F <= k` over the state's values: no
fact, which only a later join whose fork the carrying join dominates reads.
`id` is the form's own name, by which a join tells a form that every input
carries. -/
structure CarriedForm where
  id : String
  rel : Rel

/-- What a node is: a value or a version. -/
inductive NodeKind where
  | val (v : SVal)
  | ver (v : Ver)
  deriving DecidableEq

/-- A node of a state: a value or a version, by its name, with its type. -/
structure SNode (σ : StateSetting) where
  name : String
  kind : NodeKind
  ty : σ.Ty

-- spec STATE-1 59f4085a10290ab4
-- spec STATE-3 18d539ec46601c5f
/-- The state at a program point. `nodes` are its values and versions,
newest first, each naming only older ones; `roots` gives each root
[EXEC-2] its version; `names` gives each name a relation at the point may
read the root it reads, so a name declared again in an inner block reads
another root; `aliases` names a value again where STATE-3 makes two values
one, the second name standing for the first; `facts` are its facts, in the
order they entered; `joins` says, for each join a fact's condition may
name, the inputs that were not left out, under the condition its join is
reached on [STATE-4]; `known` gives each reference parameter's referent
the paths at or below it that its function's effect row and relations name
[STATE-6]; and `carried` holds the forms that the joins dominating the point
carry, which are no facts [STATE-4]. Along one path facts are only added: no
transfer removes one. -/
structure State (σ : StateSetting) where
  nodes : List (SNode σ) := []
  roots : List (String × String) := []
  names : List (String × String) := []
  aliases : List (String × String) := []
  facts : List Fact := []
  joins : List (Cond × String × List Nat) := []
  known : List (String × FormalReads) := []
  carried : List CarriedForm := []

namespace State

variable {σ : StateSetting}

/-- The node of a name. -/
def node? (st : State σ) (x : String) : Option (SNode σ) :=
  st.nodes.find? (·.name == x)

/-- Whether a name is a node. -/
def has (st : State σ) (x : String) : Bool :=
  (st.node? x).isSome

/-- The type of a node. -/
def tyOf (st : State σ) (x : String) : Option σ.Ty :=
  (st.node? x).map (·.ty)

/-- The value a name stands for: itself, or the value it is one with. -/
def canon (st : State σ) (x : String) : String :=
  (st.aliases.lookup x).getD x

/-- The state with a new node, unless the name is one already. -/
def addNode (st : State σ) (name : String) (k : NodeKind) (ty : σ.Ty) : State σ :=
  if st.has name then st else { st with nodes := { name, kind := k, ty } :: st.nodes }

/-- The state with `name` standing for the value `x`. -/
def alias (st : State σ) (name x : String) : State σ :=
  if name == x || st.has name then st else { st with aliases := (name, st.canon x) :: st.aliases }

/-- The version a root has. -/
def rootVer (st : State σ) (r : String) : Option String :=
  st.roots.lookup r

/-- The state with a root at a version. -/
def setRoot (st : State σ) (r ver : String) : State σ :=
  { st with roots := (r, ver) :: st.roots.filter (·.1 != r) }

/-- The state with a fact, unless a fact of that name is in it already. -/
def addFact (st : State σ) (id : String) (c : Cond) (s : Stated) (src : FactSource)
    (route : Option (String × String) := none) (backExit : Option BackExit := none)
    (exitClause : ∀ d, backExit = some d → src = .call ∧ route = none ∧ s = d.lengthClause := by
      intro d h
      cases h) : State σ :=
  if st.facts.any (·.id == id) then st
  else { st with facts := st.facts ++
    [{ id, cond := c, stated := s, source := src, route, backExit, exitClause }] }

/-- Publish an already constructed fact under the same first-id rule. -/
def publishFact (st : State σ) (f : Fact) : State σ :=
  st.addFact f.id f.cond f.stated f.source f.route f.backExit f.exitClause

/-- The state with a form a join carries, unless a form of that name is in
it already. -/
def carry (st : State σ) (id : String) (r : Rel) : State σ :=
  if st.carried.any (·.id == id) then st
  else { st with carried := st.carried ++ [{ id, rel := r }] }

/-- The term a value is in a relation: an integer literal as itself, so that
a fact over it reads the constant, and any other value by its name. -/
def termOf (st : State σ) (x : String) : Term :=
  match st.node? (st.canon x) with
  | some ⟨_, .val (.lit (.int b s z)), _⟩ => .lit b s z
  | _ => .name (st.canon x)

/-- Whether a name is a value of the state. -/
def isVal (st : State σ) (x : String) : Bool :=
  match st.node? x with
  | some ⟨_, .val _, _⟩ => true
  | _ => false

/-- Whether a name is a version of the state. -/
def isVer (st : State σ) (x : String) : Bool :=
  match st.node? x with
  | some ⟨_, .ver _, _⟩ => true
  | _ => false

end State

/-- The names of the nodes a node's content is computed from: its operands,
the version a read or a measure reads, each subscript of a path it walks, and
the versions a version is made of. -/
def SNode.reads {σ : StateSetting} (n : SNode σ) : List String :=
  match n.kind with
  | .val .own => []
  | .val (.lit _) => []
  | .val (.row _ args) => args
  | .val (.construct _ fields) => fields.map (·.2)
  | .val (.read ver path) => ver :: path.subscripts
  | .val (.refRead reads _) => reads.flatMap RefRead.operands
  | .val (.slot ver src path) => ver :: src.ref :: (src.projection.toList ++ path.subscripts)
  | .val (.projection ver src) => ver :: src.ref :: src.projection.toList
  | .val (.extent ref) => [ref]
  | .val (.measure x _) => [x]
  | .val (.checkedMeasure x y _) => [x, y]
  | .val (.guarded ts src) => (ts.flatMap fun t => choiceReads t.choice) ++ src.toList
  | .val (.summary ts) | .val (.ref ts) => ts.flatMap fun t => t.ver :: (t.path.subscripts ++ t.operands)
  | .val (.handed call) => call.reads
  | .ver .base => []
  | .ver (.value x) => [x]
  | .ver (.write old place w) =>
    old :: (place.subscripts ++
      (match w with
       | .value x => [x]
       | _ => []))
  | .ver (.slots old src path w) =>
    old :: src.ref :: ((src.projection.toList ++ path.subscripts) ++
      (match w with | .value x => [x] | _ => []))
  | .ver (.region old before src row) =>
    old :: before :: src.ref :: (src.projection.toList ++ row.positions)
  | .ver (.stored old call _ t) => old :: (call.reads ++ t.reads)
  | .ver (.cond _ choice chosen other) => chosen :: other :: choiceReads choice
  | .ver (.joined _ ins) => ins
  | .ver (.header entering _ _) => [entering]

/-- The roots whose places a node's content reads: each target's root of a
reference, a summary or a table row's operand, and a range source's root, a
read's of an element of a run among them. -/
def SNode.placeRoots {σ : StateSetting} (n : SNode σ) : List String :=
  match n.kind with
  | .val (.summary ts) | .val (.ref ts) => ts.map (·.root)
  | .val (.refRead reads _) => reads.flatMap fun r => (r.source.map (·.root)).toList
  | .val (.slot _ src _) | .val (.projection _ src) => [src.root]
  | .ver (.slots _ src _ _) | .ver (.region _ _ src _) => [src.root]
  | .val (.handed call) => call.targets.map (·.src.root)
  | .ver (.stored _ call _ t) => t.src.root :: call.targets.map (·.src.root)
  | _ => []

/-- The roots whose places some node of a state reads, a root a scope end
took out of `roots` among them. -/
def State.nodeRoots {σ : StateSetting} (st : State σ) : List String :=
  st.nodes.flatMap SNode.placeRoots

/-- The name of a parameter's root at entry, and of its version there. -/
def entryVerName (x : String) : String := "entry " ++ x

/-- A valuation of a state's symbolic values for one arrival: the content of
each version with no cases, each value of its own (a header version's own
content, and the content an effect write leaves, among them), the input
each join took, and the place in the store of each root. -/
structure SValuation where
  base : String → Option Owned
  own : String → Option Held
  took : String → Option Nat
  place : String → Option Place

/-- A fresh name denotes either a value of its own or a base version
such as the first read of a constant. Only owned contents can supply
a base version. A failed selection supplies no content. -/
def SValuation.supply (v : SValuation) (batch : List (String × Option Held)) : SValuation :=
  { v with
    own := fun x => (batch.lookup x).getD (v.own x)
    base := fun x => match batch.lookup x with
      | none => v.base x
      | some (some (.owned w)) => some w
      | some _ => none }

/-- Whether a condition holds under a valuation: each join it names took the
input it names. -/
def SValuation.holds (v : SValuation) (c : Cond) : Bool :=
  c.all fun t => v.took t.join == some t.input

/-- Optional owned contents at a physical slot. A range projection has
one slot for each element of the capture in logical order. -/
def ownedAt (s : Store) (p : Place) : Option Owned :=
  match s.get? p with
  | some (.owned w) => some w
  | _ => none

/-- The owned value a content is, where it is one. -/
def ownedOf : Option Held → Option Owned
  | some (.owned w) => some w
  | _ => none

def projectSlots (s : Store) (es : List Place) : Parts :=
  Parts.ofList (es.map (ownedAt s))

/-- The private representation of the contents selected by a range.
The base's other elements and its layout are absent from this value. -/
def projectRange (s : Store) (es : List Place) : Owned :=
  .agg false 0 (projectSlots s es)

/-- Element type for an existing capture. A keyed selection has no
ordinary slot operation on the map [PRE-1]. -/
def StateSetting.entryElement (σ : StateSetting) (ty : σ.Ty) : Option σ.Ty :=
  σ.rangeCells.bind fun tc => tc.entryView ty

def StateSetting.entriesLength (σ : StateSetting) (ty : σ.Ty) (path : SPath) : Bool :=
  (σ.entryElement ty).isSome && σ.hasMeasure ty "len" && path == [.field "len"]

/-- The readonly number of a keyed selection. Even the empty selection
has this place, at the same depth as a map entry [MSR-1, PRE-1]. -/
structure EntriesWord where
  map : Place
  count : Nat
  keys : List Place
  deriving DecidableEq, Repr

def EntriesWord.place (w : EntriesWord) := w.map.below [Layout.lengths, w.count]
def EntriesWord.value (w : EntriesWord) := Owned.int 64 false w.count
def EntriesWord.held (w : EntriesWord) := Held.ref w.place w.keys

def EntriesWord.ofView (σ : StateSetting) (ty : σ.Ty) (h : Held) (path : SPath) :
    Option EntriesWord := do
  guard (σ.entriesLength ty path)
  let .range ⟨m, none⟩ es ks := h | none
  guard (es.length < 2 ^ 64)
  return ⟨m, es.length, ks⟩

/-- Only a map has the fixed number table. The type of an existing
selection gives its element type even when no key was selected. -/
def EntriesWord.inMap (w : EntriesWord) (v : Owned) : Bool :=
  match v.at? [Layout.lengths] with
  | some (.keyed (.nil (.map true))) => v.at? [Layout.lengths, w.count] == some w.value
  | _ => false

/-- Whether the path avoids descending through keyed storage. Ordinary integer
subscripts in `walkPath` select sequence elements [TYPE-12]. A map entry has a
separate physical slot step in `TypeStep.entry`. -/
def Owned.unmapped (w : Owned) (q : Path) : Bool :=
  (List.range q.length).all fun i =>
    match w.at? (q.take i) with
    | some (.keyed _) => false
    | _ => true

/-- Whether a path's last step selects a part of an aggregate, which holds any
value, and no step leads through a map. A map's entry holds only an `Option`,
so a content that fits a part might not fit an entry (`Sparse.pack`). -/
def Owned.partAt (w : Owned) (q : Path) : Bool :=
  (match w.at? q.dropLast with
   | some (.agg _ _ _) => true
   | _ => false) && w.unmapped q

/-- The type a symbolic path reaches from a type. -/
def pathTy (σ : StateSetting) : σ.Ty → SPath → Option σ.Ty
  | ty, [] => some ty
  | ty, .field f :: rest => (σ.field ty f).bind fun (_, t) => pathTy σ t rest
  | ty, .payload v f :: rest => (σ.payloadField ty v f).bind fun (_, t) => pathTy σ t rest
  | ty, .index _ :: rest => (σ.element ty).bind fun t => pathTy σ t rest

/-- The machine path a symbolic path takes in a value of a type, and the
type it reaches, the subscripts having the integers `idx` gives: a field
its declared part, a payload field its part where the value holds the
variant, a subscript the part TYPE-12's slot map gives. A last step may name
a part that holds no value, which a write fills. -/
def walkPath (σ : StateSetting) (idx : String → Option Int) : Owned → σ.Ty → SPath → Option (Path × σ.Ty)
  | _, ty, [] => some ([], ty)
  | w, ty, .field f :: rest =>
    match σ.field ty f with
    | some (i, ty') =>
      match w.at? [i] with
      | some w' => (walkPath σ idx w' ty' rest).map fun (p, t) => (i :: p, t)
      | none => if rest.isEmpty && decide (i < w.partCount) then some ([i], ty') else none
    | none => none
  | w, ty, .payload vn f :: rest =>
    match σ.variants ty, σ.payloadField ty vn f with
    | some vs, some (i, ty') =>
      if w.tag?.isSome && indexIn vn vs == w.tag? then
        match w.at? [i] with
        | some w' => (walkPath σ idx w' ty' rest).map fun (p, t) => (i :: p, t)
        | none => if rest.isEmpty && decide (i < w.partCount) then some ([i], ty') else none
      else none
    | _, _ => none
  | w, ty, .index x :: rest =>
    match σ.element ty, idx x with
    | some ty', some z =>
      match σ.slot ty w z with
      | some k =>
        let q := σ.toRelSetting.slotPath ty k
        match w.at? q with
        | some w' => (walkPath σ idx w' ty' rest).map fun (p, t) => (q ++ p, t)
        | none =>
          let present := (w.at? (σ.slotsPath ty)).any fun a => decide (k < a.partCount)
          if rest.isEmpty && present then some (q, ty') else none
      | none => none
    | _, _ => none

/-- The parts with `n` further parts behind them, none of which holds a value. -/
def Parts.withRoom (n : Nat) : Parts → Parts
  | .nil => .ofList (List.replicate n none)
  | .vacant r => .vacant (r.withRoom n)
  | .full a r => .full a (r.withRoom n)

/-- The value `w` with the part at `q` that a version's write leaves.
This operation returns none for paths through keyed storage. -/
def Owned.writeAt (w : Owned) (q : Path) (x : Option Owned) : Option Owned :=
  if w.unmapped q then w.setAt q x else none

/-- The value `w` with its part at `q` taken from `post`, all of it where `q`
is the root's own path. -/
def Owned.takePart (post : Owned) (q : Path) (w : Owned) : Option Owned :=
  if q.isEmpty then some post else w.setAt q (post.at? q)

/-- The numbers of an aggregate's parts, or the keys of a map's stored entries. -/
def Owned.partNumbers : Owned → List Nat
  | .agg _ _ ps => List.range ps.length
  | .keyed s => s.keys
  | _ => []

/-- The path to the slot sequence of a value of a type. A captured range is its
own sequence. -/
def slotsBelow (σ : StateSetting) (projected : Bool) (ty : σ.Ty) : Path :=
  if projected then [] else σ.slotsPath ty

/-- The parts of a content that a path names, with their types. A subscript, a
constant one included, stands for any offset, so it names every slot, and no
fact is used to tell two of them apart [STATE-5]. A payload step names a part
only where the content holds the step's variant: a write through one variant
does not change what is read through another, for the enum holds the written
one when it is made, and a change of the variant is a changed place of its
own. -/
def wildParts (σ : StateSetting) : Bool → Option Owned → σ.Ty → SPath → List (Path × σ.Ty)
  | _, _, ty, [] => [([], ty)]
  | _, o, ty, .field f :: rest =>
    match σ.field ty f with
    | some (i, el) => (wildParts σ false (o.bind (·.at? [i])) el rest).map fun x => (i :: x.1, x.2)
    | none => []
  | _, o, ty, .payload vn f :: rest =>
    match σ.variants ty, σ.payloadField ty vn f with
    | some vs, some (i, el) =>
      if (o.bind Owned.tag?).isSome && indexIn vn vs == o.bind Owned.tag? then
        (wildParts σ false (o.bind (·.at? [i])) el rest).map fun x => (i :: x.1, x.2)
      else []
    | _, _ => []
  | projected, o, ty, .index _ :: rest =>
    match σ.element ty, o.bind (·.at? (slotsBelow σ projected ty)) with
    | some el, some slots => slots.partNumbers.flatMap fun k =>
        (wildParts σ false (slots.at? [k]) el rest).map fun x => (slotsBelow σ projected ty ++ k :: x.1, x.2)
    | _, _ => []

/-- What `f` gives for each of the parts of `o` that holds a value, each path
from `o`. -/
def underParts {τ β : Type} (o : Owned) (parts : List (Path × τ)) (f : Path → Owned → τ → List (Path × β)) :
    List (Path × β) :=
  parts.flatMap fun x =>
    match o.at? x.1 with
    | some w => (f x.1 w x.2).map fun y => (x.1 ++ y.1, y.2)
    | none => []

/-- The values at and below `o`, at any depth, with their types: what an
unknown tail may lead to [REF-1, STATE-3, STATE-5]. The steps are those of the types,
the walk is over the value, so a recursive type needs no bound on the depth.
`n` steps suffice where `n` is the size of `o`. -/
def tailValues (σ : StateSetting) : Nat → Bool → Owned → σ.Ty → List (Path × Owned × σ.Ty)
  | 0, _, o, ty => [([], o, ty)]
  | n + 1, projected, o, ty =>
    ([], o, ty) :: ((σ.partSteps ty).map Prod.fst ++ [SStep.index "*"]).flatMap fun s =>
      underParts o (wildParts σ projected (some o) ty [s]) fun _ w t => tailValues σ n false w t

/-- The values at and below the parts of `o` that the path `R` names. -/
def valuesBelow (σ : StateSetting) (projected : Bool) (o : Owned) (ty : σ.Ty) (R : SPath) :
    List (Path × Owned × σ.Ty) :=
  underParts o (wildParts σ projected (some o) ty R) fun q w t => tailValues σ w.size (projected && q.isEmpty) w t

/-- The parts of `o` a changed place's own path names from `o`: the whole slot
sequence where the place ends at a subscript, the word where it is a measure,
and else the parts its path names. A captured range holds its elements alone
[REF-4], so no word of its own is a measure of it. -/
def ChangedPlace.partsFrom (σ : StateSetting) (projected : Bool) (o : Owned) (ty : σ.Ty) (c : ChangedPlace) : List Path :=
  match c.word, c.path.getLast? with
  | some m, _ => if projected && c.path.isEmpty then [] else (wildParts σ projected (some o) ty c.path).flatMap fun x =>
      (((o.at? x.1).bind fun w => σ.measurePath x.2 w m).map (x.1 ++ ·)).toList
  | none, some (.index _) => (wildParts σ projected (some o) ty c.path.dropLast).filterMap fun x =>
      (σ.element x.2).map fun _ => x.1 ++ slotsBelow σ (projected && c.path.dropLast.isEmpty) x.2
  | none, _ => (wildParts σ projected (some o) ty c.path).map (·.1)

/-- The slot sequences of the windows whose measure a changed place's own path
names from `o`. A value of a type without elements has no slot sequence, though
it may store a measure, as a `KeySet` does, and a value that stores no such
measure is no such window, as a captured range is none. -/
def ChangedPlace.roomsFrom (σ : StateSetting) (projected : Bool) (o : Owned) (ty : σ.Ty) (c : ChangedPlace) :
    List Path :=
  match c.word with
  | some m => if projected && c.path.isEmpty then [] else (wildParts σ projected (some o) ty c.path).filterMap fun x =>
      if (σ.element x.2).isSome then
        ((o.at? x.1).bind fun w => σ.measurePath x.2 w m).map fun _ => x.1 ++ σ.slotsPath x.2
      else none
  | none => []

/-- What `f` gives of `o`, or, below an unknown tail, of each value the tail
may lead to. -/
def ChangedPlace.fromEach (σ : StateSetting) (f : Bool → Owned → σ.Ty → List Path) (projected : Bool) (o : Owned)
    (ty : σ.Ty) (c : ChangedPlace) : List Path :=
  match c.above with
  | none => f projected o ty
  | some R => (valuesBelow σ projected o ty R).flatMap fun y =>
      (f (projected && y.1.isEmpty) y.2.1 y.2.2).map (y.1 ++ ·)

/-- The parts of `o` a changed place names. -/
def ChangedPlace.partsIn (σ : StateSetting) (projected : Bool) (o : Owned) (ty : σ.Ty) (c : ChangedPlace) : List Path :=
  c.fromEach σ (fun projected o ty => c.partsFrom σ projected o ty) projected o ty

/-- The slot sequences of the windows whose measure a changed place is. -/
def ChangedPlace.roomsIn (σ : StateSetting) (projected : Bool) (o : Owned) (ty : σ.Ty) (c : ChangedPlace) : List Path :=
  c.fromEach σ (fun projected o ty => c.roomsFrom σ projected o ty) projected o ty

/-- The content `w` with its slot sequence at `q` as long as `h`'s there, the
slots behind its own holding no value, as a growth leaves them. The number of
slots is no value a program reads: the capacity is a word [WIN-1]. Neither is how
its slots are stored, so a sequence keeps its own kind of storage where `h`'s is
another. A sequence with no fewer slots than `h`'s stays as it is, as does one inside
a map. -/
def roomFrom (h w : Owned) (q : Path) : Owned :=
  match w.at? q, h.at? q with
  | some (.agg hp t ps), some (.agg _ t' qs) =>
    if t = t' ∧ ps.length < qs.length ∧ w.unmapped q = true then
      (w.setAt q (some (.agg hp t (ps.withRoom (qs.length - ps.length))))).getD w
    else w
  | _, _ => w

/-- The content `w` with its part at `q` taken from `h`, where `h` holds the
value the part is directly in. The part comes with `h`'s presence. A content
without the part stays as it is, as does one with the part inside a map. -/
def takeFrom (h w : Owned) (q : Path) : Owned :=
  if (h.at? q.dropLast).isSome && w.unmapped q then (h.takePart q w).getD w else w

/-- How a value is stored at its own node: an aggregate's storage kind, tag
and number of parts, and none for a value that has no parts. -/
def Owned.shape : Owned → Option (Bool × Nat × Nat)
  | .agg h t ps => some (h, t, ps.length)
  | _ => none

/-- The shape of the part of a content at a path, where the content has a
value there. -/
def shapeAt (w : Option Owned) (q : Path) : Option (Option (Bool × Nat × Nat)) :=
  (w.bind fun x => x.at? q).map Owned.shape

/-- Whether a write of the part at `q` meets alike a root's version and what
the store holds of the root: every value above the part is an aggregate, of
one shape in both, and the version has the part, which may hold no value. A
version agrees with the store only at what the state observes of the root, so
without this the version could lack a part the store has. -/
def writesAlike (w s : Owned) (q : Path) : Bool :=
  ((List.range q.length).all fun i =>
    shapeAt (some w) (q.take i) == shapeAt (some s) (q.take i) && (shapeAt (some w) (q.take i)).join.isSome) &&
      (q.isEmpty || (w.setAt q none).isSome)

/-- The version `w` with its part at `q` taken from `post`, where the two have
aggregates of one shape above the part. One entry of a call's row can write a
part of an element that another entry's place contains, and the call can leave
that element absent or of another shape. The part is then no place of `post`,
and the version stays as it is: the entry of the element gives it what `post`
holds. In either order of the entries the element is what `post` holds. -/
def takeShared (post w : Owned) (q : Path) : Owned :=
  if writesAlike w post q then (post.takePart q w).getD w else w

-- spec STATE-5 220f88e98b3655f9
/-- The content `o` with the parts of it that a changed place names taken from
`h`, and nothing else [STATE-5]. -/
def overlayPlace (σ : StateSetting) (projected : Bool) (o h : Owned) (ty : σ.Ty) (c : ChangedPlace) : Owned :=
  (c.partsIn σ projected o ty).foldl (takeFrom h) ((c.roomsIn σ projected o ty).foldl (roomFrom h) o)

/-- The content `o` with each changed place taken from `h`, one after another.
Only the outermost selection of a range formal uses its captured order.
The entering root determines this for both the node and the loop premise. -/
def headerOverlay (σ : StateSetting) (projected : Bool) (o h : Owned) (ty : σ.Ty)
    (pats : List ChangedPlace) : Owned :=
  pats.foldl (fun acc c => overlayPlace σ projected acc h ty c) o

/-- Each captured physical place has one path in the backing
version. A formal's projected slots use logical offsets even when
the storage is paged. The slot list of a subrange can start anywhere
within that projection, and a place can lie below one of the enclosing
capture's slots: a part of an element, or an element of a run taken of the
array an element is [REF-4]. -/
def RangeSource.versionPath (src : RangeSource) (base : Option Place)
    (parent : Option Held) (p : Place) : Option Path := do
  match src.projection with
  | none =>
    let b ← base
    guard (b.covers p)
    return p.path.drop b.path.length
  | some _ =>
    let some (.range _ es _) := parent | none
    let q ← es.find? fun q => q.covers p
    return es.idxOf q :: p.path.drop q.path.length

/-- Resolve an offset once, before walking the suffix in the requested
version. The two paths end in the same suffix. As a walked path does
(`walkPath`), the version's path names a part the version has, which may
hold no value. -/
def RangeSource.elementAddress (src : RangeSource) (σ : StateSetting) (idx : String → Option Int)
    (base : Option Place) (parent capture : Option Held) (ty : Option σ.Ty)
    (version : Option Owned) (path : SPath) : Option (Place × Path) := do
  let .index x :: rest := path | none
  let z ← idx x
  guard (0 ≤ z)
  let h ← capture
  let some (.inl p) := derefStep h (.index z.toNat) | none
  let q ← src.versionPath base parent p
  let el ← (ty.bind σ.referent).bind σ.element
  let w ← version
  if rest.isEmpty then
    guard (w.setAt q none).isSome
    return (p, q)
  let child ← w.at? q
  let (tail, _) ← walkPath σ idx child el rest
  return (⟨p.root, p.path ++ tail⟩, q ++ tail)

/-- The same for a path that continues the one place `p` of a reference. -/
def RangeSource.placeAddress (src : RangeSource) (σ : StateSetting) (idx : String → Option Int)
    (base : Option Place) (parent : Option Held) (p : Place) (ty : Option σ.Ty)
    (version : Option Owned) (path : SPath) : Option (Place × Path) := do
  let q ← src.versionPath base parent p
  let el ← ty.bind σ.referent
  let w ← version
  if path.isEmpty then
    guard (q.isEmpty || (w.setAt q none).isSome)
    return (p, q)
  let child ← w.at? q
  let (tail, _) ← walkPath σ idx child el path
  return (⟨p.root, p.path ++ tail⟩, q ++ tail)

/-- The place and the version's path a path below a capture leads to. The
capture is a run, whose offset the path begins with, or a reference to one
place, which the path continues. -/
def RangeSource.address (src : RangeSource) (σ : StateSetting) (idx : String → Option Int)
    (base : Option Place) (parent capture : Option Held) (ty : Option σ.Ty)
    (version : Option Owned) (path : SPath) : Option (Place × Path) :=
  match capture with
  | some (.ref p _) => src.placeAddress σ idx base parent p ty version path
  | _ => src.elementAddress σ idx base parent capture ty version path

/-- Recover a saved scalar from its map, without consulting the variable
that supplied the selection. A projected root still has its entry capture. -/
def EntriesWord.saved (σ : StateSetting) (base : Option Place) (parent : Option Held)
    (ty : Option σ.Ty) (h : Held) : Option EntriesWord := do
  let m ← base
  let t ← ty
  let .ref q ks := h | none
  match parent with
  | some cap =>
    let w ← ofView σ t cap [.field "len"]
    guard (w.map == m && w.held == h)
    return w
  | none =>
    guard (σ.rangeCells.any fun tc => tc.keyed t)
    let [_, n] := q.path.drop m.path.length | none
    let w : EntriesWord := ⟨m, n, ks⟩
    guard (n < 2 ^ 64 && q == w.place)
    return w

/-- A projected version contains only the entries. An owned map instead
contains the fixed table itself. Neither case yields a path for setAt. -/
def RangeSource.numberAtMap (src : RangeSource) (σ : StateSetting) (base : Option Place)
    (parent capture : Option Held) (ty rootTy : Option σ.Ty)
    (version : Option Owned) (path : SPath) : Option EntriesWord := do
  let h ← capture
  let t ← ty
  let root ← rootTy
  let v ← version
  guard (src.projection.isSome == parent.isSome)
  let w ← if path.isEmpty then do
      guard (σ.sameTy t (σ.int 64 false))
      EntriesWord.saved σ base parent rootTy h
    else do
      let w ← EntriesWord.ofView σ t h path
      guard (base == some w.map)
      match parent with
      | some cap => guard (σ.sameTy root t && cap == h)
      | none => guard (σ.rangeCells.any fun tc =>
          tc.keyed root && (tc.elem root).any fun el => (tc.entryView t).any (σ.sameTy el))
      pure w
  guard (if parent.isSome then v.partCount == w.count else w.inMap v)
  return w

/-- The place of the part at a path of a root's version. A range formal's version
lists the elements its reference captured (`parent`), so there the first step says
which of them the part lies in [REF-4]. -/
def partPlace (base : Option Place) (parent : Option Held) (q : Path) : Option Place :=
  match parent, q with
  | none, q => base.map (·.below q)
  | some (.range _ es _), k :: rest => (es[k]?).map (·.below rest)
  | _, _ => none

/-- A captured selection fixes the physical map. Check its declared path
and the corresponding part of the current version before reading the table. A map
below the root, or below an element of a range formal's capture, is a value of its
own there, with its whole table. -/
def RangeSource.numberFor (src : RangeSource) (σ : StateSetting) (base : Option Place)
    (parent capture : Option Held) (ty rootTy : Option σ.Ty)
    (version : Option Owned) (path : SPath) (mapPath : SPath := []) : Option EntriesWord := do
  if mapPath.isEmpty then
    src.numberAtMap σ base parent capture ty rootTy version path
  else do
    guard (src.projection.isSome == parent.isSome)
    let u ← rootTy
    let v ← version
    (wildParts σ parent.isSome version u mapPath).findSome? fun (q, el) =>
      { src with projection := none }.numberAtMap σ (partPlace base parent q) none capture ty (some el) (v.at? q) path

/-- `numberFor`, or, where the path is only a known prefix of the map's own,
as below a cover a header saved, the number of a map the types' steps lead to
below it [REF-1]. The capture says which map it is. -/
def RangeSource.numberUnder (src : RangeSource) (σ : StateSetting) (base : Option Place)
    (parent capture : Option Held) (ty rootTy : Option σ.Ty)
    (version : Option Owned) (path mapPath : SPath) : Option EntriesWord :=
  src.numberFor σ base parent capture ty rootTy version path mapPath <|> do
    guard (src.projection.isSome == parent.isSome)
    let u ← rootTy
    let v ← version
    (valuesBelow σ parent.isSome v u mapPath).findSome? fun (q, w, el) =>
      { src with projection := none }.numberAtMap σ (partPlace base parent q) none capture ty (some el) (some w) path

def RangeSource.number (src : RangeSource) (σ : StateSetting) (base : Option Place)
    (parent capture : Option Held) (ty rootTy : Option σ.Ty)
    (version : Option Owned) (path : SPath) (mapPath : SPath := []) : Option EntriesWord :=
  src.numberUnder σ base parent capture (ty.bind σ.referent) rootTy version path mapPath

/-- Read the immutable version in capture order. Preserve vacant slots
so that absence below one index cannot change any later offset. -/
def RangeSource.contents (src : RangeSource) (base : Option Place)
    (parent capture : Option Held) (version : Option Owned) : Option Owned := do
  let h ← capture
  let some (.inr n) := derefStep h .len | none
  let w ← version
  let paths ← (List.range n).mapM fun i => do
    let some (.inl p) := derefStep h (.index i) | none
    src.versionPath base parent p
  return .agg false 0 (Parts.ofList (paths.map fun p => w.at? p))

/-- A node's content in the contents `evalAll` gives. -/
def contentIn (memo : List (String × Option Held)) (x : String) : Option Held :=
  (memo.lookup x).join

/-- The owned value a name's content is, where it is one. -/
def contentValue (memo : List (String × Option Held)) (x : String) : Option Owned :=
  match contentIn memo x with
  | some (.owned w) => some w
  | _ => none

/-- The selected alternative is fixed at the header, even when the
reference is later copied, projected or used after another write. -/
def choiceHolds (memo : List (String × Option Held)) : Option TargetChoice → Bool
  | none => true
  | some c => (contentIn memo c).isSome

def RefTarget.selected (v : SValuation) (memo : List (String × Option Held)) (t : RefTarget) : Bool :=
  v.holds t.cond && choiceHolds memo t.choice

def activeChoice (v : SValuation) (memo : List (String × Option Held)) (ts : List RefTarget) : Bool :=
  (ts.filter (RefTarget.selected v memo)).length == 1

def RefRead.selected (origin : Option String) (v : SValuation)
    (memo : List (String × Option Held)) (r : RefRead) : Bool :=
  origin == some r.origin && r.target.selected v memo

/-- The integer a name's content is, where it is one: the value a subscript
reads. -/
def contentIndex (memo : List (String × Option Held)) (x : String) : Option Int :=
  match contentValue memo x with
  | some (.int _ _ z) => some z
  | _ => none

/-! ### Where the elements a reference selects lie

A reference to a run, and one a loop's header saved, has the places it was
given. Its target says where they lie: along the target's path in the root's
version, at the offsets of a run's selector (`RefTarget.fits`). -/

/-- Whether an offset of the type's values is the slot it selects, as in each
type a range is formed of. In a ring the slot depends on the content. -/
def slotIsOffset (σ : StateSetting) (ty : σ.Ty) : Bool :=
  σ.rangeCells.any fun tc => (tc.rangeKind ty).isSome

/-- The slot a path in a value of type `ty` starts with. -/
def slotUnder (σ : StateSetting) (ty : σ.Ty) (q : Path) : Option Nat :=
  if (σ.slotsPath ty).isPrefixOf q then q[(σ.slotsPath ty).length]? else none

/-- What is left of the path `q` below a value of type `ty` after the part the
symbolic path names, with the type there, and none where `q` lies elsewhere. A
subscript names the slot of its value where a slot is its offset, and any slot
otherwise, so no content is read. -/
def afterPath (σ : StateSetting) (idx : String → Option Int) : σ.Ty → SPath → Path → Option (σ.Ty × Path)
  | ty, [], q => some (ty, q)
  | ty, .field f :: rest, q =>
    match σ.field ty f, q with
    | some (i, el), j :: q' => if i = j then afterPath σ idx el rest q' else none
    | _, _ => none
  | ty, .payload vn f :: rest, q =>
    match σ.payloadField ty vn f, q with
    | some (i, el), j :: q' => if i = j then afterPath σ idx el rest q' else none
    | _, _ => none
  | ty, .index x :: rest, q =>
    match σ.element ty, slotUnder σ ty q with
    | some el, some k =>
      if slotIsOffset σ ty = true → idx x = some (Int.ofNat k) then
        afterPath σ idx el rest (q.drop ((σ.slotsPath ty).length + 1))
      else none
    | _, _ => none

/-- Where a target's path starts, with the type there and the steps from it:
the place of the target's root, or, where the root is a range formal, the
element the first subscript selects among those the formal's reference
captured (`parent`). -/
def RefTarget.start (t : RefTarget) (σ : StateSetting) (idx : String → Option Int) (base : Option Place)
    (parent : Option Held) (ty : Option σ.Ty) : Option (Place × σ.Ty × SPath) :=
  match t.projection with
  | none =>
    match base, ty with
    | some b, some ty => some (b, ty, t.path)
    | _, _ => none
  | some _ =>
    match parent, t.path, ty.bind σ.element with
    | some (.range _ es _), .index x :: rest, some el =>
      match idx x with
      | some z => if 0 ≤ z then (es[z.toNat]?).map fun q => (q, el, rest) else none
      | none => none
    | _, _, _ => none

/-- What is left of the path of the place `p` below the place the target's
path names, with the type there. -/
def RefTarget.past (t : RefTarget) (σ : StateSetting) (idx : String → Option Int) (base : Option Place)
    (parent : Option Held) (ty : Option σ.Ty) (p : Place) : Option (σ.Ty × Path) :=
  match t.start σ idx base parent ty with
  | some (b, el, path) => if b.covers p then afterPath σ idx el path (p.path.drop b.path.length) else none
  | none => none

/-- The slot of the window at the target's path that the place `p` is. -/
def RefTarget.slotAt (t : RefTarget) (σ : StateSetting) (idx : String → Option Int) (base : Option Place)
    (parent : Option Held) (ty : Option σ.Ty) (p : Place) : Option Nat :=
  match t.past σ idx base parent ty p with
  | some (el, q) => if q.length = (σ.slotsPath el).length + 1 then slotUnder σ el q else none
  | none => none

/-- Whether the place `p` is the one the target's path names or lies below it.
No step from a range formal's root names each element its reference captured. -/
def RefTarget.leadsTo (t : RefTarget) (σ : StateSetting) (idx : String → Option Int) (base : Option Place)
    (parent : Option Held) (ty : Option σ.Ty) (p : Place) : Bool :=
  if t.projection.isSome && t.path.isEmpty then
    match parent with
    | some (.range _ es keys) => es.any (·.covers p) ||
        (t.entriesLength && (EntriesWord.saved σ base parent ty (.ref p keys)).isSome)
    | _ => false
  else (t.past σ idx base parent ty p).isSome

/-- Whether the place `p`, which the target's path leads to, lies in a slot of
the storage that path names, where that has elements. The path a header gives a
run ends at or above the storage of the run, so an element of the run lies in a
slot there. -/
def RefTarget.inSlot (t : RefTarget) (σ : StateSetting) (idx : String → Option Int) (base : Option Place)
    (parent : Option Held) (ty : Option σ.Ty) (p : Place) : Bool :=
  match t.past σ idx base parent ty p with
  | some (el, q) => (σ.element el).isNone || (slotUnder σ el q).isSome
  | none => true

/-- The parts of `o` at and below those that the path `R` names, each of which
the types' steps lead to. A part need not hold a value: the last step may lead
to a vacant one, as the steps of a path do (`wildParts`). -/
def partsBelow (σ : StateSetting) (projected : Bool) (o : Owned) (ty : σ.Ty) (R : SPath) : List (Path × σ.Ty) :=
  wildParts σ projected (some o) ty R ++ (valuesBelow σ projected o ty R).flatMap fun y =>
    ((σ.partSteps y.2.2).map Prod.fst ++ [SStep.index "*"]).flatMap fun s =>
      (wildParts σ (projected && y.1.isEmpty) (some y.2.1) y.2.2 [s]).map fun x => (y.1 ++ x.1, x.2)

/-- Whether the path `q` of a content of type `ty` leads to a place of the type
`at_` that a header's location names: along the location's shape, where each
subscript names a slot and a payload step has its variant in the content, or,
below a known prefix, at a part the types' steps lead to there and along the
steps after it; and for a run one slot further, at an element. Neither says
that the place holds a value. -/
def HeaderLoc.names (σ : StateSetting) (l : HeaderLoc) (projected : Bool) (w : Owned) (ty at_ : σ.Ty) (q : Path) :
    Bool :=
  let last : SPath := if l.mode.isSome then [.index "*"] else []
  (if l.cover then
      (partsBelow σ projected w ty l.storage).flatMap fun y =>
        (wildParts σ (projected && y.1.isEmpty) (w.at? y.1) y.2 (shapeStorage l.suffix ++ last)).map fun x => (y.1 ++ x.1, x.2)
    else wildParts σ projected (some w) ty (l.storage ++ last)).any fun x => x.1 == q && σ.sameTy x.2 at_

/-- Whether a location names the place `p` below its root, whose version has
the content `w`. `at_` is what a reference to the place refers to, or for a
run an element of that. -/
def RangeSource.placed (src : RangeSource) (σ : StateSetting) (l : HeaderLoc) (base : Option Place)
    (parent : Option Held) (ty : Option σ.Ty) (w : Option Owned) (at_ : Option σ.Ty) (p : Place) : Bool :=
  match src.versionPath base parent p, ty, w, at_ with
  | some q, some ty, some w, some at_ => l.names σ src.projection.isSome w ty at_ q
  | _, _, _, _ => false

/-- Whether the path `q` of a content of type `ty` leads to an entry of a map that
a header's location names, where the entry's type is `at_`. The ordinary paths
of `HeaderLoc.names` exclude keyed storage (`Owned.unmapped`). This separate
check looks up only the map because every key has an entry place, even when
the key is absent [PRE-1]. -/
def HeaderLoc.namesEntry (σ : StateSetting) (l : HeaderLoc) (projected : Bool) (w : Owned) (ty at_ : σ.Ty) (q : Path) :
    Bool :=
  l.mode.isSome &&
  (if l.cover then
      (valuesBelow σ projected w ty l.storage).flatMap fun y =>
        (wildParts σ (projected && y.1.isEmpty) (some y.2.1) y.2.2 (shapeStorage l.suffix)).map fun x => (y.1 ++ x.1, x.2)
    else wildParts σ projected (some w) ty l.storage).any fun x =>
      (σ.rangeCells.any fun tc => tc.keyed x.2 && (tc.elem x.2).any fun el => σ.sameTy el at_) &&
      (x.1 ++ [Layout.slots]).isPrefixOf q && q.length == x.1.length + 2 &&
      match w.at? (x.1 ++ [Layout.slots]) with
      | some (.keyed _) => true
      | _ => false

/-- Whether the location a header saved a target with names the place `p`. The
value the iteration chose the target by has the type of the reference. A cover
names every place below its prefix [REF-1], a length of selected entries only
where a location it was joined of may be one. Neither that length nor an entry of a
map is a place of the root's version a write may name, so `HeaderLoc.names` leaves
both out. -/
def RefTarget.placed (t : RefTarget) (σ : StateSetting) (l : HeaderLoc) (base : Option Place) (parent : Option Held)
    (ty : Option σ.Ty) (w : Option Owned) (at_ : Option σ.Ty) (p : Place) : Bool :=
  if t.entriesLength then
    let keys := (parent.map Held.selectors).getD []
    let src : RangeSource := ⟨t.root, "", t.projection, []⟩
    l.root == t.root && l.entriesLength && t.path.shape == l.path.shape &&
      (at_.any fun a => σ.sameTy a (σ.int 64 false)) &&
      (src.numberFor σ base parent (some (.ref p keys)) at_ ty w [] t.path).isSome
  else
    let src : RangeSource := ⟨t.root, "", t.projection, []⟩
    src.placed σ l base parent ty w at_ p ||
      (match src.versionPath base parent p, ty, w, at_ with
       | some q, some ty, some w, some at_ => l.namesEntry σ src.projection.isSome w ty at_ q
       | _, _, _, _ => false) ||
      (t.lengths && l.root == t.root && l.cover && l.mode.isNone && l.suffix.isEmpty && t.path.shape == l.path.shape &&
        (at_.any fun a => σ.sameTy a (σ.int 64 false)) &&
        (src.numberUnder σ base parent (some (.ref p [])) at_ ty w [] t.path).isSome)

/-- The places a reference holds: its own, or the elements of its run. -/
def heldPlaces : Held → List Place
  | .ref p _ => [p]
  | .range _ es _ => es
  | _ => []

/-- Whether the locations of a reference name each place it holds, in the
content `w` of a version of its root, of type `ty`, that a write through it is
made in, a run's as a run's elements, and none inside a map
(`Owned.unmapped`). A reference formed where an enum held one variant leads,
where the enum holds another, to a place its selected path no longer names; a write
there is one no program makes, since writing the enum ends the references
below it. The root of a range formal is written along its own elements, and has
no locations. -/
def RangeSource.within (src : RangeSource) (σ : StateSetting) (base : Option Place) (parent cap : Option Held)
    (refTy ty : Option σ.Ty) (w : Option Owned) : Bool :=
  src.locs.isEmpty || cap.any fun h =>
    let referent := refTy.bind σ.referent
    let at_ := match h with
      | .range .. => referent.bind σ.element
      | _ => referent
    let run := match h with
      | .range .. => true
      | _ => false
    (heldPlaces h).all fun p =>
      (src.locs.any fun l => l.mode.isSome == run && src.placed σ l base parent ty w at_ p) &&
        (src.versionPath base parent p).all fun q => w.all (·.unmapped q)

/-- Whether the place the target's path names is the base `b` of a run of storage: none of
the path of `b` is left past it. The elements of an empty run do not show this. -/
def RefTarget.startsAt (t : RefTarget) (σ : StateSetting) (idx : String → Option Int) (base : Option Place)
    (parent : Option Held) (ty : Option σ.Ty) (b : RunBase) : Bool :=
  !b.keyed && (t.past σ idx base parent ty b.toPlace).any (·.2.isEmpty)

/-- Whether the place `p` lies below the one the target's path leads to in the
content `w` of the root's version. The state forms a run where the version and
the store lead alike (`leadsAlike`), so an element of a container whose slots
are not its offsets, as of a ring, is the one its offset selected there. A path
below a range formal's root starts at an element its reference captured and not
in the version, and is not asked. -/
def RefTarget.led (t : RefTarget) (σ : StateSetting) (idx : String → Option Int) (base : Option Place)
    (w : Option Owned) (ty : Option σ.Ty) (p : Place) : Bool :=
  t.path.isEmpty || t.projection.isSome || match base, w, ty with
    | some b, some w, some ty => (walkPath σ idx w ty t.path).any fun r => Place.covers ⟨b.root, b.path ++ r.1⟩ p
    | _, _, _ => false

/-- Whether what a reference holds lies where its target says. The elements of
an interval are the slots from its lower endpoint up to its upper one, in
order, or that part of the run, or of the slots of the place, that the
reference it was taken through leads to; those of a page, a segment or
the whole storage are slots there, each run of storage starting at the place of
the path (`RefTarget.startsAt`); the storage such a run is taken of is the one
the path leads to in the root's version (`RefTarget.led`); those a key set selects are entries of the map,
with the key sets both references carry and the set itself, in that order, which
entries the set selected being asked where the run is formed (`mapEntriesAt`); and what a header saved lies at or below
the place of the path, an element of a run in a slot of that place where it has
elements, and at a place the header's location names (`RefTarget.placed`), so
that what is written through it is a place the header lists. A formal's run is the one the entry gives, and the place
of a target with no capture, or of a part of a reference, is computed and so
is not asked for here. -/
def RefTarget.fits (t : RefTarget) (σ : StateSetting) (v : SValuation) (memo : List (String × Option Held))
    (tyOf : String → Option σ.Ty) (h : Held) : Bool :=
  let idx := contentIndex memo
  let base := v.place t.root
  let parent := t.projection.bind (contentIn memo)
  let referent := (t.choice.bind tyOf).bind σ.referent
  match t.capture, h with
  | .interval _ lo hi (some ref), .range b es _ =>
    match contentIn memo ref, idx lo, idx hi with
    | some (.range b' es' _), some l, some u =>
      decide (b = b'.advance l.toNat ∧ 0 ≤ l ∧ l ≤ u ∧ u ≤ Int.ofNat es'.length ∧
        es = (es'.drop l.toNat).take (u.toNat - l.toNat))
    | some (.ref p _), some l, some u =>
      decide (b = p.run.advance l.toNat ∧ 0 ≤ l ∧ l ≤ u ∧ es = (offsets l.toNat u.toNat).map fun k => p.below [Layout.slots, k])
    | _, _, _ => false
  | .interval _ lo hi none, .range b es _ =>
    t.startsAt σ idx base parent (tyOf t.ver) b && match idx lo, idx hi with
    | some l, some u =>
      decide (0 ≤ l ∧ l ≤ u ∧
        es.map (t.slotAt σ idx base parent (tyOf t.ver)) = (offsets l.toNat u.toNat).map some) &&
        es.all (t.led σ idx base (contentValue memo t.ver) (tyOf t.ver))
    | _, _ => false
  | .page i, .range b es _ =>
    t.startsAt σ idx base parent (tyOf t.ver) b && match σ.rangeCells, (tyOf t.ver).bind (fun ty => pathTy σ ty t.path), idx i with
    | some tc, some ty, some z =>
      let size := tc.pageSize ty
      let start := z.toNat * size
      decide (0 ≤ z ∧ es.length ≤ size ∧ es.map (t.slotAt σ idx base parent (tyOf t.ver)) =
        (offsets start (start + es.length)).map some) &&
        es.all (t.led σ idx base (contentValue memo t.ver) (tyOf t.ver))
    | _, _, _ => false
  | .all, .range b es _ =>
    t.startsAt σ idx base parent (tyOf t.ver) b &&
      (decide (es.map (t.slotAt σ idx base parent (tyOf t.ver)) = (offsets 0 es.length).map some) &&
        es.all (t.led σ idx base (contentValue memo t.ver) (tyOf t.ver)))
  | .segment i, .range b es _ =>
    t.startsAt σ idx base parent (tyOf t.ver) b &&
    ((if t.ownedRoot ∧ t.path = [] then
      match σ.rangeCells, tyOf t.ver, contentValue memo t.ver, idx i with
      | some tc, some ty, some w, some z =>
        (tc.segmentExtent ty w z.toNat).any fun bounds =>
          decide (es.map (t.slotAt σ idx base parent (tyOf t.ver)) =
            (offsets bounds.1 bounds.2).map some)
      | _, _, _, _ => false
    else true) &&
    es.all fun p => (t.slotAt σ idx base parent (tyOf t.ver) p).isSome &&
      t.led σ idx base (contentValue memo t.ver) (tyOf t.ver) p)
  | .entries map set, .range b es ks =>
    match contentIn memo map, contentIn memo set with
    | some (.ref p ms), some (.ref q ss) =>
      decide (b = p.keyedBase ∧ ks = ms ++ ss ++ [q]) &&
        es.all fun x => x.path.getLast?.any fun k => x == p.below [Layout.slots, k]
    | _, _ => false
  | .saved l, .range _ es _ =>
    es.all fun p => (t.leadsTo σ idx base parent (tyOf t.ver) p && t.inSlot σ idx base parent (tyOf t.ver) p) &&
      t.placed σ l base parent (tyOf t.ver) (contentValue memo t.ver) (referent.bind σ.element) p
  | .saved l, .ref p ks =>
    (if t.entriesLength && (t.path.isEmpty && t.projection.isSome) then
      t.projection.isSome == parent.isSome &&
        (EntriesWord.saved σ base parent (tyOf t.ver) (.ref p ks)).isSome
    else t.leadsTo σ idx base parent (tyOf t.ver) p) &&
      t.placed σ l base parent (tyOf t.ver) (contentValue memo t.ver) referent p
  | .plain, _ | .formal _, _ | .element .., _ => true
  | _, _ => false

-- spec STATE-2 9a18167327358c30
/-- Whether a content lies in a type's range, as STATE-2's type row states
it of a value wherever it is read: at a type with a range, exactly an owned
integer from its least to its greatest value; at a type with one or more
variants and no range, exactly an owned value whose tag is below their
number; at a type with neither, every content. -/
def inTypeRange (σ : StateSetting) (h : Held) (ty : σ.Ty) : Bool :=
  match σ.range ty, σ.variants ty with
  | some (lo, hi), _ =>
    match h with
    | .owned (.int _ _ z) => decide (lo ≤ z) && decide (z ≤ hi)
    | _ => false
  | none, some (_ :: vs) =>
    match h with
    | .owned (.agg _ t _) => decide (t < vs.length + 1)
    | _ => false
  | _, _ => true

/-- Whether a content is a value of a type [TYPE-12]: it lies in the type's
range, where it is an owned value it is a value of the type (L3), and where it is a
reference or a run the type is a reference's [REF-1]. -/
def typedHeld (σ : StateSetting) (h : Held) (ty : σ.Ty) : Bool :=
  inTypeRange σ h ty &&
    match h with
    | .owned w => σ.typed w ty
    | _ => (σ.referent ty).isSome

namespace BackExit

/-- Only these values are consulted after the call. Version links
identify the producer and are never resolved against a later store. -/
def names (d : BackExit) : List String :=
  d.target.src.ref :: d.entryName :: d.exitName :: d.result :: d.placed.toList

def owned (σ : StateSetting) (get : String → Option Held)
    (types : String → Option σ.Ty) (x : String) : Option (σ.Ty × Owned) := do
  let some (.owned w) := get x | none
  let ty ← types x
  guard (typedHeld σ (.owned w) ty)
  return (ty, w)

/-- The captured reference and all named operands must be present.
Check the unique written window and the result of the same evaluation. -/
def agrees (σ : StateSetting) (get : String → Option Held) (types : String → Option σ.Ty)
    (d : BackExit) : Bool := Id.run do
  let some (.ref p ks) := get d.target.src.ref | return false
  let some refTy := types d.target.src.ref | return false
  let some ty := σ.referent refTy | return false
  if !typedHeld σ (.ref p ks) refTy then return false
  let some a := owned σ get types d.entryName | return false
  let some b := owned σ get types d.exitName | return false
  let some r := owned σ get types d.result | return false
  return (σ.sameTy ty a.1 && σ.sameTy ty b.1) &&
    match d.placed with
    | none => decide (σ.rowStored (endRow d.front false) [a] = some ([b.2], r.2))
    | some x => (owned σ get types x).any fun v =>
        decide (σ.rowStored (endRow d.front true) [a, v] = some ([b.2], r.2))

/-- Protect only the exit occurrence. A failed check supplies no length,
even if the descriptor on its own is readable. -/
def read (σ : StateSetting) (get : String → Option Held) (types : String → Option σ.Ty)
    (d : BackExit) : Option Int := do
  guard (d.agrees σ get types)
  let some (.owned w) := get d.exitName | none
  let ty ← types d.exitName
  σ.measure ty "len" w

theorem read_of_exit {σ : StateSetting} {get : String → Option Held} {types : String → Option σ.Ty}
    {d : BackExit} {w : Owned} {ty : σ.Ty}
    (exit : get d.exitName = some (.owned w)) (typed : types d.exitName = some ty) :
    d.read σ get types = if d.agrees σ get types then σ.measure ty "len" w else none := by
  cases eq : d.agrees σ get types <;> simp [read, eq, exit, typed, guard]

/-- A defined length cannot come from a failed row check. -/
theorem agrees_of_read {σ : StateSetting} {get : String → Option Held}
    {types : String → Option σ.Ty} {d : BackExit}
    (present : (d.read σ get types).isSome = true) :
    d.agrees σ get types = true := by
  cases h : d.agrees σ get types with
  | true => rfl
  | false =>
    rw [read, h] at present
    cases present

/-- The contents supplied at return suffice for the checked reading.
The value list is empty for a take and a singleton for a placement. -/
theorem read_of_return {σ : StateSetting} {get : String → Option Held}
    {types : String → Option σ.Ty} {d : BackExit} {p : Place} {ks : List Place}
    {refTy ty resultTy : σ.Ty} {a b r : Owned} {z : Int}
    (capture : get d.target.src.ref = some (.ref p ks))
    (reference : types d.target.src.ref = some refTy)
    (valid : typedHeld σ (.ref p ks) refTy = true)
    (target : σ.referent refTy = some ty) (same : σ.sameTy ty ty = true)
    (initial : get d.entryName = some (.owned a)) (initialTy : types d.entryName = some ty)
    (initialOk : typedHeld σ (.owned a) ty = true)
    (current : get d.exitName = some (.owned b)) (currentTy : types d.exitName = some ty)
    (currentOk : typedHeld σ (.owned b) ty = true)
    (result : get d.result = some (.owned r)) (resultType : types d.result = some resultTy)
    (resultOk : typedHeld σ (.owned r) resultTy = true)
    (row : match d.placed with
      | none => σ.rowStored (endRow d.front false) [(ty, a)] = some ([b], r)
      | some x => ∃ t w, get x = some (.owned w) ∧ types x = some t ∧
          typedHeld σ (.owned w) t = true ∧
          σ.rowStored (endRow d.front true) [(ty, a), (t, w)] = some ([b], r))
    (length : σ.measure ty "len" b = some z) :
    d.read σ get types = some z := by
  have old : owned σ get types d.entryName = some (ty, a) := by
    simp [owned, initial, initialTy, initialOk, guard]
  have new : owned σ get types d.exitName = some (ty, b) := by
    simp [owned, current, currentTy, currentOk, guard]
  have out : owned σ get types d.result = some (resultTy, r) := by
    simp [owned, result, resultType, resultOk, guard]
  have ok : d.agrees σ get types = true := by
    cases h : d.placed with
    | none =>
      rw [h] at row
      simp [agrees, capture, reference, target, valid, old, new, out, same, h, row]
    | some x =>
      rw [h] at row
      obtain ⟨t, w, value, valueTy, valueOk, answer⟩ := row
      have arg : owned σ get types x = some (t, w) := by
        simp [owned, value, valueTy, valueOk, guard]
      simp [agrees, capture, reference, target, valid, old, new, out, same, h, arg, answer]
  rw [read_of_exit current currentTy, ite_eq_left ok, length]

private theorem owned_content {σ : StateSetting} {get : String → Option Held}
    {types : String → Option σ.Ty} {x : String} {a : σ.Ty × Owned}
    (h : owned σ get types x = some a) :
    get x = some (.owned a.2) ∧ types x = some a.1 := by
  unfold owned at h
  cases hx : get x with
  | none => rw [hx] at h; cases h
  | some held =>
    rw [hx] at h
    cases held with
    | ref | range => cases h
    | owned w =>
      obtain ⟨ty, ht, checked⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨_, _, result⟩ := Option.bind_eq_some_iff.mp checked
      have eq : (ty, w) = a := Option.some.inj result
      subst a
      exact ⟨rfl, ht⟩

private theorem owned_typed {σ : StateSetting} {get : String → Option Held}
    {types : String → Option σ.Ty} {x : String} {a : σ.Ty × Owned}
    (h : owned σ get types x = some a) : σ.typed a.2 a.1 = true := by
  unfold owned at h
  cases value : get x with
  | none => rw [value] at h; cases h
  | some held =>
    rw [value] at h
    cases held with
    | ref | range => cases h
    | owned w =>
      obtain ⟨ty, _, checked⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨_, ok, result⟩ := Option.bind_eq_some_iff.mp checked
      have eq : (ty, w) = a := Option.some.inj result
      subst a
      by_cases good : typedHeld σ (.owned w) ty = true
      · exact (Bool.and_eq_true_iff.mp good).2
      · simp [guard, good] at ok

/-- An active check supplies the exact typed operands of the operation.
The output window and the input have the same type. -/
theorem operands {σ : StateSetting} {get : String → Option Held}
    {types : String → Option σ.Ty} {d : BackExit}
    (same : ∀ t u, σ.sameTy t u = true → t = u)
    (ok : d.agrees σ get types = true) :
    ∃ ty a b r, get d.entryName = some (.owned a) ∧ types d.entryName = some ty ∧
      get d.exitName = some (.owned b) ∧ types d.exitName = some ty ∧
      σ.typed a ty = true ∧ σ.typed b ty = true ∧ get d.result = some (.owned r) ∧
      match d.placed with
      | none => σ.rowStored (endRow d.front false) [(ty, a)] = some ([b], r)
      | some x => ∃ e v, get x = some (.owned v) ∧ types x = some e ∧
          σ.rowStored (endRow d.front true) [(ty, a), (e, v)] = some ([b], r) := by
  unfold agrees at ok
  dsimp only [Id.run, pure, bind] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  cases ha : owned σ get types d.entryName with
  | none => rw [ha] at ok; cases ok
  | some a =>
    rw [ha] at ok
    cases hb : owned σ get types d.exitName with
    | none => rw [hb] at ok; cases ok
    | some b =>
      rw [hb] at ok
      cases hr : owned σ get types d.result with
      | none => rw [hr] at ok; cases ok
      | some r =>
        rw [hr] at ok
        obtain ⟨agree, answer⟩ := Bool.and_eq_true_iff.mp ok
        rw [Bool.and_eq_true] at agree
        have equal := (same _ _ agree.1).symm.trans (same _ _ agree.2)
        obtain ⟨old, oldTy⟩ := owned_content ha
        obtain ⟨new, newTy⟩ := owned_content hb
        refine ⟨a.1, a.2, b.2, r.2, old, oldTy, new, newTy.trans (congrArg some equal.symm),
          owned_typed ha, by rw [equal]; exact owned_typed hb, (owned_content hr).1, ?_⟩
        cases h : d.placed with
        | none => rw [h] at answer; exact of_decide_eq_true answer
        | some x =>
          rw [h] at answer
          cases hv : owned σ get types x with
          | none => simp [hv] at answer
          | some v =>
            obtain ⟨value, ty⟩ := owned_content hv
            refine ⟨v.1, v.2, value, ty, ?_⟩
            simpa [hv] using answer

/-- Extension and branch transport require agreement only at the frozen
names. In particular the valuation's current root places may change. -/
theorem read_congr {σ : StateSetting} {get get' : String → Option Held}
    {types types' : String → Option σ.Ty} {d : BackExit}
    (values : ∀ x ∈ d.names, get x = get' x)
    (tys : ∀ x ∈ d.names, types x = types' x) :
    d.read σ get types = d.read σ get' types' := by
  have same : ∀ x ∈ d.names, owned σ get types x = owned σ get' types' x := by
    intro x hx
    unfold owned
    rw [values x hx, tys x hx]
  have op : d.agrees σ get types = d.agrees σ get' types' := by
    unfold agrees
    rw [values d.target.src.ref (by simp [names]), tys d.target.src.ref (by simp [names]),
      same d.entryName (by simp [names]), same d.exitName (by simp [names]),
      same d.result (by simp [names])]
    cases h : d.placed with
    | none => rfl
    | some x => simp only [same x (by simp [names, h])]
  unfold read
  rw [op, values d.exitName (by simp [names]), tys d.exitName (by simp [names])]

/-- The length of the exit window, or its bound, from the entry window's. -/
def exitLength (d : BackExit) (entry : Nat × Bool) : Nat × Bool :=
  (if d.placed.isSome then entry.1 + 1 else entry.1 - 1, entry.2)

/-- What the element `depth` places before the last of the exit window is: the operand
the row placed, or the element so many places before the last of the entry window,
whose length or a bound of it `entry` gives. A placement at the front puts its operand
before every element of the entry window. -/
def entryDepth (d : BackExit) (entry : Nat × Bool) (depth : Nat) : Option (String ⊕ Nat) :=
  match d.front, d.placed with
  | false, some x => match depth with
    | 0 => some (.inl x)
    | k + 1 => some (.inr k)
  | false, none => some (.inr (depth + 1))
  | true, some x =>
    if depth < entry.1 then some (.inr depth)
    else if entry.2 && depth == entry.1 then some (.inl x) else none
  | true, none => some (.inr depth)

end BackExit

/-- The content the frame of a state's values binds a value with no content
to: the least value of its type's range, or a value holding its type's first
variant with no part; none at a type with neither. -/
def defaultHeld (σ : StateSetting) (ty : σ.Ty) : Option Held :=
  match σ.range ty, σ.variants ty with
  | some (lo, _), _ => some (.owned (.int 128 true lo))
  | none, some (_ :: _) => some (.owned (.agg false 0 .nil))
  | _, _ => none

/-- A comparison path after evaluating the positions the call fixes. -/
inductive ObservationStep where
  | field (name : String)
  | payload (variant field : String)
  | index (z : Int)
  | every
  | group (selector : SRowSelection)
  | measure (name : String)
  | missing

abbrev ObservationPath := List ObservationStep

def RowRegion.region (eval : Term → Option Int) (r : RowRegion) : ObservationPath :=
  let steps := fun (path : SPath) => path.map fun s => match s with
    | .field f => ObservationStep.field f
    | .payload v f => .payload v f
    | .index x => ((eval (.name x)).map ObservationStep.index).getD .missing
  steps r.path ++ (match r.selection with
    | .whole => []
    | .measure m => [.measure m]
    | sel => [.group sel]) ++ steps r.suffix

/-- A terminal content or measure, or the support of a selection.
Support records success and the layout or tag used at that step.
Only a whole-value observation compares the whole subtree. `lookup` marks the
word of the length by which an element or a segment is looked up: the position
looked up, and whether the length admits it (`lookupOf`). -/
structure ObservedPart where
  path : Path
  value : Option Owned := none
  number : Option Int := none
  support : Bool := false
  descriptor : Bool := false
  lookup : Option (Int × Bool) := none
  backed : Bool := true
  typed : Bool := true
  deriving DecidableEq

/-- Replacing a prefix can invalidate the rest of the path. A
descriptor also depends on its contents, just as a terminal read does,
but a write to the selected element never writes its descriptors. -/
def ObservedPart.prefixOnly (p : ObservedPart) : Bool := p.support && !p.descriptor

def layoutPaths (σ : StateSetting) (ty : σ.Ty) (a : Owned) (q : LayoutQuery) : List Path :=
  let m := match q with
    | .measure name => name
    | _ => "len"
  (σ.measurePath ty a m).toList ++ σ.layoutSupport ty a q

/-- Whether a content is a length that admits a position: an integer above it,
the position being none below zero. -/
def lengthAdmits (w : Option Owned) (z : Int) : Bool :=
  match w with
  | some (.int _ _ n) => decide (0 ≤ z ∧ z < n)
  | _ => false

/-- What the lookup of an element or a segment takes of the word that holds the
length: whether the length admits the position [WIN-1]. The length, which
counts the segments of a run of them [OP-13], overlaps no element [WIN-2], so
an element or a segment observed says no more of it. Any other word, a
segment's boundaries among them, and any word of another query is taken
whole. -/
def lookupOf (σ : StateSetting) (ty : σ.Ty) (a : Owned) (q : LayoutQuery) (p : Path) : Option (Int × Bool) :=
  match q with
  | .slot z | .segment z => if σ.measurePath ty a "len" = some p then some (z, lengthAdmits (a.at? p) z) else none
  | _ => none

/-- The value an observation lists of a word of a layout: none of the length an
element or a segment is looked up by (`lookupOf`). -/
def listedValue (σ : StateSetting) (ty : σ.Ty) (a : Owned) (q : LayoutQuery) (p : Path) : Option Owned :=
  if (lookupOf σ ty a q p).isSome then none else a.at? p

/-- The layout query must have the same result on re-resolution,
including a failed lookup and the address of each descriptor. A segment's is
that of every name whose position is the one looked up. -/
def SameLayout (σ : StateSetting) (ty : σ.Ty) (a b : Owned) (q : LayoutQuery) : Prop :=
  layoutPaths σ ty a q = layoutPaths σ ty b q ∧
    match q with
    | .slot z => σ.slot ty a z = σ.slot ty b z
    | .segment z => ∀ (x : String) (idx : String → Option Int), idx x = some z →
        σ.rowSlots ty a (.segment x) idx = σ.rowSlots ty b (.segment x) idx
    | .rowSlots sel => ∀ idx, σ.rowSlots ty a sel idx = σ.rowSlots ty b sel idx
    | .measure m => σ.measurePath ty a m = σ.measurePath ty b m ∧ σ.measure ty m a = σ.measure ty m b

/-- The part one step of an observation reaches in a value, and its type: a
field its declared part, a payload field its part where the value holds the
variant, an element the part of its slot. -/
def ObservationStep.part (σ : StateSetting) (a : Owned) (ty : σ.Ty) : ObservationStep → Option (Path × σ.Ty)
  | .field f => (σ.field ty f).map fun e => ([e.1], e.2)
  | .payload vn f =>
    match σ.variants ty, σ.payloadField ty vn f with
    | some vs, some (i, el) => if a.tag?.isSome && indexIn vn vs == a.tag? then some ([i], el) else none
    | _, _ => none
  | .index z =>
    match σ.element ty, σ.slot ty a z with
    | some el, some k => some (σ.toRelSetting.slotPath ty k, el)
    | _, _ => none
  | _ => none

/-- Whether neither path is the other or below it. -/
def pathsApart (p q : Path) : Bool := !p.isPrefixOf q && !q.isPrefixOf p

/-- What a layout keeps apart in one value of a type: two steps reach the
same part, of one type, or parts apart; no step reaches a descriptor of the
layout, a part of one or a value that holds one; and a type with elements
has neither fields nor payloads. -/
def layoutApart (σ : StateSetting) (a : Owned) (ty : σ.Ty) (s t : ObservationStep) (q : LayoutQuery) : Bool :=
  match s.part σ a ty with
  | none => true
  | some (p, el) =>
    ((t.part σ a ty).all fun e => (p == e.1 && σ.sameTy el e.2) || pathsApart p e.1) &&
      (layoutPaths σ ty a q).all (pathsApart p) &&
      ((σ.element ty).isNone || match s with
        | .index _ => true
        | _ => false)

/-- Whether each slot a row's selector names lies apart from the words of the
layout. A row may name a slot no subscript selects, of which `layoutApart`
says nothing. -/
def slotsApart (σ : StateSetting) (a : Owned) (ty : σ.Ty) (sel : SRowSelection) (idx : String → Option Int)
    (q : LayoutQuery) : Bool :=
  (σ.rowSlots ty a sel idx).all fun ks => ks.all fun k =>
    (layoutPaths σ ty a q).all (pathsApart (σ.toRelSetting.slotPath ty k))

/-- The offsets a range's ends give, which only the positions say. Ends in the
other order leave none, since no element is at or past the first and below the
second. Forming a range asks more (`selectorPlaces`, `runPartOf`): that its
ends are in order and within the length [REF-4]. A row's range may also stand
where the callee has not formed it, and there it names what it would read. -/
def intervalOffsets (idx : String → Option Int) (lo hi : String) : Option (List Nat) := do
  let l ← idx lo
  let h ← idx hi
  if 0 ≤ l ∧ 0 ≤ h then some (List.range' l.toNat (h - l).toNat) else none

def observePath (σ : StateSetting) (idx : String → Option Int) :
    ObservationPath → Path → σ.Ty → Option Owned → Bool → List ObservedPart
  | [], path, ty, w, projected =>
    if projected then
      match σ.element ty, w with
      | some el, some a =>
        (List.range a.partCount).map fun i =>
          let v := a.at? [i]
          { path := path ++ [i], value := v, typed := v.all fun x => typedHeld σ (.owned x) el }
      | _, _ => [{ path, typed := false }]
    else [{ path, value := w, typed := w.all fun x => typedHeld σ (.owned x) ty }]
  | step :: rest, path, ty, w, projected =>
    let absent : ObservedPart := { path, support := true }
    let under := fun (q : Path) (el : σ.Ty) =>
      observePath σ idx rest (path ++ q) el (w.bind fun x => x.at? q) false
    let dependencies := fun (q : LayoutQuery) =>
      match w with
      | none => []
      | some a =>
        if projected then [] else
          (layoutPaths σ ty a q).map fun p =>
            ({ path := path ++ p, value := listedValue σ ty a q p, support := true, descriptor := true,
               lookup := lookupOf σ ty a q p } : ObservedPart)
    let atSlot := fun (slot : Option Nat) (el : σ.Ty) =>
      match slot with
      | some i => { absent with number := some (Int.ofNat i) } ::
          under (if projected then [i] else σ.toRelSetting.slotPath ty i) el
      | none => [absent]
    let atIndex := fun (z : Int) =>
      match w, σ.element ty with
      | some a, some el =>
        let slot := if projected then
            if 0 ≤ z ∧ z.toNat < a.partCount then some z.toNat else none
          else σ.slot ty a z
        dependencies (.slot z) ++ atSlot slot el
      | _, _ => [absent]
    let atStored := fun (i : Nat) =>
      match σ.element ty with
      | none => [absent]
      | some el =>
        atSlot (w.bind fun a => if projected then (if i < a.partCount then some i else none) else some i) el
    match step with
    | .missing => [{ absent with typed := false }]
    | .field f =>
      match σ.field ty f with
      | some (i, el) => if w.isSome then under [i] el else [absent]
      | none => [absent]
    | .payload v f =>
      let tag := w.bind Owned.tag?
      let mark := { absent with number := tag.map Int.ofNat }
      match σ.variants ty, σ.payloadField ty v f with
      | some vs, some (i, el) =>
        if tag.isSome && indexIn v vs == tag then mark :: under [i] el else [mark]
      | _, _ => [mark]
    | .measure m =>
      if projected then
        [{ absent with number := w.map fun a => Int.ofNat a.partCount, backed := false, typed := m == "len" }]
      else
        let descriptor := w.bind fun a => σ.measurePath ty a m
        dependencies (.measure m) ++
          [{ path := path ++ descriptor.getD [], number := w.bind (σ.measure ty m),
             support := descriptor.isNone, backed := descriptor.isSome }]
    | .index z => atIndex z
    | .every =>
      let count := w.bind fun a =>
        if projected then some (Int.ofNat a.partCount) else σ.measure ty "len" a
      dependencies (.measure "len") ++ ({ absent with number := count } ::
        (List.range (count.getD 0).toNat).flatMap fun i => atIndex (Int.ofNat i))
    | .group sel =>
      let positions := w.bind fun a => match sel with
        | .interval lo hi => intervalOffsets idx lo hi
        | _ => σ.rowSlots (if projected then σ.projectionTy ty else ty) a sel idx
      let deps := match sel with
        | .interval .. => []
        | _ => dependencies (.group idx sel)
      deps ++ (match positions with
      | none => [{ absent with typed := false }]
      | some positions => absent :: positions.flatMap fun i => match sel with
        | .interval .. => atIndex (Int.ofNat i)
        | _ => atStored i)

/-- Resolve the logical slot before appending its physical suffix.
A range's own length and offset bounds depend only on its capture. -/
def physicalObservation (h : Held) (part : ObservedPart) : Option Place :=
  match h, part.path with
  | .ref p _, path => some ⟨p.root, p.path ++ path⟩
  | .range _ es _, i :: rest => es[i]?.map fun p => ⟨p.root, p.path ++ rest⟩
  | _, _ => none

/-- Evaluate a row selector using only the position bindings supplied to
the call. The terminal parts are the actual places of the effect. -/
def RowRegion.parts (σ : StateSetting) (r : RowRegion) (idx : String → Option Int)
    (ty : σ.Ty) (w : Option Owned) (projected : Bool) : List ObservedPart :=
  let path := r.region fun t => match t with | .name x => idx x | _ => none
  observePath σ idx path [] ty w projected

def RowRegion.places (σ : StateSetting) (r : RowRegion) (idx : String → Option Int)
    (ty : σ.Ty) (h : Held) (w : Option Owned) : Option (List Place) := do
  let projected := match h with | .range .. => true | _ => false
  let parts := r.parts σ idx ty w projected
  guard (parts.all fun part => part.typed && part.backed)
  (parts.filter fun p => !p.support).mapM (physicalObservation h)

/-- Whether an effect row writes nothing at, above or below the path `p` of the
window `w`, of type `ty`, which its parameter names. `rows` is what it writes
of the parameter. The places are those the row selects in `w`. An entry whose
offsets are a call's arguments selects none here, and then nothing is spared. -/
def rowsSpare (σ : StateSetting) (rows : List RowRegion) (ty : σ.Ty) (w : Owned) (p : Path) : Bool :=
  rows.all fun r => (r.parts σ (fun _ => none) ty (some w) false).all fun part =>
    part.typed && part.backed && (part.support || pathsApart part.path p)

/-- The entries a function's effect row writes of one parameter. -/
def StateSetting.writesOf (σ : StateSetting) (fn x : String) : List RowRegion :=
  (σ.rowWrites fn).filterMap fun (y, r) => if y == x then some r else none

/-- What a reference selects in the version `w` of its root. -/
def RangeSource.selected (src : RangeSource) (base : Option Place) (parent : Option Held) (h : Held)
    (w : Owned) : Option Owned :=
  match h with
  | .ref p _ => (src.versionPath base parent p).bind w.at?
  | .range .. => src.contents base parent (some h) (some w)
  | _ => none

/-- One input supplies the returned root in version coordinates. The row
selects its places in the version `before`, and only the parts of `old` there
take the input's (`takeShared`). An input that is no owned value, which has no
parts, is the root's whole content. -/
def RangeSource.applyRegion (src : RangeSource) (σ : StateSetting) (row : RowRegion)
    (args : List (String × Option Int)) (base : Option Place) (parent capture : Option Held)
    (refTy : Option σ.Ty) (before old : Option Owned) (input : Option Held) : Option Held := do
  let h ← capture
  let ty ← refTy.bind σ.referent
  let selected ← before.bind (src.selected base parent h)
  let ps ← row.places σ (fun x => (args.lookup x).join) ty h (some selected)
  match ownedOf input with
  | none => input
  | some post =>
    let out ← ps.foldlM (fun (acc : Owned) p => (src.versionPath base parent p).map (takeShared post acc)) (← old)
    return .owned out

/-- The place a reference operand of a table row names at the arrival, and
the path of its root's version before the call that leads there, where the
arrival selects this target. A range names no window. -/
def TableTarget.place (v : SValuation) (memo : List (String × Option Held)) (t : TableTarget) : Option (Place × Path) :=
  if t.target.selected v memo then
    match contentIn memo t.src.ref with
    | some (.ref p _) =>
      (t.src.versionPath (v.place t.src.root) (t.src.projection.bind (contentIn memo)) p).map fun q => (p, q)
    | _ => none
  else none

/-- The window a target names in the version before the call, with its
type. -/
def TableTarget.operand (σ : StateSetting) (v : SValuation) (memo : List (String × Option Held))
    (tyOf : String → Option σ.Ty) (t : TableTarget) : Option (σ.Ty × Owned) :=
  match t.place v memo, (tyOf t.src.ref).bind σ.referent, contentValue memo t.before with
  | some (_, q), some ty, some w => (w.at? q).map fun x => (ty, x)
  | _, _, _ => none

/-- An operand of a table row's call, with its type: a value, or the window a
reference names in the version before the call. -/
def TableOperand.operand (σ : StateSetting) (v : SValuation) (memo : List (String × Option Held))
    (tyOf : String → Option σ.Ty) : TableOperand → Option (σ.Ty × Owned)
  | .value x =>
    match tyOf x, contentValue memo x with
    | some ty, some w => some (ty, w)
    | _, _ => none
  | .ref ts => ts.findSome? (TableTarget.operand σ v memo tyOf)

-- spec OP-17 f301ab36dc6c541e
/-- What the row gives at the call's operands as the state before the call
has them: the content after the call of the window each reference operand
names, and the result. -/
def TableCall.gives (σ : StateSetting) (v : SValuation) (memo : List (String × Option Held))
    (tyOf : String → Option σ.Ty) (c : TableCall) : Option (List Owned × Owned) :=
  (c.operands.mapM (TableOperand.operand σ v memo tyOf)).bind (σ.rowStored c.op)

/-- The value `o` with its part at `q` holding `w`, all of it where `q` is
empty. A part that holds `w` already is left alone, so that a write of it
into a map adds no entry. -/
def Owned.putPart (w : Owned) (q : Path) (o : Owned) : Option Owned :=
  if o.at? q = some w then some o else if q.isEmpty then some w else o.setAt q (some w)

/-- The version `old` with the window of the call's `k`-th reference operand,
where `t` is its path, holding what the row gives there. -/
def TableCall.puts (σ : StateSetting) (v : SValuation) (memo : List (String × Option Held))
    (tyOf : String → Option σ.Ty) (c : TableCall) (k : Nat) (t : TableTarget) (old : Owned) : Option Owned :=
  match c.gives σ v memo tyOf, t.place v memo with
  | some (ws, _), some (_, q) => (ws[k]?).bind fun w => w.putPart q old
  | _, _ => none

/-- Whether at most one of a reference operand's targets is taken. Its window
is the first one's. -/
def TableOperand.picksOne (v : SValuation) (memo : List (String × Option Held)) : TableOperand → Bool
  | .value _ => true
  | .ref ts => (ts.filter fun t => t.target.selected v memo).length ≤ 1

/-- Whether the call leaves the path `t` of its `k`-th reference operand no
content, where the path is the one taken: an operand has another path taken too,
the reference's locations do not name the window (`RangeSource.within`), or the
call has no window to give it and the row changes less than its record's effect
row writes. The effect row's own
value stands for the whole of what it writes, so it does not say what such a
call left as it was. -/
def TableCall.lacks (σ : StateSetting) (v : SValuation) (memo : List (String × Option Held))
    (tyOf : String → Option σ.Ty) (c : TableCall) (k : Nat) (t : TableTarget) : Bool :=
  t.target.selected v memo &&
    (!c.operands.all (TableOperand.picksOne v memo) ||
      !t.src.within σ (v.place t.src.root) (t.src.projection.bind (contentIn memo)) (contentIn memo t.src.ref)
        (tyOf t.src.ref) (tyOf t.before) (contentValue memo t.before) ||
      σ.changesLess c.callee && !((t.place v memo).isSome && (c.gives σ v memo tyOf).any fun g => (g.1[k]?).isSome))

-- spec STATE-3 18d539ec46601c5f
-- spec STATE-3 903a84450cbeb198
-- spec STATE-3 850e716528c9f866
-- spec STATE-4 73dcbbad95f56c9a
-- spec STATE-5 220f88e98b3655f9
/-- The contents of a version along a resolved path. -/
def readContent (σ : StateSetting) (memo : List (String × Option Held))
    (tyOf : String → Option σ.Ty) (ver : String) (path : SPath) : Option Held :=
  if path.isEmpty then contentIn memo ver
  else do
    let w ← contentValue memo ver
    let ty ← tyOf ver
    let (p, _) ← walkPath σ (contentIndex memo) w ty path
    (w.at? p).map Held.owned

/-- The content of the version `ver` at an offset of a range source's
capture, along the rest of the path. -/
def RangeSource.read (src : RangeSource) (σ : StateSetting) (v : SValuation) (memo : List (String × Option Held))
    (tyOf : String → Option σ.Ty) (ver : String) (path : SPath) (mapPath : SPath := []) : Option Held := do
  let w ← contentValue memo ver
  let parent := src.projection.bind (contentIn memo)
  let cap := contentIn memo src.ref
  match src.address σ (contentIndex memo) (v.place src.root) parent cap (tyOf src.ref) (some w) path with
  | some (_, q) => (w.at? q).map Held.owned
  | none =>
    let word ← src.number σ (v.place src.root) parent cap (tyOf src.ref) (tyOf ver) (some w) path mapPath
    return .owned word.value

/-- What one alternative of a read through a reference gives. -/
def RefRead.content (r : RefRead) (σ : StateSetting) (v : SValuation) (memo : List (String × Option Held))
    (tyOf : String → Option σ.Ty) : Option Held :=
  match r.source with
  | none => readContent σ memo tyOf r.version r.path
  | some src => src.read σ v memo tyOf r.version r.path r.target.path

/-- Whether two machine values are one: the same value tree, an integer of
one width and signedness and a float of one format and encoding, so the
place holds exactly what the state gives it. -/
def Held.same : Held → Held → Bool
  | .owned a, .owned b => decide (a = b)
  | .ref p ks, .ref q js => p == q && ks == js
  | .range b es ks, .range b' es' js => b == b' && es == es' && ks == js
  | _, _ => false

/-- Whether two optional machine values are the same. -/
def sameHeld : Option Held → Option Held → Bool
  | some a, some b => a.same b
  | none, none => true
  | _, _ => false

/-- The content a target gives a reference value named `name`, whose own value
is `v.own name`. A run's elements, and what a header saved, are its own value,
where that lies where the target says (`RefTarget.fits`), and there is no
content where it lies elsewhere: a reference reads the elements it was formed
of, and nothing else [REF-4]. Every other target gives the place its path
names. -/
def RefTarget.given (t : RefTarget) (σ : StateSetting) (v : SValuation) (memo : List (String × Option Held))
    (tyOf : String → Option σ.Ty) (name : String) : Option Held :=
  if t.capture.isRun then
    match v.own name with
    | some (.range b es ks) => if t.fits σ v memo tyOf (.range b es ks) then some (.range b es ks) else none
    | _ => none
  else if t.capture.isSaved then
    match v.own name with
    | some (.ref p ks) => if t.fits σ v memo tyOf (.ref p ks) then some (.ref p ks) else none
    | _ => none
  else if t.capture != .plain then
    let src : RangeSource := ⟨t.root, t.capture.source name, t.projection, []⟩
    let cap := contentIn memo src.ref
    let parent := src.projection.bind (contentIn memo)
    match src.address σ (contentIndex memo) (v.place t.root) parent cap (tyOf src.ref)
        (contentValue memo t.ver) t.capture.below with
    | some a => some (.ref a.1 ((cap.map Held.selectors).getD []))
    | none => (src.number σ (v.place t.root) parent cap (tyOf src.ref) (tyOf t.ver)
        (contentValue memo t.ver) t.capture.below t.path).map EntriesWord.held
  else if let some ref := t.projection then
    let src : RangeSource := ⟨t.root, ref, some ref, []⟩
    let cap := contentIn memo ref
    (src.address σ (contentIndex memo) (v.place t.root) cap cap (tyOf ref)
      (contentValue memo t.ver) t.path).map fun a => Held.ref a.1 ((cap.map Held.selectors).getD [])
  else
    match v.place t.root, contentValue memo t.ver, tyOf t.ver with
    | some p, some w, some ty =>
      (walkPath σ (contentIndex memo) w ty t.path).map fun (q, _) =>
        Held.ref ⟨p.root, p.path ++ q⟩ (((v.own name).map Held.selectors).getD [])
    | _, _, _ => none

/-- What a row's operand gives the row: its content, where that is a value of the
operand's own type. A row is defined on operands of the types its table gives
[OP-17], and its spelling alone does not say them: `==` of a `u8` and a `u64`
holding one number is no row. -/
def operandValue (σ : StateSetting) (memo : List (String × Option Held)) (tyOf : String → Option σ.Ty)
    (x : String) : Option Owned :=
  (contentValue memo x).filter fun w => (tyOf x).any (σ.typed w)

/-- Keep the actual value, including any parts the version does not
describe. Two absent measures never count as agreement. -/
def checkedObservation (σ : StateSetting) (ty : σ.Ty) (label : String)
    (actual selected : Option Owned) (selectedTy : Option σ.Ty) : Option Held := do
  let w ← actual
  let u ← selected
  let t ← selectedTy
  let a ← σ.measure ty label w
  let b ← σ.measure t label u
  if a = b then some (.owned w) else none

/-- What a node's definition gives it under a valuation, given the contents
of the older nodes (`memo`) and the nodes' types. A value's is its value: a value
of its own the valuation's, a row's result its Result value at its operands, none where
an operand holds no value of its type (`operandValue`), the result
of a table row's call what the row gives, or its own value where it gives none,
a construction the aggregate of its fields' values,
a read the part of its version's content its path selects, the content
itself along no path, a reference included, a measure the
measure's value, a reference what the target whose condition holds gives
(`RefTarget.given`), and a loop header's summary its own value where it is what
the one target chosen gives, or where none is, as when the holder's use has
ended.
A version's content is the content the root holds: a version with no cases
the valuation's; a written version, by STATE-3's cases over where a path
meets the written place, the old content with the written place holding the
written value, a value of its own for an effect write, or no value for a
consumption, no content where the written value has none, and no value where
a range's element is written a content that is no owned value, as
`projectSlots` holds none for it, and none where the write is through a
reference to a place the reference's locations do not name
(`RangeSource.within`); a table row's version the old one with a window holding
what the row gives there, and none where the row changes less than its record
writes and gives nothing (`TableCall.lacks`); a conditional version the new or
the old by its condition; a
joined version the version the input taken passes; a header version the
entering content with each place the body may change holding the header's
own content, the own content whole where the body may change the whole root,
and the entering content where either is no owned value, which has no parts, a
reference having no part a write below it could replace. -/
def nodeContent (σ : StateSetting) (v : SValuation) (memo : List (String × Option Held))
    (tyOf : String → Option σ.Ty) (n : SNode σ) : Option Held :=
  match n.kind with
  | .val .own => v.own n.name
  | .val (.lit w) => some (.owned w)
  | .val (.row r args) => ((args.mapM (operandValue σ memo tyOf)).bind (σ.apply r)).map Held.owned
  | .val (.construct tag fields) =>
    ((fields.map (·.2)).mapM (contentValue memo)).map fun ws => .owned (.agg false tag (Parts.ofList (ws.map some)))
  | .val (.read ver path) => readContent σ memo tyOf ver path
  | .val (.refRead reads selection) =>
    match reads.filter (RefRead.selected (selection.origin v.took) v memo) with
    | [r] => r.content σ v memo tyOf
    | _ => none
  | .val (.slot ver src path) => src.read σ v memo tyOf ver path
  | .val (.extent ref) => do
    let h ← contentIn memo ref
    let some (.inr k) := derefStep h .len | none
    return .owned (.int 64 false (Int.ofNat k))
  | .val (.projection ver src) =>
    (src.contents (v.place src.root) (src.projection.bind (contentIn memo))
      (contentIn memo src.ref) (contentValue memo ver)).map Held.owned
  | .val (.checkedMeasure x y m) =>
    checkedObservation σ n.ty m (contentValue memo x) (contentValue memo y) (tyOf y)
  | .val (.measure x m) =>
    match contentValue memo x, tyOf x with
    | some w, some ty => (σ.measure ty m w).map fun z => Held.owned (.int 64 false z)
    | _, _ => none
  | .val (.summary ts) =>
    match ts.find? (RefTarget.selected v memo) with
    | some t =>
      if activeChoice v memo ts && sameHeld (v.own n.name) (t.given σ v memo tyOf n.name) then v.own n.name else none
    | none => v.own n.name
  | .val (.guarded ts src) =>
    if activeChoice v memo ts then
      match src with
      | some x => contentIn memo x
      | none => v.own n.name
    else none
  | .val (.ref ts) =>
    match ts.find? (RefTarget.selected v memo) with
    | some t => t.given σ v memo tyOf n.name
    | none => none
  | .val (.handed call) =>
    match call.gives σ v memo tyOf with
    | some (_, r) => some (.owned r)
    | none => v.own n.name
  | .ver .base => (v.base n.name).map Held.owned
  | .ver (.value x) => contentIn memo x
  | .ver (.write old place w) =>
    let put : Option Held :=
      match w with
      | .value x => contentIn memo x
      | .effect => v.own n.name
      | .consumed => none
    if place.isEmpty then put
    else
      match contentValue memo old, tyOf old with
      | some o, some ty =>
        match walkPath σ (contentIndex memo) o ty place, put with
        | some (p, _), some (.owned y) => (o.writeAt p (some y)).map Held.owned
        | some (p, _), none =>
          match w with
          | .value _ => none
          | _ => (o.writeAt p none).map Held.owned
        | _, _ => none
      | _, _ => none
  | .ver (.slots old src path wk) =>
    if src.within σ (v.place src.root) (src.projection.bind (contentIn memo)) (contentIn memo src.ref) (tyOf src.ref)
        (tyOf old) (contentValue memo old) then do
      let parent := src.projection.bind (contentIn memo)
      let cap := contentIn memo src.ref
      let w ← contentValue memo old
      let put : Option Owned := match wk with
        | .consumed => none
        | .value x => contentValue memo x
        | .effect => ownedOf (v.own n.name)
      let (_, q) ← src.address σ (contentIndex memo) (v.place src.root)
        parent cap (tyOf src.ref) (some w) path
      if q.isEmpty then
        match wk with
        | .consumed => none
        | .value x => contentIn memo x
        | .effect => v.own n.name
      else (w.writeAt q put).map Held.owned
    else none
  | .ver (.region old before src row) =>
    if src.within σ (v.place src.root) (src.projection.bind (contentIn memo)) (contentIn memo src.ref) (tyOf src.ref)
        (tyOf before) (contentValue memo before) then
      src.applyRegion σ row (row.positions.map fun x => (x, contentIndex memo x))
        (v.place src.root) (src.projection.bind (contentIn memo)) (contentIn memo src.ref)
        (tyOf src.ref) (contentValue memo before) (contentValue memo old) (v.own n.name)
    else none
  | .ver (.stored old call k t) =>
    if call.lacks σ v memo tyOf k t then none
    else
      match (contentValue memo old).bind (call.puts σ v memo tyOf k t) with
      | some w => some (.owned w)
      | none => contentIn memo old
  | .ver (.cond c choice chosen other) =>
    if v.holds c && choiceHolds memo choice then contentIn memo chosen else contentIn memo other
  | .ver (.joined j ins) =>
    match v.took j with
    | some i =>
      match ins[i]? with
      | some x => contentIn memo x
      | none => none
    | none => none
  | .ver (.header entering pats projected) =>
    if pats.any (·.whole) then v.own n.name
    else
      match contentValue memo entering, tyOf entering, v.own n.name with
      | some o, some ty, some (.owned h) =>
        some (.owned (headerOverlay σ projected o h ty pats))
      | _, _, _ => contentIn memo entering

-- spec STATE-2 9a18167327358c30
/-- A node's content under a valuation: a version's is what its definition
gives it, and a value's is what its definition gives it where that lies in
the range of the value's type. A value lies in its type's range wherever it
is read [STATE-2's type row], so a definition that gives another content at
an arrival gives the value none there: a value of its own of a branch the
arrival did not take, which the valuation may give anything. No node an
arrival's own path makes is touched, each having a value of its type
(`NewNodesTaken`). -/
def evalNode (σ : StateSetting) (v : SValuation) (memo : List (String × Option Held))
    (tyOf : String → Option σ.Ty) (n : SNode σ) : Option Held :=
  match n.kind with
  | .val _ => Option.filter (fun h => inTypeRange σ h n.ty) (nodeContent σ v memo tyOf n)
  | .ver _ => nodeContent σ v memo tyOf n

/-- The content of every node of a state under a valuation, by name, each
node after the older ones it names. -/
def evalAll (σ : StateSetting) (v : SValuation) (st : State σ) : List (String × Option Held) :=
  st.nodes.foldr (fun n memo => (n.name, evalNode σ v memo st.tyOf n) :: memo) []

-- spec STATE-1 59f4085a10290ab4
/-- What the frame of a state's values binds a value to: its content, or,
where it has none, the content `defaultHeld` gives its type. STATE-1's
valuation is free where a value's definition gives nothing at the arrival,
and STATE-2's type row, DER-1's problem and STATE-4's supremum take each
value's range with no condition; the model takes the least value. -/
def frameHeld (σ : StateSetting) (memo : List (String × Option Held)) (n : SNode σ) : Option Held :=
  match contentIn memo n.name with
  | some h => some h
  | none => defaultHeld σ n.ty

/-- The root of the frame of a state's values a node gives: a value, bound
by its name to what `frameHeld` gives it, with its type. A value is no
storage, so its root is a binding of its own name, which only a reference
value's validity reads. -/
def frameEntry (σ : StateSetting) (memo : List (String × Option Held)) (n : SNode σ) :
    Option (RootEntry σ.toRelSetting) :=
  match n.kind with
  | .val _ =>
    (frameHeld σ memo n).map fun h => { name := n.name, root := .binding ([], 0) n.name, held := h, ty := n.ty }
  | .ver _ => none

-- spec STATE-1 59f4085a10290ab4
/-- The frame a state's facts are read in under a valuation: each value the
state names, bound to its content, with its type (`frameEntry`); the stores
are the arrival's. Constant selections can read either store. -/
def frameOf (σ : StateSetting) (st : State σ) (memo : List (String × Option Held)) (entry now : Store)
    (history : σ.History) : RelFrame σ.toRelSetting :=
  { entry, now, history, roots := st.nodes.filterMap (frameEntry σ memo) }

/-- A valuation chooses, for each join a state names whose condition holds,
an input that was not left out. -/
def SValuation.choosesIn {σ : StateSetting} (v : SValuation) (st : State σ) : Prop :=
  ∀ e ∈ st.joins, v.holds e.1 = true → ∃ i ∈ e.2.2, v.took e.2.1 = some i

/-- The names a clause reads, its bound variables left out. -/
def Stated.names : Stated → List String
  | .rel r => r.names
  | .range c =>
    let bound := c.binders.map (·.var)
    ((c.binders.flatMap fun b => b.lo.names ++ b.hi.names) ++ c.guards.flatMap Rel.names ++
      c.concl.flatMap Rel.names).eraseDups.filter (!bound.contains ·)

/-- Definedness is separate from the branch and route tests. Failure
cannot turn an active claim into an inactive one. -/
def Fact.exitDefined (σ : StateSetting) (st : State σ) (memo : List (String × Option Held))
    (fact : Fact) : Bool :=
  fact.backExit.all fun d => (d.read σ (contentIn memo) st.tyOf).isSome

theorem Fact.exitDefined_of_none {σ : StateSetting} {st : State σ} {memo : List (String × Option Held)}
    {f : Fact} (h : f.backExit = none) : f.exitDefined σ st memo = true := by
  unfold Fact.exitDefined
  rw [h]
  rfl

-- spec STATE-1 59f4085a10290ab4
-- spec STATE-2 9a18167327358c30
/-- Each fact of a state whose condition holds is true under a valuation, in
the frame of the state's values and these stores. An active protected
return has a defined exit read. Each value a fact of a
value's type whose condition holds names has a content of its own. STATE-2's
type row enters where the value is read, so that fact says the value exists
there; the frame's least value (`frameHeld`) stands only for a value whose
type facts' conditions do not hold at the arrival. -/
def FactsHold (σ : StateSetting) (st : State σ) (v : SValuation) (entry now : Store)
    (history : σ.History) : Prop :=
  ∀ fact ∈ st.facts, v.holds fact.cond = true →
    (fact.Selected (frameOf σ st (evalAll σ v st) entry now history) →
      Holds σ.toRelSetting (frameOf σ st (evalAll σ v st) entry now history) fact.stated) ∧
    (fact.source = .type → ∀ x ∈ fact.stated.names, st.isVal x = true →
      (contentIn (evalAll σ v st) x).isSome = true) ∧
    fact.exitDefined σ st (evalAll σ v st) = true

/-- Only the matching active occurrence supplies the operation check.
A clause with the same id or the same length terms is insufficient. -/
theorem FactsHold.back_agrees {σ : StateSetting} {st : State σ} {v : SValuation}
    {entry now : Store} {history : σ.History} (h : FactsHold σ st v entry now history)
    {fact : Fact} (member : fact ∈ st.facts) (active : v.holds fact.cond = true)
    {d : BackExit} (link : fact.backExit = some d) :
    d.agrees σ (contentIn (evalAll σ v st)) st.tyOf = true := by
  have defined := (h fact member active).2.2
  unfold Fact.exitDefined at defined
  rw [link] at defined
  exact BackExit.agrees_of_read (d := d) defined

/-! ## Observations of a formal referent

The descriptor stays symbolic. EFF-5 widens a position only when
resolving the finite comparison region at an arrival. -/

def Term.positionArithmetic (σ : StateSetting) (xs : List String) : Term → Bool
  | .lit .. => true
  | .name x => xs.contains x || (σ.constant x).isSome
  | .add a b | .sub a b | .mul a b =>
    a.positionArithmetic σ xs && b.positionArithmetic σ xs
  | _ => false

def ReadUse.keepPosition (σ : StateSetting) (d : FormalReads) (req : Bool) (u : ReadUse) (t : Term) : Bool :=
  !(t.names.any fun x => x == d.result || u.scope.any (·.var == x)) &&
    (req || t.positionArithmetic σ d.byValue)

/-- This is the frame of evaluated arguments for computing a frozen
position. The entry premise supplies validity at the call. It cannot
depend on whether a subsequent write has invalidated a reference. -/
def frozenIndex {σ : StateSetting} (st : State σ) (entry : Store)
    (memo : List (String × Option Held)) (d : FormalReads) (t : Term) : Option Int :=
  let τ : RelSetting := { σ.toRelSetting with History := Unit, refValid := fun _ _ => true }
  let roots : List (RootEntry τ) := d.params.filterMap fun x =>
    match st.tyOf (entryVerName x), contentIn memo (entryVerName x) with
    | some ty, some h => some { name := x, root := .binding ([], 0) x, held := h, ty }
    | _, _ => none
  let f : RelFrame τ := { entry, now := entry, history := (), roots }
  evalInt τ f t

def Term.observation (pos : Term → ObservationStep) : Term → ObservationPath
  | .deref _ => []
  | .field t f => t.observation pos ++ [.field f]
  | .payload t v f => t.observation pos ++ [.payload v f]
  | .index t i => t.observation pos ++ [pos i]
  | .measure t m => t.observation pos ++ [.measure m]
  | _ => [.missing]

/-- A position that is a name or a literal has a value at every call. -/
def Term.direct : Term → Bool
  | .name _ | .lit .. => true
  | _ => false

/-- The step of a kept position. One that a read gives may have no value, in the
form formation gives it: a range clause owes no definedness of what its guards
and conclusions read, and states nothing where such a read selects no slot [REL-4].
No element is then read at the position, and the step is one below every offset. The
rule is the same for a read outside a range clause, whose definedness is owed apart
from this. -/
def keptStep (eval : Term → Option Int) (t : Term) : ObservationStep :=
  match eval t.norm with
  | some z => .index z
  | none => if t.direct then .missing else .index (-1)

def ReadUse.region (σ : StateSetting) (d : FormalReads) (req : Bool)
    (eval : Term → Option Int) (u : ReadUse) : ObservationPath :=
  u.term.observation fun t => if u.keepPosition σ d req t then keptStep eval t else .every

/-- Entry-only selections participate in the contract footprint. They
do not impose equality on the current version. -/
def FormalReads.regions (σ : StateSetting) (d : FormalReads) (eval : Term → Option Int)
    (includeEntry : Bool) : List ObservationPath :=
  let clauses := fun (req : Bool) (uses : List ReadUse) =>
    (uses.filter fun u => includeEntry || u.selection == some false).map (ReadUse.region σ d req eval)
  d.rows.map (RowRegion.region eval) ++ clauses true d.requirements ++ clauses false d.postconditions

/-- Private referent storage for the requested store version. -/
def captureContents (s : Store) : Held → Option Owned
  | .ref p _ => ownedAt s p
  | .range _ es _ => some (projectRange s es)
  | _ => none

/-- Whether a reference's value is one captured at a place, with values of
the type there. The elements of a range lie apart, as the slots of one run
do (L4), so a write within one leaves every other as it was. -/
def captureTyped (σ : StateSetting) (ty : σ.Ty) (mode : Option RangeMode)
    (s : Store) (p : Place) : Held → Bool
  | .ref q _ => mode.isNone && p == q && (ownedAt s p).any (fun w => typedHeld σ (.owned w) ty)
  | .range b es _ =>
    mode.isSome && p == b && placesApart es &&
      (σ.entryElement ty).isSome == b.keyed && (σ.element ty).any fun el =>
      es.all fun q => b.covers q && (ownedAt s q).any (fun w => typedHeld σ (.owned w) el)
  | _ => false

/-- The observations of a formal's referent, one list for each region. Each is
compared with its own: lists joined end to end can agree where the offsets of
two selections differ. -/
def observedEach {σ : StateSetting} (st : State σ) (d : FormalReads)
    (memo : List (String × Option Held)) (entry : Store) (ty : σ.Ty)
    (w : Option Owned) (includeEntry : Bool := false) : List (List ObservedPart) :=
  let eval := frozenIndex st entry memo d
  (d.regions σ eval includeEntry).map fun path =>
    observePath σ (fun x => eval (.name x)) path [] ty w d.mode.isSome

def observed {σ : StateSetting} (st : State σ) (d : FormalReads)
    (memo : List (String × Option Held)) (entry : Store) (ty : σ.Ty)
    (w : Option Owned) (includeEntry : Bool := false) : List ObservedPart :=
  (observedEach st d memo entry ty w includeEntry).flatten

/-- Whether a formal's version agrees with the store at the point: the
snapshot is the store at entry, and the version is observed as the store is.
An observation below a selection that fails tells no content from another, so
the version of a range also has the range's length. Any other referent the
formal observes has a content in the version where the store has one, and each
lies in its type's range. -/
def formalAgreement {σ : StateSetting} (st : State σ) (d : FormalReads)
    (memo : List (String × Option Held)) (entry now : Store) (root ver : String) (p : Place) : Bool :=
  let e := entryVerName root
  match contentIn memo d.capture, st.tyOf e, st.tyOf ver with
  | some h, some ty, some current =>
    let actual := captureContents now h
    let version := contentValue memo ver
    let parts := observedEach st d memo entry ty actual
    st.isVer e && st.isVer ver && σ.sameTy ty current &&
      sameHeld (some h) (contentIn memo (entryVerName d.parameter)) &&
      captureTyped σ ty d.mode entry p h &&
      decide (contentValue memo e = captureContents entry h) &&
      (match h with
       | .range _ es _ => version.any fun w => w.partCount == es.length
       | _ => parts.isEmpty || (version.isSome == actual.isSome &&
           version.all (fun w => inTypeRange σ (.owned w) current) &&
           actual.all (fun w => inTypeRange σ (.owned w) current))) &&
      parts.all (·.all (·.typed)) && decide (parts = observedEach st d memo entry ty version)
  | _, _, _ => false

/-- A synthetic formal root is never an ordinary source binding. -/
def State.formal? {σ : StateSetting} (st : State σ) (r : String) : Option FormalReads :=
  if st.known.isEmpty || st.names.any (·.2 == r) then none else st.known.lookup r

def RootAgreement {σ : StateSetting} (st : State σ) (memo : List (String × Option Held))
    (entry now : Store) (root ver : String) (p : Place) : Prop :=
  match st.formal? root with
  | some d => formalAgreement st d memo entry now root ver p = true
  | none =>
    now.get? p = contentIn memo ver ∧
    (∀ h ty, now.get? p = some h → st.tyOf ver = some ty → typedHeld σ h ty = true) ∧
    (st.has (entryVerName root) = true → entry.get? p = contentIn memo (entryVerName root) ∧
      ∀ h ty, entry.get? p = some h → st.tyOf (entryVerName root) = some ty → typedHeld σ h ty = true)

-- spec STATE-1 59f4085a10290ab4
/-- STATE-1's meaning of a state for a frame of chapter 10, under a
valuation. The valuation chooses among each join's inputs. The frame
has no bound variables and binds exactly the readable names to their
typed contents. Ordinary roots agree with the stores at the point and at
entry where placed. Formal referents retain their complete entry snapshot
and agree at the current observations of STATE-6. The selected facts hold. -/
def ModelsUnder (σ : StateSetting) (st : State σ) (f : RelFrame σ.toRelSetting) (v : SValuation) : Prop :=
  v.choosesIn st ∧ f.bound = [] ∧
  (∀ e ∈ f.roots, ∃ r ver, st.names.lookup e.name = some r ∧ st.roots.lookup r = some ver ∧
      contentIn (evalAll σ v st) ver = some e.held ∧ st.tyOf ver = some e.ty) ∧
  (∀ e ∈ f.roots, typedHeld σ e.held e.ty = true) ∧
  (∀ x r ver h, st.names.lookup x = some r → st.roots.lookup r = some ver →
      contentIn (evalAll σ v st) ver = some h → ∃ e ∈ f.roots, e.name = x) ∧
  (∀ r ∈ st.roots, ∀ p, v.place r.1 = some p →
      RootAgreement st (evalAll σ v st) f.entry f.now r.1 r.2 p) ∧
  FactsHold σ st v f.entry f.now f.history

/-- A state describes a frame when some valuation makes it so: the frames
of the arrivals the state describes, `Derivation.models`. -/
def Models (σ : StateSetting) (st : State σ) (f : RelFrame σ.toRelSetting) : Prop :=
  ∃ v, ModelsUnder σ st f v

/-- An arrival at a point: the store there and at the activation's entry,
the execution's history, the place of each root of the activation, and the
input each join of the activation took most recently, which is the edge its
activation took in the current iteration of each enclosing loop. -/
structure ArrivalAt (σ : StateSetting) where
  store : Store
  entry : Store
  history : σ.History
  place : String → Option Place
  took : String → Option Nat

-- spec STATE-1 59f4085a10290ab4
/-- STATE-1 for one arrival, under a valuation consistent with it: the
valuation's places and join choices are the arrival's. Each root has
a place and satisfies the same store comparisons as in ModelsUnder.
Each active fact holds under its route test. -/
def CoversUnder (σ : StateSetting) (st : State σ) (a : ArrivalAt σ) (v : SValuation) : Prop :=
  v.took = a.took ∧ v.place = a.place ∧ v.choosesIn st ∧
  (∀ r ∈ st.roots, ∃ p, a.place r.1 = some p ∧
    RootAgreement st (evalAll σ v st) a.entry a.store r.1 r.2 p) ∧
  FactsHold σ st v a.entry a.store a.history

/-- A state covers an arrival when some valuation consistent with it makes
STATE-1 hold. -/
def Covers (σ : StateSetting) (st : State σ) (a : ArrivalAt σ) : Prop :=
  ∃ v, CoversUnder σ st a v

/-- The root of the point frame a name in scope gives: where its root's
version has a content, the name holding it with the version's type, at the
root its place has in the arrival, whose validity a referent selection
reads. -/
def pointEntry (σ : StateSetting) (st : State σ) (v : SValuation) (x : String) :
    Option (RootEntry σ.toRelSetting) :=
  match st.names.lookup x with
  | some r =>
    match st.rootVer r, v.place r with
    | some ver, some p =>
      match contentIn (evalAll σ v st) ver, st.tyOf ver with
      | some h, some ty => some { name := x, root := p.root, held := h, ty }
      | _, _ => none
    | _, _ => none
  | none => none

/-- The frame of the names a state reads at an arrival, under a valuation:
each name in scope whose root's version has a content, holding it with the
version's type, between the arrival's stores. A state that covers the
arrival describes it (`StateProof.coversUnder_models`). -/
def pointFrame (σ : StateSetting) (st : State σ) (v : SValuation) (a : ArrivalAt σ) : RelFrame σ.toRelSetting :=
  { entry := a.entry, now := a.store, history := a.history,
    roots := st.names.filterMap fun p => pointEntry σ st v p.1 }

/-- Whether a read reaches what a frame holds: a name is a root of the frame
or a const it reads, and a referent selection follows a valid reference to a
place the store holds, at the point or at the function's entry as the read
says. -/
def readHolds (σ : RelSetting) (f : RelFrame σ) (t : Term) : Bool :=
  match readAt σ f false t with
  | some (.place s p, _, _) => (s.get? p).isSome
  | some _ => true
  | none => (evalVal σ f t).isSome

/-- Whether each read of a list reaches what a frame holds (`readHolds`). -/
def frameReads (σ : StateSetting) (f : RelFrame σ.toRelSetting) (ts : List Term) : Bool :=
  ts.all (readHolds σ.toRelSetting f)

/-- What the reads of a list reach holds values at an arrival: in the point
frame of every valuation that covers it, each read reaches what the frame
holds. A consumed place is read nowhere [OWN-17], and a reference that is
read is valid [REF-2]: `InvariantRootsLive` says it of what the invariants
read, from chapter 7's judgment of those reads. -/
def ReadsHeld (σ : StateSetting) (st : State σ) (a : ArrivalAt σ) (ts : List Term) : Prop :=
  ∀ v, CoversUnder σ st a v → frameReads σ (pointFrame σ st v a) ts = true

/-- What deciding STATE-1 for an arrival under a valuation found: how many
roots' contents it compared, how many facts it evaluated, each by its
source, and each content or fact that failed. -/
structure CoverReport where
  contents : List String := []
  facts : List FactSource := []
  problems : List String := []

/-- No problem where a check holds, else the one problem it names. -/
def problemUnless (c : Bool) (m : String) : List String :=
  if c then [] else [m]

/-- No problem where a place holds no value or the version has no type, else
the problem that the value is not one of the type, where it is not. -/
def typedProblem (σ : StateSetting) (h : Option Held) (ty : Option σ.Ty) (m : String) : List String :=
  match h, ty with
  | some h, some ty => problemUnless (typedHeld σ h ty) m
  | _, _ => []

/-- What fails of a join's choice under a valuation: where its condition
holds, it took one of the inputs it kept. -/
def joinProblems (v : SValuation) (e : Cond × String × List Nat) : List String :=
  problemUnless (!(v.holds e.1 && !(e.2.2.any fun i => v.took e.2.1 == some i)))
    s!"the join {e.2.1} took an input it left out"

/-- What fails of an ordinary root placed at `p`: the store holds its
version's content there, a value of the version's type, and, where the state
has the root's version at entry, the entry store held that version's content
there, a value of its type. -/
def ordinaryRootProblems (σ : StateSetting) (st : State σ) (a : ArrivalAt σ)
    (memo : List (String × Option Held)) (root ver : String) (p : Place) : List String :=
  problemUnless (sameHeld (a.store.get? p) (contentIn memo ver))
      s!"the root {root} does not hold the content of its version {ver}" ++
    typedProblem σ (a.store.get? p) (st.tyOf ver)
      s!"the root {root} does not hold a value of its version's type" ++
    (if st.has (entryVerName root) then
      problemUnless (sameHeld (a.entry.get? p) (contentIn memo (entryVerName root)))
          s!"the root {root} did not hold the content of its version at entry at the activation's entry" ++
        typedProblem σ (a.entry.get? p) (st.tyOf (entryVerName root))
          s!"the root {root} did not hold a value of its version's type at the activation's entry"
    else [])

/-- What fails of a root placed at `p` (`RootAgreement`): a formal referent's
observations and entry snapshot, or an ordinary root's contents. -/
def placedRootProblems (σ : StateSetting) (st : State σ) (a : ArrivalAt σ)
    (memo : List (String × Option Held)) (root ver : String) (p : Place) : List String :=
  match st.formal? root with
  | some d =>
    problemUnless (formalAgreement st d memo a.entry a.store root ver p)
      s!"the root {root} disagrees with its observations or entry snapshot"
  | none => ordinaryRootProblems σ st a memo root ver p

/-- What fails of a root of a state at an arrival: it has a place, and
agrees with the stores there. -/
def rootProblems (σ : StateSetting) (st : State σ) (a : ArrivalAt σ)
    (memo : List (String × Option Held)) (root ver : String) : List String :=
  match a.place root with
  | some p => placedRootProblems σ st a memo root ver p
  | none => [s!"the root {root} has no place"]

/-- What fails of a fact under a valuation (`FactsHold`): where its
condition holds and its route selects it, it is true in the frame, and a
fact of a value's type names only values with a content. -/
def factProblems (σ : StateSetting) (st : State σ) (v : SValuation)
    (memo : List (String × Option Held)) (fr : RelFrame σ.toRelSetting) (fact : Fact) : List String :=
  if v.holds fact.cond then
    problemUnless (!fact.selectedAt fr ||
        (fact.exitDefined σ st memo && decideStated σ.toRelSetting fr fact.stated))
        s!"the fact {fact.id} ({fact.source.text}) is not true" ++
      problemUnless (!(fact.source == .type &&
          fact.stated.names.any (fun x => st.isVal x && (contentIn memo x).isNone)))
        s!"the fact {fact.id} ({fact.source.text}) names a value with no content"
  else []

/-- Decide STATE-1 for an arrival under a valuation whose places and join
choices are the arrival's: each join's choice, each root's place and
agreement with the stores (`rootProblems`), and each fact whose condition
holds, decided over its finite ranges, with, for a fact of a value's type,
that the value it names has a content. `kind` names the transfer that made
each version, for the report. -/
def checkCovers (σ : StateSetting) (st : State σ) (a : ArrivalAt σ) (v : SValuation)
    (kind : String → String) : CoverReport :=
  let memo := evalAll σ v st
  let fr := frameOf σ st memo a.entry a.store a.history
  let r : CoverReport := {}
  let r := st.joins.foldl (fun r e => { r with problems := r.problems ++ joinProblems v e }) r
  let r := st.roots.foldl (fun r rv =>
    { r with contents := r.contents ++ [kind rv.2],
             problems := r.problems ++ rootProblems σ st a memo rv.1 rv.2 }) r
  st.facts.foldl (fun r fact =>
    { r with facts := r.facts ++ (if v.holds fact.cond then [fact.source] else []),
             problems := r.problems ++ factProblems σ st v memo fr fact }) r

/-- Decide that each form a state carries is true in the frame of its values
at an arrival under a valuation. A carried form is no fact, so STATE-1 does
not say it, while a later join reads it as a fact of each input [STATE-4]. -/
def checkCarried (σ : StateSetting) (st : State σ) (a : ArrivalAt σ) (v : SValuation) : List String :=
  if st.carried.isEmpty then []
  else
    let fr := frameOf σ st (evalAll σ v st) a.entry a.store a.history
    st.carried.flatMap fun c =>
      problemUnless (decideStated σ.toRelSetting fr (.rel c.rel)) s!"the carried form {c.id} is not true"

-- spec STATE-1 c03912870898eb85
/-- A state is contradictory when no valuation that chooses among its joins'
inputs makes its facts true. -/
def Contradictory (σ : StateSetting) (st : State σ) : Prop :=
  ∀ v entry now history, v.choosesIn st → ¬ FactsHold σ st v entry now history

/-- The relation `0 < 0`, which no frame makes true. -/
def falsumRel : Rel := .cmp .lt (.lit 8 false 0) (.lit 8 false 0)

/-- The obligation of a relation no frame makes true: a derivation derives
it in a state exactly where it finds the state contradictory [DER-1]. -/
def Obligation.falsum : Obligation := .holds .localInvariant 0 (.rel falsumRel) none

-- spec STATE-1 c03912870898eb85
/-- Whether a state is contradictory, as a rule asks it: the one derivation
finds it so [DER-1]. -/
def contradictoryIn {σ : StateSetting} (derives : State σ → Obligation → Bool) (st : State σ) : Bool :=
  derives st .falsum

-- spec STATE-1 fa1fbc6be5418a00
/-- An instance whose entry state is contradictory is uninhabited: the one
derivation derives every obligation of its body from that contradiction,
since every state of its body holds the entry state's facts, and every other
judgment of its body still applies. -/
def Uninhabited {σ : StateSetting} (derives : State σ → Obligation → Bool) (entry : State σ) : Bool :=
  contradictoryIn derives entry

/-- The derivation part L8 fills: its states are this part's, and a state
describes the frames STATE-1 gives it; whether an obligation is derived is
part L9's, `derives`. -/
def stateDerivation (σ : StateSetting) (derives : State σ → Obligation → Bool) : Derivation σ.toRelSetting :=
  { State := State σ, derives, models := Models σ }

namespace State

variable {σ : StateSetting}

/-- The root of a range formal indexes the entry capture directly. -/
def projectionOf (st : State σ) (root : String) : Option String := do
  let d ← st.formal? root
  guard d.mode.isSome
  return d.capture

def rangeSource (st : State σ) (root ref : String) : RangeSource :=
  ⟨root, st.canon ref, st.projectionOf root, []⟩

/-- The source of what a write through the reference `ref` writes of the root:
the reference's, with its locations below the root (`RangeSource.within`). -/
def writeSource (st : State σ) (locs : String → List HeaderLoc) (root ref : String) : RangeSource :=
  { st.rangeSource root ref with locs := (locs (st.canon ref)).filter (·.root == root) }

def writeVersion (st : State σ) (root old : String) (path : SPath) (wk : WriteKind) : Ver :=
  match st.projectionOf root with
  | some r => .slots old (st.rangeSource root r) path wk
  | none => .write old path wk

-- spec STATE-3 903a84450cbeb198
-- spec STATE-3 1575058549a22603
/-- A step that writes a place of a root gives the root a new version, named
`ver`, whose read along a path `evalNode` gives by STATE-3's cases; a step
that writes a value to the whole root gives the version whose content is
that value. A write removes no fact: a fact about a value of the old version
stays a fact about that value, since facts name values and not places. -/
def write (st : State σ) (root : String) (place : SPath) (w : WriteKind) (ver : String) : State σ :=
  match st.rootVer root with
  | some old =>
    match st.tyOf old with
    | some ty =>
      let k : Ver :=
        match place, w with
        | [], .value x => .value x
        | _, _ => st.writeVersion root old place w
      (st.addNode ver (.ver k) ty).setRoot root ver
    | none => st
  | none => st

/-- The version that holds target `i`'s new content under its condition
[STATE-3]. An effect write takes this version's value from the arrival. -/
def writtenVersion (ver : String) (i : Nat) : String := ver ++ "#" ++ toString i

/-- What a write through a reference takes of the state before its step: the
locations of each reference value, and for an entry of a call's row the entry
with the roots, whose versions its places resolve in [EFF-5]. -/
structure ThroughSource where
  locs : RefTarget → String → List HeaderLoc
  entry : Option (RowRegion × List (String × String)) := none

-- spec STATE-3 850e716528c9f866
/-- A write through a reference whose value is several paths: each target's
root gets the new version under the condition that selects that target, and
keeps its old version under the others. -/
def writeThrough (st : State σ) (ref : String) (targets : List RefTarget) (place : SPath) (w : WriteKind)
    (ver : String) (region : ThroughSource) : State σ :=
  targets.zipIdx.foldl (fun st (t, i) =>
    match st.rootVer t.root with
    | some old =>
      match st.tyOf old with
      | some ty =>
        let fresh := writtenVersion ver i
        let chosen := ver ++ "?" ++ toString i
        let update := match region.entry with
          | some (row, roots) =>
            Ver.region old ((roots.lookup t.root).getD old) (st.writeSource (region.locs t) t.root ref) row
          | none => if t.capture == .plain then st.writeVersion t.root old (t.path ++ place) w
            else Ver.slots old (st.writeSource (region.locs t) t.root (t.capture.source ref)) (t.capture.below ++ place) w
        let st := st.addNode fresh (.ver update) ty
        (st.addNode chosen (.ver (.cond t.cond t.choice fresh old)) ty).setRoot t.root chosen
      | none => st
    | none => st) st

/-- A reference originates at a stored target list or follows an older
node. A join adds its input literal on the way to that node. Both full
targets and the selector paths of a parent follow these same edges. -/
def targetInputs {α : Type} (kind : NodeKind) (stored : List RefTarget → List α)
    (follow : Cond → String → List α) : List α :=
  match kind with
  | .val (.summary ts) | .val (.ref ts) => stored ts
  | .val (.read y []) | .ver (.value y) | .ver (.write _ [] (.value y)) => follow [] y
  | .ver (.joined j ins) => ins.zipIdx.flatMap fun (y, i) => follow [⟨j, i⟩] y
  | _ => []

/-- At an arrival follow only the join inputs it took. Keep the
conditions on the resulting targets for their ordinary selection. -/
def targetsVia (st : State σ) (holds : Cond → Bool) : Nat → String → List RefTarget
  | 0, _ => []
  | n + 1, x =>
    match st.node? (st.canon x) with
    | none => []
    | some node => targetInputs node.kind id fun c y =>
      if !holds c then [] else
      let ts := st.targetsVia holds n y
      if c.isEmpty then ts else ts.map fun t => { t with cond := c ++ t.cond }

/-- The paths of a reference value under all join conditions. -/
def targetsOf (st : State σ) : Nat → String → List RefTarget :=
  st.targetsVia (fun _ => true)

/-- The locations of a reference value of the state, over the paths admitted by
`keep`, with those of each value read on the way: a run several paths slice is
read once. A target a header saved has the location `saved` gives it, and a
part of a run, or a place below one of its elements or below a saved
reference, is below the locations of what it is taken of. The nesting of
those, each older than its part, is at most the number given. -/
def locationsIn (st : State σ) (keep : RefTarget → Bool) (saved : RefTarget → HeaderLoc → Option HeaderLoc) :
    Nat → String → List (String × List HeaderLoc) → List HeaderLoc × List (String × List HeaderLoc)
  | 0, _, seen => ([], seen)
  | n + 1, x, seen =>
    match seen.lookup x with
    | some ls => (ls, seen)
    | none =>
      let (ls, seen) := ((st.targetsOf st.nodes.length x).filter keep).foldl (fun (ls, seen) t =>
        let below := fun (l : HeaderLoc) =>
          if l.cover then { l with mode := t.capture.mode? }
          else { l with steps := l.steps ++ t.capture.steps.map .run, mode := t.capture.mode? }
        match t.capture, t.capture.parent? with
        | .saved l, _ => (ls ++ (saved t l).toList, seen)
        | .element parent path, _ =>
          let (ps, seen) := st.locationsIn keep saved n parent seen
          (ls ++ (ps.filter (·.root == t.root)).map fun l =>
            if l.cover then { l with suffix := l.suffix ++ path.shape, mode := none, lengths := l.lengths || t.entriesLength }
            else { l with steps := l.steps ++ path.shape, mode := none, number := t.numbered }, seen)
        | _, some parent =>
          let (ps, seen) := st.locationsIn keep saved n parent seen
          (ls ++ (ps.filter (·.root == t.root)).map below, seen)
        | _, none =>
          let keyed := t.capture.isRun && (st.tyOf x).any fun ty =>
            (σ.referent ty).any fun base => (σ.entryElement base).isSome
          let steps := t.path.shape ++ (if keyed then [.run .entries] else [])
          (ls ++ [below { root := t.root, steps }], seen)) ([], seen)
      let ls := ls.eraseDups
      (ls, (x, ls) :: seen)

/-- A slice or part inherits its parent's join literals and header choice.
Keep only paths selected by this target, including when tracing back to the
run it came from. Each alternative gets its own write version, so the list
check still visits all alternatives. -/
def onTargetPath (selected t : RefTarget) : Bool :=
  t.choice == selected.choice && t.cond.all selected.cond.contains

def locationsOf (st : State σ) (selected : RefTarget) (x : String) : List HeaderLoc :=
  (st.locationsIn (onTargetPath selected) (fun _ l => some l) (st.nodes.length + 1) x []).1

/-- Whether a reference value has a known place whichever join inputs an
arrival took. An input without one adds no path to `targetsOf`, so the paths
alone do not show that it may be the value [REF-1, STATE-4]. -/
def targetsKnown (st : State σ) : Nat → String → Bool
  | 0, _ => false
  | n + 1, x =>
    match st.node? (st.canon x) with
    | none => false
    | some node =>
      match node.kind with
      | .val (.summary ts) | .val (.ref ts) => !ts.isEmpty
      | .val (.read y []) | .ver (.value y) | .ver (.write _ [] (.value y)) => st.targetsKnown n y
      | .ver (.joined _ ins) => !ins.isEmpty && ins.all fun y => st.targetsKnown n y
      | _ => false

/-- Whether every path to the point gives a reference value a known place. -/
def placesKnown (st : State σ) (ref : String) : Bool :=
  st.targetsKnown st.nodes.length ref

/-- The integer a subscript is where it is a literal, a value of its type. -/
def litIndex (st : State σ) (x : String) : Option Int :=
  match st.node? x with
  | some ⟨_, .val (.lit (.int b s z)), ty⟩ => if inTypeRange σ (.owned (.int b s z)) ty then some z else none
  | _ => none

-- spec STATE-3 615ddf22e2e33a95
/-- The version whose content along `p` the version `ver` keeps, where `ver`
is a write whose place the steps alone separate from `p` [STATE-3]. -/
def beforeWrite (st : State σ) (ver : String) (p : SPath) : Option String :=
  match st.node? ver with
  | some ⟨_, .ver (.write old place _), ty⟩ =>
    if SPath.apart st.litIndex p place && (st.tyOf old).any (σ.sameTy ty) then some old else none
  | _ => none

-- spec STATE-3 615ddf22e2e33a95
/-- `beforeWrite`, for a write through a reference too: under no condition
its version is the write's own, and under one that selects a target the read
is known where the version keeps the old content along `p` either way, the
target's write leaving it there. -/
def unwritten (st : State σ) (ver : String) (p : SPath) : Option String :=
  match st.node? ver with
  | some ⟨_, .ver (.cond c choice chosen other), ty⟩ =>
    if !(st.tyOf chosen).any (σ.sameTy ty) then none
    else if c.isEmpty && choice.isNone then some chosen
    else if st.beforeWrite chosen p == some other then some other else none
  | _ => st.beforeWrite ver p

-- spec STATE-3 615ddf22e2e33a95
/-- The value a write gave the version `ver`, with the rest of `p` below the
place it wrote, where the steps alone put `p` at or below that place
[STATE-3]. -/
def writtenAt (st : State σ) (ver : String) (p : SPath) : Option (String × SPath) :=
  match st.node? ver with
  | some ⟨_, .ver (.write old place (.value x)), ty⟩ =>
    if (st.tyOf old).any (σ.sameTy ty) && ((pathTy σ ty place).bind fun t => (st.tyOf x).map (σ.sameTy t)) == some true
    then (SPath.below st.litIndex p place).map fun rest => (x, rest)
    else none
  | _ => none

/-- The elements a call's row writes, as its reference argument and the
row's entry name them: a path to them, the ends of the run of elements where
they are one, and the path below each. None where the argument may name
several places or a place known only at an arrival. -/
def rowPlace (st : State σ) (src : RangeSource) (row : RowRegion) :
    Option (SPath × Option (String × String) × SPath) :=
  match src.projection, st.node? src.ref with
  | none, some ⟨_, .val (.ref [t]), _⟩ =>
    if t.projection.isSome || t.root != src.root then none
    else match t.capture, row.selection with
      | .plain, .whole => some (t.path ++ row.path ++ row.suffix, none, [])
      | .plain, .interval lo hi => some (t.path ++ row.path, some (lo, hi), row.suffix)
      | .interval _ lo hi none, .whole =>
        if row.path.isEmpty && row.suffix.isEmpty then some (t.path, some (lo, hi), []) else none
      | _, _ => none
  | _, _ => none

/-- Whether a comparison of two literals alone puts a subscript outside a
run: before its start, at or past its end, or in a run that is empty. -/
def outsideRun (st : State σ) (i lo hi : String) : Bool :=
  let atMost := fun x y => match st.litIndex x, st.litIndex y with
    | some x, some y => decide (x ≤ y)
    | _, _ => false
  (match st.litIndex i, st.litIndex lo with
    | some i, some lo => decide (i < lo)
    | _, _ => false) || atMost hi i || atMost hi lo

/-- Whether the steps alone separate a path from the elements a call's row
writes: from the path to them, or, below it, by a subscript outside the run
[OWN-7]. -/
def apartFromRow (st : State σ) : SPath → SPath → Option (String × String) → Bool
  | .index i :: _, [], some (lo, hi) => st.outsideRun i lo hi
  | s :: p, t :: q, run => s.apart st.litIndex t || (s.passes st.litIndex t && st.apartFromRow p q run)
  | _, _, _ => false

/-- The version and path a value reads, where it is a read of one. -/
def readOf (st : State σ) (x : String) : Option (String × SPath) :=
  match st.node? x with
  | some ⟨_, .val (.read ver path), _⟩ => some (ver, path)
  | _ => none

/-- The one target of a reference that names a place of its root by a path. -/
def onePlace (st : State σ) (src : RangeSource) : Option RefTarget :=
  match src.projection, st.node? src.ref with
  | none, some ⟨_, .val (.ref [t]), _⟩ =>
    if t.capture == .plain && t.projection.isNone && t.root == src.root then some t else none
  | _, _ => none

/-- Whether a call made the version `ver` from `before` by writes through the one
reference of `src`, under no condition. -/
def onlyThrough (st : State σ) (src : RangeSource) (before : String) : Nat → String → Bool
  | 0, _ => false
  | n + 1, ver =>
    ver == before ||
      match st.node? ver with
      | some ⟨_, .ver (.region old _ from_ _), _⟩ =>
        from_.root == src.root && from_.ref == src.ref && from_.projection.isNone && st.onlyThrough src before n old
      | some ⟨_, .ver (.stored old _ _ t), _⟩ =>
        t.src.root == src.root && t.src.ref == src.ref && t.src.projection.isNone && st.onlyThrough src before n old
      | some ⟨_, .ver (.cond [] none chosen _), _⟩ => st.onlyThrough src before n chosen
      | _ => false

/-- The version before the call that made `ver` of type `ty`, where the call wrote
through one reference to a place apart from the window at `path`. Where a subscript
separates the two, the reference was formed in that version, so both subscripts select
elements of one content [OWN-7]. -/
def belowCall (st : State σ) (src : RangeSource) (before ver : String) (path : SPath) (ty : σ.Ty) : Option String :=
  (st.onePlace src).bind fun t =>
    if (st.tyOf t.ver).any (σ.sameTy ty) && (st.tyOf before).any (σ.sameTy ty) &&
        st.onlyThrough src before st.nodes.length ver &&
        (SPath.fieldsPart path t.path || (t.ver == before && SPath.apart st.litIndex path t.path)) then some before
    else none

/-- The version below a write of `ver`, for the window at `path`: past a write or a
call the steps alone separate from the window (`belowCall`), or past a write at or below
an element of it whose position a literal gives, with that position and the value where
the write put a whole element. A write through a reference to one place under no
condition is that write [STATE-3]. -/
def belowWrite (st : State σ) (ver : String) (path : SPath) : Option (String × Option (Int × Option String)) :=
  match st.node? ver with
  | some ⟨_, .ver (.cond [] none chosen _), ty⟩ =>
    if (st.tyOf chosen).any (σ.sameTy ty) then some (chosen, none) else none
  | some ⟨_, .ver (.write old place (.value x)), ty⟩ =>
    if !(st.tyOf old).any (σ.sameTy ty) then none
    else if SPath.apart st.litIndex path place then some (old, none)
    else match SPath.below st.litIndex place path with
      | some (.index i :: rest) =>
        (st.litIndex i).map fun z => (old, some (z, if rest.isEmpty then some x else none))
      | _ => none
  | some ⟨_, .ver (.region _ before src _), ty⟩ => (st.belowCall src before ver path ty).map (·, none)
  | some ⟨_, .ver (.stored _ _ _ t), ty⟩ => (st.belowCall t.src t.before ver path ty).map (·, none)
  | _ => none

/-- The checked row under no condition that left the window at `path` of the version
`ver`. -/
def exitAt (st : State σ) (ver : String) (path : SPath) : Option BackExit :=
  st.facts.findSome? fun f => f.backExit.filter fun d =>
    f.cond.isEmpty && (st.readOf d.exitName).any fun (u, q) =>
      u == ver && SPath.below st.litIndex q path == some []

/-- `exitAt`, past the writes `belowWrite` passes. -/
def exitUnder (st : State σ) : Nat → String → SPath → Option BackExit
  | 0, _, _ => none
  | n + 1, ver, path =>
    match st.belowWrite ver path with
    | some (old, _) => st.exitUnder n old path
    | none => st.exitAt ver path

/-- The length that a fact under no condition gives a window as a literal, as a new
window's postcondition does. -/
def statedLength (st : State σ) (x : String) : Option Nat :=
  st.facts.findSome? fun f =>
    match f.stated with
    | .rel (.cmp .eq (.measure (.name y) "len") (.lit _ _ z)) =>
      if f.plain && y == x && st.isVal x && decide (0 ≤ z) then some z.toNat else none
    | _ => none

/-- A number of elements the entry window of a checked row has at least, and whether it
is its length: a literal a fact gives, counted on by the rows since. -/
def entryLength (st : State σ) : Nat → BackExit → Nat × Bool
  | 0, _ => (0, false)
  | n + 1, d =>
    match st.statedLength d.entryName with
    | some k => (k, true)
    | none =>
      match (st.readOf d.entryName).bind fun r => st.exitUnder st.nodes.length r.1 r.2 with
      | some e => e.exitLength (st.entryLength n e)
      | none => (0, false)

/-- The same of the window at `path` of the version `ver`, from the row that left it. -/
def lengthUnder (st : State σ) (ver : String) (path : SPath) : Nat × Bool :=
  match st.exitUnder st.nodes.length ver path with
  | some e => e.exitLength (st.entryLength st.facts.length e)
  | none => (0, false)

/-- The value put `depth` places before the last element of the window at `path` of the
version `ver`. A checked row leaves each element it does not place or take at its place
from the other end of the window: a placement at the back is the last element and one at
the front the first, which is the one asked where the entry window has just `depth`
elements. A write at a literal position gives the element there, where the length tells
the position from the end. A row under a condition gives none, and so does a position
that no length known here settles. -/
def backElement (st : State σ) : Nat → String → SPath → Nat → Option String
  | 0, _, _, _ => none
  | n + 1, ver, path, depth =>
    match st.belowWrite ver path with
    | some (old, none) => st.backElement n old path depth
    | some (old, some (z, put)) =>
      if (st.lengthUnder old path).2 && decide (z + depth + 1 = (st.lengthUnder old path).1) then put
      else if (st.lengthUnder old path).2 || decide (z + depth + 1 < (st.lengthUnder old path).1) then
        st.backElement n old path depth
      else none
    | none =>
      (st.exitAt ver path).bind fun d =>
        match d.entryDepth (st.entryLength st.facts.length d) depth with
        | some (.inl x) => some x
        | some (.inr k) => (st.readOf d.entryName).bind fun r => st.backElement n r.1 r.2 k
        | none => none

/-- The value that a checked `take_back` under no condition hands back, where the state
names what put it in the window [STATE-3]. -/
def backSource (st : State σ) (result : String) : Option String :=
  (st.facts.findSome? fun g => g.backExit.filter fun take =>
    g.cond.isEmpty && take.result == result && take.placed.isNone && !take.front).bind fun take =>
  (st.readOf take.entryName).bind fun r => st.backElement (st.nodes.length + st.facts.length) r.1 r.2 0

/-- Both the state and the obligation use the source at the result type. -/
def backSourceAt (st : State σ) (result : String) (ty : σ.Ty) : Option String :=
  (st.backSource result).filter fun x => (st.tyOf x).any (σ.sameTy ty)

-- spec STATE-3 615ddf22e2e33a95
/-- Where the value of the read of `src` along `p` comes from, `src` a
version or a value: past each write the steps alone separate from the path
[STATE-3], a call's own included, and into the value a write put at or above
it. -/
def readSource (st : State σ) : Nat → String → SPath → String × SPath
  | 0, src, p => (src, p)
  | n + 1, src, p =>
    match st.unwritten src p, st.writtenAt src p, st.node? src with
    | some old, _, _ => st.readSource n old p
    | none, some (x, rest), _ => st.readSource n x rest
    | none, none, some ⟨_, .val (.read u q), _⟩ => st.readSource n u (q ++ p)
    | none, none, some ⟨_, .val (.handed _), ty⟩ =>
      match st.backSourceAt src ty with
      | some x => st.readSource n x p
      | none => (src, p)
    | none, none, some ⟨_, .ver (.value x), _⟩ => st.readSource n x p
    | none, none, some ⟨_, .ver (.region old _ from_ row), _⟩ =>
      match st.rowPlace from_ row with
      | some (place, run, _) => if st.apartFromRow p place run then st.readSource n old p else (src, p)
      | none => (src, p)
    | none, none, some ⟨_, .ver (.cond _ _ chosen other), _⟩ =>
      match st.node? chosen with
      | some ⟨_, .ver (.region old _ from_ row), _⟩ =>
        match st.rowPlace from_ row with
        | some (place, run, _) =>
          if old == other && st.apartFromRow p place run then st.readSource n other p else (src, p)
        | none => (src, p)
      | _ => (src, p)
    | _, _, _ => (src, p)

-- spec STATE-3 615ddf22e2e33a95
/-- STATE-3's first bullet: two values are one without a proof exactly when
they are one name, the results of one row at operands that are one, which for
the exact multiplication row may stand in either order, the reads of one
version along one path whose subscripts are one, the read of a written
version and the value its case gives where the steps of the two paths settle
the case alone (`readSource`), or the value of a join whose every remaining
input passes that value. The state names such values once (`aliases`) where a
transfer finds the older one by its name (`readVer`), so a transfer that
makes a value one with an older one then gives it the older one's name. A
value of its own is one with another only through such a join. The comparison
compares only literals: an offset that a rule forms as a sum of them settles
nothing here. A handed result follows the element it was through the checked rows at
the ends of its window, past the writes at literal positions and the writes and calls
beside the window, under no condition (`backSource`). It does not follow a write through a
reference to an element of a run or through a projected formal, whose places
the state knows only at an arrival. -/
def oneValue (st : State σ) : Nat → String → String → Bool
  | 0, a, b => st.canon a == st.canon b
  | n + 1, a, b =>
    let a := st.canon a
    let b := st.canon b
    let (u, p) := st.readSource st.nodes.length a []
    let (w, q) := st.readSource st.nodes.length b []
    a == b ||
      (u == w && p.length == q.length && (p.zip q).all fun (s, t) =>
        s.same st.litIndex t ||
          match s, t with
          | .index i, .index j => st.oneValue n i j
          | _, _ => false) ||
      match st.node? u, p, st.node? w, q with
      | some ⟨_, .val (.row r xs), _⟩, [], some ⟨_, .val (.row s ys), _⟩, [] =>
        r == s && σ.sameOperands (st.oneValue n) r xs ys
      | some ⟨_, .ver (.joined j ins), _⟩, [], _, _ =>
        let left := (st.joins.find? (·.2.1 == j)).map (·.2.2)
        ins.zipIdx.all fun (x, i) =>
          !(left.getD [i]).contains i ||
            (match st.node? x with
             | some ⟨_, .ver (.value y), _⟩ => st.oneValue n y b
             | _ => false)
      | _, _, _, _ => false

end State

end Kernel
