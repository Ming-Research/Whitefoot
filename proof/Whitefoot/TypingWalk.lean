module

public import Whitefoot.StopStatements
public import Whitefoot.SourceSites
public import Whitefoot.CellTypes

/-!
# What a row's reads give, and the walk that types a source by it (parts L2 and L3)

A row of the construct table goes on by the values its reads give, and is
stuck where one is not of the type its form asks: an offset that is no
`u64`, a condition that is no `Bool`. The table's rows (`Rows.lean`) are
functions of those values. This file states what the rows ask of them.

- `Kind` says what a held value is: a value of a type, a reference, or a
  reference to a run of elements, or a byte read for a map key. `nodeTape` and `guardTape` list the kinds
  the reads and consumptions of a node, and of its guard, give, in order, as
  chapter 7's view types their places (`accessKind`).
- `codeWalk`, `headerWalk` and `operandWalk` follow the rows of
  `SiteCode.rowAt`, the guard of an atomic statement and the operand a match
  or a forwarding construct dispatches on. They carry kinds where the rows
  carry values, and take the kind of each read from such a list. Each ends as
  its row does: with the text the row gives, or with the kind of the value it
  hands on. They have a case for each case of the rows, so a row that changes
  changes its walk.
- `SourceTypes` is what chapters 3 to 6 give the walk: the type of a
  literal, of an operation row's result and of a construction, and which
  reference bindings hold a run.

A walk that ends with a text of chapter 6's found a typing fault. One that
ends with another part's text did not: that part excludes the text.
-/

@[expose] public section


namespace Kernel

/-! ## What a held value is -/

/-- What a held value is: a value of a type, a reference to one place, or a
reference to a run of elements [REF-4], which are consecutive elements or the
selected entries of a map, whose number the map keeps (`Layout.lengths`). -/
inductive Kind (T : Type) where
  | value (t : T)
  | ref
  | run (entries : Bool)
  /-- The element kind of a map key [OP-4]. The source lists it once per
  subscript, the execution once per selected byte. -/
  | keyByte
  deriving DecidableEq, Repr

section
variable {T : Type} [DecidableEq T]

/-- Whether a held value is of a kind. A run's length is a word, which a
length and a subscript of it read [OP-15]. -/
def Kind.admits (tc : TypeCells T) : Kind T → Held → Prop
  | .value t, .owned v => fitsTy tc t v = true
  | .ref, .ref _ _ => True
  | .run entries, .range b es _ => b.keyed = entries ∧ fitsTy tc tc.word (.int 64 false es.length) = true
  | .keyByte, .owned v => (Prelude.KeySet.byte (some v)).isSome = true
  | _, _ => False

/-- Where chapter 7's view gives no kind, nothing is known of the value. -/
def Kind.admitsAt (tc : TypeCells T) : Option (Kind T) → Held → Prop
  | some κ, h => κ.admits tc h
  | none, _ => True

/-- The kinds the reads and consumptions of a row give, in order. -/
abbrev Tape (T : Type) := List (Option (Kind T))

/-- What a binding of a body holds whole: a value of its declared type, a
reference, or a reference to a run where `runs` says of its name which. -/
def bindingKind (b : Body T) (runs : String → Option Bool) (x : String) : Option (Kind T) :=
  (b.decl? x).map fun d =>
    match d.2 with
    | .own => .value d.1
    | .ref =>
      match runs x with
      | some entries => .run entries
      | none => .ref

/-- The type of a place, its root's by the root's kind: the state an atomic
statement's binding names has the binding's declared type [SHARE-2]. -/
def placeTyAt (b : Body T) (tc : TypeCells T) (p : RPlace T) : Option T :=
  match p.root with
  | .state x => (b.decl? x).bind fun d => stepsTy tc d.1 p.steps
  | _ => b.placeTy tc p

/-- What an access that reads or consumes gives, as chapter 7's view names
it: a binding read whole, a key byte, or a place below a binding by its type. No kind is given
of the boundaries of a run of segments, which are no
word, nor of what a one-word cell's word holds, which no row of a source
reads: only a body the implementation supplies does [SHARE-3]. -/
def accessKind (c : Ctx T) (runs : String → Option Bool) (sa : SAccess T) : Option (Kind T) :=
  match sa.place with
  | some p =>
    match p.root, p.steps with
    | .binding x, [] => bindingKind c.body runs x
    | _, _ =>
      if p.steps.getLast? = some (.measure Layout.bounds) then none
      else (placeTyAt c.body c.tc p).map .value
  | none =>
    match sa.subject, sa.locs with
    | some (.preparation x), _ => bindingKind c.body runs x
    | some (.key ⟨_, _, some _⟩), _ => some .keyByte
    | some (.key ⟨_, _, none⟩), [.path ⟨.binding x, []⟩]
    | none, [.path ⟨.binding x, []⟩] => bindingKind c.body runs x
    | _, _ => none

/-- What the reads and consumptions of a list of accesses give, in order. -/
def tapeOf (c : Ctx T) (runs : String → Option Bool) (accs : List (SAccess T)) : Tape T :=
  (accs.filter (·.kind != .write)).map (accessKind c runs)

/-- How many reads each captured key's bytes take. The reads the walk is told
of leave out the read of a captured length, as realization lists them
(`keyWidths`): the read of the reference gives it. -/
abbrev KeyWidths := Sym → Nat

/-- A source walk consumes one block even for an empty key. Unlike the
effect list, it counts no extra read for a captured length. -/
def sourceWidths : KeyWidths := fun _ => 1

/-- What the reads and consumptions of a node's row give, in order. -/
def nodeTape (kw : KeyWidths) (c : Ctx T) (runs : String → Option Bool) (st0 : AState T) (node : Node T) : Tape T :=
  tapeOf c runs (nodeAccesses ⟨kw, false⟩ c st0 node.evs)

/-- What the reads of the guard of a node's atomic statement give, in
order. -/
def guardTape (kw : KeyWidths) (c : Ctx T) (runs : String → Option Bool) (st0 : AState T) (node : Node T) : Tape T :=
  tapeOf c runs (guardReads ⟨kw, false⟩ c st0 node)

/-! ## What the walk reads of typing -/

/-- What chapters 3 to 6 give the walk of a source. -/
structure SourceTypes (T : Type) where
  /-- The type of a literal's value [FORM-5]. -/
  literal : Owned → Option T
  /-- `Bool` [TYPE-1]. -/
  truth : T
  /-- The type of an operation row's result, by the row, the type arguments a
  call writes and the types of the operands; none where the row takes no such
  operands [OP-17]. -/
  row : String → List String → List T → Option T
  /-- The type a construction's call node makes a value of [TYPE-5]. -/
  construction : Tree → Option T
  /-- Whether a reference binding of a function, by the index of its body,
  holds a run of elements, and then whether these are selected entries of a
  map [REF-4]. -/
  runs : Nat → String → Option Bool

/-- The types of the fields a value of a type has at a tag, for a struct or
an enum: those `fitsTy` fits its parts to. -/
def fieldTypes (tc : TypeCells T) (t : T) (tag : Nat) : Option (List T) :=
  if tc.primitive t || tc.handle t || (tc.entryView t).isSome || (tc.elem t).isSome then none
  else
    match tc.variants t with
    | [] => if tc.keySet t && (tc.fields t).isEmpty then none else some (tc.fields t)
    | vs => vs[tag]?

/-- Whether values fit types, one each in order. -/
def allFit (tc : TypeCells T) : List T → List Owned → Bool
  | [], [] => true
  | t :: ts, v :: vs => fitsTy tc t v && allFit tc ts vs
  | _, _ => false

/-- What the walk's answers and the rows' parameters owe each other.

- `word`: a word is a `u64` in range.
- `truth`: a `Bool` is one of its two values.
- `operation`: at operands of the types a row takes, the operation gives a
  value of the result's type, or its domain does not hold there, which is no
  reason of chapter 6's or of the grammar's.
- `outcome`: a forwarded operand's outcome fails for no such reason. -/
structure SourceTypes.Sound (x : SourceTypes T) (tc : TypeCells T) (prm : RowParams) (src : Source) : Prop where
  word : ∀ v, fitsTy tc tc.word v = true ↔ v.isInt 64 false = true
  truth : ∀ v, fitsTy tc x.truth v = true → v = .agg false 0 .nil ∨ v = .agg false 1 .nil
  operation : ∀ (row : String) (targs : List String) (ts : List T) (t : T) (vs : List Owned),
    x.row row targs ts = some t → allFit tc ts vs = true →
    match prm.operation row targs vs with
    | .ok v => fitsTy tc t v = true
    | .error why => stuckOwner why ≠ some .typing
  outcome : ∀ (v : Owned) (why : String), prm.outcome src v = .error why → stuckOwner why ≠ some .typing

end

/-! ## The walk -/

/-- Whether the type of the value a statement of the function `caller` took
through phase 1 has copy: the first result of the function its expression
calls, the result of the one with no source body it calls, or the handle an
object operation made, which has none (`resumed` of `stmtRow`). -/
def resultCopy (prm : RowParams) (src : Source) (caller : String) (s : Tree) : Option Bool :=
  match (rowExprs s).head?.bind (callOf prm src), (rowExprs s).head?.bind (instanceOf? prm src caller none) with
  | some (g, _), _ => prm.copyResult g 0
  | none, some (t, _) => some t.copy
  | none, none => some false

/-- How a walk ends early: at a text of chapter 6's, a typing fault, or at
another part's, which that part excludes. -/
inductive TypeWalkEnd where
  | fault
  | stops
  deriving DecidableEq, Repr

/-- A byte subscript in the order its operand finishes. The offset counts
source reads, one per key, from the start of the row. The evaluation runs all
that the row runs before it hands on the operand's value, so its answers are
those the row has read, and a row that stops earlier reaches no key, even one
of an empty range. -/
structure KeySite where
  operand : Tree
  stop : Nat
  evaluate : ActId → Row Held

/-- What a row runs before a point of it, which hands the point a value. -/
abbrev Sofar (α : Type) := ActId → (α → Row Held) → Row Held

/-- Nothing runs before a row's first operand. -/
def Sofar.start : Sofar Unit := fun _ k => k ()

/-- What the row runs next, from the value at hand. -/
def Sofar.and {α β : Type} (before : Sofar α) (next : α → Sofar β) : Sofar β :=
  fun act k => before act fun a => next a act k

/-- What follows does not look at the value. -/
def Sofar.drop {α : Type} (before : Sofar α) : Sofar Unit := fun act k => before act fun _ => k ()

/-- The row first takes a value back out of the binding that holds it. A replay
does not ask which place a read is of. -/
def Sofar.taken : Sofar Unit := fun act k => .read (Place.binding act "") fun _ => k ()

/-- Keep the sites already visited even when a later walk stops. -/
structure WalkState (T : Type) where
  rest : Tape T
  offset : Nat := 0
  sites : List KeySite := []

abbrev Walk (T α : Type) := ExceptT TypeWalkEnd (StateM (WalkState T)) α

/-- An evaluation whose value `f` changes as it is handed on. -/
def Row.handing (f : Held → Held) : Row Held → Row Held
  | .read p k => .read p fun h => handing f (k h)
  | .consume p k mark => .consume p (fun h => handing f (k h)) mark
  | .write p v n => .write p v (handing f n)
  | .finish (.goto h) => .finish (.goto (f h))
  | row => row

/-- A key of a row that `caller` evaluates, at a point another activation is
at: the call row of a member (`memberCallRow`). -/
def KeySite.runBy (caller : ActId) (site : KeySite) : KeySite :=
  { site with evaluate := fun _ => site.evaluate caller }

/-- A key of a statement member's row. The row reads each of its bytes in the
activation that byte's name belongs to (`MemberAt.row`). -/
def KeySite.inMember (w : MemberAt) (site : KeySite) : KeySite :=
  { site with evaluate := fun act => (site.evaluate act).handing (w.held act) }

def WalkState.moved {T : Type} (f : KeySite → KeySite) (s : WalkState T) : WalkState T :=
  { s with sites := s.sites.map f }

/-- The walk of a whole row, each of whose keys `f` moves. -/
def Walk.moved {T α : Type} (f : KeySite → KeySite) (w : Walk T α) : Walk T α :=
  ExceptT.mk fun s => (((ExceptT.run w).run s).1, ((ExceptT.run w).run s).2.moved f)

/-- The ordinary typing projection, independent of all runtime widths. -/
def Walk.run {T α : Type} (w : Walk T α) (tape : Tape T) : Except TypeWalkEnd (α × Tape T) :=
  let (result, st) := (ExceptT.run w).run { rest := tape }
  result.map fun a => (a, st.rest)

/-- The same traversal gives the operand evaluations for the ownership
correspondence. No site is guessed from the machine's flattened reads. -/
def Walk.sites {T α : Type} (w : Walk T α) (tape : Tape T) : List KeySite :=
  ((ExceptT.run w).run { rest := tape }).2.sites

namespace Walk
variable {T : Type} [DecidableEq T]

/-- The walk ends where its row gives this text. -/
def outside {α : Type} (why : String) : Walk T α :=
  throw (if stuckOwner why = some .typing then .fault else .stops)

/-- The walk ends at an expression chapter 6 gives no type. -/
def untyped {α : Type} : Walk T α := throw .fault

/-- The kind the next read or consumption gives. -/
def next : Walk T (Kind T) := do
  let st ← get
  match st.rest with
  | some .keyByte :: _ => untyped
  | some κ :: rest => set { st with rest, offset := st.offset + 1 }; pure κ
  | _ => untyped

/-- Go past a read whose value the row does not look at. -/
def skip : Walk T Unit := do
  let st ← get
  match st.rest with
  | some .keyByte :: _ => untyped
  | _ :: rest => set { st with rest, offset := st.offset + 1 }
  | [] => untyped

/-- Only the subscript that evaluated the range may take its block. -/
def keyBlock (operand : Tree) (evaluate : ActId → Row Held) : Walk T Unit := do
  let st ← get
  match st.rest with
  | some .keyByte :: rest =>
    set ({ rest, offset := st.offset + 1, sites := st.sites ++ [⟨operand, st.offset, evaluate⟩] } : WalkState T)
  | _ => untyped

/-- The next read gives a word, or the row ends with the text. -/
def word (tc : TypeCells T) (why : String) : Walk T Unit := do
  if (← next) = .value tc.word then pure () else outside why

/-- The kind of a word whose value is `n`. -/
def wordOf (tc : TypeCells T) (n : Nat) : Walk T (Kind T) :=
  if fitsTy tc tc.word (.int 64 false n) then pure (.value tc.word) else untyped

/-- The kind of a literal's value, or of `unit`. -/
def literal (x : SourceTypes T) (tc : TypeCells T) (v : Owned) : Walk T (Kind T) :=
  match x.literal v with
  | some t => if fitsTy tc t v then pure (.value t) else untyped
  | none => untyped

/-- The two reads by which a subscript cell selects a slot (`withSlot`). -/
def slot (tc : TypeCells T) (sub : Subscript) : Walk T Unit := do
  if sub.reads then
    word tc "a head that is no u64"
    word tc "a capacity that is no u64"

/-- The run between two endpoints of a base (`withRun`). -/
def between (tc : TypeCells T) (sub? : Option Subscript) (base lo hi : Kind T) : Walk T (Kind T) :=
  if lo = .value tc.word ∧ hi = .value tc.word then
    match base with
    | .run entries => pure (.run entries)
    | .ref =>
      match sub? with
      | some sub => do slot tc sub; pure (.run false)
      | none => outside "a run of a base with no subscript"
    | .value _ => outside "a referent step of a value that is no reference"
    | .keyByte => untyped
  else outside "a run endpoint that is no u64"

/-- The number of elements of a run (`withCount`). -/
def count (tc : TypeCells T) : Kind T → Walk T (Kind T)
  | .run _ => pure (.value tc.word)
  | _ => outside "a length of a value that is no range reference"

/-- The read of a reference to selected entries, from whose number the row goes
on (`withEntriesLength`). -/
def selected : Walk T Unit := do
  match ← next with
  | .run true => pure ()
  | _ => outside "a length of a value that is no reference to selected entries"

/-- The read of the key set entries are selected by (`Row.readKeySet`). -/
def keySet (tc : TypeCells T) : Walk T Unit := do
  match ← next with
  | .value t => if tc.keySet t then pure () else outside "the selecting key set is malformed"
  | _ => outside "the selector must name a key set"

/-- Segment boundaries have no scalar kind in the tape. Both the total
element count and the initialized page length are words. -/
def descriptor (tc : TypeCells T) (d : DescriptorBorrow) : Walk T (Kind T) := do
  match d.selector with
  | .segment => skip
  | _ => word tc "a run endpoint that is no u64"
  slot tc d.sub
  pure (.run false)

variable (x : SourceTypes T) (tc : TypeCells T) (prm : RowParams) (src : Source) (scope : List (String × String))

mutual
/-- The kind of an atom's value (`withAtom`), where the row has run `before`. -/
def atom : Sofar Unit → Nat → Tree → Walk T (Kind T)
  | _, 0, _ => outside "an atom nested deeper than its tokens"
  | before, fuel + 1, n =>
    match n.kids with
    | [.leaf t] =>
      match literalValue t with
      | .ok v => literal x tc v
      | .error why => outside why
    | [.leaf _, p] => do place before fuel p; next
    | [.node "borrow_expr" [_, p]] =>
      match runBorrow? p with
      | some r => runOf before fuel r
      | none =>
        match entriesBorrow? (prm.key src) p with
        | some (m, set) => do
          place before fuel m
          place (before.and fun _ act => withPlace prm src act scope fuel m).drop fuel set
          keySet tc
          pure (.run true)
        | none =>
          match measured? prm src p with
          | some (b, .entries) =>
            match referentHolder? b with
            | some holder => do place before fuel holder; selected; pure .ref
            | none => outside "a length of a place that selects no entries"
          | _ =>
            match descriptorBorrow? (prm.storage src) p with
            | some d => do
              place before fuel d.base
              if let some a := d.index then
                if (← atom (before.and fun _ act => withPlace prm src act scope fuel d.base).drop fuel a) != .value tc.word then
                  outside "a subscript offset that is no u64"
              descriptor tc d
            | none => do place before fuel p; pure .ref
    | [p] =>
      match measured? prm src p with
      | some (b, .constant n) => do place before fuel b; wordOf tc n
      | some (b, .word _) => do place before fuel b; next
      | some (b, .elements) =>
        match runBorrow? b with
        | some r => do let κ ← runOf before fuel r; count tc κ
        | none =>
          match referentHolder? b with
          | some holder => do place before fuel holder; let κ ← next; count tc κ
          | none => outside "a length of a place that is no run"
      | some (b, .entries) =>
        match referentHolder? b with
        | some holder => do place before fuel holder; selected; next
        | none => outside "a length of a place that selects no entries"
      | none => do place before fuel p; next
    | _ => outside "an atom of no form"

/-- The run a borrow or a length's base names (`withRunOf`). -/
def runOf : Sofar Unit → Nat → RunBorrow → Walk T (Kind T)
  | _, 0, _ => outside "a place nested deeper than its tokens"
  | before, fuel + 1, r => do
    let based : Sofar Held :=
      (before.and fun _ act => withPlace prm src act scope fuel (r.holder.getD r.base)).and
        fun q _ => withRunBase r.holder.isSome q
    place before fuel (r.holder.getD r.base)
    let base ← if r.holder.isSome then next else pure .ref
    let lo ← atom based.drop fuel r.lo
    let hi ← atom (based.and fun _ act => withAtom prm src act scope fuel r.lo).drop fuel r.hi
    between tc (prm.subscript src r.step) base lo hi

/-- A place (`withPlace`). -/
def place : Sofar Unit → Nat → Tree → Walk T Unit
  | _, 0, _ => outside "a place nested deeper than its tokens"
  | before, fuel + 1, n =>
    match n.kids with
    | .node "pbase" [.leaf y] :: ss =>
      match List.lookup y.text scope with
      | some binding => steps (before.and fun _ act k => k { place := Place.binding act binding }) fuel ss
      | none => outside s!"the name {y.text} is not in scope"
    | _ => outside "an entry place waits for part L4"

/-- A place's steps (`withSteps`), from the place the row has selected. -/
def steps : Sofar KeyedPlace → Nat → List Tree → Walk T Unit
  | _, 0, _ => outside "a place nested deeper than its tokens"
  | _, _ + 1, [] => pure ()
  | before, fuel + 1, s :: rest =>
    match s.kids with
    | [.leaf _, .leaf _] =>
      match prm.step src s with
      | some i => steps (before.and fun p _ k => k (p.below [i])) fuel rest
      | none => outside "a field place waits for part L4"
    | [.leaf _, .leaf _, .leaf _, .leaf _] =>
      match prm.step src s with
      | some i => steps (before.and fun p _ k => k (p.below [i])) fuel rest
      | none => outside "a payload field place waits for part L4"
    | [.leaf _] => do
      match ← next, rest with
      | .ref, _ =>
        steps (before.and fun p _ k => .read p.place fun h =>
          match derefStep h .whole with
          | some (.inl q) => k { place := q, keys := h.selectors }
          | _ => .outside "a referent step of a value that is no reference") fuel rest
      | .run entries, s' :: more =>
        let run : Sofar Held := before.and fun p _ => Row.read p.place
        if hasNode s'.kids "range_tail" then rangeStep run fuel (.run entries) s' more
        else element run fuel (s' :: more)
      | .run _, [] => outside "a range reference's referent read whole"
      | .value _, _ => outside "a referent step of a value that is no reference"
      | .keyByte, _ => untyped
    | .leaf _ :: a :: more =>
      if hasNode more "range_tail" then rangeStep (before.and fun p _ k => k p.borrowed) fuel .ref s rest
      else
        match prm.key src s with
        | none => do
          if (← atom before.drop fuel a) = .value tc.word then
            match prm.subscript src s with
            | some sub => do
              slot tc sub
              steps (before.and fun p act k => withAtom prm src act scope fuel a fun
                | .owned (.int 64 false i) => withSlot sub p.place i.toNat fun q => k { place := q, keys := p.keys }
                | _ => .outside "a subscript offset that is no u64") fuel rest
            | none => outside "a subscript waits for part L4"
          else outside "a subscript offset that is no u64"
        | some .bytes => do
          match ← atom before.drop fuel a with
          | .run false =>
            keyBlock a fun act => before act fun _ => withAtom prm src act scope fuel a fun h => .finish (.goto h)
            steps (before.and fun p act k => withAtom prm src act scope fuel a fun
              | .range _ ps _ => Row.readKeyBytes ps fun key => k { p with place := p.place.entry key }
              | _ => .outside "a map subscript needs a map and a byte range") fuel rest
          | _ => untyped
        | some .set => outside "entries selected outside a borrow"
    | _ => outside "a place step of no form"

/-- The steps after a range step over a base (`withRangeStep`). -/
def rangeStep : Sofar Held → Nat → Kind T → Tree → List Tree → Walk T Unit
  | _, 0, _, _, _ => outside "a place nested deeper than its tokens"
  | before, fuel + 1, base, s, rest =>
    match rangeEnds? s with
    | some (a, b) => do
      let lo ← atom before.drop fuel a
      let hi ← atom (before.and fun _ act => withAtom prm src act scope fuel a).drop fuel b
      let _ ← between tc (prm.subscript src s) base lo hi
      element (before.and fun base act k => withAtom prm src act scope fuel a fun lo =>
        withAtom prm src act scope fuel b fun hi => withRun (prm.subscript src s) base lo hi k) fuel rest
    | none => outside "a place step of no form"

/-- The steps after a run of elements (`withElement`). -/
def element : Sofar Held → Nat → List Tree → Walk T Unit
  | _, 0, _ => outside "a place nested deeper than its tokens"
  | _, _ + 1, [] => outside "a run of elements outside a borrow"
  | before, fuel + 1, s :: rest =>
    match s.kids with
    | .leaf _ :: a :: tail =>
      if a.prod != "atom" then outside "a range reference's referent read by a step other than a subscript"
      else if hasNode tail "range_tail" then outside "a run of elements outside a borrow"
      else do
        if (← atom before.drop fuel a) = .value tc.word then
          steps (before.and fun run act k => withAtom prm src act scope fuel a fun
            | .owned (.int 64 false n) =>
              match derefStep run (.index n.toNat) with
              | some (.inl q) => k { place := q, keys := run.selectors }
              | _ => .outside "a subscript past the elements of a range reference"
            | _ => .outside "a subscript offset that is no u64") fuel rest
        else outside "a subscript offset that is no u64"
    | _ => outside "a range reference's referent read by a step other than a subscript"
end

/-- The kinds of atoms' values, in order (`withAtoms`). -/
def atoms (before : Sofar Unit) (fuel : Nat) : List Tree → Walk T (List (Kind T))
  | [] => pure []
  | a :: as => do
    let κ ← atom x tc prm src scope before fuel a
    let κs ← atoms (before.and fun _ act => withAtom prm src act scope fuel a).drop fuel as
    pure (κ :: κs)

/-- The reads of an atomic statement's handles, each a value of a handle's
type, in order (`withHandles`). -/
def handles (before : Sofar Unit) (fuel : Nat) : List Tree → Walk T Unit
  | [] => pure ()
  | p :: ps => do
    place x tc prm src scope before fuel p
    let κ ← next
    match κ with
    | .value t =>
      if tc.handle t then
        handles ((before.and fun _ act => withPlace prm src act scope fuel p).and fun q _ => Row.read q.place).drop fuel ps
      else outside "an atomic statement's handle place that holds no handle"
    | _ => outside "an atomic statement's handle place that holds no handle"

/-- The types of owned operands, or none when one is a reference
(`ownedAll`). -/
def valueTypes : List (Kind T) → Option (List T)
  | [] => some []
  | .value t :: rest => (valueTypes rest).map (t :: ·)
  | _ :: _ => none

/-- The kind of an operation row's result at operands of these kinds. -/
def operate (row : String) (targs : List String) (κs : List (Kind T)) : Walk T (Kind T) :=
  match valueTypes κs with
  | some ts =>
    match x.row row targs ts with
    | some t => pure (.value t)
    | none => untyped
  | none => outside "an operation on a reference"

/-- The kind of the value of an expression that enters no function of the
source (`withExpr`). -/
def expr (before : Sofar Unit) (fuel : Nat) (e : Tree) : Walk T (Kind T) :=
  match e.kids with
  | [a, .node "infix_tail" [op, b]] => do
    let κs ← atoms x tc prm src scope before fuel [a, b]
    operate x (String.join (op.tokens.map (·.text))) [] κs
  | [.node "atom" ak] => atom x tc prm src scope before fuel (.node "atom" ak)
  | [.node "truth_apply" (row :: rest)] => do
    let κs ← atoms x tc prm src scope before fuel (rest.filter (·.prod == "atom"))
    operate x (String.join (row.tokens.map (·.text))) [] κs
  | [.node "call" ck] =>
    let args := callArgs ck
    match resolveCall prm src (.node "call" ck) with
    | .operation row => do
      let κs ← atoms x tc prm src scope before fuel (args.map (·.2))
      operate x row (callTargs ck) κs
    | .construction tag fields => do
      let κs ← atoms x tc prm src scope before fuel (args.map (·.2))
      let named := (args.map (·.1)).zip κs
      let parts := fields.map fun f => (named.find? (·.1 == some f)).map (·.2)
      if parts.any (·.isNone) then outside "a construction that does not write each declared field"
      else
        match valueTypes (parts.filterMap id) with
        | some ts =>
          match x.construction (.node "call" ck) with
          | some t => if fieldTypes tc t tag = some ts then pure (.value t) else untyped
          | none => untyped
        | none => outside "a construction holding a reference waits for part L4"
    | .exchange => do
      match ← atoms x tc prm src scope before fuel (args.map (·.2)) with
      | [.ref, .ref] => skip; skip; literal x tc .unit
      | _ => outside "the exchange takes two references"
    | .function _ => outside "a function call outside a call position"
    | .object _ => outside "an object's creation or share in a guard"
    | .external name => outside s!"no instance of {name} at a call position here"
    | .unresolved why => outside why
  | _ => outside "an expression of no form"

/-- The kinds of the values of expressions, in order (`withExprs`). -/
def exprs (before : Sofar Unit) (fuel : Nat) : List Tree → Walk T (List (Kind T))
  | [] => pure []
  | e :: rest => do
    let κ ← expr x tc prm src scope before fuel e
    let κs ← exprs (before.and fun _ act => withExpr prm src act scope fuel e).drop fuel rest
    pure (κ :: κs)

/-- The evaluation of named arguments, after which a call's row enters its
callee (`callRow`). -/
def args (before : Sofar Unit) (fuel : Nat) (as : List (String × Tree)) : Walk T (List (Kind T)) :=
  atoms x tc prm src scope before fuel (as.map (·.2))

/-- The passing of arguments to parameters, each in its mode (`passArgs`). -/
def pass : List (String × PassMode) → List (Kind T) → Walk T Unit
  | [], [] => pure ()
  | (_, mode) :: ps, κ :: κs => do
    pass ps κs
    match mode, κ with
    | .owned, .value _ | .ref, .ref | .rangeRef, .run _ => pure ()
    | _, _ => outside "an argument whose value is not of its parameter's mode"
  | _, _ => outside "a call whose arguments are not one for each parameter"

/-- The call of a function with no source body on its arguments
(`enterTarget`): one that ends the execution takes one value, its status. -/
def enter (t : CallTarget) (κs : List (Kind T)) : Walk T Unit := do
  pass t.params κs
  match t.kind with
  | .host _ _ true =>
    let values := κs.filter fun
      | .value _ => true
      | _ => false
    if values.length = 1 then pure () else outside "the end of the execution by a call without one status"
  | _ => pure ()

/-- A call of a function with no source body (`targetRow`). -/
def target (fuel : Nat) (t : CallTarget) (as : List Tree) : Walk T Unit := do
  let κs ← atoms x tc prm src scope .start fuel as
  enter t κs

/-- A starting call of a supplied function (`startTargetRow`). -/
def startTarget (fuel : Nat) (t : CallTarget) (as : List Tree) : Walk T Unit := do
  let κs ← atoms x tc prm src scope .start fuel as
  pass t.params κs
  if (valueTypes κs).isNone then outside "a starting call's argument that is a reference"
  else
    match t.kind with
    | .supplied _ => pure ()
    | .host .. => outside "a start of a host function"

/-- What an object operation does with its argument (`ObjectOp.apply`). -/
def apply (op : ObjectOp) (κ : Kind T) : Walk T Unit :=
  match op, κ with
  | .create .., .value _ => pure ()
  | .create .., _ => outside "an object's value that is a reference"
  | .share, .ref => do
    match ← next with
    | .value t => if tc.handle t then pure () else outside "a share of a place that holds no handle"
    | _ => outside "a share of a place that holds no handle"
  | .share, _ => outside "a share of a value that is no reference to a handle"

/-- The creation or share an expression makes, of one argument. -/
def object (fuel : Nat) (op : ObjectOp) (as : List Tree) : Walk T Unit :=
  match as with
  | [a] => do
    let κ ← atom x tc prm src scope .start fuel a
    apply tc op κ
  | _ => outside "an object's creation or share with other than one argument"

/-- The evaluation of an expression in the function `caller` that may enter a
function or make an object: then the row ends there, and otherwise it goes on
from the value. -/
def evalThen (caller : String) (fuel : Nat) (e : Tree) (k : Sofar Unit → Kind T → Walk T Unit) : Walk T Unit :=
  match callOf prm src e, objectOf prm src e with
  | some (_, as), _ => discard (args x tc prm src scope .start fuel as)
  | none, some (op, as) => object x tc prm src scope fuel op as
  | none, none =>
    match instanceOf? prm src caller none e with
    | some (t, as) => target x tc prm src scope fuel t as
    | none => do
      let κ ← expr x tc prm src scope .start fuel e
      k (Sofar.start.and fun _ act => withExpr prm src act scope fuel e).drop κ

/-- A value taken back out of the binding that holds it (`takeOne`). -/
def takeOne : Option Bool → Walk T (Kind T)
  | some _ => next
  | none => outside "whether a held result's type has copy waits for part L3"

/-- The result of a function a statement of the function `caller` called, or
the object it made, taken back from its binding (`resumed` of `stmtRow`). -/
def resumed (caller : String) (s : Tree) (k : Sofar Unit → Kind T → Walk T Unit) : Walk T Unit := do
  let κ ← takeOne (resultCopy prm src caller s)
  k .taken κ

/-- The parts of a result list a function with no source body returned as one
value, one for each of `n` binders: the fields of its struct type. -/
def spread (n : Nat) : Kind T → Walk T Unit
  | .value t =>
    match tc.variants t, fieldTypes tc t 0 with
    | [], some ts => if n = ts.length then pure () else outside "a result list of another length"
    | _, _ => untyped
  | _ => outside "a result list that is a reference"

/-- The values a return holds for the declared results of these indices, taken
back from their bindings (`takeHeld`). -/
def takeHeld (f : SourceFn) : List Nat → Walk T Unit
  | [] => pure ()
  | i :: rest => do
    let _ ← takeOne (T := T) (prm.copyResult f i)
    takeHeld f rest

/-- A return of `n` values (`returnWith` of `stmtRow`). -/
def returns (f : SourceFn) (n : Nat) : Walk T Unit :=
  if n = f.results.length then pure ()
  else outside "a return of another number of values than its function declares"

/-- The write of an assignment, once its target is selected (`assign` of
`stmtRow`): a value it displaces is read first. -/
def assign (pt : SourcePt) (act : ActId) : Walk T Unit :=
  match prm.displaced src pt act with
  | none => outside "whether an assignment's target holds a value waits for part L4"
  | some .vacant => pure ()
  | some (.held _) => skip

/-- What an in-place update has run before its other arguments: the read of the
target its first one gives. -/
def updated (fuel : Nat) (target : Tree) : Sofar Unit :=
  ((Sofar.start.and fun _ act => withPlace prm src act scope fuel target).and fun q _ => Row.read q.place).drop

/-- A condition's two branches. -/
def branch (κ : Kind T) : Walk T Unit :=
  if κ = .value x.truth then pure () else outside "a condition that is no Bool"

/-- The dispatch of a match on its scrutinee's value. That some arm selects
the value is chapter 9's. -/
def dispatch : Kind T → Walk T Unit
  | .value _ => pure ()
  | _ => outside "a scrutinee that is a reference its expression does not form"

/-- The evaluation of a match's scrutinee, then its dispatch. -/
def matchOn (caller : String) (fuel : Nat) (e : Tree) : Walk T Unit :=
  match scrutineeThrough? e with
  | some p =>
    if (measured? prm src p).isSome then do
      let κ ← expr x tc prm src scope .start fuel (dispatchedExpr e)
      dispatch κ
    else do
      place x tc prm src scope .start fuel p
      let κ ← next
      dispatch κ
  | none => evalThen x tc prm src scope caller fuel e fun _ => dispatch

/-- A starting call's arguments [WAIT-3]. -/
def start (fuel : Nat) (as : List (String × Tree)) : Walk T Unit := do
  let κs ← args x tc prm src scope .start fuel as
  if (valueTypes κs).isNone then outside "a starting call's argument that is a reference"

/-- The row of a statement (`stmtRow`). An edge, a write and a return ask
nothing of a value's type. The activation decides, as in the row, which
releases a return owes and which value an assignment displaces. -/
def stmt (pt : SourcePt) (act : ActId) (f : SourceFn) (pi : PosInfo) : Walk T Unit :=
  let s := pi.stmt
  let fuel := pi.fuel
  let scope := pi.scope
  let expr? : Tree → Option Tree := fun n => n.kids.find? (·.prod == "expr")
  let evalThen := evalThen x tc prm src scope pt.fn fuel
  let matchOn := matchOn x tc prm src scope pt.fn fuel
  let done : Sofar Unit → Kind T → Walk T Unit := fun _ _ => pure ()
  let resumed := resumed prm src pt.fn s
  let returnsOne : Sofar Unit → Kind T → Walk T Unit := fun _ _ => returns f 1
  let takeKept := takeHeld prm f (List.range f.results.length)
  if leavePhase 0 ≤ pt.phase then pure ()
  else match s.prod, pt.phase with
  | _, 4 => takeKept
  | _, 9 =>
    if (prm.release pt act (returnScope posInfo f s pt.pos pt.phase (takenAt prm src pt.fn f.body s pt.pos pt.phase))).isEmpty
    then takeKept else pure ()
  | _, 5 | _, 6 | _, 7 | _, 8 | _, 12 | _, 14 => pure ()
  | "return_stmt", 13 | "let_stmt", 13 => pure ()
  | "let_stmt", ph =>
    match formOf s, valueForm? s with
    | some (_, "tuple"), _ =>
      let target? := (s.kids.find? (·.prod == "call")).bind fun c =>
        instanceOf? prm src pt.fn none (.node "expr" [c])
      if ph == 0 then
        match s.kids.find? (·.prod == "call") with
        | some c =>
          match callOf prm src (.node "expr" [c]) with
          | some (g, as) =>
            if (bindsAfter s).length != g.results.length then outside "a result list of another length"
            else discard (args x tc prm src scope .start fuel as)
          | none =>
            match target? with
            | some (t, as) => target x tc prm src scope fuel t as
            | none => outside "a result list bound from no function"
        | none => outside "a result list bound from no call"
      else if target?.isSome then resumed fun _ => spread tc (bindsAfter s).length
      else pure ()
    | some (_, "destructure"), _ =>
      let ty : List String := match s.kids with
        | _ :: .leaf t :: _ => [t.text]
        | _ :: n :: _ => calleePath fuel n
        | _ => []
      match s.kids.find? (·.prod == "place") with
      | none => outside "a destructuring of no place"
      | some p => do
        place x tc prm src scope .start fuel p
        match ← next, prm.callee src ty with
        | .value _, .construction _ _ => pure ()
        | _, _ => outside "a destructuring whose type resolves to no struct"
    | _, some v =>
      if ph == 0 then
        match expr? v with
        | some c => if v.prod == "value_if" then evalThen c fun _ => branch x else matchOn c
        | none => outside "a value form with no condition"
      else resumed fun _ => if v.prod == "value_if" then branch x else dispatch
    | _, none =>
      match s.kids.find? (·.prod == "ordinary_let_rhs"), s.kids.find? (·.prod == "propagate_let_rhs") with
      | some rhs, _ =>
        if ph == 1 then pure ()
        else
          match expr? rhs with
          | some e =>
            match callOf prm src e, spawnOf prm src e, objectOf prm src e with
            | none, some (_, as), _ => start x tc prm src scope fuel as
            | none, none, none =>
              match instanceOf? prm src pt.fn none e, instanceOf? prm src pt.fn (some "spawn") e with
              | none, some (t, as) => startTarget x tc prm src scope fuel t as
              | _, _ => evalThen e done
            | _, _, _ => evalThen e done
          | none => outside "a binding with no expression"
      | none, some rhs =>
        if ph == 0 then
          match expr? rhs with
          | some e => evalThen e returnsOne
          | none => outside "a propagation with no expression"
        else resumed returnsOne
      | none, none => outside "a binding of no form"
  | "value_if", ph | "if_stmt", ph =>
    if ph == 0 then
      match expr? s with
      | some c => evalThen c fun _ => branch x
      | none => outside "a conditional with no condition"
    else resumed fun _ => branch x
  | "set_stmt", ph =>
    let store : Sofar Unit → Kind T → Walk T Unit := fun before _ =>
      match s.kids.find? (·.prod == "place") with
      | some p => do place x tc prm src scope before fuel p; assign prm src pt act
      | none => outside "an assignment with no target"
    match updateOf prm src s with
    | some u =>
      if ph == 0 then do
        place x tc prm src scope .start fuel u.place
        skip
        discard (args x tc prm src scope (updated prm src scope fuel u.place) fuel u.rest)
      else pure ()
    | none =>
      match targetUpdateOf? prm src pt.fn s with
      | some u =>
        if ph == 0 then do
          place x tc prm src scope .start fuel u.place
          let κ ← next
          let κs ← atoms x tc prm src scope (updated prm src scope fuel u.place) fuel u.rest
          enter u.target (κ :: κs)
        else pure ()
      | none =>
        if ph == 0 then
          match expr? s with
          | some e => evalThen e store
          | none => outside "an assignment with no right side"
        else resumed store
  | "expr_stmt", 1 => pure ()
  | "expr_stmt", 3 =>
    match s.kids.head?.bind fun c => callOf prm src (.node "expr" [c]) with
    | some (g, _) =>
      match prm.discarded { pt with phase := 0 } g with
      | some walks =>
        if walks.length != g.results.length then outside "a call statement's releases of another number of results"
        else pure ()
      | none => outside "a call statement's results with no release"
    | none => outside "the results of no call"
  | "expr_stmt", 15 =>
    match s.kids.head?.bind fun c => objectOf prm src (.node "expr" [c]) with
    | some _ => pure ()
    | none =>
      match s.kids.head?.bind fun c => instanceOf? prm src pt.fn none (.node "expr" [c]) with
      | some _ => pure ()
      | none => outside "a result of no call to release"
  | "expr_stmt", _ =>
    match s.kids with
    | c :: _ =>
      let e := Tree.node "expr" [c]
      match callOf prm src e, spawnOf prm src e with
      | none, some (_, as) => start x tc prm src scope fuel as
      | none, none =>
        match objectOf prm src e, instanceOf? prm src pt.fn none e, instanceOf? prm src pt.fn (some "spawn") e with
        | none, none, some (t, as) => startTarget x tc prm src scope fuel t as
        | _, _, _ => evalThen e done
      | _, _ => evalThen e done
    | [] => outside "an expression statement with no call"
  | "return_stmt", ph =>
    let es := s.kids.filter (·.prod == "expr")
    if ph == 0 || ph == 16 then
      match es with
      | [e] =>
        match tailArgs prm src f e with
        | some as =>
          if (atomicAround f.body pt.pos).isSome then outside whyTailInAtomic
          else if ph == 0 && startsWhole f.body then pure ()
          else do
            let κs ← atoms x tc prm src scope .start fuel as
            pass f.modes κs
        | none => evalThen e returnsOne
      | _ => do
        let κs ← exprs x tc prm src scope .start fuel es
        returns f κs.length
    else if ph == 17 then do
      takeHeld prm f (List.range es.length)
      returns f es.length
    else resumed returnsOne
  | "give_stmt", ph =>
    match enclosingInit f.body pt.pos, expr? s with
    | some _, some e => if ph == 1 || ph == 13 then pure () else evalThen e done
    | none, _ => outside "a delivery outside a value initializer"
    | _, none => outside "a delivery with no expression"
  | "match_stmt", ph =>
    if ph == 0 then
      match expr? s with
      | some c => matchOn c
      | none => outside "a match with no scrutinee"
    else resumed fun _ => dispatch
  | "loop_stmt", _ | "invariant_stmt", _ => pure ()
  | "for_stmt", ph =>
    if ph == 0 then
      match s.kids.find? (·.prod == "for_binding") with
      | some b =>
        match b.kids.filter (·.prod == "atom") with
        | [lo, hi] => do
          if (← atom x tc prm src scope .start fuel lo) = .value tc.word then pure ()
          else outside "a counted loop endpoint that is no u64"
          if (← atom x tc prm src scope (Sofar.start.and fun _ act => withAtom prm src act scope fuel lo).drop fuel hi) = .value tc.word then pure ()
          else outside "a counted loop endpoint that is no u64"
          skip
        | _ => outside "a counted loop without two endpoints"
      | none => outside "a counted loop without a binding"
    else do
      word tc "a counted loop binder that is no u64"
      if ph == 2 then word tc "a counted loop binder that is no u64" else assign prm src pt act
  | "break_stmt", _ =>
    if (enclosingLoop f.body pt.pos (labelOf s.kids)).isSome then pure () else outside "a break outside its loop"
  | "continue_stmt", _ =>
    if (enclosingLoop f.body pt.pos (labelOf s.kids)).isSome then pure () else outside "a continue outside its loop"
  | "atomic_stmt", _ =>
    let targets := atomicTargets s
    match atomicChoice prm src pt targets.length with
    | .error why => outside why
    | .ok _ => handles x tc prm src scope .start fuel (targets.map (·.2))
  | _, _ => outside "no row at this point"

/-- The first row of a statement that moves a part (`holdRow`), which the
atoms it holds decide. -/
def hold (pi : PosInfo) (m : PartMove) : Walk T Unit :=
  discard (args x tc prm src pi.scope .start pi.fuel m.held)

/-- One expression of a result list that holds a call or makes a handle
(`listRow`). -/
def listed (pt : SourcePt) (pi : PosInfo) (es : List Tree) (i : Nat) (second : Bool) : Walk T Unit :=
  match es[i]? with
  | none => outside "a result list's stage past its expressions"
  | some e =>
    let value : List (String × String) → Tree → Walk T Unit := fun scope e =>
      match callOf prm src e, instanceOf? prm src pt.fn none e, objectOf prm src e with
      | some (_, as), _, _ => discard (args x tc prm src scope .start pi.fuel as)
      | none, some (t, as), _ => target x tc prm src scope pi.fuel t as
      | none, none, some (op, as) => object x tc prm src scope pi.fuel op as
      | none, none, none => discard (expr x tc prm src scope .start pi.fuel e)
    match partMove? pi.scope (.node "return_stmt" [e]) with
    | none => value pi.scope e
    | some m =>
      if second then value (m.names pt.pos ++ pi.scope) ((rowExprs m.stmt).headD e)
      else hold x tc prm src pi m

end Walk

/-- The statement a point's row carries out, with its phase: the statement of
its position, or, at the second row of one that moves a part, the statement
over the values the first row holds, whose rows count from phase 0
(`sourceRowWith`). None at the first row of such a statement. -/
def rowStmt (pt : SourcePt) (pi : PosInfo) : Option (SourcePt × PosInfo) :=
  match partMove? pi.scope pi.stmt with
  | none => some (pt, pi)
  | some m =>
    if pt.phase = 0 then none
    else some ({ pt with phase := if pt.phase = afterPartMove then 0 else pt.phase },
      { pi with stmt := m.stmt, scope := m.names pt.pos ++ pi.scope })

section
variable {T : Type} [DecidableEq T] (x : SourceTypes T) (tc : TypeCells T)

/-- The walk of the row at an ordinary source point (`sourceRowWith`). -/
def sourceWalk (prm : RowParams) (src : Source) (pt : SourcePt) (act : ActId) : Walk T Unit :=
  match pt.caller, src.fn? pt.fn with
  | some _, _ => .outside "a member entry without its site"
  | none, none => .outside (if pt.fn = suppliedFn then whyUnlinked else noFunctionText pt.fn)
  | none, some f =>
    match posInfo f pt.pos with
    | none => .outside whyNormalExit
    | some pi =>
      match listStage? prm src pt.fn pi.stmt pt.phase with
      | some (es, i, second) => .listed x tc prm src pt pi es i second
      | none =>
        match rowStmt pt pi, partMove? pi.scope pi.stmt with
        | some (pt', pi'), _ => .stmt x tc prm src pt' act f pi'
        | none, some m => .hold x tc prm src pi m
        | none, none => .untyped

/-- The walk of the row at a member's entry (`memberCallRow`). -/
def memberWalk (prm : RowParams) (src : Source) (pt : SourcePt) : Walk T Unit :=
  match (src.fn? pt.fn).bind (fun f => posInfo f pt.pos) with
  | none => .outside whyNormalExit
  | some pi =>
    if pi.stmt.prod == "expr_stmt" then
      match partMove? pi.scope pi.stmt with
      | some _ => .outside "a member that moves a part of a binding"
      | none =>
        match pi.stmt.kids.head?.bind (fun call => callOf prm src (.node "expr" [call])) with
        | some (_, as) => discard (Walk.args x tc prm src pi.scope .start pi.fuel as)
        | none => .outside "a member with no call of a function of the source"
    else .outside "a member that is no expression statement"

/-- The reads of the reference variables a site's members are given
(`readRefs`), whose values the row does not look at. -/
def refsWalk : List String → Walk T Unit
  | [] => pure ()
  | _ :: names => do Walk.skip; refsWalk names

/-- The walk of the row that launches a site (`siteRow`). Only the step before
the launch of a run, which reads the reference variables its members name,
reads anything. -/
def siteWalk (src : Source) (s : SourceSite) (pt : SourcePt) : Walk T Unit :=
  match src.fn? s.fn, s.form with
  | some f, .run => if s.ready f pt then pure () else refsWalk (usedRefs f s.positions)
  | _, _ => pure ()

/-- The walk of the header of a counted loop that is a site (`loopHeaderRow`):
its binder, its bound and the reference variables its iterations name. -/
def loopHeaderWalk (f : SourceFn) (pt : SourcePt) : Walk T Unit := do
  if (posInfo f pt.pos).isNone then .outside whyNormalExit
  else
    Walk.word tc "a counted loop binder that is no u64"
    Walk.word tc "a counted loop binder that is no u64"
    refsWalk (usedRefs f [pt.pos])

/-- The walk of `SiteCode.plainRow`, also used inside a statement member.
After the iterations, `loopEndRow` reads only the upper endpoint and writes
the binder directly. The edge out of a run reads nothing. -/
def plainWalk (code : SiteCode) (pt : SourcePt) (act : ActId) : Walk T Unit :=
  match code.base.source.fn? pt.fn with
  | none => sourceWalk x tc code.base.params code.base.source pt act
  | some f =>
    if pt.phase == 2 && code.isLoop pt.fn pt.pos then loopHeaderWalk tc f pt
    else if pt.phase == loopLaunchPhase && code.isLoop pt.fn pt.pos then
      if (posInfo f pt.pos).isNone then .outside whyNormalExit
      else Walk.word tc "a counted loop binder that is no u64"
    else if pt.phase == runLeavePhase && code.inRun pt.fn pt.pos then pure ()
    else sourceWalk x tc code.base.params code.base.source pt act

/-- The walk of the row at a point of a source's code (`SiteCode.rowAt`). A
member runs the statement in another activation (`MemberAt.row`), and a
member that is a call evaluates its arguments in its caller's. Its marks
displace no value (`SiteCode.marking`), and a member's return reads nothing. -/
def codeWalk (code : SiteCode) (pt : SourcePt) (act : ActId) : Walk T Unit :=
  match code.siteAt pt, pt.caller with
  | some s, _ => siteWalk code.base.source s pt
  | none, none => plainWalk x tc code pt act
  | none, some (.call caller) =>
    if code.inRun pt.fn pt.pos then
      if pt.returnsMember then pure ()
      else if pt.phase == 0 then (memberWalk x tc code.base.params code.base.source pt).moved (.runBy caller)
      else sourceWalk x tc code.base.params code.base.source pt act
    else sourceWalk x tc code.base.params code.base.source pt act
  | none, some (.member w) =>
    if code.hasMember w then
      if pt.phase == memberReturnPhase then pure ()
      else (plainWalk x tc code.marking { pt with caller := none } act).moved (.inMember w)
    else sourceWalk x tc code.base.params code.base.source pt act
  | none, some (.launch _ _ _) => sourceWalk x tc code.base.params code.base.source pt act

/-- The walk of the guard the source has at a point (`atomicHeader`). -/
def guardWalk (code : SiteCode) (pt : SourcePt) : Walk T Unit :=
  let prm := code.base.params
  let src := code.base.source
  match (src.fn? pt.fn).bind (fun f => posInfo f pt.pos) with
  | none => pure ()
  | some pi =>
    match atomicGuard? pi.stmt with
    | some g => do
      let bound := boundIn pi.stmt 0 (pt.pos ++ [0])
      let κ ← Walk.expr x tc prm src (bound ++ pi.scope) .start pi.fuel g
      if κ = .value x.truth then pure () else .outside "a guard that is no Bool"
    | none => pure ()

/-- The walk of the guard of the atomic statement at a point of a source's
code (`SiteCode.headerAt`). -/
def headerWalk (code : SiteCode) (pt : SourcePt) : Walk T Unit :=
  match pt.caller with
  | some (.member w) => (guardWalk x tc code pt).moved (.inMember w)
  | _ => guardWalk x tc code pt

end

/-! ## The operand a statement dispatches on -/

/-- The expression a statement evaluates for its dispatch, and whether the
dispatch is a match's: a `match`, a value match, or the forwarding construct
`propagate`. -/
def dispatched? (s : Tree) : Option (Bool × Tree) :=
  let v := (valueForm? s).getD s
  if v.prod == "match_stmt" || v.prod == "value_match" then
    (v.kids.find? (·.prod == "expr")).map (true, ·)
  else (propagated? s).map (false, ·)

/-- The evaluation of the operand the row at a point dispatches on, handed to
a dispatch: at the point where the operand's expression is evaluated, its
value, with the place it is read at where a match reads it through a
reference [OWN-13]; at the point after a function it calls, the result taken
from its slot. At a point whose row dispatches on nothing it hands on
`unit`. -/
def sourceOperand (code : SiteCode) (pt : SourcePt) (act : ActId)
    (k : Option Place × Held → Row SourcePt) : Row SourcePt :=
  let prm := code.base.params
  let src := code.base.source
  match ((src.fn? pt.fn).bind fun f => posInfo f pt.pos).bind (rowStmt pt) with
  | none => k (none, .owned .unit)
  | some (pt', pi) =>
    match dispatched? pi.stmt with
    | none => k (none, .owned .unit)
    | some (isMatch, e) =>
      if pt'.phase = 0 then
        match if isMatch then scrutineeThrough? e else none with
        | some p =>
          if (measured? prm src p).isSome then
            withExpr prm src act pi.scope pi.fuel (dispatchedExpr e) fun h => k (none, h)
          else withPlace prm src act pi.scope pi.fuel p fun q => .read q.place fun h => k (some q.place, h)
        | none => withExpr prm src act pi.scope pi.fuel e fun h => k (none, h)
      else takeOne (Place.binding act (hiddenName "result" pt'.pos)) (resultCopy prm src pt'.fn pi.stmt) fun h => k (none, h)

/-- The walk of `sourceOperand`. -/
def operandWalk {T : Type} [DecidableEq T] (x : SourceTypes T) (tc : TypeCells T) (code : SiteCode)
    (pt : SourcePt) : Walk T (Kind T) :=
  let prm := code.base.params
  let src := code.base.source
  match ((src.fn? pt.fn).bind fun f => posInfo f pt.pos).bind (rowStmt pt) with
  | none => Walk.literal x tc .unit
  | some (pt', pi) =>
    match dispatched? pi.stmt with
    | none => Walk.literal x tc .unit
    | some (isMatch, e) =>
      if pt'.phase = 0 then
        match if isMatch then scrutineeThrough? e else none with
        | some p =>
          if (measured? prm src p).isSome then Walk.expr x tc prm src pi.scope .start pi.fuel (dispatchedExpr e)
          else do Walk.place x tc prm src pi.scope .start pi.fuel p; Walk.next
        | none => Walk.expr x tc prm src pi.scope .start pi.fuel e
      else Walk.takeOne (resultCopy prm src pt'.fn pi.stmt)

end Kernel
