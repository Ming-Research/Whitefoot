module

public import Whitefoot.Realizes
public import Whitefoot.Rows
public import Whitefoot.ReadBodies.Types

/-!
# The ownership events of atoms, places and expressions (GRAM-13, OWN-16, OP-4)

Chapter 7 judges a function by its body: nodes that hold events over written
places. This file reads the operands of those events off the parse tree in the
order the rows evaluate them (`withAtom`, `withPlace`, `withExpr`).

Each offset has its own capture. An operand with steps is recorded after
its children, so the selector can evaluate it between the base and the
selected element, even inside an argument.
-/

@[expose] public section


namespace Kernel.ReadBodies

/-- Why a point of a body has no reading. -/
inductive Unread where
  /-- The declaration's record gives no type to a binding, a place or an
  expression written here. -/
  | untyped (what : String)
  /-- A call in the guard of an atomic statement. -/
  | guardCall
  /-- The length of an array, borrowed, read through a reference or below a
  subscript. -/
  | arrayLength
  /-- The length of a run of elements that is written in place. -/
  | runLength
  /-- A key of a map that no reference variable names. -/
  | key
  /-- A count of pages, or a page selector that no subscript follows. -/
  | pages
  /-- A place that starts at `entry(...)`. -/
  | entryPlace
  /-- A call of a function the program's signatures do not hold. -/
  | callee (name : String)
  /-- A tree no accepted program has at this place. -/
  | form (why : String)
  deriving Repr, DecidableEq, Inhabited

/-- What the bodies of a program are read from. `sigs` holds, in the program's
order, each function by its name: a function of the source with its signature
alone, and one with no source body as chapter 7 takes it. A program with
generic functions has one entry for each instance, whose types answer for the
trees of `src` (`BodyTypes.through`). The rows' parameters
that depend on the bodies, `release`, `remaining` and `displaced`, are asked
nothing here. -/
structure Inputs (Ty : Type) where
  prm : RowParams
  src : Source
  tc : TypeCells Ty
  types : String → Option (BodyTypes Ty)
  sigs : List (String × Body Ty)
  /-- Declaring modules of the instantiated function and its target state,
  keyed by the written ordinal before the target is selected [SHARE-2]. -/
  atomicModules : String → SPos → Nat → Option (Modules.ModId × Modules.ModId) := fun _ _ _ => none
  /-- Whether an instance with no source body applies a window row itself
  (`Body.rowCalls`). -/
  windowRow : String → Bool := fun _ => false
  /-- Whether a function is an instance of a generic one. How its body spells a
  consumption was judged once, at the parameters' bounds [FN-2, OWN-16]. -/
  concrete : String → Bool := fun _ => false
  info : PosLookup := posInfo

/-- The number of a function in the program. -/
def Inputs.index {Ty : Type} (inp : Inputs Ty) (name : String) : Option Nat :=
  inp.sigs.findIdx? (·.1 == name)

/-- The statement being read: its function, its types, its position, the
statement as the row at the point carries it out, and the bindings in scope.
`written` gives, for a node that a part move rewrote, the node of the source
that has its type [WIN-3]. -/
structure At (Ty : Type) where
  inp : Inputs Ty
  f : SourceFn
  types : BodyTypes Ty
  pos : SPos
  phase : Nat
  stmt : Tree
  scope : List (String × String)
  next : Option Arrival
  written : List (Tree × Tree) := []

/-- Where a node's edge goes: a point, with the relations the way there
passes, or another node of the same point, by its number. -/
inductive Next where
  | point (pos : SPos) (phase : Nat) (passed : List Passed := [])
  | part (i : Nat)
  deriving Repr, DecidableEq

/-- A node before the body has numbers. `direct` are the events of a return
that owes no release, which returns at once [STOR-3]. -/
structure Draft (Ty : Type) where
  evs : List (Ev Ty) := []
  next : List Next := []
  counted : Option String := none
  rowCall : Bool := false
  direct : Option (List (Ev Ty)) := none

/-- What a reading has made: the events of the node in progress, the finished
nodes of the point, and what the body declares for them. -/
structure Made (Ty : Type) where
  /-- During reachability, points are read in isolation for their edges.
  Only the ordered pass has the declarations made at earlier points. -/
  edgesOnly : Bool := false
  evs : List (Ev Ty) := []
  done : List (Draft Ty) := []
  rowCall : Bool := false
  offsets : Array (Option (RPlace Ty × Spell)) := #[]
  /-- The binding each captured offset is read from, where it is one. -/
  syms : List (Sym × String) := []
  /-- The place the source reads for each symbol (`Body.capturedFrom`). -/
  capturedFrom : List (Sym × Option (RPlace Ty)) := []
  /-- The atom whose value each held binding of a statement that moves a part has, with the place
  it read, if it read one, the newest first: two expressions of a result list hold theirs under
  one name, one after the other [WIN-3]. -/
  heldFrom : List (String × Tree × Option (RPlace Ty)) := []
  /-- The atom the source writes for each symbol that a held value gives. -/
  written : List (Sym × Tree) := []
  /-- The atom each symbol captures, with the point that captures it. -/
  captures : List (Sym × SPos × Nat × Tree) := []
  /-- The key set each selection of a map's entries reads. -/
  selections : List (Sym × RPlace Ty) := []
  locals : List (String × Ty × BindMode) := []
  consts : List (String × Ty) := []

/-- A reading: it makes events, or finds a form it has none for. -/
abbrev Rd (Ty : Type) := StateT (Made Ty) (Except Unread)

variable {Ty : Type}

/-- An answer that has to be there. -/
def need {α : Type} (o : Option α) (e : Unread) : Rd Ty α :=
  match o with
  | some a => return a
  | none => throw e

/-- Add an event, which completes the one in progress. -/
def emit (e : Ev Ty) : Rd Ty Unit := modify fun m => { m with evs := m.evs ++ [e] }

/-- The body declares a binding, once. -/
def declare (x : String) (t : Ty) (mode : BindMode) : Rd Ty Unit := modify fun m =>
  if m.locals.any (·.1 == x) then m else { m with locals := m.locals ++ [(x, t, mode)] }

/-- The place a read of `p` reads: `p`, or, where `p` is a binding that holds an operand of a
statement that moves a part, the place that operand was read from. -/
def Made.origin (m : Made Ty) (p : RPlace Ty) : Option (RPlace Ty) :=
  match p with
  | ⟨.binding x, []⟩ => ((m.heldFrom.lookup x).map (·.2)).getD (some p)
  | _ => some p

/-- The atom whose value the binding `p` holds, where a statement that moves a part holds it. -/
def Made.heldAtom (m : Made Ty) (p : RPlace Ty) : Option Tree :=
  match p with
  | ⟨.binding x, []⟩ => (m.heldFrom.lookup x).map (·.1)
  | _ => none

/-- Record the occurrence and its operand at the same index, with the place `read` that
the source reads there. -/
def Made.record (m : Made Ty) (pos : SPos) (phase : Nat) (a : Tree) (x : Option String)
    (src : Option (RPlace Ty × Spell)) (read : Option (RPlace Ty)) : Made Ty :=
  let i := Sym.at m.offsets.size
  { m with offsets := m.offsets.push src, captures := m.captures ++ [(i, pos, phase, a)],
           syms := m.syms ++ (x.map (i, ·)).toList
           capturedFrom := m.capturedFrom ++ [(i, read.bind m.origin)]
           written := m.written ++ ((read.bind m.heldAtom).map (i, ·)).toList }

theorem Made.record_new (m : Made Ty) (pos : SPos) (phase : Nat) (a : Tree) (x : Option String)
    (src : Option (RPlace Ty × Spell)) (read : Option (RPlace Ty)) :
    let r := m.record pos phase a x src read
    r.offsets[m.offsets.size]? = some src ∧
    r.captures.getLast? = some (.at m.offsets.size, pos, phase, a) := by
  simp [record]

theorem Made.record_keeps (m : Made Ty) (pos : SPos) (phase : Nat) (a : Tree) (x : Option String)
    (src : Option (RPlace Ty × Spell)) (read : Option (RPlace Ty)) (j : Nat) (lt : j < m.offsets.size) :
    (m.record pos phase a x src read).offsets[j]? = m.offsets[j]? := by
  simp [record, Array.getElem?_push, lt, Nat.ne_of_lt lt]

/-- A new symbol for the offset an atom gives, with the binding it is read
from, if it is one, the operand a composite offset has, and the place read. -/
def capture (at_ : At Ty) (a : Tree) (x : Option String)
    (src : Option (RPlace Ty × Spell) := none) (read : Option (RPlace Ty) := none) : Rd Ty Sym := do
  let m ← get
  set (m.record at_.pos at_.phase a x src read)
  return .at m.offsets.size

/-- An operand: a value, or a reference, by the place it is formed to; a
reference variable's bare name stands for its referent [REF-1]. -/
inductive Operand (Ty : Type) where
  | val (l : Leaf Ty)
  | ref (p : RPlace Ty)

/-- The node of the source a node stands for. -/
def At.source (at_ : At Ty) (n : Tree) : Tree := ((at_.written.find? fun x => x.1.same n).map (·.2)).getD n

/-- The type and mode of a place after so many of its steps. -/
def At.placeTy (at_ : At Ty) (p : Tree) (n : Nat) : Rd Ty (Ty × BindMode) :=
  need (at_.types.place at_.pos (at_.source p) n) (.untyped "a place")

/-- The mode of a place without a step. A name no source spells is a hidden
binding's, which holds a value. -/
def At.wholeMode (at_ : At Ty) (p : Tree) : Rd Ty BindMode :=
  if p.tokens.head?.any (·.text.startsWith "#") then return .own
  else do return (← at_.placeTy p 0).2

/-- A written `move` of the place `p`, read as `q`. At an instance whose
argument has copy it denotes a copy [FN-2], so it is read as one. Anywhere
else it is a consumption, whose spelling [OWN-16] judges. -/
def At.moveOf (at_ : At Ty) (p : Tree) (q : RPlace Ty) : Rd Ty Spell := do
  if !at_.inp.concrete at_.f.name then return .move
  let m ← get
  let hidden : Option Ty := match q with
    | ⟨.binding x, []⟩ => (m.locals.find? (·.1 == x)).map (·.2.1)
    | _ => none
  let t ← match hidden with
    | some t => pure t
    | none => (·.1) <$> at_.placeTy p (p.kids.length - 1)
  return if at_.inp.tc.copy t then .bare else .move

/-- The place of the length of an array `q` in a binding or its fields. The
type gives its value [OP-15], but naming the array uses the binding, which has
to be live [OWN-17]. -/
def ownLength (q : RPlace Ty) : Rd Ty (RPlace Ty) :=
  if q.steps.all fun | .field _ | .payload .. => true | _ => false then return q.extend [.measure Layout.len]
  else throw .arrayLength

/-- The type supplies a fixed capacity's value. Its ownership path still
uses the capacity step, also through a reference [TYPE-12, OWN-17]. -/
def At.ownershipMeasure (at_ : At Ty) (t : Ty) (name : String) : Option MeasureRead :=
  match at_.types.measure t name with
  | some (.constant n) => if name == "cap" then some (.word [Layout.cap]) else some (.constant n)
  | other => other

/-- How a place's last step reads a measure, if it names one. -/
def At.measureAt (at_ : At Ty) (p : Tree) : Option MeasureRead :=
  match p.kids.getLast? with
  | some (.node _ [.leaf _, .leaf m]) =>
    (at_.types.place at_.pos (at_.source p) (p.kids.length - 2)).bind fun (t, _) =>
      if (at_.types.field t m.text).isSome then none else at_.ownershipMeasure t m.text
  | _ => none

mutual
/-- The operand an atom gives (`withAtom`). -/
def atomOf (at_ : At Ty) : Nat → Tree → Rd Ty (Operand Ty)
  | 0, _ => throw (.form "an atom nested deeper than its tokens")
  | fuel + 1, n =>
    match n.kids with
    | [.leaf t] =>
      match literalValue t with
      | .ok v => return .val (.lit v)
      | .error why => throw (.form why)
    | [.leaf _, p] => do
      let q ← placeOf at_ fuel p
      if let some (.constant _) := at_.measureAt p then
        let l ← ownLength q
        return .val (.use l (if at_.inp.concrete at_.f.name then .bare else .move))
      return .val (.use q (← at_.moveOf p q))
    | [.node "borrow_expr" [_, p]] => do
      if let some (.constant _) := at_.measureAt p then throw .arrayLength
      return .ref (← placeOf at_ fuel p)
    | [p] => do
      match at_.measureAt p with
      | some (.constant _) =>
        let l ← ownLength (← placeOf at_ fuel p)
        return .val (.use l .bare)
      | _ =>
        let q ← placeOf at_ fuel p
        let whole := q.steps.isEmpty
        if whole then
          match q.root with
          | .binding _ =>
            if (← at_.wholeMode p) == .ref then return .ref { q with steps := [.deref] }
          | _ => pure ()
        return .val (.use q .bare)
    | _ => throw (.form "an atom of no form")

/-- The place a `place` node names (`withPlace`). A name that is no binding in
scope is a named constant's. -/
def placeOf (at_ : At Ty) : Nat → Tree → Rd Ty (RPlace Ty)
  | 0, _ => throw (.form "a place nested deeper than its tokens")
  | fuel + 1, n =>
    match n.kids with
    | .node "pbase" [.leaf x] :: steps =>
      match at_.scope.lookup x.text with
      | some r => stepsOf at_ fuel n 0 ⟨.binding r, []⟩ steps
      | none => do
        let (t, _) ← at_.placeTy n 0
        modify fun m => if m.consts.any (·.1 == x.text) then m else { m with consts := m.consts ++ [(x.text, t)] }
        stepsOf at_ fuel n 0 ⟨.constant x.text, []⟩ steps
    | _ => throw .entryPlace

/-- A place extended by its steps (`withSteps`), `n` of which it has taken. -/
def stepsOf (at_ : At Ty) : Nat → Tree → Nat → RPlace Ty → List Tree → Rd Ty (RPlace Ty)
  | 0, _, _, _, _ => throw (.form "a place nested deeper than its tokens")
  | _ + 1, _, _, p, [] => return p
  | fuel + 1, whole, n, p, s :: rest =>
    let go := fun (e : StepR Ty) => stepsOf at_ fuel whole (n + 1) (p.extend [e]) rest
    match s.kids with
    | [.leaf _] => do
      go .deref
    | [.leaf _, .leaf x] => do
      let (t, _) ← at_.placeTy whole n
      match at_.types.field t x.text, at_.ownershipMeasure t x.text with
      | some i, _ => go (.field i)
      | none, some (.word [w]) => go (.measure w)
      | none, some .elements => if p.formsRange then throw .runLength else go (.measure Layout.len)
      | none, some .entries => go (.measure Layout.len)
      -- The type gives this length: the atom that names it is a value.
      | none, some (.constant _) => if rest.isEmpty then return p else throw (.form "a step below a length")
      | none, some (.word _) => throw (.form "a measure below a word")
      | none, none =>
        if x.text == "all" && at_.inp.tc.segmented t then
          go (.segAll t)
        else if x.text == "pages" && at_.inp.tc.pageSize t != 0 then
          match rest with
          | s' :: more =>
            match s'.kids with
            | [.leaf _, a, .leaf _] =>
              let i ← offsetOf at_ fuel a
              stepsOf at_ fuel whole (n + 2) (p.extend [.page t i]) more
            | _ => throw .pages
          | [] => throw .pages
        else throw (.untyped s!"the step {x.text}")
    | [.leaf _, .leaf v, .leaf _, .leaf x] => do
      let (t, _) ← at_.placeTy whole n
      let (k, i) ← need (at_.types.payload t v.text x.text) (.untyped s!"the payload {v.text}.{x.text}")
      go (.payload k i)
    | .leaf _ :: a :: more => do
      let (t, _) ← at_.placeTy whole n
      match more.find? (·.prod == "range_tail") with
      | some (.node _ [_, b]) =>
        let lo ← offsetOf at_ fuel a
        let hi ← offsetOf at_ fuel b
        go (.range t lo hi)
      | some _ => throw (.form "a range of no endpoint")
      | none =>
        if at_.inp.tc.keyed t then
          let (k, _) ← need (at_.types.atom at_.pos (at_.source a)) (.untyped "a key")
          let q ← match ← atomOf at_ fuel a with
            | .ref q => pure q
            -- OP-4 takes a KeySet place. For keys^ the atom reads a value,
            -- but the selecting place is still named by the reference keys.
            | .val (.use q .bare) =>
              match q.root, q.steps with
              | .binding _, [.deref] =>
                if at_.inp.tc.keySet k then pure q else throw .key
              | _, _ => throw .key
            | .val _ => throw .key
          if at_.inp.tc.keySet k then
            let i ← capture at_ a none none (some q)
            modify fun m => { m with selections := m.selections ++ [(i, q)] }
            go (.keys i)
          else
            match q.root, q.steps with
            | .binding r, [.deref] => do go (.key (← capture at_ a (some r) none (some q)))
            | _, _ => throw .key
        else
          let i ← offsetOf at_ fuel a
          if at_.inp.tc.segmented t then
            go (.segment t i)
          else
            go (.index t i)
    | _ => throw (.form "a place step of no form")

/-- The symbol of an offset: a literal's or a constant's, which no step reads;
a binding's, which the step that captures it reads; or that of any other
operand, recorded with its spelling at the selector. -/
def offsetOf (at_ : At Ty) : Nat → Tree → Rd Ty Sym
  | 0, _ => throw (.form "an offset nested deeper than its tokens")
  | fuel + 1, a =>
    match a.kids with
    | [.leaf _] => capture at_ a none none
    | [.node "place" [.node "pbase" [.leaf x]]] =>
      match at_.scope.lookup x.text with
      | some r => do
        capture at_ a (some r) none (some ⟨.binding r, []⟩)
      | none => capture at_ a none
    | _ => do
      match ← atomOf at_ fuel a with
      | .val (.lit _) => capture at_ a none
      | .val (.use p sp) => capture at_ a none (some (p, sp)) (some p)
      | .ref _ => throw (.form "an offset that is a reference")
end

/-- The fuel a tree's reading needs. -/
def fuelOf (n : Tree) : Nat := n.tokens.length * 4 + 8

/-- The operands of atoms, in order. -/
def atomsOf (at_ : At Ty) (as : List Tree) : Rd Ty (List (Operand Ty)) :=
  as.mapM fun a => atomOf at_ (fuelOf a) a

/-- An operand that is a value. -/
def Operand.leaf : Operand Ty → Rd Ty (Leaf Ty)
  | .val l => return l
  | .ref _ => throw (.form "a reference where a value stands")

/-- The operands of atoms that are values, in order. -/
def leavesOf (at_ : At Ty) (as : List Tree) : Rd Ty (List (Leaf Ty)) := do
  (← atomsOf at_ as).mapM Operand.leaf

/-- What an expression that enters no function gives. -/
inductive Value (Ty : Type) where
  | src (s : Src Ty)
  | ref (p : RPlace Ty)
  /-- The exchange of two places, whose value is `unit`. -/
  | swap (p q : RPlace Ty)
  /-- An aggregate with a reference among its parts [REF-3]. -/
  | stored (r : RPlace Ty)

/-- The type of an expression. -/
def At.exprTy (at_ : At Ty) (e : Tree) : Rd Ty Ty := do
  let (t, _) ← need (at_.types.expr at_.pos (at_.source e)) (.untyped "an expression")
  return t

/-- What an expression that enters no function gives (`withExpr`). -/
def valueOf (at_ : At Ty) (e : Tree) : Rd Ty (Value Ty) :=
  match e.kids with
  | [a, .node "infix_tail" [_, b]] => do return .src (.op (← at_.exprTy e) (← leavesOf at_ [a, b]))
  | [.node "atom" ak] => do
    match ← atomOf at_ (fuelOf e) (.node "atom" ak) with
    | .val l => return .src (.leaf l)
    | .ref p => return .ref p
  | [.node "truth_apply" (_ :: rest)] => do
    return .src (.op (← at_.exprTy e) (← leavesOf at_ (rest.filter (·.prod == "atom"))))
  | [.node "call" ck] =>
    let args := callArgs ck
    match resolveCall at_.inp.prm at_.inp.src (.node "call" ck) with
    | .operation _ => do return .src (.op (← at_.exprTy e) (← leavesOf at_ (args.map (·.2))))
    | .construction tag fields => do
      if args.map (·.1) != fields.map some then throw (.form "a construction whose fields are not the declared ones in order")
      let parts ← atomsOf at_ (args.map (·.2))
      match parts.findSome? fun | .ref p => some p | .val _ => none with
      | some p => return .stored p
      | none => return .src (.agg false tag (← parts.mapM Operand.leaf))
    | .exchange => do
      match ← atomsOf at_ (args.map (·.2)) with
      | [.ref p, .ref q] => return .swap p q
      | _ => throw (.form "an exchange of no two references")
    | .function name | .external name => throw (.callee name)
    | .object _ => throw (.form "an object's creation or share outside a call position")
    | .unresolved why => throw (.form why)
  | _ => throw (.form "an expression of no form")

/-- The reads and consumptions of an operand that no event binds. -/
def spend : Operand Ty → Rd Ty Unit
  | .val (.lit _) => pure ()
  | .val (.use p .bare) => emit (.read p)
  | .val (.use p .move) => emit (.destructure (.use p .move) [] [])
  | .ref ⟨root, [.deref]⟩ => emit (.read ⟨root, []⟩)
  | .ref _ => throw (.form "a reference that nothing takes")

/-- The operand atoms of an expression that enters no function, where nothing
but its operands is asked, as of a test: each is read by an event of its own. -/
def spendAll (at_ : At Ty) (as : List Tree) : Rd Ty Unit :=
  as.forM fun a => do spend (← atomOf at_ (fuelOf a) a)

end Kernel.ReadBodies
