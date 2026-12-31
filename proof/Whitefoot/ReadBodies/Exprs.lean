module

public import Whitefoot.Realizes
public import Whitefoot.Rows
public import Whitefoot.ReadBodies.Types

/-!
# The ownership events of atoms, places and expressions (GRAM-13, OWN-16, OP-4)

Chapter 7 judges a function by its body: nodes that hold events over written
places. This file reads the operands of those events off the parse tree in the
order the rows evaluate them (`withAtom`, `withPlace`, `withExpr`).

An event lists the bindings its place's offsets are captured from, and reads
each when it reaches that step. An offset that is itself read from a place with
steps, or from a measure, has no such binding: it is read by an event before
the one that uses it. That states the rows' order only where the event that
uses the offset has made no access yet. Every other order is unread
(`Unread.order`): no event is written for it, and the body has no reading.
-/

@[expose] public section


namespace Kernel.ReadBodies

/-- Why a point of a body has no reading. -/
inductive Unread where
  /-- The declaration's record gives no type to a binding, a place or an
  expression written here. -/
  | untyped (what : String)
  /-- An offset that is read after another access of the event using it. -/
  | order
  /-- A call in the guard of an atomic statement. -/
  | guardCall
  /-- The length of an array, borrowed, read through a reference or below a
  subscript. -/
  | arrayLength
  /-- The length of a run of elements that is written in place. -/
  | runLength
  /-- A map operand without a range or a final selecting place. -/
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
nodes of the point, and what the body declares for them. `accessed` tells
whether the event in progress has made an access. -/
structure Made (Ty : Type) where
  /-- During reachability, points are read in isolation for their edges.
  Only the ordered pass has the declarations made at earlier points. -/
  edgesOnly : Bool := false
  evs : List (Ev Ty) := []
  accessed : Bool := false
  done : List (Draft Ty) := []
  rowCall : Bool := false
  nextSym : Nat := 0
  /-- The binding each captured offset is read from, where it is one. -/
  syms : List (Sym × String) := []
  /-- The atom each symbol captures, with the point that captures it. -/
  captures : List (Sym × SPos × Nat × Tree) := []
  /-- Each direct byte key, with its base and captured endpoints. -/
  directKeys : List (Sym × RPlace Ty) := []
  /-- Computed offsets evaluated inside later update arguments, in capture order. -/
  inlineOffsets : List (Sym × RPlace Ty) := []
  laterArgument : Bool := false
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
def emit (e : Ev Ty) : Rd Ty Unit := modify fun m => { m with evs := m.evs ++ [e], accessed := false }

/-- The event in progress makes an access. -/
def access : Rd Ty Unit := modify fun m => { m with accessed := true }

/-- The body declares a binding, once. -/
def declare (x : String) (t : Ty) (mode : BindMode) : Rd Ty Unit := modify fun m =>
  if m.locals.any (·.1 == x) then m else { m with locals := m.locals ++ [(x, t, mode)] }

/-- A new symbol for the offset an atom gives, with the binding it is read
from, if it is one. -/
def capture (at_ : At Ty) (a : Tree) (x : Option String) : Rd Ty Sym := do
  let m ← get
  let i := Sym.at m.nextSym
  set { m with nextSym := m.nextSym + 1, captures := m.captures ++ [(i, at_.pos, at_.phase, a)],
               syms := m.syms ++ (x.map (i, ·)).toList }
  return i

/-- Capturing an operand extends the source order by exactly one
fresh occurrence, even if an earlier atom has identical text. -/
theorem capture_order (at_ : At Ty) (a : Tree) (x : Option String)
    {m n : Made Ty} {i : Sym}
    (prior : m.captures.map Prod.fst = (List.range m.nextSym).map Sym.at)
    (read : (capture at_ a x).run m = .ok (i, n)) :
    i ∉ m.captures.map Prod.fst ∧
    n.captures = m.captures ++ [(i, at_.pos, at_.phase, a)] ∧
    n.syms = m.syms ++ (x.map (i, ·)).toList ∧
    n.captures.map Prod.fst = (List.range n.nextSym).map Sym.at := by
  change Except.ok (α := Sym × Made Ty) (ε := Unread)
    (Sym.at m.nextSym, { m with
      nextSym := m.nextSym + 1,
      captures := m.captures ++ [(Sym.at m.nextSym, at_.pos, at_.phase, a)],
      syms := m.syms ++ (x.map (Sym.at m.nextSym, ·)).toList }) = _ at read
  cases read
  refine ⟨?_, rfl, rfl, ?_⟩
  · rw [prior]
    simp
  · simp only [List.map_append, prior, List.range_succ, List.map_cons, List.map_nil]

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
        access
        return .val (.use l (if at_.inp.concrete at_.f.name then .bare else .move))
      access
      return .val (.use q (← at_.moveOf p q))
    | [.node "borrow_expr" [_, p]] => do
      if let some (.constant _) := at_.measureAt p then throw .arrayLength
      return .ref (← placeOf at_ fuel p)
    | [p] => do
      match at_.measureAt p with
      | some (.constant _) =>
        let l ← ownLength (← placeOf at_ fuel p)
        access
        return .val (.use l .bare)
      | _ =>
        let q ← placeOf at_ fuel p
        let whole := q.steps.isEmpty
        access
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
      access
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
          access
          go (.segAll t)
        else if x.text == "pages" && at_.inp.tc.pageSize t != 0 then
          match rest with
          | s' :: more =>
            match s'.kids with
            | [.leaf _, a, .leaf _] =>
              let i ← offsetOf at_ fuel a
              access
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
        if (at_.inp.tc.subscript t).reads then access
        go (.range t lo hi)
      | some _ => throw (.form "a range of no endpoint")
      | none =>
        if at_.inp.tc.keyed t then
          let (k, mode) ← need (at_.types.atom at_.pos (at_.source a)) (.untyped "a key")
          if at_.inp.tc.keySet k then
            -- As in placedLast?, the set is a place. formEntries resolves
            -- that place and reads it once, without moving its value.
            if !rest.isEmpty then throw .key
            let some (_, _, selector) := placedLast? whole | throw .key
            let q ← placeOf at_ fuel selector
            access
            let i ← capture at_ a none
            modify fun m => { m with selections := m.selections ++ [(i, q)] }
            go (.keys i)
          else
            let .ref := mode | throw .key
            if !at_.inp.tc.byteKeyRun k then throw .key
            let .ref q ← atomOf at_ fuel a | throw .key
            access
            match q.root, q.steps with
            | .binding r, [.deref] => do go (.key (← capture at_ a (some r)))
            | _, _ =>
              if !q.formsRange then throw .key
              let i ← capture at_ a none
              modify fun m => { m with directKeys := m.directKeys ++ [(i, q)] }
              go (.key i)
        else
          let i ← offsetOf at_ fuel a
          if at_.inp.tc.segmented t then
            access
            go (.segment t i)
          else
            if (at_.inp.tc.subscript t).reads then access
            go (.index t i)
    | _ => throw (.form "a place step of no form")

/-- The symbol of an offset: a literal's or a constant's, which no step reads;
a binding's, which the step that captures it reads; or that of any other
operand, read by an event of its own before the event in progress. -/
def offsetOf (at_ : At Ty) : Nat → Tree → Rd Ty Sym
  | 0, _ => throw (.form "an offset nested deeper than its tokens")
  | fuel + 1, a =>
    match a.kids with
    | [.leaf _] => capture at_ a none
    | [.node "place" [.node "pbase" [.leaf x]]] =>
      match at_.scope.lookup x.text with
      | some r => do
        access
        capture at_ a (some r)
      | none => capture at_ a none
    | _ => do
      if (← get).laterArgument then
        let .val (.use p .bare) ← atomOf at_ fuel a | throw .order
        let i ← capture at_ a none
        modify fun m => { m with inlineOffsets := m.inlineOffsets ++ [(i, p)] }
        return i
      if (← get).accessed then throw .order
      match ← atomOf at_ fuel a with
      | .val (.lit _) => pure ()
      | .val (.use p .bare) => emit (.read p)
      | .val (.use p .move) => emit (.destructure (.use p .move) [] [])
      | .ref _ => throw (.form "an offset that is a reference")
      capture at_ a none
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
