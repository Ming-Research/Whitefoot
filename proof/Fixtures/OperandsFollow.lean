import Fixtures.CallOperandGap
import Fixtures.MapMeasures
import Whitefoot.OperandsFollow

/-!
# Which rows' borrows follow their node (#2231)

`borrowFollows` is evaluated here at each direct borrow a source statement
writes among its arguments. The arguments are the ones the construct table's
own readings select for the kind of statement, and each is evaluated by the
table's walk (`withAtom`) in the store in which a run of the body reaches the
statement's node. A body that names the borrow the source writes meets it for
each kind of statement and of place. A body that names another place does not,
though no comparison of accesses tells the two apart (`CallOperandGap`).

The walk of a map entry `m[&k]` ends at its key, which the table's subscript
does not evaluate yet, so a borrow of one gives no reference to compare.
-/

namespace OperandsFollow

open Kernel OwnFixture OwnHost OwnStopsTesting PartialRowsTesting

/-! ## The source's side -/

/-- A caller that holds the statement `stmt`, beside the function `f` it may
call and, with `self`, may be. -/
def text (stmt : String) : String :=
  "fn f(a: &u64, b: u64) -> result: u64 reads(a) {\n  " ++ stmt ++ "\n}\n"

def source? (stmt : String) : Option Source :=
  match judgeRecord .source (bytesOf (text stmt)) with
  | .derived tree _ => some (readSource tree)
  | _ => none

/-- The instance a call of `g` names. -/
def target : CallTarget :=
  { name := "g", copy := true, waits := true, kind := .host "g" [] false, params := [("a", .ref), ("b", .owned)] }

def prm : RowParams :=
  { Fixture.params with
    callee := fun src path => match src.expand path with
      | [n] => if (src.fn? n).isSome then .function n else .external n
      | _ => .unresolved "a path"
    target := fun _ _ => some target
    step := fun _ _ => some 0
    subscript := fun _ _ => some directSubscript
    measure := fun _ _ => some .entries }

/-- Each binding under its own name. -/
def scope : List (String × String) :=
  ["c", "d", "i", "r", "p", "a", "picked", "table", "keys"].map fun x => (x, x)

/-- What a kind of statement evaluates: the scope, and the arguments. -/
abbrev Reading := Source → SourceFn → Tree → Option (List (String × String) × List Tree)

/-- A call of a source function. -/
def called : Reading := fun src _ s => do
  let (_, args) ← callOf prm src (← (rowExprs s).head?)
  return (scope, args.map (·.2))

/-- A call of a host's or a library's instance. -/
def instance_ : Reading := fun src _ s => do
  let (_, args) ← instanceOf? prm src "f" none (← (rowExprs s).head?)
  return (scope, args)

/-- A guaranteed self-tail call. -/
def tail_ : Reading := fun src f s => do
  return (scope, ← tailArgs prm src f (← (rowExprs s).head?))

/-- An update, by a source function or by an instance, after its target. -/
def updated : Reading := fun src _ s =>
  match updateOf prm src s, targetUpdateOf? prm src "f" s with
  | some u, _ => some (scope, u.rest.map (·.2))
  | none, some u => some (scope, u.rest)
  | none, none => none

/-- The call at index `i` of a result list. -/
def listed (i : Nat) : Reading := fun src _ s => do
  let (es, n, second) ← listStage? prm src "f" s (if i == 0 then 0 else 20 + 2 * i)
  guard (n == i)
  let (_, args) ← callOf prm src (← DescribeProof.listedExpr scope es n second)
  return (scope, args.map (·.2))

/-- The second row of a statement that moves a part. -/
def afterMove : Reading := fun src _ s => do
  let m ← partMove? scope s
  let (_, args) ← callOf prm src (← (rowExprs m.stmt).head?)
  return (m.names [0] ++ scope, args.map (·.2))

/-- The name of the binding the first held value has. -/
def heldName (stmt : String) : String :=
  (do
    let f ← (← source? stmt).fn? "f"
    let m ← partMove? scope (← stmtAt f.body [0]).stmt
    return (← (m.names [0]).head?).2).getD "no part moved"

/-! ## The comparison -/

/-- Whether each direct borrow among the arguments follows the node of `x`,
each argument evaluated in the store and with the records the earlier ones
left. -/
def follows (x : Site) (src : Source) (names : List (String × String)) :
    List Tree → Nat → Store → List RowEvent → Option (List Bool)
  | [], _, _, _ => some []
  | a :: rest, i, s, acc => do
    let one : Row Pt := withAtom prm src x.frame.act names 60 a fun h => .finish (.endExecution "" [] h)
    let .ok after more (.endExecution _ _ h) := execRow x.strand.reach one s [] | none
    let here := if (borrowedOutright (atomExpr a)).isNone then [] else
      match h with
      | .ref p _ =>
        [borrowFollows x.ctx x.val x.machine.store after
          (stackRootTy x.low.prog { node := fun p => some p } x.strand.frames after) x.frame.act
          (boundSoFar x.frame.act (acc ++ more)) x.input x.node.evs i p]
      | _ => [false]
    return here ++ (← follows x src names rest (i + 1) after (acc ++ more))

/-- `follows` where a run of `L` first comes to the point `pt`. -/
def checkAt (L : Lowered) (pt : Pt) (read : Reading) (stmt : String) : Option (List Bool) := do
  let x ← (sitesOf L).find? (·.frame.point == pt)
  let src ← source? stmt
  let f ← src.fn? "f"
  let (names, args) ← read src f (← stmtAt f.body [0]).stmt
  follows x src names args 0 x.machine.store []

/-! ## Bodies -/

def slots : Leaf T := lit (storage 2 2 0 [some (u 1), some (u 2)])

/-- `c` and `d`, the number `i` and a reference `r` to `c[1]`, then the events
`more`, a node each from node 1; then a scope exit and a return. -/
def program (more : List (Ev T)) (locals : List (String × T × BindMode) := []) (callee : Option (Body T) := none) :
    Lowered :=
  let names := [("c", "Slots<u64>", .own), ("d", "Slots<u64>", .own), ("i", "u64", .own), ("r", "u64", .ref),
    ("got", "u64", .own)] ++ locals
  { prog := [
      { results := ["Status"], locals := names, syms := [(9, "i")],
        nodes := nd [.init "c" (.leaf slots), .init "d" (.leaf slots), .init "i" (.leaf (lit (u 1))),
            .formRef "r" (at_ "c" [.index "Slots<u64>" (1 : Nat)])] [1] ::
          (more.zipIdx.map fun (e, n) => nd [e] [n + 2]) ++
          [nd [.scopeExit [names.map (·.1)]] [more.length + 2], nd [retStatus 0] []] },
      callee.getD
        { params := [("a", "u64", .ref), ("b", "u64", .own)], results := ["u64"], host := some ⟨"g", true⟩ }] }

/-- One call whose arguments are `args`. -/
def calling (args : List (Arg T)) (callee : Option (Body T) := none) : Lowered :=
  program [.call 1 args [] ["got"] false] [] callee

def slot (x : String) (i : Nat) : RPlace T := at_ x [.index "Slots<u64>" i]
def n0 : Arg T := .own (lit (u 0))

/-- The function that takes a whole storage by reference. -/
def takesSlots : Body T :=
  { params := [("a", "Slots<u64>", .ref), ("b", "u64", .own)], results := ["u64"], host := some ⟨"g", true⟩ }

/-- Whether the body is accepted, and the comparison at its first statement
after the preparation. -/
def one (L : Lowered) (read : Reading) (stmt : String) : Bool × Option (List Bool) :=
  (accepted cells L.pr L.prog, checkAt L (0, 1) read stmt)

def yes : Bool × Option (List Bool) := (true, some [true])
def no : Bool × Option (List Bool) := (true, some [false])

/-! ## Kinds of statement -/

#eval expectEq "a call of a source function"
  (one (calling [.ref (slot "c" 0), n0]) called "let got = f(a: &c[0_u64], b: 0_u64);") yes
#eval expectEq "a call of an instance"
  (one (calling [.ref (slot "c" 0), n0]) instance_ "let got = g(a: &c[0_u64], b: 0_u64);") yes

/-- The arguments the other way round. -/
def second : Lowered :=
  calling [n0, .ref (slot "c" 0)] (some
    { params := [("b", "u64", .own), ("a", "u64", .ref)], results := ["u64"], host := some ⟨"g", true⟩ })

#eval expectEq "an argument that is not the first"
  (one second instance_ "let got = g(b: 0_u64, a: &c[0_u64]);") yes

/-- `set c = g(w: move c, a: &d[0_u64])`. -/
def update : Lowered :=
  program [.update (B "c") 1 [.ref (slot "d" 0)] []] [] (some
    { params := [("w", "Slots<u64>", .own), ("a", "u64", .ref)], results := ["Slots<u64>"], host := some ⟨"g", true⟩ })

#eval expectEq "an update by an instance" (checkAt update (0, 1) updated "set c = g(w: move c, a: &d[0_u64]);")
  (some [true])
#eval expectEq "an update by a source function" (checkAt update (0, 1) updated "set c = f(w: move c, a: &d[0_u64]);")
  (some [true])

/-- Two calls, the second at node 2. -/
def two : Lowered :=
  program [.call 1 [.ref (slot "c" 0), n0] [] ["got"] false, .call 1 [.ref (slot "d" 1), n0] [] ["more"] false]
    [("more", "u64", .own)]

def pairText : String := "return f(a: &c[0_u64], b: 0_u64), f(a: &d[1_u64], b: 0_u64);"
#eval expectEq "the first call of a result list" (checkAt two (0, 1) (listed 0) pairText) (some [true])
#eval expectEq "the second call of a result list" (checkAt two (0, 2) (listed 1) pairText) (some [true])
#eval expectEq "the first call's borrow at the second" (checkAt two (0, 2) (listed 0) pairText) (some [false])

/-- `p.a` is moved and `p` ended by the row before, which leaves the value in
the binding the second row reads. -/
def partText : String := "let got = f(b: move p.a, a: &c[0_u64]);"
def part : Lowered :=
  program [.init (heldName partText) (.leaf (lit (u 7))),
      .call 1 [.own (mv (B (heldName partText))), .ref (slot "c" 0)] [] ["got"] false]
    [(heldName partText, "u64", .own)] (some
      { params := [("b", "u64", .own), ("a", "u64", .ref)], results := ["u64"], host := some ⟨"g", true⟩ })

#eval expectEq "the second row of a part move" (checkAt part (0, 2) afterMove partText) (some [true])

/-- Function 1 passes the element it was given on to itself. -/
def tailBody : Body T :=
  { params := [("a", "u64", .ref), ("b", "u64", .own)], results := ["u64"],
    nodes := [nd [.call 1 [.ref (via "a"), n0] [] [] true, .scopeExit [["b", "a"]]] []] }

#eval expectEq "a self-tail call"
  (checkAt (calling [.ref (slot "c" 0), n0] (some tailBody)) (1, 0) tail_ "return musttail f(a: &a^, b: 0_u64);")
  (some [true])

/-! ## Kinds of place -/

#eval expectEq "a whole binding"
  (one (calling [.ref (B "c"), n0] (some takesSlots)) instance_ "let got = g(a: &c, b: 0_u64);") yes
#eval expectEq "a subscript a binding holds"
  (checkAt (calling [.ref (slot "c" 9), n0]) (0, 1) instance_ "let got = g(a: &c[i], b: 0_u64);") (some [true])
#eval expectEq "a place through a reference"
  (one (calling [.ref (via "r"), n0]) instance_ "let got = g(a: &r^, b: 0_u64);") yes

/-- `fetch(p: &picked^.len)`, the number of the selected entries. -/
def lengths : Lowered :=
  MapMeasures.mapMain MapMeasures.twoKeys [[MapMeasures.pick], [MapMeasures.ask [.ref MapMeasures.count]]]
    [MapMeasures.fetch]

#eval expectEq "the length of selected entries"
  (checkAt lengths (0, 2) instance_ "let got = g(a: &picked^.len);") (some [true])

/-- How the walk of the first argument of `stmt` ends at node 2 of `lengths`,
where it does not give a value. -/
def stopOf (stmt : String) : Option String := do
  let x ← (sitesOf lengths).find? (·.frame.point == (0, 2))
  let src ← source? stmt
  let f ← src.fn? "f"
  let (names, args) ← instance_ src f (← stmtAt f.body [0]).stmt
  let row : Row Pt := withAtom prm src x.frame.act names 60 (← args.head?) fun h => .finish (.endExecution "" [] h)
  match execRow x.strand.reach row x.machine.store [] with
  | .stuck why => some why
  | _ => none

#eval expectEq "a map entry" (stopOf "let got = g(a: &table[&keys]);") (some "a subscript offset that is no u64")

/-! ## Bodies that name another place -/

#eval expectEq "another element" (one (calling [.ref (slot "c" 1), n0]) instance_ "let got = g(a: &c[0_u64], b: 0_u64);") no
#eval expectEq "the borrow at another position"
  (checkAt second (0, 1) instance_ "let got = g(a: &c[0_u64], b: 0_u64);") (some [false])

/-- `c` is moved to `kept` before the call, whose body borrows `d`. The row
borrows `c`, whole or an element. -/
def moved (operand : RPlace T) (callee : Option (Body T) := none) : Lowered :=
  program [.init "kept" (.leaf (mv (B "c"))), .call 1 [.ref operand, n0] [] ["got"] false] [("kept", "Slots<u64>", .own)]
    callee

#eval expectEq "a whole binding that was moved"
  (checkAt (moved (B "d") (some takesSlots)) (0, 2) instance_ "let got = g(a: &c, b: 0_u64);") (some [false])
#eval expectEq "an element of a binding that was moved"
  (checkAt (moved (slot "d" 0)) (0, 2) instance_ "let got = g(a: &c[0_u64], b: 0_u64);") (some [false])

/-! ## A move after the borrow

`h(p: move c, a: &c[0_u64], b: …)` borrows from what it moved. Its first access
is that move whichever argument makes it, so a body with the borrow before the
move agrees with the row at each access and at the borrow's position. The
judgment keeps every moved argument apart from every other argument, whatever
their order [EFF-5]. -/

def movedAfter (operand : RPlace T) : Lowered :=
  calling [n0, .ref operand, .own (mv (B "c"))] (some
    { params := [("x", "u64", .own), ("a", "u64", .ref), ("p", "Slots<u64>", .own)], results := ["u64"],
      host := some ⟨"g", true⟩ })

#eval expectEq "a borrow of what a later argument moves"
  (accepted cells (movedAfter (slot "c" 0)).pr (movedAfter (slot "c" 0)).prog) false
#eval expectEq "a borrow of another binding"
  (accepted cells (movedAfter (slot "d" 0)).pr (movedAfter (slot "d" 0)).prog) true

end OperandsFollow
