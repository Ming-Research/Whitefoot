import Fixtures.OperandsFollow

/-!
# More borrows compared with their node (#2231)

`OperandsFollow.lean` compares borrows of a binding, an element and a place
through a reference. Here are the other places the construct table forms a
reference to [GRAM-5, REF-1, REF-4], several borrows in one call, and borrows
beside an update, a result list and a part move. For each, a body that names
the place the source writes must follow, or `BorrowsFollowTheirNode` is false
of an accepted program, and one that names another must not.

The last part asks that `ArgumentPhase` has each row that evaluates a self-tail
call's arguments [FN-10].
-/

namespace OperandsFollowTesting

open Kernel OwnFixture OwnStopsTesting PartialRowsTesting OperandsFollow

/-! ## The comparison -/

/-- The path step of a name: `a` is the first field and `b` the second. -/
def stepOf (s : Tree) : Option Nat :=
  match (s.tokens.map (·.text)).getLast? with
  | some "a" => some 0
  | some "b" => some 1
  | _ => none

/-- The rows' parameters where each subscript is of the type `t`. -/
def params (t : T) : RowParams :=
  { prm with step := fun _ s => stepOf s, subscript := fun _ _ => some (subscriptOf t), measure := fun _ _ => none }

/-- Each name a statement here uses, under itself. -/
def names : List (String × String) :=
  ["c", "d", "i", "r", "p", "s", "e", "w", "v", "o"].map fun x => (x, x)

/-- Whether each direct borrow among the arguments follows the node, each
argument evaluated after the earlier ones. -/
def along (x : Site) (q : RowParams) (src : Source) (scope : List (String × String)) :
    List Tree → Store → List RowEvent → Option (List Bool)
  | [], _, _ => some []
  | a :: rest, s, acc => do
    let one : Row Pt := withAtom q src x.frame.act scope 60 a fun h => .finish (.endExecution "" [] h)
    let .ok after more (.endExecution _ _ h) := execRow x.strand.reach one s [] | none
    let here := if (borrowedOutright (atomExpr a)).isNone then [] else
      match h with
      | .ref p _ =>
        [borrowFollows x.ctx x.val x.machine.store after
          (stackRootTy x.low.prog { node := fun p => some p } x.strand.frames after) x.frame.act
          (boundSoFar x.frame.act (acc ++ more)) x.input x.node.evs (rest.length + 1) p]
      | _ => [false]
    return here ++ (← along x q src scope rest after (acc ++ more))

/-- The comparison at the node `pt` of `L`. An update's arguments are evaluated
after the row has taken its target. -/
def compared (L : Lowered) (pt : Pt) (read : Reading) (stmt : String) (t : T := "Slots<u64>") : Option (List Bool) := do
  let x ← (sitesOf L).find? (·.frame.point == pt)
  let src ← source? stmt
  let f ← src.fn? "f"
  let s := (← stmtAt f.body [0]).stmt
  let (held, args) ← read src f s
  let q := params t
  match targetUpdateOf? prm src "f" s with
  | none => along x q src (held ++ names) args x.machine.store []
  | some u =>
    let take : Row Pt := takeUpdated q src x.frame.act names 60 u.place u.moves fun _ v => .finish (.endExecution "" [] v)
    let .ok after acc _ := execRow x.strand.reach take x.machine.store [] | none
    along x q src (held ++ names) args after acc

/-- What refuses the body, and the comparison. -/
def both (L : Lowered) (pt : Pt) (read : Reading) (stmt : String) (t : T := "Slots<u64>") :
    List String × Option (List Bool) :=
  (OperandsFollow.refusals L, compared L pt read stmt t)

/-- A host function that takes a reference to a `t` and a number. -/
def takes (t : T) : Body T :=
  { params := [("a", t, .ref), ("b", "u64", .own)], results := ["u64"], host := some ⟨"g", true⟩ }

/-- The binding `x` of type `t` holds `v`; then the call at node 3 borrows
`p`. -/
def borrowing (x : String) (t : T) (v : Owned) (p : RPlace T) (facts : List (Query T) := []) (of : T := "u64") : Lowered :=
  let L := program [.init x (.leaf (lit v)), .call 1 [.ref p, n0] [] ["got"] false] [(x, t, .own)] (some (takes of))
  { L with facts := L.facts ++ facts.map ((0, ·)) }

/-! ## Kinds of place -/

def pair (n : Nat) : Lowered := borrowing "p" "Pair" (strct [u 1, u 2]) (at_ "p" [.field n])
#eval expectEq "a field" (both (pair 1) (0, 3) instance_ "let got = g(a: &p.b, b: 0_u64);") yes
#eval expectEq "another field" (both (pair 0) (0, 3) instance_ "let got = g(a: &p.b, b: 0_u64);") no

def shelf (n : Nat) : Lowered :=
  let b := at_ "s" [.field 0]
  borrowing "s" "Shelf" (strct [storage 2 2 0 [some (u 1), some (u 2)]]) (b.extend [.index "Slots<u64>" n])
    [.ltLen 0 b, .ltLen 1 b]
#eval expectEq "an element of a field" (both (shelf 1) (0, 3) instance_ "let got = g(a: &s.a[1_u64], b: 0_u64);") yes
#eval expectEq "another element of the field" (both (shelf 0) (0, 3) instance_ "let got = g(a: &s.a[1_u64], b: 0_u64);") no

def payload (n : Nat) : Lowered :=
  borrowing "e" "E" (.agg false 1 (.full (u 1) (.full (u 2) .nil))) (at_ "e" [.payload 1 n]) [.variant (B "e") 1]
#eval expectEq "a payload field" (both (payload 1) (0, 3) instance_ "let got = g(a: &e.Far.b, b: 0_u64);") yes
#eval expectEq "another payload field" (both (payload 0) (0, 3) instance_ "let got = g(a: &e.Far.b, b: 0_u64);") no

/-- A ring whose element 0 is in slot 3 and element 1 in slot 0. -/
def ring (n : Nat) : Lowered :=
  borrowing "w" "Ring<u64>" (storage 2 4 3 [some (u 6), none, none, some (u 5)]) (at_ "w" [.index "Ring<u64>" n])
    [.ltLen 0 (B "w"), .ltLen 1 (B "w")]
#eval expectEq "an element of a ring that wraps"
  (both (ring 1) (0, 3) instance_ "let got = g(a: &w[1_u64], b: 0_u64);" "Ring<u64>") yes
#eval expectEq "another element of the ring"
  (both (ring 0) (0, 3) instance_ "let got = g(a: &w[1_u64], b: 0_u64);" "Ring<u64>") no

def paged (n : Nat) : Lowered :=
  borrowing "w" "Paged<u64>" (storage 2 4 0 [some (u 5), some (u 6), none, none]) (at_ "w" [.index "Paged<u64>" n])
    [.ltLen 0 (B "w"), .ltLen 1 (B "w")]
#eval expectEq "an element of paged storage"
  ([1, 0].map fun n => compared (paged n) (0, 3) instance_ "let got = g(a: &w[1_u64], b: 0_u64);" "Paged<u64>")
  [some [true], some [false]]

/-- `v = &c[0..2]`, then a call that borrows `p`. -/
def range (p : RPlace T) : Lowered :=
  let L := program [.formRange "v" (B "c") 0 2, .call 1 [.ref p, n0] [] ["got"] false] [("v", "Range<u64>", .ref)]
    (some (takes "u64"))
  { L with facts := L.facts ++ [(0, .le 0 2), (0, .leLen 2 (B "c")), (0, .ltLen 1 (via "v")), (0, .ltLen 0 (via "v"))] }
#eval expectEq "an element through a range reference"
  (both (range (via "v" [.index "Range<u64>" 1])) (0, 3) instance_ "let got = g(a: &v^[1_u64], b: 0_u64);") yes
#eval expectEq "another element through the range reference"
  (both (range (via "v" [.index "Range<u64>" 0])) (0, 3) instance_ "let got = g(a: &v^[1_u64], b: 0_u64);") no
#eval expectEq "an element of a run formed on the way"
  (compared (range (at_ "c" [.range "Slots<u64>" 0 2, .index "Range<u64>" 1])) (0, 3) instance_
    "let got = g(a: &c[0_u64..2_u64][1_u64], b: 0_u64);") (some [true])

/-- A call inside an atomic statement borrows the state. -/
def opened : Lowered :=
  inStatement false [.call 1 [.ref (via "v"), n0] [] ["x"] false]
    [{ takes "u64" with host := some ⟨"g", false⟩ }]
#eval expectEq "an object's state" (compared opened (0, 2) instance_ "let got = g(a: &v^, b: 0_u64);") (some [true])

/-! ## Several borrows in one call -/

def twoRefs (p q : RPlace T) : Lowered :=
  calling [.ref p, .ref q] (some
    { params := [("a", "u64", .ref), ("b", "u64", .ref)], results := ["u64"], host := some ⟨"g", true⟩ })
def twoText : String := "let got = g(a: &c[0_u64], b: &d[1_u64]);"
#eval expectEq "two borrows" (both (twoRefs (slot "c" 0) (slot "d" 1)) (0, 2) instance_ twoText) ([], some [true, true])
#eval expectEq "two borrows in the other order"
  (both (twoRefs (slot "d" 1) (slot "c" 0)) (0, 2) instance_ twoText) ([], some [false, false])
#eval expectEq "two borrows, the second another's"
  (both (twoRefs (slot "c" 0) (slot "d" 0)) (0, 2) instance_ twoText) ([], some [true, false])

/-- The argument before the borrow reads the binding its subscript reads. -/
def readFirst : Lowered :=
  calling [.own (bare (B "i")), .ref (slot "c" 9)] (some
    { params := [("b", "u64", .own), ("a", "u64", .ref)], results := ["u64"], host := some ⟨"g", true⟩ })
#eval expectEq "a borrow after a read of its subscript"
  (compared readFirst (0, 2) instance_ "let got = g(b: i, a: &c[i]);") (some [true])

/-! ## Beside an update

The target has been taken when the borrow is formed, so what holds both lacks a
part then [OP-12]. -/

def updating (x : String) (t : T) (v : Owned) (target borrowed : RPlace T) (w a : T) (facts : List (Query T)) : Lowered :=
  let L := program [.init x (.leaf (lit v)), .update target 1 [.ref borrowed] []] [(x, t, .own)] (some
    { params := [("w", w, .own), ("a", a, .ref)], results := [w], host := some ⟨"g", true⟩ })
  { L with facts := L.facts ++ facts.map ((0, ·)) }

def boxes (n : Nat) : Lowered :=
  let e := fun k => at_ "w" [.index "Slots<Box<u64>>" k]
  updating "w" "Slots<Box<u64>>" (storage 2 2 0 [some (boxed (u 1)), some (boxed (u 2))]) (e 0) (e n) "Box<u64>" "Box<u64>"
    [.ltLen 0 (B "w"), .ltLen 1 (B "w"), .ne 0 1, .ne 1 0]
#eval expectEq "the element beside the one an update took"
  (both (boxes 1) (0, 3) updated "set w[0_u64] = g(w: move w[0_u64], a: &w[1_u64]);") yes
-- own1-neg-update-forms-a-later-reference-in-its-taken-field: chapter 7
-- refuses the borrow itself, besides the overlap of the arguments.
#eval expectEq "the element an update took"
  (OperandsFollow.refusals (boxes 0))
  ["OWN-17 at node 3: a later argument refers into the taken update target", "arguments overlap"]

def outer : Lowered :=
  updating "o" "Outer" (strct [strct [u 1], u 2]) (at_ "o" [.field 0]) (at_ "o" [.field 1]) "Inner" "u64" []
#eval expectEq "the field beside the one an update took"
  (both outer (0, 3) updated "set o.a = g(w: move o.a, a: &o.b);") yes

def copying (p q : RPlace T) : Lowered :=
  program [.update (B "i") 1 [.ref p, .ref q] []] [] (some
    { params := [("w", "u64", .own), ("a", "u64", .ref), ("b", "u64", .ref)], results := ["u64"], host := some ⟨"g", true⟩ })
def copyText : String := "set i = g(w: i, a: &c[0_u64], b: &d[1_u64]);"
#eval expectEq "a copying update with two borrows, in both readings"
  ([updated, instance_].map fun read => both (copying (slot "c" 0) (slot "d" 1)) (0, 2) read copyText)
  [([], some [true, true]), ([], some [true, true])]
#eval expectEq "a copying update with its two borrows exchanged"
  ([updated, instance_].map fun read => compared (copying (slot "d" 1) (slot "c" 0)) (0, 2) read copyText)
  [some [false, false], some [false, false]]

/-! ## Beside a part move -/

/-- The names of the bindings that hold what the first row of `stmt` evaluates. -/
def heldNames (stmt : String) : List String :=
  (do
    let f ← (← source? stmt).fn? "f"
    let m ← partMove? scope (← stmtAt f.body [0]).stmt
    return (m.names [0]).map fun (x : String × String) => x.2).getD []

/-- The offset `p.b` is held with the part, and the second row reads it from
there. -/
def offsetText : String := "let got = f(b: move p.a, a: &c[p.b]);"
#eval expectEq "what the first row holds of a borrow's offset" (heldNames offsetText).length 2
def offset (k : Nat) : Lowered :=
  let held := fun n => (heldNames offsetText).getD n "nothing held"
  let L := program [.init (held 0) (.leaf (lit (u 7))), .init (held 1) (.leaf (lit (u k))),
      .call 1 [.own (mv (B (held 0))), .ref (slot "c" 8)] [] ["got"] false]
    [(held 0, "u64", .own), (held 1, "u64", .own)] (some
      { params := [("b", "u64", .own), ("a", "u64", .ref)], results := ["u64"], host := some ⟨"g", true⟩ })
  { L with prog := L.prog.map fun b => if b.nodes.isEmpty then b else { b with syms := (8, held 1) :: b.syms } }
#eval expectEq "a borrow at a held offset" (compared (offset 1) (0, 4) afterMove offsetText) (some [true])

/-- The second row of the second expression of a result list. -/
def listedAfter : Reading := fun src _ s => do
  let (es, n, second) ← listStage? prm src "f" s 23
  guard (n == 1 && second)
  let e ← es[n]?
  let m ← partMove? scope (.node "return_stmt" [e])
  let (_, args) ← callOf prm src (← DescribeProof.listedExpr scope es n second)
  return (m.names [0], args.map (·.2))
def listText : String := "return f(a: &c[0_u64], b: 0_u64), f(b: move p.a, a: &d[1_u64]);"
#eval expectEq "a listed call after its part move"
  ([1, 0].map fun k => compared (program [.init (OperandsFollow.heldName partText) (.leaf (lit (u 7))),
      .call 1 [.own (mv (B (OperandsFollow.heldName partText))), .ref (slot "d" k)] [] ["got"] false]
    [(OperandsFollow.heldName partText, "u64", .own)] (some
      { params := [("b", "u64", .own), ("a", "u64", .ref)], results := ["u64"], host := some ⟨"g", true⟩ }))
    (0, 3) listedAfter listText)
  [some [true], some [false]]

/-- Two keys held in one row, with the part between them. -/
def keysText : String := "let got = g(a: &table[&c], b: move p.a, e: &table[&d]);"
def keys (first second : String) : Lowered :=
  let held := fun n => (heldNames keysText).getD n "nothing held"
  let L := program [.init "p" (.leaf (lit (strct [strct [u 1], u 2]))), .read (B "i")]
    [("p", "Outer", .own), (held 0, "Slots<u64>", .ref), (held 1, "Inner", .own), (held 2, "Slots<u64>", .ref)]
  let evs : List (Ev T) := [.formRef (held 0) (B first), .init (held 1) (.leaf (mv (at_ "p" [.field 0]))),
    .formRef (held 2) (B second)]
  { L with prog := L.prog.map fun b =>
      { b with nodes := b.nodes.zipIdx.map fun (n, j) => if j == 3 then { n with evs } else n } }
#eval expectEq "what the first row holds of two keys" (heldNames keysText).length 3
#eval expectEq "two held keys" (checkHeld (keys "c" "d") (0, 3) keysText) (some [true, true])
#eval expectEq "two held keys exchanged" (checkHeld (keys "d" "c") (0, 3) keysText) (some [false, false])

/-! ## A self-tail call after a start

A function that starts a call as a whole statement joins its contexts before a
self-tail transfer [FN-10, WAIT-3]. The first row of the return only joins, and
the row at phase 16 evaluates the arguments. -/

def startText : String :=
  "fn g(b: u64) -> result: u64 pure waits {\n  return b;\n}\n" ++
  "fn f(a: &u64, b: u64) -> result: u64 reads(a) waits {\n  spawn g(b: b);\n" ++
  "  return musttail f(a: &a^, b: 0_u64);\n}\n"

def startSource : Option Source :=
  match judgeRecord .source (bytesOf startText) with
  | .derived tree _ => some (readSource tree)
  | _ => none

/-- What the return's row does first at a phase. -/
def firstAt (phase : Nat) : Option String := do
  let src ← startSource
  match sourceRowOf prm src posInfo { fn := "f", pos := [1], phase } ([], 0) with
  | .finish (.join next) => some s!"joins, then phase {next.phase}"
  | .read p _ => if p == Place.binding ([], 0) "a" then some "reads a" else some "reads"
  | .outside why => some why
  | _ => none

/-! A constant is in no scope that the table's walk reads, so the row of a call
that borrows one stops there and gives no reference to compare. -/

def constantText : String :=
  "const limit: u64 = 2_u64;\nfn g(a: &u64, b: u64) -> result: u64 reads(a) {\n  return a^;\n}\n" ++
  "fn f(b: u64) -> result: u64 pure {\n  return g(a: &limit, b: b);\n}\n"

#eval expectEq "a borrow of a constant"
  (match judgeRecord .source (bytesOf constantText) with
    | .derived tree _ =>
      match sourceRowOf prm (readSource tree) posInfo { fn := "f", pos := [0], phase := 0 } ([], 0) with
      | .outside why => some why
      | _ => none
    | _ => none)
  (some "the name limit is not in scope")

-- Forming the reference needs no load of limit. The first read is b.
#eval expectEq "borrow a declared constant before reading the next argument"
  (match judgeRecord .source (bytesOf constantText) with
    | .derived tree _ =>
      let q := { prm with constant := fun _ x => if x == "limit" then some (u 2) else none }
      match sourceRowOf q (readSource tree) posInfo { fn := "f", pos := [0], phase := 0 } ([], 0) with
      | .read p _ => if p == Place.binding ([], 0) "b" then "reads b" else "other read"
      | .outside why => why
      | _ => "other row"
    | _ => "source did not parse")
  "reads b"

#eval expectEq "the return's first row" (firstAt 0) (some "joins, then phase 16")
#eval expectEq "the return's row after the join" (firstAt 16) (some "reads a")

/-- The same return where it also moves a part: the rows after the part move
are the join and then the arguments, over the bindings that hold what the first
row evaluated [WIN-3, FN-10]. -/
def startMoveText : String :=
  "struct Pair {\n  a: Box<u64>;\n  b: u64;\n}\n" ++
  "fn g(b: u64) -> result: u64 pure waits {\n  return b;\n}\n" ++
  "fn f(a: &u64, b: Box<u64>) -> result: u64 reads(a) waits {\n  spawn g(b: 0_u64);\n" ++
  "  let p = Pair(a: move b, b: 0_u64);\n  return musttail f(a: &a^, b: move p.a);\n}\n"

/-- What the row of the return does first at a phase, whether `statementRead`,
by which `BorrowsFollowTheirNode` names the arguments, adds a held name to the
scope there, and which of the arguments it gives are direct borrows. -/
def movedAt (phase : Nat) : Option (String × Bool × List Bool) := do
  let .derived tree _ := judgeRecord .source (bytesOf startMoveText) | none
  let src := readSource tree
  let f ← src.fn? "f"
  let pt : SourcePt := { fn := "f", pos := [2], phase }
  let (stmt, names, _) ← statementRead prm src f pt
  let args ← tailArgs prm src f (← (rowExprs stmt).head?)
  let first := match sourceRowOf prm src posInfo pt ([], 0) with
    | .finish (.join next) => s!"joins, then phase {next.phase}"
    | .read p _ => if p == Place.binding ([], 0) "a" then "reads a" else "reads another"
    | .outside why => why
    | _ => "another row"
  return (first, names.length == (scopeAt f [2]).length + 1, args.map fun x => (borrowedOutright (atomExpr x)).isSome)

#eval expectEq "the row after a part move joins"
  (movedAt afterPartMove) (some ("joins, then phase 16", true, [true, false]))
#eval expectEq "the row after that join evaluates the borrow"
  (movedAt 16) (some ("reads a", true, [true, false]))

/-- `ArgumentPhase` has the row at phase 16, as it has the row of a self-tail
call in a function that starts nothing. Without it `ArgumentBorrowsPresent` and
`BorrowsFollowTheirNode` say nothing of the borrow `&a^` above. -/
example {R : Reader} {src : SourceProgram} {fn : SourceFn} {pt : SourcePt} {pi : PosInfo} {tree e : Tree}
    {entry : Store} {args : List Tree} (at_ : posInfo fn pt.pos = some pi)
    (single : listStage? (R.params src) (R.source src) pt.fn pi.stmt pt.phase = none)
    (site : DescribeProof.RowCall tree e) (kind : tree.prod = "return_stmt")
    (called : tailArgs (R.params src) (R.source src) fn e = some args) (joined : pt.phase = 16) :
    ArgumentPhase R src fn pt tree entry args entry [] := by
  refine ⟨pi, at_, ?_⟩
  rw [single]
  refine ⟨?_, .tail site kind called⟩
  simp [joined, afterPartMove]

end OperandsFollowTesting
