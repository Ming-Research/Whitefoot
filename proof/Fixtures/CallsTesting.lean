import Whitefoot.CallStatements
import Fixtures.Calls

/-!
# Tests of part L6 against chapter 9 of the specification

Each `#guard` states what a sentence of `spec/kernel-spec.md` gives,
named beside it, and the build fails where the model gives another answer.
They test what `Fixtures/Calls.lean` leaves out: corners of EFF-1's canonical
order and coverage, the call's pairs that one argument's window parts supply,
the contract-read footprint's absence from the row, the answer of a
function's row and requirements to whether two reference parameters are apart
(`rowApart`) where both covers are contract reads, one is a postcondition's
or a kept position names another value, FN-11 over a body whose block entries and exits are vertices
of their own (each body giving its count of vertices), ERR-2 over a signed
type, EFF-3's four conditions, the host's production of an outcome, and the
referents of an overlapped run's member. They
reuse the fixture types, boundaries and scripts of `Fixtures/Calls.lean`.
-/

namespace CallTesting

open Kernel Probe Probe.Calls

/-! ## FN-11: a body whose blocks have entries and exits of their own

FN-11 gives the graph's vertices as the statements and each block's entry and
normal exit: "a statement's normal successor is the entry of its next sibling
statement in its block when one exists, and otherwise that block's normal
exit; a block's entry reaches its first statement". `{ { { f(); } } }` has
three statements, the two block statements `B1` (0) and `B2` (1) and the call
(2), and, numbered apart from them, the entries of the inner blocks `E1` (3)
and `E2` (4), their normal exits `X2` (5) and `X1` (6), the body's normal exit
(7), its entry (8) and its return sink (9). The call keeps its normal result
edge [FN-11], so the path `8 → 0 → 3 → 1 → 4 → 2 → 5 → 6 → 7` reaches the
body's normal exit. -/

/-- The body `{ { { f(); } } }`, its block entries and exits numbered apart
from its three statements. -/
def nestedBlocks : BodyView FTy :=
  { nodes := [.other, .other, .call { callee := "f", args := [] } 0],
    statements := [0, 1, 2], entry := 8, normalExit := 7, returnSink := 9, vertices := 10,
    succ := fun i =>
      match i with
      | 8 => [0] | 0 => [3] | 3 => [1] | 1 => [4] | 4 => [2] | 2 => [5] | 5 => [6] | 6 => [7]
      | _ => [],
    contributes := fun _ => [] }

-- FN-11: the normal exit is reachable, so the function is rejected for that
-- condition; every statement is reachable.
#guard fn11Check nestedBlocks == some .normalExitReachable

-- FN-11, the same nesting with a written return after the call: the call's
-- normal successor is the return, whose edge goes to the return sink, and
-- the normal exit is unreachable.
def nestedReturn : BodyView FTy :=
  { nodes := [.other, .other, .call { callee := "f", args := [] } 0, .ret []],
    statements := [0, 1, 2, 3], entry := 9, normalExit := 7, returnSink := 10, vertices := 11,
    succ := fun i =>
      match i with
      | 9 => [0] | 0 => [4] | 4 => [1] | 1 => [5] | 5 => [2] | 2 => [3] | 3 => [10]
      | _ => [],
    contributes := fun _ => [] }

#guard fn11Check nestedReturn == none

-- FN-11 and the construct table's `loop_stmt` row [GRAM-13]: a loop has "an
-- edge to its normal successor exactly when some break resolves to it", so a
-- body that is a loop with no break never reaches its normal exit; the loop
-- header (0) reaches its body's call (1), which goes back to the header.
def endlessLoop : BodyView FTy :=
  { nodes := [.other, .call { callee := "f", args := [] } 0], statements := [0, 1],
    entry := 2, normalExit := 3, returnSink := 4, vertices := 5,
    succ := fun i => match i with | 2 => [0] | 0 => [1] | 1 => [0] | _ => [],
    contributes := fun _ => [] }

#guard fn11Check endlessLoop == none

-- FN-11: a statement after a return in the same block is unreachable, and the
-- first unreachable statement in the traversal order is the one rejected.
def afterReturn : BodyView FTy :=
  { nodes := [.ret [], .other, .other], statements := [0, 1, 2],
    entry := 3, normalExit := 4, returnSink := 5, vertices := 6,
    succ := fun i => match i with | 3 => [0] | 0 => [5] | 1 => [2] | 2 => [4] | _ => [],
    contributes := fun _ => [] }

#guard fn11Check afterReturn == some (.unreachable 1)

-- The vertex bound: a view is numbered (`BodyView.numbered`) when its entry
-- and every target of `succ` of a vertex below its count are below the
-- count; a target past the count is refused, the entry being below it.
def pastCount : BodyView FTy :=
  { nodes := [.other], statements := [0], entry := 0, normalExit := 0, returnSink := 0, vertices := 1,
    succ := fun i => if i == 0 then [2] else [],
    contributes := fun _ => [] }

#guard !pastCount.numbered
-- Every view of these tests and of `Calls.lean` is numbered.
#guard [nestedBlocks, nestedReturn, endlessLoop, afterReturn, oneNode [],
  callBody { callee := "f", args := [] }].all BodyView.numbered

/-! ## EFF-1: the canonical order and coverage -/

-- EFF-1, the entries of a category in the order of their reference
-- parameters: a read of `q` between two reads of `p` puts the second read of
-- `p` out of order.
#guard eff1Check [refP "p", refP "q"]
    [ent .reads "p" [.field "x"], ent .reads "q" [], ent .reads "p" [.field "y"]] ==
  some ⟨2, .notCanonical⟩
-- The parameters' order is the signature's, not the names'.
#guard eff1Check [refP "q", refP "p"] [ent .writes "q" [], ent .writes "p" []] == none
#guard eff1Check [refP "q", refP "p"] [ent .writes "p" [], ent .writes "q" []] == some ⟨1, .notCanonical⟩
-- The entries of one parameter stand in the byte order of their paths.
#guard eff1Check [refP "p"] [ent .reads "p" [.field "y"], ent .reads "p" [.field "x"]] == some ⟨1, .notCanonical⟩
#guard eff1Check [refP "p"] [ent .reads "p" [.field "x"], ent .reads "p" [.field "y"]] == none
-- `.` comes before `[`, a name before one it begins, and an uppercase letter
-- before a lowercase one: `p.len`, `p.length`, `p[i]`, and `p.Some.value`
-- before `p.len`.
#guard eff1Check [refP "p", valP "i"]
    [ent .writes "p" [.payload "Some" "value"], ent .writes "p" [.field "len"], ent .writes "p" [.field "length"],
     ent .writes "p" [.index "i"]] == none
#guard eff1Check [refP "p", valP "i"] [ent .writes "p" [.index "i"], ent .writes "p" [.field "len"]] == some ⟨1, .notCanonical⟩
#guard eff1Check [refP "p"] [ent .writes "p" [.field "length"], ent .writes "p" [.field "len"]] == some ⟨1, .notCanonical⟩
#guard eff1Check [refP "p"] [ent .writes "p" [.field "len"], ent .writes "p" [.payload "Some" "value"]] ==
  some ⟨1, .notCanonical⟩
-- The order is judged before a repeated path and before a covered entry.
#guard eff1Check [refP "p"]
    [ent .reads "p" [.field "y"], ent .reads "p" [.field "x"], ent .reads "p" [.field "y"]] == some ⟨1, .notCanonical⟩
#guard eff1Check [refP "p"] [ent .writes "p" [.field "x"], ent .writes "p" []] == some ⟨1, .notCanonical⟩
-- EFF-1's covering sentence: a read entry below a payload step is covered by
-- a write of the whole parameter, followed by its suffixes.
#guard eff1Check [refP "p"] [ent .reads "p" [.payload "Some" "value"], ent .writes "p" []] ==
  some ⟨0, .covered 1⟩
-- A write of an element is covered by the write of the whole parameter.
#guard eff1Check [refP "v", valP "i"] [ent .writes "v" [], ent .writes "v" [.index "i"]] == some ⟨1, .covered 0⟩
-- A read of one element beside a write of another is no cover: neither path
-- is the other followed by suffixes.
#guard eff1Check [refP "v", valP "i", valP "j"] [ent .reads "v" [.index "i"], ent .writes "v" [.index "j"]] == none
-- The rejection names the first covering entry in written order: `reads(p.x.y)`
-- is covered by `writes(p)` (1) and by `writes(p.x)` (2).
#guard eff1Check [refP "p"]
    [ent .reads "p" [.field "x", .field "y"], ent .writes "p" [], ent .writes "p" [.field "x"]] ==
  some ⟨0, .covered 1⟩

/-! ## EFF-2: the contract-read footprint is no part of the row -/

/-- `helper(b)` has an empty row and requires a fact of `b^.value`. -/
def requiresOnly : Boundary FTy Clause :=
  bnd [refP "b"] [] (reqs := [⟨[⟨"b", [.plain (.field "value")]⟩]⟩])

-- EFF-2, "The separation of a callee's contract reads at a call is [EFF-5]'s",
-- and EFF-5, "the declared row and its exactness [EFF-2] ... use the call's
-- accesses": a caller passing its reference parameter to `helper` exhibits
-- nothing through it, so its empty row is exact.
#guard eff2Check (calleesOf [("helper", requiresOnly)]) (bnd [refP "p"] [])
    (callBody { callee := "helper", args := [par "p"] }) == none
-- The callee's row with the argument substituted is exhibited: a callee that
-- writes `b.value` makes its caller exhibit a write of `p.value`.
#guard eff2Check (calleesOf [("helper", bnd [refP "b"] [ent .writes "b" [.field "value"]])])
    (bnd [refP "p"] []) (callBody { callee := "helper", args := [par "p"] }) ==
  some (.undeclared ⟨true, ⟨.refParam "p", [.field "value"]⟩⟩)

/-! ## EFF-5: the pairs one argument's window parts supply

EFF-5: two declared paths of one parameter overlap at every position when the
first pair of steps at which they differ is "an index, range or page position
and a window's last or filled part, ..., a window's next and free parts, or
its last and filled parts", and such a pair is not compared; every other pair
of one argument is compared, and with no fact at the call it is refused. -/

def onWindow (row : EffRow) : Boundary FTy Clause := bnd [refP "w", valP "i"] row

def windowCall : CallSite := { callee := "g", args := [.ref [loc "o"], .byValue false none [] "a"] }

-- A window's next and free parts: not compared.
#guard (eff5Check (overlapAt []) (onWindow [ent .writes "w" [.part .next], ent .writes "w" [.part .free]])
  windowCall).isNone
-- Its last and filled parts: not compared.
#guard (eff5Check (overlapAt []) (onWindow [ent .reads "w" [.part .filled], ent .writes "w" [.part .last]])
  windowCall).isNone
-- Its next part and an element: compared, and with no fact refused; WIN-2's
-- proof of the position apart from the next part is what would admit it.
#guard (eff5Check (overlapAt []) (onWindow [ent .reads "w" [.index "i"], ent .writes "w" [.part .next]])
  windowCall).isSome

/-! ## EFF-1 and OP-15: a page count is compared as the length

EFF-1: "A measure path names the descriptor word that supports it", which for
the page count is the length's. So `reads(a.pages.len)` beside `writes(b.len)`
is refused where one window is passed twice. -/

/-- `g(a, b)` reads the page count of `a` and writes the measure `m` of `b`. -/
def countBeside (m : String) : Boundary FTy Clause :=
  bnd [refP "a", refP "b"] [pageCountOf .reads "a", ent .writes "b" [.measure m]]

/-- It called with the caller's `o` as both arguments. -/
def oneTwice : CallSite := { callee := "g", args := [.ref [loc "o"], .ref [loc "o"]] }

#guard (eff5Check (overlapAt []) (countBeside "len") oneTwice).isSome
-- Beside another word of the descriptor it is not, so the refusal is the
-- length's.
#guard (eff5Check (overlapAt []) (countBeside "cap") oneTwice).isNone
-- EFF-2: a body that reads the count exhibits a read of the length [OP-15],
-- which the entry states.
#guard eff2Check [] (bnd [refP "p"] [pageCountOf .reads "p"])
  (oneNode [⟨false, ⟨.refParam "p", [.measure "len"]⟩⟩]) == none

/-! ## EFF-5 clause 1 and STATE-6: two reference parameters of the caller

STATE-6: "the referent of each reference parameter is a root of its own whose
version is known only along the paths that the function's effect row [EFF-1]
and its relations [REL-3] name at or below it", and "The interference
judgment of a call's arguments [EFF-5] holds apart each pair of those paths
of which one is written". EFF-5: a footprint read is "compared only with
effects other arguments supply", so two contract reads are never compared,
and "A position is kept ... standing for its value at the call". -/

/-- `helper(p, q)` writes `p` and reads `q`. -/
def writesFirst : Boundary FTy Clause := bnd [refP "p", refP "q"] [ent .reads "q" [], ent .writes "p" []]

def helperProg : Prog FTy Clause := calleesOf [("helper", writesFirst)]

/-- A path of a reference parameter of the caller. -/
def refArg (n : String) (steps : List RStep := []) : CallArg := .ref [⟨.refParam n, steps⟩]

/-- `caller(a, b)` with an empty row, requiring facts of `a^.x` and `b^.x`. -/
def readsBothX : Boundary FTy Clause :=
  bnd [refP "a", refP "b"] [] (reqs := [⟨[⟨"a", [.plain (.field "x")]⟩, ⟨"b", [.plain (.field "x")]⟩]⟩])

-- Two contract reads of the caller: no caller of `caller` compared `a.x` with
-- `b.x`, which may be one place, so `helper(p: a.x, q: b.x)`, which writes
-- the first beside a read of the second, is refused.
#guard (callCheck helperProg readsBothX (overlapAt []) 0
  { callee := "helper", args := [refArg "a" [.field "x"], refArg "b" [.field "x"]] }).isSome

/-- `caller(v, w, i)` writes `w` and requires a fact of `v^.items[i]`, the
position kept since it lies in a requirement. -/
def keptItemRead (k : PosFacts) : Boundary FTy Clause :=
  bnd [refP "v", refP "w", valP "i"] [ent .writes "w" []]
    (reqs := [⟨[⟨"v", [.plain (.field "items"), .position (.index "i") k]⟩]⟩])

def keptPos : PosFacts := ⟨[.name "i"], false, true, false⟩
def boundPos : PosFacts := ⟨[.name "k"], true, false, false⟩

-- Every caller compared `w` (written) with `v.items[i]` at the value `i`
-- had at the call, so `helper(p: w, q: v.items[i])` is admitted.
#guard (callCheck helperProg (keptItemRead keptPos) (overlapAt []) 0
  { callee := "helper", args := [refArg "w", refArg "v" [.field "items", .index "i"]] }).isNone
-- No caller compared `w` with `v.items[j]`, a position not proved equal to
-- `i`: refused.
#guard (callCheck helperProg (keptItemRead keptPos) (overlapAt []) 0
  { callee := "helper", args := [refArg "w", refArg "v" [.field "items", .index "j"]] }).isSome
-- A position bound by its clause widens to the whole field [EFF-5], which
-- every caller compared with `w`, so any element of it is apart from `w`.
#guard (callCheck helperProg (keptItemRead boundPos) (overlapAt []) 0
  { callee := "helper", args := [refArg "w", refArg "v" [.field "items", .index "j"]] }).isNone

/-- `caller(a, b)` writes `b`, and a clause of its contract reads `a^.x`. -/
def clauseOnAX (asRequirement : Bool) : Boundary FTy Clause :=
  let clause : Clause := ⟨[⟨"a", [.plain (.field "x")]⟩]⟩
  if asRequirement then bnd [refP "a", refP "b"] [ent .writes "b" []] (reqs := [clause])
  else { bnd [refP "a", refP "b"] [ent .writes "b" []] with ensures := [clause] }

-- EFF-5: a caller by name compares `b` (written) with every read of `a.x` the
-- contract makes, in a requirement or in a postcondition; a call through a
-- formal compares it too, since the formal's row or contract names every place
-- an actual's contract reads [FN-4]. So `helper(p: b, q: a.x)` is admitted for
-- either clause, and refused where no clause reads `a.x`.
#guard (callCheck helperProg (clauseOnAX true) (overlapAt []) 0
  { callee := "helper", args := [refArg "b", refArg "a" [.field "x"]] }).isNone
#guard (callCheck helperProg (clauseOnAX false) (overlapAt []) 0
  { callee := "helper", args := [refArg "b", refArg "a" [.field "x"]] }).isNone
#guard (callCheck helperProg (bnd [refP "a", refP "b"] [ent .writes "b" []]) (overlapAt []) 0
  { callee := "helper", args := [refArg "b", refArg "a" [.field "x"]] }).isSome

/-- `bounded(x)` has the row `pure` and requires a fact of `x^`. -/
def bounded : Boundary FTy Clause := bnd [refP "x"] [] (reqs := [⟨[⟨"x", []⟩]⟩])

/-- `asks(r, y)` writes `y`, and requires the fact of `r^` where `named`. -/
def asks (named : Bool) : Boundary FTy Clause :=
  bnd [refP "r", refP "y"] [ent .writes "y" []] (reqs := if named then [⟨[⟨"r", []⟩]⟩] else [])

/-- The judgment of the call `bounded(x: r)` in a function of boundary `self`. -/
def asksAt (self : Boundary FTy Clause) (arg : CallArg := refArg "r") : Option (L6Fail FTy) :=
  callCheck (calleesOf [("bounded", bounded)]) self (overlapAt []) 0 { callee := "bounded", args := [arg] }

-- EFF-5: a contract read below a reference parameter is named by the enclosing
-- function whatever else the call writes.
-- eff5-neg-contract-read-after-the-payload-is-cleared: `y` is written in
-- another statement, and the call is refused with the one path as its payload.
#guard match asksAt (asks false) with
  | some (.eff5 0 ⟨a, none⟩) => a == ⟨false, { root := .refParam "r", steps := [] }⟩
  | _ => false
#guard (asksAt (asks true)).isNone
-- eff5-neg-contract-read-by-a-helper-of-one-reference: `h(r)` writes nothing.
#guard (asksAt (bnd [refP "r"] [])).isSome
#guard (asksAt (bnd [refP "r"] [ent .reads "r" []])).isNone
-- A row entry names what lies below it, and not what lies above it.
#guard (asksAt (bnd [refP "r"] [ent .writes "r" []]) (refArg "r" [.field "x"])).isNone
#guard (asksAt (bnd [refP "r"] [ent .writes "r" [.field "x"]])).isSome
-- A place of the caller's own storage is no reference parameter's.
#guard (asksAt (bnd [] []) (.ref [loc "n"])).isNone

-- eff5-neg-capacity-unnamed-beside-its-length-at-a-clear and
-- eff5-pos-capacity-named-beside-a-clear: the length names no capacity. Only the
-- write of the length is kept of the row, which the capacity stands beside.
def clears (capacity : Bool) : Boundary FTy Clause :=
  { bnd [refP "w"] [ent .writes "w" [.measure "len"]] with
    ensures := if capacity then [⟨[⟨"w", [.plain (.measure "cap")]⟩]⟩] else [] }
def clearsAt (capacity : Bool) : Option (L6Fail FTy) :=
  callCheck (calleesOf [("clear", clears true)]) (clears capacity) (overlapAt []) 0
    { callee := "clear", args := [refArg "w"] }
#guard (clearsAt false).isSome
#guard (clearsAt true).isNone

/-- `caller(x, y)` writes `x.a` and reads `y`. -/
def writesField : Boundary FTy Clause :=
  bnd [refP "x", refP "y"] [ent .reads "y" [], ent .writes "x" [.field "a"]]

-- `x.b` lies under no path the row names, so its version is a value of its
-- own [STATE-6] and no caller compared it with `y`: `helper(p: x.b, q: y)` is
-- refused, while `helper(p: x.a, q: y)` is admitted.
#guard (callCheck helperProg writesField (overlapAt []) 0
  { callee := "helper", args := [refArg "x" [.field "b"], refArg "y"] }).isSome
#guard (callCheck helperProg writesField (overlapAt []) 0
  { callee := "helper", args := [refArg "x" [.field "a"], refArg "y"] }).isNone

-- CONST-2 lets a named constant be passed to a parameter its callee only
-- reads, so a parameter the caller only reads may be that constant: a write
-- through it beside a read of the constant is refused.
#guard (callCheck helperProg (bnd [refP "r"] [ent .reads "r" []]) (overlapAt []) 0
  { callee := "helper", args := [refArg "r", .ref [⟨.constant "K", []⟩]] }).isSome

/-! ## ERR-2 over a signed type -/

/-- A signed 8-bit type. -/
inductive SignedTy where
  | i8
  deriving DecidableEq

instance : TypeSys SignedTy where
  rangeReferent _ := false
  intRange _ := some (-128, 127)
  variants _ := none
  resultParts _ := none
  step _ _ := none
  invariantReads _ _ _ := []

/-- One arm for each value of `i8`. -/
def allI8 : List (List Label) := (List.range 256).map fun (k : Nat) => [Label.int ((k : Int) - 128)]

-- ERR-2, "The values of an integer type are its decoded values, max(T) -
-- min(T) + 1 of them": a match naming each of the 256 values of `i8` is
-- exhaustive, one missing `-128` leaves it unselected, and an else arm after
-- all of them selects nothing.
#guard err2Check SignedTy.i8 allI8 false == none
#guard err2Check SignedTy.i8 (allI8.drop 1) false == some ⟨.unselectedInt (-128)⟩
#guard err2Check SignedTy.i8 (allI8.filter (· != [Label.int 0])) false == some ⟨.unselectedInt 0⟩
#guard err2Check SignedTy.i8 allI8 true == some ⟨.uselessElse⟩
#guard err2Check SignedTy.i8 (allI8.drop 1) true == none
-- An enum's else arm after every variant selects nothing; after all but one it
-- selects that one.
#guard err2Check FTy.color [[.variant "Red"], [.variant "Green"], [.variant "Blue"]] true ==
  some ⟨.uselessElse⟩
#guard err2Check FTy.color [[.variant "Red"], [.variant "Green"]] true == none

/-! ## EFF-3: each of the licence's four conditions -/

-- EFF-3: "when its row is empty, its boundary reaches no one-word cell
-- [SHARE-3], it is not a waiting call [WAIT-1], and it creates no new storage
-- identity"; each condition alone withholds the licence.
#guard licensed (bnd [refP "p"] []) false false
#guard !licensed (bnd [refP "p"] [ent .reads "p" []]) false false
#guard !licensed (bnd [refP "p"] []) true false
#guard !licensed (bnd [refP "p"] [] (waits := true)) false false
#guard !licensed (bnd [refP "p"] []) false true

/-! ## FN-10: a reference argument rooted at no reference parameter -/

-- FN-10 condition 2: "every path in every reference argument's path set is
-- rooted at a reference parameter of the current function": a named
-- constant is none, and one path of a set rooted at the activation's own
-- storage fails the condition though the other is a parameter's.
#guard fn10Check walker (selfCall ⟨.constant "K", []⟩) goodTail == some (.argumentRooted 0)
#guard fn10Check walker
    { callee := "walk", args := [.ref [⟨.refParam "r", []⟩, loc "buf"], .byValue false none [] "m"] }
    goodTail == some (.argumentRooted 0)

/-! ## CONST-2 through a self-tail transfer -/

/-- `g` passes a named constant to its own written parameter by a self-tail
transfer. -/
def tailConstProg (row : EffRow) : Prog FTy Clause :=
  [ { name := "g", boundary := bnd [refP "a"] row,
      body := some { nodes := [.tail { callee := "g", args := [.ref [⟨.constant "K", []⟩]] } goodTail],
                     statements := [0], entry := 2, normalExit := 3, returnSink := 1, vertices := 4,
                     succ := fun i => if i == 2 then [0] else if i == 0 then [1] else [],
                     contributes := fun _ => [] } } ]

-- CONST-2 ("no declared row may write a path rooted at one"), which
-- `ConstArgsUnwritten` states over every call node, a self-tail transfer
-- among them.
#guard !constArgsUnwritten (tailConstProg [ent .writes "a" []])
#guard constArgsUnwritten (tailConstProg [ent .reads "a" []])
#guard (tailConstProg []).all fun f => f.body.all BodyView.numbered

/-! ## HOST-2: one outcome for each outstanding call -/

/-- The machine once the host has produced the outcome of the root context's
waiting `read`. -/
def afterProduce : Option (Machine Pt) :=
  afterCall.bind fun m => stepAt waitsThenSteps readGives9 m (.host [])

-- HOST-2, produce: "an outcome once produced does not change": the host
-- produces the outstanding call's outcome once, and no second production
-- follows before the context resumes.
#guard afterProduce.isSome
#guard (afterProduce.bind fun m => stepAt waitsThenSteps readGives9 m (.host [])).isNone
-- A production concerns an outstanding call: before the context calls, the
-- host produces nothing for it.
#guard (stepAt waitsThenSteps readGives9 (Machine.start waitsThenSteps) (.host [])).isNone

/-! ## An overlapped run's member has its starter's referents

`main(a, b)` reads `b` and writes `a`, and its node 1 is an overlapped run
[WAIT-2] of one member, which runs at node 2 of `main` with the starter's
two references, executed in order on the starter's strand. The run's step
begins the member's activation at a node that calls nothing, so no call
compared its arguments. `ArgumentsStillSelectAt` asks there that each
parameter a cover names refers to what the starter's does (`SameReferents`). A
reading that passes the member `b`'s reference for `a` fails it. -/

/-- `main`: bindings `A` and `B`, references `a` to `A`'s field and `b` to
`B`'s, each also in its entry target (`entryName`), through which a path
rooted at the parameter selects, as the invocation would pass them; then the
run, passing the member its arguments as `pass` gives them from `a` and
`b`. -/
def runOf (pass : Held → Held → List (String × Held)) : Script := ⟨[[
  fun act => .write (v act "A") (.owned (Owned.agg false 0 (.full (u8 0) .nil)))
    (.write (v act "B") (.owned (Owned.agg false 0 (.full (u8 0) .nil)))
    (.write (v act "a") (.ref ⟨.binding act "A", [0]⟩)
    (.write (v act "b") (.ref ⟨.binding act "B", [0]⟩)
    (.write (v act (entryName "a")) (.ref ⟨.binding act "A", [0]⟩)
    (.write (v act (entryName "b")) (.ref ⟨.binding act "B", [0]⟩) (.finish (.goto (0, 1)))))))),
  fun act => .read (v act "a") fun ra => .read (v act "b") fun rb =>
    .finish (.overlap [((0, 2), pass ra rb)] [] (0, 3)),
  fun _ => .finish (.ret []),
  fun _ => .finish (.ret [statusOwned 0]) ]]⟩

/-- The member passed the starter's references, and passed them swapped,
each parameter's with its entry target. -/
def passSame (ra rb : Held) : List (String × Held) :=
  [("a", ra), ("b", rb), (entryName "a", ra), (entryName "b", rb)]
def passSwapped (ra rb : Held) : List (String × Held) :=
  [("a", rb), ("b", ra), (entryName "a", rb), (entryName "b", ra)]

/-- `main`'s boundary, `reads(b), writes(a)`. -/
def runBnd : Boundary FTy Clause := bnd [refP "a", refP "b"] [ent .reads "b" [], ent .writes "a" []]

/-- Points `(0, i)` at node `i` of `main`, each path resolved over the
fixture's cells. -/
def runReal : Realization FTy Pt :=
  { site := fun pt => if pt.1 == 0 then some ("main", pt.2) else none,
    entry := fun n => if n == "main" then some (0, 0) else none,
    states := fun _ _ => overlapAt [],
    val := fun _ _ _ => 0,
    variantOf := fun _ _ => none,
    okTag := 0,
    errTag := 1 }

/-- The machine at the run's node, and the machine after the run's step. -/
def atRun (c : Script) : Option (Machine Pt) := stepBy c {} (Machine.start c) []
def afterRun (c : Script) : Option (Machine Pt) := (atRun c).bind fun m => stepBy c {} m []

/-- The root context's running frame. -/
def topFrame (m : Machine Pt) : Option (Frame Pt) := (m.strand? []).bind fun st => st.frames.head?

/-- Whether the run's step begins an activation no frame had before, at the
member's entry, from the starter's frame at the run's node. -/
def beginsMember (c : Script) : Option Bool := do
  let m₀ ← atRun c
  let m₁ ← afterRun c
  let g ← topFrame m₀
  let fr ← topFrame m₁
  pure (g.point == (0, 1) && fr.point == (0, 2) && fr.act != g.act &&
    m₀.strands.all fun y => y.frames.all fun h => h.act != fr.act)

/-- Whether each parameter a cover of `main` names refers at the member's
first running frame to what it did at the starter's. -/
def memberSame (c : Script) : Option Bool := do
  let m₀ ← atRun c
  let m₁ ← afterRun c
  let g ← topFrame m₀
  let fr ← topFrame m₁
  let shown := fun (x : Sel) => (x.places, x.base?)
  pure ((comparedCovers runBnd).all fun cv =>
    (rootSel m₁.store fr.act cv.2.root).isSome &&
      (rootSel m₁.store fr.act cv.2.root).map shown == (rootSel m₀.store g.act cv.2.root).map shown)

#guard beginsMember (runOf passSame) == some true
#guard memberSame (runOf passSame) == some true
#guard memberSame (runOf passSwapped) == some false

/-! ## ERR-3, EXEC-2, EXEC-6: a failure crossing a scope exit

The caller starts a second strand before calling the forwarding function.
That function receives an error from a call, leaves an inner scope, then
forwards the error while releasing the last handle of a shared object.
The second strand writes a binding of the forwarding activation directly.
This is machine code testing the need for a separation premise, outside
the accesses a source start is allowed by WAIT-3. -/

namespace Forwarding

def errorValue (n : Int) : Held := .owned (.agg false 1 (.full (u8 n) .nil))

def script (target : String) (readOnly : Bool := false) : Script := ⟨[
  [ fun _ => .finish (.start (3, 0) [] none (0, 1)),
    fun a => .finish (.call (1, 0) [("old", .owned .unit)] [v a "answer"] (0, 2)),
    fun _ => .finish (.join (0, 3)),
    fun _ => .finish (.ret [statusOwned 0]) ],
  [ fun a => .finish (.create .shared Owned.handles .unit (v a "h") (1, 1)),
    fun a => .finish (.call (2, 0) [] [v a "operand"] (1, 2)),
    fun a => .finish (.scopeExit [] [(v a "old", Owned.handles)] (1, 3)),
    fun a => .consume (v a "operand") (propagateCont (forwardOutcome 0 1)
      (fun x => .write (v a "x") (.owned x) (.finish (.goto (1, 5))))
      (fun h => .write (v a "%ret") h
        (.finish (.scopeExit [] [(v a "h", Owned.handles)] (1, 4))))),
    fun a => .consume (v a "%ret") retOne,
    fun _ => .outside "success" ],
  [ fun _ => retOne (errorValue 7) ],
  [ fun _ =>
      let next : Row Pt := .finish (.goto (3, 1))
      if readOnly then .read (v ([], 1) target) (fun _ => next)
      else .write (v ([], 1) target) (errorValue 9) next,
    fun _ => .write (v ([], 1) target) (errorValue 9) (.finish (.goto (3, 2))),
    fun _ => .finish (.ret []) ]]⟩

def follow (target : String) (schedule : List StrandId) : Option (Machine Pt) :=
  let c := script target
  schedule.foldlM (fun m s => stepAt c {} m (.strand s)) (Machine.start c)

def rootSteps (n : Nat) : List StrandId := List.replicate n []

-- Start, call, create, call, return, inner exit. The forwarding point
-- is already current when the inner exit still owes its release.
def atPoint := rootSteps 6

def pointAndOperand (schedule : List StrandId) : Option (Pt × Bool × Option Held) := do
  let m ← follow "operand" schedule
  let st ← m.strand? []
  let f ← st.frames.head?
  pure (f.point, st.pending.isEmpty, m.store.get? (v f.act "operand"))

#guard pointAndOperand atPoint == some ((1, 3), false, some (errorValue 7))
#guard pointAndOperand (atPoint ++ [[]]) == some ((1, 3), true, some (errorValue 7))
#guard pointAndOperand (atPoint ++ [[0], []]) == some ((1, 3), true, some (errorValue 9))

def forwarded := atPoint ++ rootSteps 2

def lastHandleCleanup : Option Bool := do
  let m ← follow "%ret" (forwarded ++ [[]])
  let st ← m.strand? []
  let [.endOfLife o none] := st.pending | none
  let n ← stepAt (script "%ret") {} m (.strand [])
  let next ← n.strand? []
  let [.release p _] := next.pending | none
  pure (o == ([], 0) && p == ⟨ObjKind.shared.root o, []⟩)

-- Handle release, end of life, state release, return at the sink.
def delivered (target : String) (schedule : List StrandId) : Option Held := do
  let m ← follow target (schedule ++ rootSteps 4)
  m.store.get? (v ([], 0) "answer")

#guard delivered "%ret" forwarded == some (errorValue 7)

-- The operand comes from the store when the row executes. An end of
-- life queues a further release. A write after forwarding changes what
-- the sink returns even though no release names the result binding.
#guard delivered "operand" (atPoint ++ [[0], [], []]) == some (errorValue 9)
#guard lastHandleCleanup == some true
#guard delivered "%ret" (forwarded ++ [[0]]) == some (errorValue 9)

-- Without cleanup the dispatch can return to the caller in the same step.
def direct : Script := ⟨[
  [ fun a => .finish (.call (1, 0) [] [v a "answer"] (0, 1)),
    fun _ => .finish (.ret [statusOwned 0]) ],
  [ fun _ => propagateCont (forwardOutcome 0 1) (fun _ => .outside "success") retOne (errorValue 7) ]
]⟩

example : Passes (P := Pt) (fun k => k (errorValue 7)) {} {} (errorValue 7) :=
  ⟨{}, [], fun _ => rfl⟩

-- Check the consuming handoff for any store with the operand present.
-- The guard above fixes that value to error 9 in the changed execution.
example (store : Store) (h : Held) (p : Place)
    (read : store.get? p = some h) (allowed : (Access.mk .consume p false false []).defined store [] = true)
    (after : Store) (taken : store.put p none = some after) :
    Passes (P := Pt) (fun k => .consume p k) {} store h := by
  refine ⟨after, [.access { kind := .consume, place := p } none], fun k => ?_⟩
  simp [execRow, StrandReach.writeHolding, Place.redirectBy, allowed, read, taken]

#guard ((afterRun direct).bind fun m => m.store.get? (v ([], 0) "answer")) == some (errorValue 7)

abbrev c := script "%ret"
abbrev root : StepSource := .strand []
abbrev other : StepSource := .strand [0]
abbrev saved := v ([], 1) "%ret"

-- Decide the two interval conditions while running the script. The
-- equivalence lets the kernel check the split once for every schedule.
private theorem onCons {c : Script} {m n last : Machine Pt} {src : StepSource} {ss : List StepSource}
    {p : Machine Pt → StepSource → Machine Pt → Prop}
    (h : stepAt c {} m src = some n) (path : Confluence.Path (stepAt c {}) n ss last) :
    OnReturnPath c {} m (src :: ss) last p ↔ p m src n ∧ OnReturnPath c {} n ss last p := by
  constructor
  · intro all
    refine ⟨all [] src ss m n rfl (.nil _) h path, ?_⟩
    intro pre a post u u' eq hp hs ht
    exact all (src :: pre) a post u u' (by simp [eq]) (.cons _ _ _ _ _ h hp) hs ht
  · rintro ⟨head, tail⟩ pre a post u u' eq hp hs ht
    cases pre with
    | nil =>
      cases hp
      cases eq
      rw [h] at hs
      cases hs
      exact head
    | cons x xs =>
      obtain ⟨rfl, rfl⟩ := List.cons.inj eq
      obtain ⟨z, hz, rest⟩ := hp.uncons
      rw [h] at hz
      cases hz
      exact tail xs a post u u' rfl rest hs ht

private theorem eachNil {c : Script} (m : Machine Pt) (p : Machine Pt → StepSource → Machine Pt → Prop) :
    OnReturnPath c {} m [] m p := by
  intro pre a post _ _ eq
  cases pre <;> cases eq

private structure Checked (c : Script) (m : Machine Pt) (ss : List StepSource) where
  last : Machine Pt
  path : Confluence.Path (stepAt c {}) m ss last
  beforeRow : Decidable (OnReturnPath c {} m ss last (BeforeReturnRow []))
  untouched : Decidable (ResultUntouched c {} m ss last saved)

private def check (c : Script) (m : Machine Pt) : (ss : List StepSource) → Option (Checked c m ss)
  | [] => some ⟨m, .nil _, isTrue (eachNil m _), isTrue (eachNil m _)⟩
  | a :: ss => do
    match h : stepAt c {} m a with
    | none => none
    | some n =>
      let rest ← check c n ss
      letI := rest.beforeRow
      letI : Decidable (OnReturnPath c {} n ss rest.last (LeavesResultAlone saved)) := rest.untouched
      letI : Decidable (BeforeReturnRow [] m a n) := by unfold BeforeReturnRow; infer_instance
      letI : Decidable (LeavesResultAlone saved m a n) := by
        simp only [LeavesResultAlone, saved, v, Place.binding]
        infer_instance
      pure ⟨rest.last, .cons _ _ _ _ _ h rest.path,
        decidable_of_iff _ (onCons (p := BeforeReturnRow []) h rest.path).symm,
        decidable_of_iff _ (onCons (p := LeavesResultAlone saved) h rest.path).symm⟩

private def interval (ss : List StepSource) : Option (Bool × Bool) := do
  let start ← follow "%ret" forwarded
  let result ← check c start ss
  pure (@decide _ result.beforeRow, @decide _ result.untouched)

#guard interval [] == some (true, true)
#guard interval [root, root, root] == some (true, true)
-- Including the sink consumes the result and crosses the row boundary.
#guard interval [root, root, root, root] == some (false, false)
#guard interval [other, root, root, root] == some (true, false)

-- The second write puts back the same error but still accesses the place.
private def equalWrite : Option Bool := do
  let m ← follow "%ret" (forwarded ++ [[0]])
  let result ← check c m [other]
  pure (m.store.get? saved == some (errorValue 9) &&
    result.last.store.get? saved == m.store.get? saved && !(@decide _ result.untouched))

#guard equalWrite == some true

-- An unrelated read and a read of the saved failure both leave its value
-- unchanged, but only the unrelated read leaves the interval untouched.
private def outsideRead (target : String) : Option (Bool × Bool × Bool) := do
  let code := script target true
  let m ← (forwarded.map StepSource.strand).foldlM (stepAt code {}) (Machine.start code)
  let result ← check code m [other]
  pure (@decide _ result.beforeRow, @decide _ result.untouched,
    result.last.store.get? saved == some (errorValue 7))

#guard outsideRead "%ret" == some (true, false, true)
#guard outsideRead "h" == some (true, true, true)

end Forwarding

end CallTesting
