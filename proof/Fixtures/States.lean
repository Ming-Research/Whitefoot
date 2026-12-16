import Fixtures.Relations
import Whitefoot.IntervalTheory

/-!
# Probes of part L8's state

`#guard`s that fail the build when part L8's state, computed by its rules
from hand-built steps, does not cover an arrival the machine can make there,
or covers one a wrong implementation's state does not. Each probe decides
STATE-1 for one arrival under a witness valuation built from the arrival
(`checkCovers`): every root of the state holds in the arrival's store the
content the state gives its version, and every fact whose condition holds is
true. Each has a guard that a wrong state, the one a named wrong
implementation computes, is not covered at that arrival.

The probes are the fragments F2, F3 and F4 of
`research/investigations/spec-redesign/SKELETON.md`, the exchange of
`CHAPTER-11.md` (#309), #216's write under another outer subscript,
STATE-6's path that no relation names, SKELETON.md's S2, a write through a
joined reference, a join's input check and a state form whose margin is 0
(STATE-4), a call's writes through a reference parameter
(CALL-6), an exit's view of its result and a parameter the body set (REL-3),
a routed postcondition's state at an exit (REL-6, CALL-6), and the entry of
an atomic statement's block (STATE-2, STATE-3).
The setting is `Relations.lean`'s, with the fields chapter 11 reads
beside it: `+` with its exact result fact, `<` as a comparison row, `bump`,
whose effect row writes `p^.lo`, and the stand-in theory step of
`Whitefoot/IntervalTheory.lean`.
-/

namespace StateProbe

open Kernel RelProbe

/-- An integer type's range. -/
def tRange : T → Option (Int × Int)
  | .int b false => some (0, (2 : Int) ^ b - 1)
  | .int b true => some (-((2 : Int) ^ (b - 1)), (2 : Int) ^ (b - 1) - 1)
  | _ => none

/-- Whether a value is a value of a type. -/
def tTyped : Owned → T → Bool
  | .int b s z, .int b' s' => b == b' && s == s' && fits (.int b s) z
  | .agg _ t _, .bool => decide (t ≤ 1)
  | .agg _ _ _, .int _ _ => false
  | .agg _ _ _, _ => true
  | _, _ => false

/-- The value rows: `+` on `u64`, defined where the sum fits, and `<`. -/
def tApply : String → List Owned → Option Owned
  | "+", [.int 64 false a, .int 64 false b] => if fits u64 (a + b) then some (u (a + b)) else none
  | "<", [.int _ _ a, .int _ _ b] => some (Owned.bool (decide (a < b)))
  | _, _ => none

/-- `+`'s result fact: the result is the sum. -/
def tRowFacts : String → List Term → Term → List Rel
  | "+", [a, b], r => [.cmp .eq r (.add a b)]
  | _, _, _ => []

def tRowCmp : String → Option Cmp
  | "<" => some .lt
  | _ => none

/-- `bump`'s effect row writes `p^.lo`. -/
def tRowWrites : String → List (String × SPath)
  | "bump" => [("p", [.field "lo"])]
  | _ => []

/-- `Pair`'s `ordered`, over its binder `w`. -/
def tCarried (c : String) : String × Stated :=
  if c == "ordered" then ("w", .rel (.cmp .le (.field (n "w") "lo") (.field (n "w") "hi")))
  else ("w", .rel (.cmp .eq (lit 0) (lit 0)))

/-- The probes' setting. -/
def stSetting : StateSetting :=
  { toRelSetting := RelProbe.setting
    truth := T.bool
    typed := tTyped
    range := tRange
    rowCmp := tRowCmp
    rowTruth := fun _ => none
    rowFacts := tRowFacts
    apply := tApply
    measureFacts := fun _ _ _ _ => []
    constBounds := fun c => if c == "N" then some (8, 8) else none
    rowPaths := fun _ _ => []
    rowWrites := tRowWrites
    component := fun f => [f]
    carriedClause := tCarried
    theoryContra := IntervalTheory.contra RelProbe.setting
    theorySup := IntervalTheory.sup RelProbe.setting }

abbrev St := State stSetting

/-- The stand-in derivation. -/
def derives : St → Obligation → Bool := IntervalTheory.derives stSetting

def pl (x : String) : Place := ⟨rootOf x, []⟩

def o (z : Int) : Held := .owned (u z)

/-- A store holding each root's value. -/
def storeOf (xs : List (String × Held)) : Store :=
  { roots := xs.map fun (x, h) => (rootOf x, h) }

/-- An arrival: its store, the input each join took, and where each root of
the state is, a root at the binding of its own name unless `places` says
otherwise. -/
def arrive (xs : List (String × Held)) (took : List (String × Nat) := [])
    (places : List (String × String) := []) : ArrivalAt stSetting :=
  { store := storeOf xs, entry := storeOf xs, history := ([] : List Root),
    place := fun r => some (pl ((places.lookup r).getD r)), took := fun j => took.lookup j }

/-- The witness valuation of an arrival: the content of each version with no
cases, each value of its own, and the arrival's join choices and places. -/
def witness (a : ArrivalAt stSetting) (base : List (String × Owned)) (own : List (String × Held) := []) :
    SValuation :=
  { base := fun x => base.lookup x, own := fun x => own.lookup x, took := a.took, place := a.place }

def problems (st : St) (a : ArrivalAt stSetting) (v : SValuation) : List String :=
  (checkCovers stSetting st a v (fun _ => "")).problems

def covered (st : St) (a : ArrivalAt stSetting) (v : SValuation) : Bool := (problems st a v).isEmpty

/-- Whether STATE-1 fails for a root's content, the first conjunct. -/
def contentFails (st : St) (a : ArrivalAt stSetting) (v : SValuation) : Bool :=
  (problems st a v).any (·.startsWith "the root")

/-- Whether STATE-1 fails for a fact, the second conjunct. -/
def factFails (st : St) (a : ArrivalAt stSetting) (v : SValuation) : Bool :=
  (problems st a v).any (·.startsWith "the fact")

/-- What fails of STATE-1's meaning for a frame (`ModelsUnder`): a root of
the frame whose name the state does not read, or whose version's content is
not what the frame gives it, and a fact whose condition holds that is not
true. The probes that use it have no joins, so no join choice can fail. -/
def modelsProblems (st : St) (f : RelFrame stSetting.toRelSetting) (v : SValuation) : List String :=
  let memo := evalAll stSetting v st
  let roots := f.roots.filterMap fun e =>
    match (st.names.lookup e.name).bind fun r => st.roots.lookup r with
    | some ver => if sameHeld (some e.held) (contentIn memo ver) then none else some s!"the root {e.name}"
    | none => some s!"the name {e.name}"
  let fr := frameOf stSetting st memo f.entry f.now f.history
  roots ++ st.facts.filterMap fun fact =>
    if v.holds fact.cond && !decideStated stSetting.toRelSetting fr fact.stated then some s!"the fact {fact.id}"
    else none

/-- The integer a value holds under a valuation. -/
def valueOf (st : St) (v : SValuation) (x : String) : Option Int := intIn (evalAll stSetting v st) (st.canon x)

/-- A function's entry signature, with no type invariant. -/
def sig (params : List (String × T × Bool)) (reqs : List Stated := []) : EntrySig stSetting :=
  { fn := "f", params, contract := { params := params.map (·.1), result := "result", requires := reqs, ensures := [] },
    ctx := {} }

/-! ## F2: two calls of a constant function

`x = k()` and `y = k()`, `k` returning 7 with the postcondition
`result <= 7`. The two results are distinct symbols, and no fact says they
differ: the arrival where both are 7 is covered. A checker that derives
`x != y` from the distinct symbols computes a state this arrival is not
covered by. -/

namespace F2

def k (result site : String) : CallInfo stSetting :=
  { callee := "k",
    contract := { params := [], result := "result", requires := [],
                  ensures := [{ route := none, body := .rel (.cmp .le (n "result") (lit 7)) }] },
    values := [], result, resultTy := u64, site }

def st : St :=
  let s1 := (callContinuation stSetting {} (k "c1" "call 1")).applyAll [.declare "x" "x" "c1" "x1"]
  (callContinuation stSetting s1 (k "c2" "call 2")).applyAll [.declare "y" "y" "c2" "y1"]

def a : ArrivalAt stSetting := arrive [("x", o 7), ("y", o 7)]
def v : SValuation := witness a [] [("c1", o 7), ("c2", o 7)]

/-- The wrong checker's state: the two results differ. -/
def wrong : St := st.addFact "distinct" [] (.rel (.cmp .ne (n "c1") (n "c2"))) .call

#guard covered st a v
#guard !st.oneValue 8 "c1" "c2"
#guard st.facts.any fun f => f.source == .call
#guard factFails wrong a v && !contentFails wrong a v

/-- The check reports no problem at this arrival, so by the check's
soundness the state covers it; the wrong state above reports one. -/
example : Covers stSetting st a :=
  checkCovers_covers (v := v) (kind := fun _ => "") (by decide +kernel) rfl rfl

end F2

/-! ## F3: one instruction in two iterations

`prev` is carried around a loop whose body computes `v = g(i)` and branches
on `v < 10`. In the second iteration, just after `g` returns 15, `prev` holds
the first iteration's 5 through its header version, and the first
iteration's branch fact is no fact of this iteration's `v`: the header takes
no fact of a next-header input. A state that carries that branch fact to the
header's values is not covered. -/

namespace F3

def entering : St :=
  (stateAtEntry stSetting (sig [("i", u64, false)])).applyAll
    [.lit "zero" (u 0) u64, .declare "prev" "prev" "zero" "prev0"]

def h : HeaderInfo := { name := "L", writes := [("prev", []), ("i", [])] }

def hdr : St := header stSetting derives entering h

def g : CallInfo stSetting :=
  { callee := "g", contract := { params := ["n"], result := "result", requires := [], ensures := [] },
    values := [("n", "vi")], result := "gv", resultTy := u64, site := "call g" }

def afterCall : St :=
  (callContinuation stSetting (hdr.applyAll [.read "vi" "i" []]) g).applyAll [.declare "v" "v" "gv" "v1"]

/-- The state on the branch's true edge, from which the body sets `prev`. -/
def taken : St :=
  afterCall.applyAll [.read "vv" "v" [], .lit "ten" (u 10) u64, .row "lt" "<" ["vv", "ten"] T.bool,
    .branch "lt" true "taken", .write "prev" [] (.value "vv") "prev1"]

/-- The second iteration, just after `g` returned 15: `i` is 2 and `prev` the
first iteration's 5. -/
def a2 : ArrivalAt stSetting := arrive [("i", o 2), ("prev", o 5), ("v", o 15)]
def v2 : SValuation := witness a2 [("entry i", u 1)] [("L prev", o 5), ("L i", o 2), ("gv", o 15)]

/-- The first iteration, on the true edge after `prev` was set to 5. -/
def a1 : ArrivalAt stSetting := arrive [("i", o 1), ("prev", o 5), ("v", o 5)]
def v1 : SValuation := witness a1 [("entry i", u 1)] [("L prev", o 0), ("L i", o 1), ("gv", o 5)]

/-- The wrong state: the first iteration's branch fact read as a fact of the
value the instruction computed last. -/
def wrong : St := afterCall.addFact "carried" [] (.rel (.cmp .lt (n "gv") (lit 10))) .header

#guard covered afterCall a2 v2
#guard covered taken a1 v1
#guard hdr.facts.all (·.source != .branch)
#guard taken.facts.any (·.source == .branch)
#guard factFails wrong a2 v2

end F3

/-! ## F4: one instruction in two activations

`x = h(n)`, with `h`'s postcondition `result == n`, before a recursive call
`f(n)`; after the call `x` is the caller's activation's value, 3, whatever
the callee's activation computed, and the fact `x == n` survives the call. A
state that reads the callee's instance of the fact, `x == n - 1`, as a fact
of the caller's value is not covered. -/

namespace F4

def entry : St := stateAtEntry stSetting (sig [("n", u64, false)])

def hInfo : CallInfo stSetting :=
  { callee := "h",
    contract := { params := ["n"], result := "result", requires := [],
                  ensures := [{ route := none, body := .rel (.cmp .eq (n "result") (n "n")) }] },
    values := [("n", "vn")], result := "hx", resultTy := u64, site := "call h" }

def fInfo : CallInfo stSetting :=
  { callee := "f", contract := { params := ["n"], result := "result", requires := [], ensures := [] },
    values := [("n", "vn")], result := "fr", resultTy := u64, site := "call f" }

def afterH : St := (callContinuation stSetting (entry.applyAll [.read "vn" "n" []]) hInfo).applyAll
  [.declare "x" "x" "hx" "x1"]

def afterF : St := (callContinuation stSetting afterH fInfo).applyAll [.read "vx" "x" []]

def a : ArrivalAt stSetting := arrive [("n", o 3), ("x", o 3)]
def v : SValuation := witness a [("entry n", u 3)] [("hx", o 3), ("fr", o 0)]

/-- The wrong state: the callee's instance of `h`'s fact taken as the caller's. -/
def wrong : St := afterF.addFact "callee's" [] (.rel (.cmp .eq (n "hx") (.sub (n "vn") (lit 1)))) .call

#guard covered afterF a v
#guard afterF.canon "vx" == "hx"
#guard afterF.facts.any fun f => f.id == "call h postcondition 0"
#guard factFails wrong a v

end F4

/-! ## The exchange (#309)

After `a` and `s` exchange their values, `a` holds the value `s` held at
entry, so the requirement `len(s) >= 3`, a fact of that value, is a fact of
what `a` holds: a relation over `a` reads the value the requirement names.
The state that keeps `a`'s old version is not covered. -/

namespace Exchange

def entry : St :=
  stateAtEntry stSetting (sig [("a", T.arr u64, false), ("s", T.arr u64, false)]
    [.rel (.cmp .ge (len (n "s")) (lit 3))])

def swapped : St :=
  entry.applyAll [.read "va" "a" [], .read "vs" "s" [], .write "a" [] (.value "vs") "a1",
    .write "s" [] (.value "va") "s1"]

def a : ArrivalAt stSetting := arrive [("a", .owned (arrV [1, 2, 3])), ("s", .owned (arrV [1, 2]))]
def v : SValuation := witness a [("entry a", arrV [1, 2]), ("entry s", arrV [1, 2, 3])]

def wrong : St := swapped.setRoot "a" "entry a"

#guard covered swapped a v
#guard (swapped.valuesFor ["a"]).2.name "a" == some "v entry s"
#guard swapped.facts.any fun f => f.id == "entry requirement 0" && f.stated.names == ["v entry s"]
#guard contentFails wrong a v

end Exchange

/-! ## #216: a write under another outer subscript

`rows[a][k] = 0` after a fact about `rows[b][l]`: the write gives `rows` a
new version and removes no fact, and the read of the new version at `[b][l]`
is, where `k < l`, the value the fact is about. With `k == l` the new read is
another value and the old fact stays a fact of the old one. A state that
writes at `[b][l]` is not covered. -/

namespace Rows

def entry : St :=
  stateAtEntry stSetting (sig [("rows", T.arr (T.arr u64), false), ("a", u64, false), ("b", u64, false),
    ("k", u64, false), ("l", u64, false)])

def before : St :=
  entry.applyAll [.read "va" "a" [], .read "vb" "b" [], .read "vk" "k" [], .read "vl" "l" [],
    .read "old" "rows" [.index "vb", .index "vl"], .lit "five" (u 5) u64, .row "lt" "<" ["old", "five"] T.bool,
    .branch "lt" true "guard", .lit "zero" (u 0) u64]

def after : St := before.applyAll [.write "rows" [.index "va", .index "vk"] (.value "zero") "rows1",
  .read "new" "rows" [.index "vb", .index "vl"]]

def rowsV (xs : List Int) : Owned := .agg false 0 (Parts.ofList [some (arrV xs)])

def base (rows : List Int) (k l : Int) : List (String × Owned) :=
  [("entry rows", rowsV rows), ("entry a", u 0), ("entry b", u 0), ("entry k", u k), ("entry l", u l)]

def store (rows : List Int) (k l : Int) : List (String × Held) :=
  [("rows", .owned (rowsV rows)), ("a", o 0), ("b", o 0), ("k", o k), ("l", o l)]

/-- `k < l`: the row read at `[0][1]` keeps 4. -/
def aApart : ArrivalAt stSetting := arrive (store [0, 4] 0 1)
def vApart : SValuation := witness aApart (base [3, 4] 0 1)

/-- `k == l`: the write reaches the read. -/
def aSame : ArrivalAt stSetting := arrive (store [3, 0] 1 1)
def vSame : SValuation := witness aSame (base [3, 4] 1 1)

def wrong : St := before.applyAll [.write "rows" [.index "vb", .index "vl"] (.value "zero") "rows1",
  .read "new" "rows" [.index "vb", .index "vl"]]

#guard covered after aApart vApart
#guard valueOf after vApart "new" == some 4 && valueOf after vApart "old" == some 4
#guard covered after aSame vSame
#guard valueOf after vSame "new" == some 0 && valueOf after vSame "old" == some 4
#guard after.facts.any fun f => f.id == "guard"
#guard contentFails wrong aApart vApart

end Rows

/-! ## STATE-6: a path no relation names

`f(p: &Pair)` requires `p^.lo <= 3`. The referent `p^` is a root of its own,
known along `.lo` only, and its read along `.hi` is a value no fact names, so
an entry where `hi` is 9 is covered. A state that carries the requirement to
the path it does not name is not. -/

namespace Unnamed

def entry : St :=
  stateAtEntry stSetting (sig [("p", T.ref T.pair, true)] [.rel (.cmp .le (.field (deref "p") "lo") (lit 3))])

def read : St := entry.applyAll [.read "h" "p^" [.field "hi"]]

def a : ArrivalAt stSetting :=
  arrive [("p", .ref (pl "obj")), ("obj", .owned (pairV 1 9 0))] [] [("p^", "obj")]
def v : SValuation := witness a [("entry p^", pairV 1 9 0)]

def wrong : St := read.addFact "spread" [] (.rel (.cmp .le (.field (n "v entry p^") "hi") (lit 3))) .entry

#guard covered read a v
#guard entry.known == [("p^", [[.field "lo"]])]
#guard valueOf read v "h" == some 9
#guard read.facts.all fun f => !(f.stated.names.contains "h") || f.source == .type
#guard factFails wrong a v

end Unnamed

/-! ## S2: a write through a joined reference

SKELETON.md's S2: `s` and `t` hold pairs whose `lo` (the skeleton's
`count`) is 1; on the edge e where `x < 10`, `r` refers to `s`, elsewhere to
`t`; the write `r^.lo = y` gives each target's root a new version under the
condition that selects it, and `v = s.lo` reads it. The arrival that takes
e is covered with `s.lo` at `y`'s value and `t.lo` at 1, the one that does
not the other way round, and the state that skips the update and keeps
`s.lo` at 1 is not covered on e, by a root's content. -/

namespace S2

def built : St :=
  (stateAtEntry stSetting (sig [("x", u64, false), ("y", u64, false)])).applyAll
    [.lit "S" (pairV 1 0 0) T.pair, .declare "s" "s" "S" "s0", .lit "T" (pairV 1 0 0) T.pair,
     .declare "t" "t" "T" "t0", .read "vx" "x" [], .lit "ten" (u 10) u64, .row "lt" "<" ["vx", "ten"] T.bool]

def onE : St :=
  built.applyAll [.branch "lt" true "e", .form "rs" "s" [] (T.ref T.pair) none, .declare "r" "r" "rs" "r1"]

def offE : St :=
  built.applyAll [.branch "lt" false "not e", .form "rt" "t" [] (T.ref T.pair) none, .declare "r" "r" "rt" "r2"]

def joined : St := join stSetting "J" built [onE, offE]

def written : St :=
  joined.applyAll [.read "vr" "r" [], .read "vy" "y" [], .through "vr" [.field "lo"] (.value "vy") "W",
    .read "v" "s" [.field "lo"], .read "tc" "t" [.field "lo"]]

def aE : ArrivalAt stSetting :=
  arrive [("x", o 5), ("y", o 9), ("s", .owned (pairV 9 0 0)), ("t", .owned (pairV 1 0 0)), ("r", .ref (pl "s"))]
    [("J", 0)]
def vE : SValuation := witness aE [("entry x", u 5), ("entry y", u 9)]

def aNotE : ArrivalAt stSetting :=
  arrive [("x", o 12), ("y", o 9), ("s", .owned (pairV 1 0 0)), ("t", .owned (pairV 9 0 0)), ("r", .ref (pl "t"))]
    [("J", 1)]
def vNotE : SValuation := witness aNotE [("entry x", u 12), ("entry y", u 9)]

/-- The state of an implementation that skips the update after the write. -/
def wrong : St := written.setRoot "s" "s0"

#guard covered written aE vE
#guard valueOf written vE "v" == some 9 && valueOf written vE "tc" == some 1
#guard covered written aNotE vNotE
#guard valueOf written vNotE "v" == some 1 && valueOf written vNotE "tc" == some 9
#guard written.facts.any fun f => f.id == "e" && f.cond == [{ join := "J", input := 0 }]
#guard contentFails wrong aE vE && !factFails wrong aE vE

end S2

/-! ## J1: a join's input check and a state form whose margin is 0

`x` enters with `5 < x` and `x < 11`; on the edge where `y < 6` the body
sets `x` to `y`, on the other it leaves `x`, and a third input, on the edge
where `x < 3`, is contradictory with the entry's facts, so the basis leaves
it out (STATE-4). `x` moves by at most 0 on both remaining inputs, so the
state form `x <= 10` is not bounded: the join records it at its constant
plus its margin of 0 and carries it, and a later join reads the carried form
as a state form and the join's bound as none. The arrival that leaves `x` at
10 is covered, and a bound of 9 there is not. -/

namespace J1

def atFork : St :=
  (stateAtEntry stSetting (sig [("x", u64, false), ("y", u64, false)])).applyAll
    [.read "vx" "x" [], .lit "five" (u 5) u64, .row "gt" "<" ["five", "vx"] T.bool, .branch "gt" true "g",
     .lit "eleven" (u 11) u64, .row "lt" "<" ["vx", "eleven"] T.bool, .branch "lt" true "l",
     .read "vy" "y" [], .lit "six" (u 6) u64, .row "c" "<" ["vy", "six"] T.bool]

def onEdge : St := atFork.applyAll [.branch "c" true "e", .write "x" [] (.value "vy") "x1"]

def offEdge : St := atFork.applyAll [.branch "c" false "not e"]

def ruledOut : St :=
  atFork.applyAll [.lit "three" (u 3) u64, .row "small" "<" ["vx", "three"] T.bool, .branch "small" true "n"]

def joined : St := join stSetting "J" atFork [onEdge, offEdge, ruledOut]

/-- `x`'s value after the join as a later join bounds it, its `x0`. -/
def nextPlaces : List Bounded := [{ x0 := some "J x value", v := "K x value", ends := [] }]

def aOn : ArrivalAt stSetting := arrive [("x", o 3), ("y", o 3)] [("J", 0)]
def vOn : SValuation := witness aOn [("entry x", u 8), ("entry y", u 3)]

def aOff : ArrivalAt stSetting := arrive [("x", o 10), ("y", o 9)] [("J", 1)]
def vOff : SValuation := witness aOff [("entry x", u 10), ("entry y", u 9)]

/-- A join that records `x <= 9`. -/
def wrong : St := joined.addFact "tight" [] (.rel (.cmp .le (n "J x value") (lit 9))) .join

#guard joined.joins.any fun (c, j, ins) => c.isEmpty && j == "J" && ins == [0, 1]
#guard derives joined (.holds .localInvariant 0 (.rel (.cmp .le (n "x") (lit 10))) none)
#guard joined.carried.length == 1
#guard (stateForms stSetting joined nextPlaces).any fun f => f.const == 10 && f.sources.length == 1
#guard (stateForms stSetting joined nextPlaces).all fun f => f.const != 10 || f.sources.length == 1
#guard covered joined aOn vOn
#guard covered joined aOff vOff
#guard factFails wrong aOff vOff

end J1

/-! ## CALL-6: a call's writes and its postcondition over a written referent

`bump(p: r)`, `r` referring to `s`, whose effect row writes `p^.lo` and whose
postcondition is `p^.lo >= 5`. At the continuation `s` has a new version,
the callee's value at `.lo` and the old one's elsewhere, and the
postcondition is a fact of that new version. An arrival where the callee
also changed `.hi`, which its row does not write, is not covered, nor is the
state that keeps `s`'s old version across the call. -/

namespace Bump

def bumpInfo : CallInfo stSetting :=
  { callee := "bump",
    contract := { params := ["p"], result := "result", requires := [],
                  ensures := [{ route := none, body := .rel (.cmp .ge (.field (deref "p") "lo") (lit 5)) }] },
    values := [], refs := [("p", "rs")], result := "br", resultTy := u64, site := "call bump" }

def before : St :=
  (stateAtEntry stSetting (sig [])).applyAll
    [.lit "S" (pairV 1 2 0) T.pair, .declare "s" "s" "S" "s0", .form "rs" "s" [] (T.ref T.pair) none,
     .declare "r" "r" "rs" "r1"]

def after : St := callContinuation stSetting before bumpInfo

def a : ArrivalAt stSetting := arrive [("s", .owned (pairV 7 2 0)), ("r", .ref (pl "s"))]
def v : SValuation := witness a [] [("call bump write 0#0", o 7), ("br", o 0)]

def aHi : ArrivalAt stSetting := arrive [("s", .owned (pairV 7 9 0)), ("r", .ref (pl "s"))]
def vHi : SValuation := witness aHi [] [("call bump write 0#0", o 7), ("br", o 0)]

def wrong : St := after.setRoot "s" "s0"

#guard covered after a v
#guard after.facts.any fun f => f.id == "call bump postcondition 0" && f.source == .call
#guard contentFails after aHi vHi
#guard contentFails wrong a v

end Bump

/-! ## REL-3 at an exit: the result and a parameter the body set

`f(x: u64) -> u64` with `requires x <= 4` and `ensures result > x`, whose
body sets `x = 10` and returns 5, at its exit from an entry where `x` was 3.
The exit's state covers the arrival, `x`'s root holding 10. The
postcondition reads `x` at entry and the result binder as the returned value
(`exitView`): the exit's view describes the frame of the return, where `x`
is 3 and the result 5, and the stand-in derivation derives the
postcondition in it. The exit's state itself names no result binder, so it
derives nothing over one; and a view that reads `x` at its current version
does not describe the frame and does not derive the postcondition. -/

namespace ExitView

def post : Stated := .rel (.cmp .gt (n "result") (n "x"))

def fSig : EntrySig stSetting :=
  { fn := "f", params := [("x", u64, false)],
    contract := { params := ["x"], result := "result", requires := [.rel (.cmp .le (n "x") (lit 4))],
                  ensures := [{ route := none, body := post }] },
    ctx := {} }

def atExit : St :=
  (stateAtEntry stSetting fSig).applyAll [.lit "ten" (u 10) u64, .write "x" [] (.value "ten") "x1", .lit "ret" (u 5) u64]

def a : ArrivalAt stSetting := { arrive [("x", o 10)] with entry := storeOf [("x", o 3)] }
def v : SValuation := witness a [("entry x", u 3)] []

def retFrame : RelFrame stSetting.toRelSetting :=
  returnFrame stSetting [entryOf "x" u64 (o 3)] (entryOf "result" u64 (o 5)) a.entry a.store a.history

def owed : Obligation := .holds .postcondition 0 post none

/-- The wrong view: the result binder named, `x` read at its current
version. -/
def current : St := atExit.declare "result" "exit result" "ret" "exit result version"

#guard covered atExit a v
#guard (modelsProblems (exitView fSig atExit "ret") retFrame v).isEmpty
#guard decideStated stSetting.toRelSetting retFrame post
#guard derives (exitState fSig atExit "ret" owed) owed
#guard !derives atExit owed
#guard (modelsProblems current retFrame v).any (·.startsWith "the root x")
#guard !derives current owed

end ExitView

/-! ## REL-6 and CALL-6: a routed postcondition's state at an exit

At an exit whose returned value `ret`, an `Insn`, may hold `Branch`, the
postcondition `ensures result is Branch { t: bt, c: bc } => bt <= bc` is owed
in the exit's view on its route (`exitState`, `State.onRoute`): the fact
that `ret` holds `Branch`, and `bt` and `bc` names of roots whose versions
hold `ret`'s payload fields. Where `ret` is `Branch { t: 4, c: 6 }` the state
describes the frame the postcondition is read in, the result `ret` and the
binders at 4 and 6; where `ret` is a `Jump` the route's fact fails; a state
that reads each binder from the other field does not describe the frame;
and every obligation but a routed one is derived in the exit's view, off
the route. -/

namespace OnRoute

def rRoute : Route :=
  { result := none, variant := "Branch", binds := [{ field := "t", bound := "bt" }, { field := "c", bound := "bc" }] }

def rBody : Stated := .rel (.cmp .le (n "bt") (n "bc"))

def rSig : EntrySig stSetting :=
  { fn := "f", params := [],
    contract := { params := [], result := "result", requires := [], ensures := [{ route := some rRoute, body := rBody }] },
    ctx := {} }

def atExit : St := (stateAtEntry stSetting rSig).addValue "ret" .own T.insn

def onBranch : St := exitState rSig atExit "ret" (.routed 0 1 rBody)

/-- The frame the routed postcondition is read in: the result binder and the
route's binders. -/
def frame (ret : Owned) (t c : Int) : RelFrame stSetting.toRelSetting :=
  { entry := storeOf [], now := storeOf [], history := ([] : List Root),
    roots := [entryOf "result" T.insn (.owned ret), entryOf "bt" u64 (o t), entryOf "bc" u64 (o c)] }

def v : SValuation := witness (arrive []) [] [("ret", .owned (branch 4 6))]
def vJump : SValuation := witness (arrive []) [] [("ret", .owned (jump 4))]

/-- The wrong state: each binder read from the other field. -/
def wrong : St :=
  (exitView rSig atExit "ret").onRoute "ret" "Branch" [{ field := "c", bound := "bt" }, { field := "t", bound := "bc" }]
    "exit route 0"

#guard (modelsProblems onBranch (frame (branch 4 6) 4 6) v).isEmpty
#guard valueOf onBranch v "exit route 0 bt" == some 4 && valueOf onBranch v "exit route 0 bc" == some 6
#guard onBranch.names.lookup "bt" == some "exit route 0 root bt"
#guard onBranch.facts.any fun f => f.id == "exit route 0" && f.stated.names == ["ret"]
#guard (modelsProblems onBranch (frame (jump 4) 4 6) vJump).any (·.startsWith "the fact")
#guard (modelsProblems wrong (frame (branch 4 6) 4 6) v).any (·.startsWith "the root")
#guard !(exitState rSig atExit "ret" (.holds .postcondition 0 rBody none)).facts.any (·.id == "exit route 0")
#guard (routeState stSetting (sig []) T.insn (some "Branch") []).facts.any fun f => f.id == "route"

end OnRoute

/-! ## The entry of an atomic statement's block (STATE-2, STATE-3)

`saved` is declared before two atomic statements on one object. The first,
guarded by `0 < value^`, sets `saved` to the state it reads, 5, and writes 1
to the state. Before the second statement another strand writes 0. At the
second statement's entry the state is a root of its own, so the arrival
where it holds 0 is covered, while the reading that keeps the first
statement's version, whose content is 1, is not. The guard's fact stays a
fact of the value `saved` holds, so `0 < saved`, a division by `saved`'s
domain, is derived there, and `0 < value^` is not; a state that carries the
first statement's `value^ == 1` to the new version fails by that fact. A
guard of the second statement adds its relation at the block's entry, and
the invariant a state's type carries is a fact there. -/

namespace AtomicEntry

def first : St :=
  (stateAtEntry stSetting (sig [])).applyAll
    [.lit "zero" (u 0) u64, .declare "saved" "saved" "zero" "saved0",
     .atomic "obj" "obj1" u64 "first", .read "g1" "obj" [], .row "pos1" "<" ["zero", "g1"] T.bool,
     .branch "pos1" true "first guard", .write "saved" [] (.value "g1") "saved1",
     .lit "one" (u 1) u64, .write "obj" [] (.value "one") "obj1w"]

/-- The second statement's binder and its read of the state. -/
def binder : List (Act stSetting) :=
  [.form "rv" "obj" [] (T.ref u64) none, .declare "value" "value" "rv" "value2", .read "g2" "obj" []]

def second : St := first.applyAll (.atomic "obj" "obj2" u64 "second" :: binder)

/-- The reading the draft left open: the second statement's state keeps the
first statement's version. -/
def stale : St := first.applyAll binder

def a : ArrivalAt stSetting := arrive [("obj", o 0), ("saved", o 5), ("value", .ref (pl "obj"))]
def v : SValuation := witness a [("obj1", u 5), ("obj2", u 0)]

/-- The wrong state: the first statement's write read as a fact of this
statement's state. -/
def wrong : St := second.addFact "carried" [] (.rel (.cmp .eq (n "v obj2") (lit 1))) .atomic

def savedNonzero : Obligation := .holds .localInvariant 0 (.rel (.cmp .lt (lit 0) (n "saved"))) none
def stateNonzero : Obligation := .holds .localInvariant 0 (.rel (.cmp .lt (lit 0) (deref "value"))) none

def guarded : St := second.applyAll [.row "pos2" "<" ["zero", "g2"] T.bool, .branch "pos2" true "second guard"]

def aGuarded : ArrivalAt stSetting := arrive [("obj", o 4), ("saved", o 5), ("value", .ref (pl "obj"))]
def vGuarded : SValuation := witness aGuarded [("obj1", u 5), ("obj2", u 4)]

#guard covered second a v
#guard second.rootVer "obj" == some "obj2"
#guard contentFails stale a v
#guard factFails wrong a v
#guard derives second savedNonzero
#guard !derives second stateNonzero
#guard derives stale stateNonzero
#guard derives guarded stateNonzero
#guard covered guarded aGuarded vGuarded
#guard factFails guarded a v

def pairState : St := (stateAtEntry stSetting (sig [])).applyAll [.atomic "pobj" "pobj1" T.pair "pair"]

def aOrdered : ArrivalAt stSetting := arrive [("pobj", .owned (pairV 1 9 0))]
def aCrossed : ArrivalAt stSetting := arrive [("pobj", .owned (pairV 9 1 0))]

#guard pairState.facts.any fun f => f.id == "pair invariant 0" && f.source == .atomic
#guard covered pairState aOrdered (witness aOrdered [("pobj1", pairV 1 9 0)])
#guard factFails pairState aCrossed (witness aCrossed [("pobj1", pairV 9 1 0)])

end AtomicEntry

end StateProbe
