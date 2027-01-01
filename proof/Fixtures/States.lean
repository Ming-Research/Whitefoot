import Whitefoot.CoverCheck
import Whitefoot.StateStatements
import Fixtures.Relations
import Whitefoot.ObligationProblem.Derives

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
joined reference, reads beside writes at constant positions (STATE-3), a
join's input check and a state form whose margin is 0 (STATE-4), a call's writes through a reference parameter
(CALL-6), an exit's view of its result and a parameter the body set (REL-3),
a routed postcondition's state at an exit (REL-6, CALL-6), and the entry of
an atomic statement's block (STATE-2, STATE-3).
The setting is `Relations.lean`'s, with the fields chapter 11 reads
beside it: `+` with its exact result fact, `<` as a comparison row, `bump`,
whose effect row writes `p^.lo`, and the theory step of
`Whitefoot/ObligationProblem/Theory.lean`.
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
  | w, .arr _ => w.arraySlots.isSome
  | .agg _ _ _, .int _ _ => false
  | .agg _ _ _, _ => true
  | _, _ => false

/-- The value rows: `+`, `-` and `*` on `u64`, defined where the result fits,
and `<`. -/
def tApply : String → List Owned → Option Owned
  | "+", [.int 64 false a, .int 64 false b] => if fits u64 (a + b) then some (u (a + b)) else none
  | "-", [.int 64 false a, .int 64 false b] => if fits u64 (a - b) then some (u (a - b)) else none
  | "*", [.int 64 false a, .int 64 false b] => if fits u64 (a * b) then some (u (a * b)) else none
  | "<", [.int _ _ a, .int _ _ b] => some (Owned.bool (decide (a < b)))
  | _, _ => none

/-- `+`'s result fact: the result is the sum. -/
def tRowFacts : String → List Term → Term → List Rel
  | "+", [a, b], r => [.cmp .eq r (.add a b)]
  | _, _, _ => []

def tRowCmp : String → Option Cmp
  | "<" => some .lt
  | _ => none

/-- The rows exercise a field, an element at a supplied position
or interval, and a write through the second of two reference arguments. -/
def tRowWrites : String → List (String × RowRegion)
  | "bump" => [("p", { path := [.field "lo"] })]
  | "setSlice" => [("p", { path := [], selection := .interval "i" "j" })]
  | "setAt" => [("p", { path := [.index "i"] })]
  | "setSecond" => [("q", { path := [] })]
  | _ => []

/-- `Pair`'s `ordered`, over its binder `w`. -/
def tCarried (c : String) : String × Stated :=
  if c == "ordered" then ("w", .rel (.cmp .le (.field (n "w") "lo") (.field (n "w") "hi")))
  else ("w", .rel (.cmp .eq (lit 0) (lit 0)))

def projectionType : T → T
  | .wordStorage => .projection u64
  | .arr e => .projection e
  | ty => ty

def tMeasurePath : T → Owned → String → Option Path
  | .arr _, _, "len" | .wordStorage, _, "len" => some [Layout.len]
  | _, _, _ => none

/-- The probes' setting. -/
def stSetting : StateSetting :=
  { toRelSetting := RelProbe.setting
    truth := T.bool
    typed := tTyped
    measurePath := tMeasurePath
    projectionTy := projectionType
    range := tRange
    rowCmp := tRowCmp
    rowTruth := fun _ => none
    rowFacts := tRowFacts
    commutes := (· == "*")
    apply := tApply
    measureFacts := fun _ _ _ _ => []
    constBounds := fun c => if c == "N" then some (8, 8) else none
    rowPaths := fun _ _ => []
    rowWrites := tRowWrites
    component := fun f => [f]
    carriedClause := tCarried
    theoryContra := ObligationProblem.contra RelProbe.setting
    theorySup := ObligationProblem.sup RelProbe.setting
    partSteps := tPartSteps
    partDepth := 1 }

abbrev St := State stSetting

/-- The one derivation. -/
def derives : St → Obligation → Bool := ObligationProblem.derives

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

/-- What fails of STATE-1's meaning for a frame (`ModelsUnder`): a join
whose condition holds that took an input it left out; a variable the frame
binds; a root of the frame whose name the state does not read, or whose
version's content or type is not what the frame gives it, or that holds no
value of its type; a name the state reads whose root's version has a
content and that is no root of the frame; a root with a place where the
frame's store does not hold its version's content, a value of the version's
type, or its store at entry its version's content at entry, a value of that
version's type; a fact whose condition holds that is not true; and a fact of
a value's type whose condition holds that names a value with no content. -/
def modelsProblems (st : St) (f : RelFrame stSetting.toRelSetting) (v : SValuation) : List String :=
  let memo := evalAll stSetting v st
  let typedAt (h : Option Held) (ty : Option stSetting.Ty) : Bool :=
    match h, ty with
    | some h, some ty => typedHeld stSetting h ty
    | _, _ => true
  let joins := st.joins.filterMap fun (c, j, ins) =>
    if v.holds c && !(ins.any fun i => v.took j == some i) then some s!"the join {j}" else none
  let bound := if f.bound.isEmpty then [] else ["the frame binds a variable"]
  let roots := f.roots.filterMap fun e =>
    match (st.names.lookup e.name).bind fun r => st.roots.lookup r with
    | some ver =>
      if sameHeld (some e.held) (contentIn memo ver) && (st.tyOf ver).any (stSetting.sameTy e.ty) then none
      else some s!"the root {e.name}"
    | none => some s!"the name {e.name}"
  let typed := f.roots.filterMap fun e =>
    if typedHeld stSetting e.held e.ty then none else some s!"the root {e.name} holds no value of its type"
  let names := (st.names.map (·.1)).eraseDups.filterMap fun x =>
    match (st.names.lookup x).bind fun r => st.roots.lookup r with
    | some ver =>
      if (contentIn memo ver).isSome && !(f.roots.any (·.name == x)) then some s!"the name {x} is no root of the frame"
      else none
    | none => none
  let stores := st.roots.filterMap fun (r, ver) =>
    match v.place r with
    | some p =>
      match st.formal? r with
      | some d =>
        if formalAgreement st d memo f.entry f.now r ver p then none
        else some s!"the store at the root {r}"
      | none =>
        if sameHeld (f.now.get? p) (contentIn memo ver) && typedAt (f.now.get? p) (st.tyOf ver) &&
            (!st.has (entryVerName r) || (sameHeld (f.entry.get? p) (contentIn memo (entryVerName r)) &&
              typedAt (f.entry.get? p) (st.tyOf (entryVerName r)))) then none
        else some s!"the store at the root {r}"
    | none => none
  let fr := frameOf stSetting st memo f.entry f.now f.history
  let facts := st.facts.filterMap fun fact =>
    if v.holds fact.cond && fact.selectedAt fr && !decideStated stSetting.toRelSetting fr fact.stated then some s!"the fact {fact.id}"
    else none
  let unread := st.facts.filterMap fun fact =>
    if v.holds fact.cond && fact.source == .type &&
        fact.stated.names.any (fun x => st.isVal x && (contentIn memo x).isNone) then
      some s!"the fact {fact.id} names a value with no content"
    else none
  joins ++ bound ++ roots ++ typed ++ names ++ stores ++ facts ++ unread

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

def s1 : St := (callContinuation stSetting {} (k "c1" "call 1")).applyAll [.declare "x" "x" "c1" "x1"]

def st : St := (callContinuation stSetting s1 (k "c2" "call 2")).applyAll [.declare "y" "y" "c2" "y1"]

def a : ArrivalAt stSetting := arrive [("x", o 7), ("y", o 7)]
def v : SValuation := witness a [] [("c1", o 7), ("c2", o 7)]

/-- The wrong checker's state: the two results differ. -/
def wrong : St := st.addFact "distinct" [] (.rel (.cmp .ne (n "c1") (n "c2"))) .call

#guard covered st a v
#guard !st.oneValue 8 "c1" "c2"
#guard st.facts.any fun f => f.source == .call
#guard factFails wrong a v && !contentFails wrong a v
-- The premises the statements take of the steps.
#guard (k "c1" "call 1").formedIn {} && (k "c2" "call 2").formedIn s1
#guard (callContinuation stSetting {} (k "c1" "call 1")).actsFormed [.declare "x" "x" "c1" "x1"]
#guard (callContinuation stSetting s1 (k "c2" "call 2")).actsFormed [.declare "y" "y" "c2" "y1"]
#guard s1.WellFormed && st.WellFormed

/-- The check reports no problem at this arrival, so by the check's
soundness the state covers it; the wrong state above reports one. -/
example : Covers stSetting st a :=
  checkCovers_covers (v := v) (kind := fun _ => "") (by decide +kernel) rfl rfl

end F2

/-! ## A product in both orders

`n * p` and `p * n` are one value [STATE-3], so `twice` keeps one node for the
two; `n - p` and `p - n` are two. The arrival is `n = 3` and `p = 5`, and `p`
less `n`. -/

namespace Products

def both (r : String) : St :=
  ({} : St).applyAll [.lit "n" (u 3) u64, .lit "p" (u 5) u64, .row "np" r ["n", "p"] u64, .row "pn" r ["p", "n"] u64]

#guard (both "*").canon "pn" == (both "*").canon "np" && (both "*").oneValue 8 "np" "pn"
#guard (both "-").canon "pn" != (both "-").canon "np" && !(both "-").oneValue 8 "np" "pn"
-- An addition gives one integer too, and STATE-3 names the multiplication row
-- alone: its result fact shows the two sums equal.
#guard !(both "+").oneValue 8 "np" "pn"
#guard (both "*").WellFormed && (both "-").WellFormed
#guard valueOf (both "*") (witness (arrive []) [] []) "pn" == some 15

/-- Two arms that each compute one order: the products of the operands' older
names, so the arms' results name one row at swapped operands. -/
def ofArm (a b : String) : St :=
  ({} : St).applyAll [.lit "n" (u 3) u64, .lit "p" (u 5) u64, .row "np" "*" ["n", "p"] u64, .row "arm" "*" [a, b] u64]
#guard (ofArm "n" "p").canon "arm" == (ofArm "p" "n").canon "arm"

end Products

/-! ## F3: one instruction in two iterations

`prev` is carried around a loop whose body computes `v = g(i)` and branches
on `v < 10`. In the second iteration, just after `g` returns 15, `prev` holds
the first iteration's 5 through its header version, and the first
iteration's branch fact is no fact of this iteration's `v`: the header takes
no fact of a next-header input. A state that carries that branch fact to the
header's values is not covered. -/

namespace F3

def enterActs : List (Act stSetting) := [.lit "zero" (u 0) u64, .declare "prev" "prev" "zero" "prev0"]

def entering : St := (stateAtEntry stSetting (sig [("i", u64, false)])).applyAll enterActs

def h : HeaderInfo := { name := "L", writes := [("prev", { path := [] }), ("i", { path := [] })] }

def hdr : St := header stSetting derives entering h

def g : CallInfo stSetting :=
  { callee := "g", contract := { params := ["n"], result := "result", requires := [], ensures := [] },
    ctx := { params := [("n", u64)] }, values := [("n", "vi")], result := "gv", resultTy := u64, site := "call g" }

def afterCall : St :=
  (callContinuation stSetting (hdr.applyAll [.read "vi" "i" []]) g).applyAll [.declare "v" "v" "gv" "v1"]

def bodyActs : List (Act stSetting) :=
  [.read "vv" "v" [], .lit "ten" (u 10) u64, .row "lt" "<" ["vv", "ten"] T.bool,
    .branch "lt" true "taken", .write "prev" [] (.value "vv") "prev1"]

/-- The state on the branch's true edge, from which the body sets `prev`. -/
def taken : St := afterCall.applyAll bodyActs

/-- The second iteration, just after `g` returned 15: `i` is 2 and `prev` the
first iteration's 5. -/
def a2 : ArrivalAt stSetting := { arrive [("i", o 2), ("prev", o 5), ("v", o 15)] with entry := storeOf [("i", o 1)] }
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
-- The premises the statements take of the steps, the header with the
-- body's end as its next-header input.
#guard (stateAtEntry stSetting (sig [("i", u64, false)])).actsFormed enterActs
#guard h.formedIn entering [taken]
#guard hdr.actsFormed [.read "vi" "i" []] && g.formedIn (hdr.applyAll [.read "vi" "i" []])
#guard (callContinuation stSetting (hdr.applyAll [.read "vi" "i" []]) g).actsFormed [.declare "v" "v" "gv" "v1"]
#guard afterCall.actsFormed bodyActs
#guard entering.WellFormed && hdr.WellFormed && afterCall.WellFormed && taken.WellFormed

-- Read the binder-free loop's batch at both inputs, before installing
-- the next iteration's values. The call in the body leaves `i` alone.
def batch : HeaderInfo := { h with invariants := [.rel "positive" (.cmp .ge (n "i") (lit 1))] }
def initial : ArrivalAt stSetting := arrive [("i", o 1), ("prev", o 0)]
def initialV : SValuation := witness initial [("entry i", u 1)]

#guard batch.formedIn entering [taken] && covered entering initial initialV
#guard heldAt stSetting entering initial ["i"] &&
  frameReads stSetting (pointFrame stSetting (baseBatchState entering batch) initialV initial)
    ((baseBatchState entering batch).readsFor batch.stated)
#guard heldAt stSetting taken a1 ["i"] &&
  frameReads stSetting (pointFrame stSetting (nextBatchState taken batch) v1 a1)
    ((nextBatchState taken batch).readsFor batch.stated)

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
    ctx := { params := [("n", u64)] }, values := [("n", "vn")], result := "hx", resultTy := u64, site := "call h" }

def fInfo : CallInfo stSetting :=
  { callee := "f", contract := { params := ["n"], result := "result", requires := [], ensures := [] },
    ctx := { params := [("n", u64)] }, values := [("n", "vn")], result := "fr", resultTy := u64, site := "call f" }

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
#guard entry.actsFormed [.read "vn" "n" []] && hInfo.formedIn (entry.applyAll [.read "vn" "n" []])
#guard (callContinuation stSetting (entry.applyAll [.read "vn" "n" []]) hInfo).actsFormed [.declare "x" "x" "hx" "x1"]
#guard fInfo.formedIn afterH && (callContinuation stSetting afterH fInfo).actsFormed [.read "vx" "x" []]
#guard entry.WellFormed && afterH.WellFormed && afterF.WellFormed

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

def swapActs : List (Act stSetting) :=
  [.read "va" "a" [], .read "vs" "s" [], .write "a" [] (.value "vs") "a1", .write "s" [] (.value "va") "s1"]

def swapped : St := entry.applyAll swapActs

/-- The activation's entry store. -/
def atEntry : Store := storeOf [("a", .owned (arrV [1, 2])), ("s", .owned (arrV [1, 2, 3]))]

def a : ArrivalAt stSetting := { arrive [("a", .owned (arrV [1, 2, 3])), ("s", .owned (arrV [1, 2]))] with entry := atEntry }
def v : SValuation := witness a [("entry a", arrV [1, 2]), ("entry s", arrV [1, 2, 3])]

/-- The arrival at the function's entry. -/
def a0 : ArrivalAt stSetting := { a with store := atEntry }

def wrong : St := swapped.setRoot "a" "entry a"

#guard covered swapped a v
#guard (swapped.valuesFor ["a"]).2.name "a" == some "v entry s"
#guard swapped.facts.any fun f => f.id == "entry requirement 0" && f.stated.names == ["v entry s"]
#guard contentFails wrong a v
#guard entry.actsFormed swapActs && entry.WellFormed && swapped.WellFormed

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

def beforeActs : List (Act stSetting) :=
  [.read "va" "a" [], .read "vb" "b" [], .read "vk" "k" [], .read "vl" "l" [],
    .read "old" "rows" [.index "vb", .index "vl"], .lit "five" (u 5) u64, .row "lt" "<" ["old", "five"] T.bool,
    .branch "lt" true "guard", .lit "zero" (u 0) u64]

def before : St := entry.applyAll beforeActs

def afterActs : List (Act stSetting) :=
  [.write "rows" [.index "va", .index "vk"] (.value "zero") "rows1", .read "new" "rows" [.index "vb", .index "vl"]]

def after : St := before.applyAll afterActs

def rowsV (xs : List Int) : Owned := .fullArray [arrV xs]

def base (rows : List Int) (k l : Int) : List (String × Owned) :=
  [("entry rows", rowsV rows), ("entry a", u 0), ("entry b", u 0), ("entry k", u k), ("entry l", u l)]

def store (rows : List Int) (k l : Int) : List (String × Held) :=
  [("rows", .owned (rowsV rows)), ("a", o 0), ("b", o 0), ("k", o k), ("l", o l)]

/-- `k < l`: the row read at `[0][1]` keeps 4. -/
def aApart : ArrivalAt stSetting := { arrive (store [0, 4] 0 1) with entry := storeOf (store [3, 4] 0 1) }
def vApart : SValuation := witness aApart (base [3, 4] 0 1)

/-- `k == l`: the write reaches the read. -/
def aSame : ArrivalAt stSetting := { arrive (store [3, 0] 1 1) with entry := storeOf (store [3, 4] 1 1) }
def vSame : SValuation := witness aSame (base [3, 4] 1 1)

def wrong : St := before.applyAll [.write "rows" [.index "vb", .index "vl"] (.value "zero") "rows1",
  .read "new" "rows" [.index "vb", .index "vl"]]

#guard covered after aApart vApart
#guard valueOf after vApart "new" == some 4 && valueOf after vApart "old" == some 4
#guard covered after aSame vSame
#guard valueOf after vSame "new" == some 0 && valueOf after vSame "old" == some 4
#guard after.facts.any fun f => f.id == "guard"
#guard contentFails wrong aApart vApart
#guard entry.actsFormed beforeActs && before.actsFormed afterActs && before.WellFormed && after.WellFormed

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
  { arrive [("p", .ref (pl "obj")), ("obj", .owned (pairV 1 9 0))] [] [("p^", "obj")] with
    history := [rootOf "p"] }
def v : SValuation := witness a [("entry p^", pairV 1 9 0)] [("h", o 9)]

-- Assert the same bound at the independently read hi. It has a
-- content, so only the false comparison can fail.
def wrong : St := read.addFact "spread" [] (.rel (.cmp .le (n "h") (lit 3))) .entry

#guard covered read a v
#guard entry.known.length == 1 && (entry.known.lookup "p^").any fun d =>
  d.rows.isEmpty && d.requirements.length == 1 && d.requirements.all fun u =>
    u.term.beq (.field (deref "p") "lo") && u.selection == some false
#guard valueOf read v "h" == some 9
#guard !entry.versionRead "p^" [.field "hi"] && entry.versionRead "p^" [.field "lo"]
#guard independentRead stSetting entry v a "h" "p^" [.field "hi"]
#guard !independentRead stSetting entry v { a with history := [] } "h" "p^" [.field "hi"]
#guard !independentRead stSetting entry (v.supply [("h", some (o 1))]) a "h" "p^" [.field "hi"]
#guard read.facts.all fun f => !(f.stated.names.contains "h") || f.source == .type
#guard factFails wrong a v
#guard entry.actsFormed [.read "h" "p^" [.field "hi"]] && entry.WellFormed && read.WellFormed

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

def buildActs : List (Act stSetting) :=
  [.lit "S" (pairV 1 0 0) T.pair, .declare "s" "s" "S" "s0", .lit "T" (pairV 1 0 0) T.pair,
     .declare "t" "t" "T" "t0", .read "vx" "x" [], .lit "ten" (u 10) u64, .row "lt" "<" ["vx", "ten"] T.bool]

def built : St := (stateAtEntry stSetting (sig [("x", u64, false), ("y", u64, false)])).applyAll buildActs

def onActs : List (Act stSetting) :=
  [.branch "lt" true "e", .form "rs" "s" [] (T.ref T.pair) none, .declare "r" "r" "rs" "r1"]

def offActs : List (Act stSetting) :=
  [.branch "lt" false "not e", .form "rt" "t" [] (T.ref T.pair) none, .declare "r" "r" "rt" "r2"]

def onE : St := built.applyAll onActs

def offE : St := built.applyAll offActs

def joined : St := join stSetting "J" built [onE, offE]

def writeActs : List (Act stSetting) :=
  [.read "vr" "r" [], .read "vy" "y" [], .through "vr" [.field "lo"] (.value "vy") "W",
    .read "v" "s" [.field "lo"], .read "tc" "t" [.field "lo"]]

def written : St := joined.applyAll writeActs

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
#guard (stateAtEntry stSetting (sig [("x", u64, false), ("y", u64, false)])).actsFormed buildActs
#guard built.actsFormed onActs && built.actsFormed offActs && joinFormed "J" built [onE, offE]
#guard joined.actsFormed writeActs
#guard built.WellFormed && onE.WellFormed && offE.WellFormed && joined.WellFormed && written.WellFormed

end S2

/-! ## A read beside a write at constant positions

The write's case is settled by the steps of the two paths alone where each
comparison is of one step with itself, of two different fields or of two
literals [STATE-3]. The read of the new version is then one value with the
older version's read, or with the written value, with no proof. A read whose
case only a fact or a condition settles is one with neither. -/

namespace Beside

def entry : St :=
  (stateAtEntry stSetting (sig [("a", T.arr u64, false), ("i", u64, false), ("j", u64, false)])).applyAll
    ([.read "vi" "i" [], .read "vj" "j" [], .lit "nine" (u 9) u64] ++
      (List.range 6).map fun k => .lit s!"at {k}" (u k) u64)

/-- The elements 0 to 5 and the one at `i`, read under names that begin with `tag`. -/
def reads (tag : String) : List (Act stSetting) :=
  .read s!"{tag} i" "a" [.index "vi"] :: (List.range 6).map fun k => .read s!"{tag} {k}" "a" [.index s!"at {k}"]

/-- The elements among 0 to 5 whose second read is one value with the first. -/
def kept (st : St) : List Nat := (List.range 6).filter fun k => st.oneValue 8 s!"old {k}" s!"new {k}"

/-- Those the transfer names as the older value. -/
def named (st : St) : List Nat := (List.range 6).filter fun k => st.canon s!"old {k}" == st.canon s!"new {k}"

/-- A write of element 2, and one of the element at `j`. -/
def at2 : St := entry.applyAll (reads "old" ++ [.write "a" [.index "at 2"] (.value "nine") "a1"] ++ reads "new")
def atJ : St := entry.applyAll (reads "old" ++ [.write "a" [.index "vj"] (.value "nine") "a1"] ++ reads "new")

#guard kept at2 == [0, 1, 3, 4, 5] && named at2 == [0, 1, 3, 4, 5]
#guard at2.oneValue 8 "new 2" "nine" && at2.canon "new 2" == at2.canon "nine"
#guard kept atJ == [] && named atJ == []
-- `i` and `j` are no literals, so their comparisons with anything else settle nothing.
#guard !at2.oneValue 8 "old i" "new i" && !atJ.oneValue 8 "old i" "new i" && !atJ.oneValue 8 "new i" "nine"
#guard at2.WellFormed && atJ.WellFormed

-- A fact can settle a comparison that the steps alone do not settle.
def equalOffsets : St := atJ.addFact "equal offsets" [] (.rel (.cmp .eq (n "vi") (n "vj"))) .entry
#guard derives equalOffsets (.entails [] (.rel (.cmp .eq (n "i") (n "j"))))
#guard !equalOffsets.oneValue equalOffsets.nodes.length "new i" "nine"
-- A value holds one variant, so a write of another variant's payload leaves a payload's read.
#guard SPath.apart (fun _ => none) [.payload "A" "x"] [.payload "B" "x"]
#guard !SPath.apart (fun _ => none) [.payload "A" "x"] [.payload "A" "x"]

/-- A call that writes the elements from `lo` below `hi`. -/
def run (lo hi : String) : St :=
  let st := entry.applyAll (reads "old" ++ [.form "ra" "a" [] (T.ref (T.arr u64)) none])
  let a0 := (st.rootVer "a").getD ""
  let row : RowRegion := { path := [], selection := .interval lo hi }
  ((st.addNode "a1" (.ver (.region a0 a0 ⟨"a", "ra", none, []⟩ row)) (T.arr u64)).setRoot "a" "a1").applyAll (reads "new")

#guard kept (run "at 2" "at 4") == [0, 1, 4, 5]
#guard kept (run "at 2" "at 2") == [0, 1, 2, 3, 4, 5]
-- One end that is a literal separates what lies beyond it.
#guard kept (run "at 2" "vj") == [0, 1] && kept (run "vj" "at 4") == [4, 5] && kept (run "vj" "vi") == []

/-- `r` refers to `s` or to `t`, and `lo` is written through it: `s.hi` is
the older read whichever `r` names, while `s.lo` is one with neither. -/
def through : St :=
  S2.joined.applyAll [.read "old lo" "s" [.field "lo"], .read "old hi" "s" [.field "hi"], .read "vr" "r" [],
    .read "vy" "y" [], .through "vr" [.field "lo"] (.value "vy") "W", .read "new lo" "s" [.field "lo"],
    .read "new hi" "s" [.field "hi"]]

-- A join looks for a field by its version, so the state keeps both names.
#guard through.oneValue 8 "old hi" "new hi" && through.canon "old hi" != through.canon "new hi"
#guard !through.oneValue 8 "old lo" "new lo" && !through.oneValue 8 "new lo" "vy"
#guard through.WellFormed

end Beside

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

def aOn : ArrivalAt stSetting :=
  { arrive [("x", o 3), ("y", o 3)] [("J", 0)] with entry := storeOf [("x", o 8), ("y", o 3)] }
def vOn : SValuation := witness aOn [("entry x", u 8), ("entry y", u 3)]

def aOff : ArrivalAt stSetting := arrive [("x", o 10), ("y", o 9)] [("J", 1)]
def vOff : SValuation := witness aOff [("entry x", u 10), ("entry y", u 9)]

/-- The two atoms of each state form that the comparisons `x <= y` of `rels`
give over places with these fork and joined values. -/
def formsOver (rels places : List (String × String)) : List (String × String) :=
  let fork : St := rels.foldl (fun st r => st.addFact (r.1 ++ r.2) [] (.rel (.cmp .le (n r.1) (n r.2))) .entry) {}
  (stateForms stSetting fork (places.map fun p => { x0 := some p.1, v := p.2, ends := [] }) []).filterMap fun f =>
    match f.F.terms with
    | [(.name x, 1), (.name y, -1)] => some (x, y)
    | _ => none

/-- The fork with `y` written last. -/
def yLast : St := atFork.applyAll [.write "y" [] (.value "vx") "y1"]

/-- A join that records `x <= 9`. -/
def wrong : St := joined.addFact "tight" [] (.rel (.cmp .le (n "J x value") (lit 9))) .join

#guard joined.joins.any fun (c, j, ins) => c.isEmpty && j == "J" && ins == [0, 1]
#guard derives joined (.holds .localInvariant 0 (.rel (.cmp .le (n "x") (lit 10))) none)
#guard joined.carried.length == 1
#guard (stateForms stSetting joined nextPlaces []).any fun f => f.const == 10 && f.sources.length == 1
#guard (stateForms stSetting joined nextPlaces []).all fun f => f.const != 10 || f.sources.length == 1
#guard formsOver [("a", "b")] [("a", "A1"), ("a", "A2"), ("b", "B1"), ("b", "B2")] ==
  [("A1", "B1"), ("A1", "b"), ("A2", "B1"), ("A2", "b"), ("A1", "B1"), ("a", "B1"), ("A1", "B2"), ("a", "B2")]
#guard formsOver [("a", "b")] [("a", "A1"), ("c", "C1")] == [("A1", "b"), ("A1", "b")]
/- What a measure's cell states of it gives an arm form and no state form. -/
#guard !(stateForms stSetting (atFork.addFact "m" [] (.rel (.cmp .le (n "vy") (n "vx"))) .row)
  [{ x0 := some "vy", v := "Y", ends := [] }] []).all fun f => f.F.terms.length != 2
#guard (stateForms stSetting (atFork.addFact "m" [] (.rel (.cmp .le (n "vy") (n "vx"))) .measure)
  [{ x0 := some "vy", v := "Y", ends := [] }] []).all fun f => f.F.terms.length != 2
#guard (armForms stSetting atFork
  [(0, atFork.addFact "m" [] (.rel (.cmp .le (n "vy") (n "vx"))) .measure)]).any fun f => f.F.terms.length == 2
#guard (declaredOrder onEdge onEdge.roots).map (·.1) == ["x", "y"] && onEdge.roots.map (·.1) == ["x", "y"]
#guard (declaredOrder yLast yLast.roots).map (·.1) == ["x", "y"] && yLast.roots.map (·.1) == ["y", "x"]
#guard covered joined aOn vOn
#guard covered joined aOff vOff
#guard factFails wrong aOff vOff
#guard joinFormed "J" atFork [onEdge, offEdge, ruledOut]
#guard atFork.WellFormed && onEdge.WellFormed && offEdge.WellFormed && ruledOut.WellFormed && joined.WellFormed

end J1

/-! ## The range of a type gives a join no form

`x` is a `u8`. One arm sets it to a call's result that is at most 5 and at most
the old `x`, the other to one that is at most 7 and at most the old `x`. The
range `x <= 255` holds at the fork as it does everywhere; were it a state form,
its margin would be 0 and the join would keep it in place of the interval
form's bound. It gives no form [STATE-4], so the join records `x <= 7`. -/

namespace TypeRange

def u8 : T := .int 8 false
def l8 (z : Int) : Term := .lit 8 false z

def entrySig : EntrySig stSetting :=
  { fn := "f", params := ([("x", u8, false), ("y", u64, false), ("z", u64, false)] : List (String × T × Bool)),
    contract := { params := ["x", "y", "z"], result := "result", requires := [], ensures := [] }, ctx := {} }

def fork : St :=
  (stateAtEntry stSetting entrySig).applyAll
    [.read "vx" "x" [], .read "vy" "y" [], .read "vz" "z" [], .row "c" "<" ["vy", "vz"] T.bool]

/-- `x = most(x)`, whose result is at most `bound` and at most its argument. -/
def arm (truth : Bool) (bound : Int) (result : String) : St :=
  let taken := fork.applyAll [.branch "c" truth result]
  let call : CallInfo stSetting :=
    { callee := "most",
      contract := { params := ["a"], result := "result", requires := [],
                    ensures := [{ route := none, body := .rel (.cmp .le (n "result") (n "a")) },
                                { route := none, body := .rel (.cmp .le (n "result") (l8 bound)) }] },
      ctx := { params := [("a", u8)] }, values := [("a", "vx")], result, resultTy := u8, site := "call " ++ result }
  (callContinuation stSetting taken call).applyAll [.write "x" [] (.value result) (result ++ " x")]

def joined : St := join stSetting "J" fork [arm true 5 "r1", arm false 7 "r2"]
def atMost (z : Int) : Bool := derives joined (.holds .localInvariant 0 (.rel (.cmp .le (n "x") (l8 z))) none)

#guard fork.WellFormed && joined.WellFormed && joinFormed "J" fork [arm true 5 "r1", arm false 7 "r2"]
#guard fork.facts.any fun f => f.source == .type && f.stated.names.contains "vx"
#guard atMost 7 && !atMost 6
/-- Whether the join records that a joined value is at most `z`. The derivation
above also takes the arms one by one, so it does not show the record. -/
def records (z : Int) : Bool :=
  joined.facts.any fun f => f.source == .join && match f.stated with
    | .rel r => (r.asBounds RelProbe.setting).any fun l =>
        l.k == -z && match l.terms with
          | [(.name _, 1)] => true
          | _ => false
    | _ => false
#guard records 7 && !records 255

/-- The problem of an obligation that the joined value's recorded bound holds. -/
def bounded : Option Der.Problem :=
  (joined.facts.find? fun f => f.source == .join && f.cond.isEmpty).bind fun f =>
    ObligationProblem.problemOf joined [] [] false f.stated
/-- Whether a literal is a fact of a problem that holds with no condition. -/
def isFact (p : Der.Problem) (l : Der.Lit) : Bool := p.facts.any fun f => f.1.isEmpty && decide (f.2 = l)
-- DER-1 keeps the join's bound and the types' ranges apart from the facts, so
-- they make no join's choice near.
#guard bounded.any fun p => !p.bounds.isEmpty && p.bounds.all fun l => !isFact p l
#guard bounded.any fun p => (p.ranges.any fun r => r.2 == (0, 255)) &&
  p.ranges.all fun r => (ObligationProblem.rangeLits r).all fun l => !isFact p l

/-- A setting whose pair has a truth value and a byte for its first two fields. -/
def flagged : StateSetting :=
  { stSetting with
    field := fun (t : T) f => match t, f with
      | .pair, "lo" => some (0, T.bool)
      | .pair, "hi" => some (1, u8)
      | t, f => tField t f
    partSteps := fun (t : T) => match t with
      | .pair => [(.field "lo", T.bool), (.field "hi", u8), (.field "secret", u64)]
      | t => tPartSteps t }
def flaggedAt : State flagged :=
  (stateAtEntry flagged
    { fn := "f", params := ([("w", T.pair, false)] : List (String × T × Bool)),
      contract := { params := ["w"], result := "result", requires := [], ensures := [] }, ctx := {} }).applyAll
    [.read "vw" "w" []]
/-- An obligation that reads the truth value and the byte of a value known to
have its type. -/
def partsRead : Option Der.Problem :=
  ObligationProblem.problemOf flaggedAt ["vw"] [] false
    (.rel (.truth2 .band (.isV (.field (n "vw") "lo") false "True") (.cmp .le (.field (n "vw") "hi") (l8 7))))
-- The type range of a part an obligation reads is a range too, whatever the type.
#guard partsRead.any fun p => [(0, 1), (0, 255)].all fun b =>
  p.ranges.any fun r => r.2 == b && (ObligationProblem.rangeLits r).all fun l => !isFact p l

end TypeRange

/-! ## A read at entry is not the current one

After a write of `p^`, `p^ <= entry(p^)` need not hold. The derivation reads
the version the referent had at the entry: the clause is derived before the
write and not after it, and the requirement still bounds the entry's read.
Were the current version read for the entry's, the clause would be
`p^ <= p^`, which is derived after any write. -/

namespace EntryRead

def entry : St :=
  stateAtEntry stSetting (sig [("p", T.ref u64, true)] [.rel (.cmp .le (deref "p") (lit 3))])
def after : St := entry.applyAll [.lit "nine" (u 9) u64, .write "p^" [] (.value "nine") "p1"]
def lowered : Stated := .rel (.cmp .le (deref "p") (.entry (deref "p")))

#guard entry.WellFormed && after.WellFormed
#guard !derives after (.holds .localInvariant 0 lowered none)
#guard derives entry (.holds .localInvariant 0 lowered none)
#guard derives after (.holds .localInvariant 0 (.rel (.cmp .le (.entry (deref "p")) (lit 3))) none)
#guard derives after (.holds .localInvariant 0 (.rel (.cmp .le (deref "p") (deref "p"))) none)
#guard derives after (.holds .localInvariant 0 (.rel (.cmp .le (deref "p") (lit 9))) none)
-- The same of a field: `p^.lo <= entry(p^.lo)`.
def field : St := Unnamed.entry.applyAll [.lit "nine" (u 9) u64, .write "p^" [.field "lo"] (.value "nine") "p1"]
def low (t : Term) : Term := .field t "lo"
#guard !derives field (.holds .localInvariant 0 (.rel (.cmp .le (low (deref "p")) (.entry (low (deref "p"))))) none)

end EntryRead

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
    ctx := { params := [("p", T.ref T.pair)], written := ["p"] },
    values := [], refs := [("p", "rs")], result := "br", resultTy := u64, site := "call bump" }

def actsFor (hi : Int) : List (Act stSetting) :=
  [.lit "S" (pairV 1 hi 0) T.pair, .declare "s" "s" "S" "s0", .form "rs" "s" [] (T.ref T.pair) none,
     .declare "r" "r" "rs" "r1"]

def beforeActs := actsFor 8

def before : St := (stateAtEntry stSetting (sig [])).applyAll beforeActs

def after : St := callContinuation stSetting before bumpInfo

def a : ArrivalAt stSetting := arrive [("s", .owned (pairV 7 8 0)), ("r", .ref (pl "s"))]
def v : SValuation := witness a [] [("call bump write 0#0", .owned (pairV 7 8 0)), ("br", o 0)]

def aHi : ArrivalAt stSetting := arrive [("s", .owned (pairV 7 9 0)), ("r", .ref (pl "s"))]
def vHi : SValuation := witness aHi [] [("call bump write 0#0", .owned (pairV 7 9 0)), ("br", o 0)]

def wrong : St := after.setRoot "s" "s0"

-- Keep the former arrival. It satisfies the written postcondition but
-- violates Pair's ordered invariant, which a written parameter carries.
#guard (let old := (stateAtEntry stSetting (sig [])).applyAll (actsFor 2)
        let bad := arrive [("s", .owned (pairV 7 2 0)), ("r", .ref (pl "s"))]
        problems (callContinuation stSetting old bumpInfo) bad
          (witness bad [] [("call bump write 0#0", .owned (pairV 7 2 0)), ("br", o 0)])) ==
  ["the fact call bump invariant 0 (a call) is not true"]
#guard covered after a v
#guard after.facts.any fun f => f.id == "call bump invariant 0" && f.source == .call
#guard after.facts.any fun f => f.id == "call bump postcondition 0" && f.source == .call
#guard contentFails after aHi vHi
#guard contentFails wrong a v
#guard (stateAtEntry stSetting (sig [])).actsFormed beforeActs && bumpInfo.formedIn before
#guard before.WellFormed && after.WellFormed

def prior : ArrivalAt stSetting :=
  { arrive [("s", .owned (pairV 1 8 0)), ("r", .ref (pl "s"))] with history := [rootOf "r"] }

#guard covered before prior (witness prior [])
#guard heldAt stSetting before prior ["r"] && heldAt stSetting after a ["r"]
#guard frameReads stSetting (pointFrame stSetting before (witness prior []) prior) (before.valueReads ["r"])
#guard ((before.singleTarget "rs").bind fun t => placeUnder stSetting before (witness prior []) t.root t.path).any
  fun q => (prior.store.get? q).isSome && (a.store.get? q).isSome

end Bump

/-! ## REL-3 at an exit: the result and a parameter the body set

`f(x: u64) -> u64` with `requires x <= 4` and `ensures result > x`, whose
body sets `x = 10` and returns 5, at its exit from an entry where `x` was 3.
The exit's state covers the arrival, `x`'s root holding 10. The
postcondition reads `x` at entry and the result binder as the returned value
(`exitView`): the exit's view describes the frame of the return, where `x`
is 3 and the result 5, and the one derivation derives the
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

def exitActs : List (Act stSetting) :=
  [.lit "ten" (u 10) u64, .write "x" [] (.value "ten") "x1", .lit "ret" (u 5) u64]

def atExit : St := (stateAtEntry stSetting fSig).applyAll exitActs

def a : ArrivalAt stSetting := { arrive [("x", o 10)] with entry := storeOf [("x", o 3)] }
def v : SValuation := witness a [("entry x", u 3)] []

def retFrame : RelFrame stSetting.toRelSetting :=
  returnFrame stSetting [entryOf "x" u64 (o 3)] (entryOf "result" u64 (o 5)) a.entry a.store a.history

def owed : Obligation := .holds .postcondition 0 post none

/-- The wrong view: the result binder named, `x` read at its current
version. -/
def current : St := atExit.declare "result" "exit result" "ret" "exit result version"

#guard covered atExit a v
#guard frameReads stSetting retFrame owed.rootReads
#guard (modelsProblems (exitView fSig atExit "ret") retFrame (viewValuation atExit (exitView fSig atExit "ret") v)).isEmpty
#guard decideStated stSetting.toRelSetting retFrame post
#guard derives (exitState fSig atExit "ret" owed) owed
#guard !derives atExit owed
#guard (modelsProblems current retFrame v).any (·.startsWith "the root x")
#guard !derives current owed
#guard (stateAtEntry stSetting fSig).actsFormed exitActs && atExit.WellFormed
#guard (exitView fSig atExit "ret").WellFormed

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

/-- The valuations: the returned value `ret` a `Branch` or a `Jump`, and no
root placed, the frame's stores holding none of the view's roots. -/
def v : SValuation :=
  { base := fun _ => none, own := fun x => if x == "ret" then some (.owned (branch 4 6)) else none,
    took := fun _ => none, place := fun _ => none }
def vJump : SValuation := { v with own := fun x => if x == "ret" then some (.owned (jump 4)) else none }

/-- The wrong state: each binder read from the other field. -/
def wrong : St :=
  (exitView rSig atExit "ret").onRoute "ret" "Branch" [{ field := "c", bound := "bt" }, { field := "t", bound := "bc" }]
    "exit route 0"

#guard (modelsProblems onBranch (frame (branch 4 6) 4 6) v).isEmpty
#guard frameReads stSetting (frame (branch 4 6) 4 6) rBody.rootReads
#guard valueOf onBranch v "exit route 0 bt" == some 4 && valueOf onBranch v "exit route 0 bc" == some 6
#guard onBranch.names.lookup "bt" == some "exit route 0 root bt"
#guard onBranch.facts.any fun f => f.id == "exit route 0" && f.stated.names == ["ret"]
#guard (modelsProblems onBranch (frame (jump 4) 4 6) vJump).any (·.startsWith "the fact")
#guard (modelsProblems wrong (frame (branch 4 6) 4 6) v).any (·.startsWith "the root")
#guard !(exitState rSig atExit "ret" (.holds .postcondition 0 rBody none)).facts.any (·.id == "exit route 0")
#guard (routeState stSetting (sig []) T.insn (some "Branch") []).facts.any fun f => f.id == "route"
#guard atExit.WellFormed && onBranch.WellFormed

end OnRoute

/-! ## The statements the proof pieces take of one another

Each statement of `StateStatements.lean` that one piece of part L8's proofs
proves and others take as a premise, decided at one instance on the probes
above where its hypotheses hold, and at one where a hypothesis is dropped
and its conclusion fails. -/

namespace Interfaces

/-- For a join input, check the witnesses of `ExtendsWhere`: an old
condition can acquire the selected input literal. Other transfers must
preserve the condition and the carried forms (`Extends`). -/
def extendsB (st st' : St) (j : String := "") (i : Nat := 0) : Bool :=
  let lit : Cond := if j.isEmpty then [] else [{ join := j, input := i }]
  st.nodes.all (fun n => st'.nodes.any (SNode.same n)) &&
    st.facts.all (fun f => st'.facts.any fun f' =>
      f'.stated.same f.stated && f'.source == f.source && f'.route == f.route && (f'.cond == f.cond || f'.cond == lit ++ f.cond)) &&
    st.joins.all (fun e => st'.joins.any fun e' => e'.2 == e.2 && (e'.1 == e.1 || e'.1 == lit ++ e.1)) &&
    (!j.isEmpty || st.carried.all fun c => st'.carried.any fun d => c.id == d.id && c.rel.same d.rel)

/-! ### `TransfersExtend` -/

-- The entry states of a function of values and of one with a reference
-- parameter are well formed; an act, `valuesFor`, a header, a call's
-- continuation and a join's input each extend the state and keep it well
-- formed.
#guard Exchange.entry.WellFormed && Unnamed.entry.WellFormed
#guard extendsB Exchange.entry (Exchange.entry.perform (.read "va" "a" [])) &&
  (Exchange.entry.perform (.read "va" "a" [])).WellFormed
#guard
  let (t, m) := Exchange.swapped.valuesFor ["a", "s"]
  extendsB Exchange.swapped t && t.WellFormed && t.sameFormals Exchange.swapped &&
    decide (m.inputs.map (·.name)).Nodup && m.inputs.all fun i => !Exchange.swapped.has i.name
#guard extendsB F3.entering F3.hdr && F3.hdr.WellFormed
#guard extendsB F4.afterH (callContinuation stSetting F4.afterH F4.fInfo) &&
  (callContinuation stSetting F4.afterH F4.fInfo).WellFormed
#guard extendsB S2.onE S2.joined "J" 0 && extendsB S2.offE S2.joined "J" 1
#guard
  let inv : LocalInvariant := ⟨"limit", .cmp .le (n "x") (lit 10), none, 0⟩
  let t := J1.joined.localInvariant derives inv "local limit"
  extendsB J1.joined t && t.WellFormed && t.facts.any (·.id == "local limit")
-- An ordinary transfer cannot drop the form that J1's join carried.
#guard !extendsB J1.joined { J1.joined with carried := [] }
-- With `Act.formedIn` dropped, a branch on a name that is no value leaves a
-- state that is not well formed.
#guard !(Act.branch "k" true "s" : Act stSetting).formedIn ({} : St)
#guard !(({} : St).perform (.branch "k" true "s")).WellFormed

/-! ### `ReadMapMeans` -/

def lenA : Stated := .rel (.cmp .ge (len (n "a")) (lit 3))

/-- The read map of the exchange's names, the frame of the names it reads at
its arrival, and the frame of its values. -/
def swapMap (xs : List String) : St × ReadMap :=
  Exchange.swapped.valuesFor xs (requests := some lenA.readUses)
def pointF : RelFrame stSetting.toRelSetting := pointFrame stSetting Exchange.swapped Exchange.v Exchange.a
def valuesF (xs : List String) : RelFrame stSetting.toRelSetting :=
  frameOf stSetting (swapMap xs).1 (evalAll stSetting Exchange.v (swapMap xs).1) Exchange.a.entry Exchange.a.store
    Exchange.a.history

def swapReads := (swapMap ["a", "s"]).2
def mappedFrame := valuesF ["a", "s"]
def useA : ReadUse := ⟨[], "a", len (n "a"), none⟩
-- Change only the contents of the mapped array, keeping its name and type.
def shorter : RelFrame stSetting.toRelSetting :=
  { mappedFrame with roots := mappedFrame.roots.map fun e =>
      if swapReads.name "a" == some e.name then { e with held := .owned (arrV [1, 2]) } else e }

#guard (statedFailure setting { params := [("a", T.arr u64)] } .requirement lenA).isNone
#guard decideStated setting pointF lenA
#guard (lenA.checkedValues stSetting swapReads).any fun body =>
  decideStated setting mappedFrame body && !decideStated setting shorter body

example : ReadMapAgrees stSetting swapReads lenA pointF mappedFrame := by
  refine ⟨rfl, rfl, ?_⟩
  intro u hu
  change u ∈ [useA] at hu
  obtain rfl := List.mem_singleton.mp hu
  exact ⟨entryOf "a" (T.arr u64) (.owned (arrV [1, 2, 3])),
    entryOf "v entry s" (T.arr u64) (.owned (arrV [1, 2, 3])), rfl, rfl, rfl, rfl, rfl⟩

example : ¬ ReadMapAgrees stSetting swapReads lenA pointF shorter := by
  intro agrees
  have h := agrees.2.2 useA (List.mem_singleton.mpr rfl)
  have name : swapReads.name "a" = some "v entry s" := rfl
  simp only [ReadUse.Agrees, useA, ReadUse.mapped, name] at h
  obtain ⟨x, y, hx, hy, eq, _⟩ := h
  have src : pointF.lookup "a" = some (entryOf "a" (T.arr u64) (.owned (arrV [1, 2, 3]))) := rfl
  have dst : shorter.lookup "v entry s" =
      some (entryOf "v entry s" (T.arr u64) (.owned (arrV [1, 2]))) := rfl
  obtain rfl := Option.some.inj (hx.symm.trans src)
  obtain rfl := Option.some.inj (hy.symm.trans dst)
  have bad := congrArg (fun h : Held => h.same (.owned (arrV [1, 2]))) eq
  change true = false at bad
  contradiction

-- An omitted name fails earlier, at the rewrite itself.
def aBeyondS : Stated := .rel (.cmp .ge (len (n "a")) (len (n "s")))

#guard ((swapMap ["a"]).2.name "s").isNone
#guard (aBeyondS.checkedValues stSetting (swapMap ["a"]).2).isNone
#guard decideStated stSetting.toRelSetting pointF aBeyondS
#guard !decideStated stSetting.toRelSetting (valuesF ["a"]) (aBeyondS.toValues (swapMap ["a"]).2)

/-! ### `ValuesForCovered` -/

/-- Whether the reads `valuesFor` makes keep an arrival covered, and each
name it maps reads the content its root's version has. -/
def valuesForHolds (st : St) (xs : List String) (a : ArrivalAt stSetting) (v : SValuation) : Bool :=
  let us := xs.map fun x => (⟨[], x, n x, none⟩ : ReadUse)
  let (st', m) := st.valuesFor xs (requests := some us)
  let f := pointFrame stSetting st v a
  let memo := evalAll stSetting v st'
  let g := frameOf stSetting st' memo a.entry a.store a.history
  covered st' a v && us.all fun u =>
    match u.mapped m, (st.names.lookup u.root).bind st.rootVer, f.lookup u.root with
    | some y, some ver, some e =>
      typedHeld stSetting e.held e.ty && (st.tyOf ver).any (stSetting.sameTy e.ty) &&
        sameHeld (contentIn memo y) (contentIn (evalAll stSetting v st) ver) &&
        (g.lookup y).any fun e' =>
          e'.held.same e.held && stSetting.sameTy e'.ty e.ty &&
          (st'.tyOf y).any (stSetting.sameTy e'.ty) && sameHeld (contentIn memo y) (some e'.held)
    | _, _, _ => false

#guard heldAt stSetting Exchange.swapped Exchange.a ["a", "s"]
#guard frameReads stSetting (pointFrame stSetting Exchange.swapped Exchange.v Exchange.a)
  (Exchange.swapped.valueReads ["a", "s"])
#guard valuesForHolds Exchange.swapped ["a", "s"] Exchange.a Exchange.v
-- The requested names of this probe must each receive a mapping.
#guard !valuesForHolds Exchange.swapped ["a", "absent"] Exchange.a Exchange.v
-- With `State.WellFormed` dropped: a literal of the name `valuesFor` gives
-- the read of `a`'s version is what the map maps `a` to.
def readName : String := ((Exchange.entry.valuesFor ["a"]).2.name "a").getD ""
def taken : St := Exchange.entry.applyAll [.lit readName (arrV [9]) (T.arr u64)]

#guard readName != "" && !Exchange.entry.has readName
#guard covered taken Exchange.a0 Exchange.v && heldAt stSetting taken Exchange.a0 ["a"]
#guard !taken.WellFormed
#guard !valuesForHolds taken ["a"] Exchange.a0 Exchange.v

/-! ### `ValueActsCovered` -/

#guard (Act.read "va" "a" [] : Act stSetting).formedIn Exchange.entry
#guard covered Exchange.entry Exchange.a0 Exchange.v
#guard covered (Exchange.entry.perform (.read "va" "a" [])) Exchange.a0 Exchange.v
example : ActOutput Exchange.entry (.read "va" "a" []) Exchange.v Exchange.v :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩
-- With `Act.formedIn` dropped, a row's result named by a literal of the
-- state gives the row's result fact, `c == 1 + 2`, of that literal, 7.
def lits : St := Exchange.entry.applyAll [.lit "one" (u 1) u64, .lit "two" (u 2) u64, .lit "c" (u 7) u64]

#guard covered lits Exchange.a0 Exchange.v
#guard !(Act.row "c" "+" ["one", "two"] u64 : Act stSetting).formedIn lits
#guard factFails (lits.perform (.row "c" "+" ["one", "two"] u64)) Exchange.a0 Exchange.v

/-! ### `EdgeActsCovered` -/

def aB : ArrivalAt stSetting :=
  arrive [("x", o 5), ("y", o 9), ("s", .owned (pairV 1 0 0)), ("t", .owned (pairV 1 0 0))]
def vB : SValuation := witness aB [("entry x", u 5), ("entry y", u 9)]

#guard covered S2.built aB vB
#guard (Act.branch "lt" true "e" : Act stSetting).formedIn S2.built
#guard covered (S2.built.perform (.branch "lt" true "e")) aB vB
example : ActOutput S2.built (.branch "lt" true "e") vB vB :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩
-- With `Act.formedIn` dropped, a binding that declares the root `a` anew
-- places it where the activation's entry store holds nothing, while its
-- version at entry has a content.
def withVa : St := Exchange.entry.perform (.read "va" "a" [])
def aMoved : ArrivalAt stSetting :=
  { Exchange.a0 with store := (Exchange.a0.store.put (pl "a2") (some (.owned (arrV [1, 2])))).getD Exchange.a0.store,
                     place := fun r => if r == "a" then some (pl "a2") else Exchange.a0.place r }
def vMoved : SValuation := { Exchange.v with place := aMoved.place }

#guard covered withVa Exchange.a0 Exchange.v
#guard !(Act.declare "z" "a" "va" "z0" : Act stSetting).formedIn withVa
#guard (problems (withVa.perform (.declare "z" "a" "va" "z0")) aMoved vMoved).any
  (·.startsWith "the root a did not hold")

end Interfaces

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

/-- The reading the specification left open: the second statement's state keeps the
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
