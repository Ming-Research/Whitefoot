import Fixtures.StateCounterexamples

/-!
# Probes of the bounds a join records of the parts of its joined values

`#guard`s over `join` (STATE-4) at small states: a payload's bound is under
the variant that has the payload, and is over the inputs whose value may hold
it; two fields of one value keep a relation between them; a container's own
length keeps a bound by a value of the fork, which a plain integer does not;
and where an input passes one value for two parts, the first of them in the
order of the fields stands for it in another part's form. A lowered ceiling
leaves the parts after it without a bound. The payload's
bound recorded without its variant is a state that does not cover an arrival
whose value holds another variant.

The theory step of this setting gives a form the least bound that one given
relation over the same atoms states, which is exact for every set of
relations below; the interval stand-in of `Whitefoot/IntervalTheory.lean`
gives a difference of two values the bound of their ranges alone.
-/

namespace JoinPartBounds

open Kernel RelProbe StateProbe StateCounter

/-- The least bound one of the relations states of a form's atoms. -/
def supOf (fs : List Rel) (F : Term) : Option Int :=
  (Term.lin setting F).bind fun l =>
    (fs.flatMap (Rel.asBounds setting)).foldl (fun (acc : Option Int) b =>
      if b.sameAtoms l then some (match acc with
        | some c => min c (l.k - b.k)
        | none => l.k - b.k)
      else acc) none

/-- What each bound below reads is among the first 512 of its type. -/
def px : StateSetting := cxWith tRowCmp (fun _ => false) supOf

abbrev Px := State px

def pSig (params : List (String × T × Bool)) : EntrySig px :=
  { fn := "f", params, contract := { params := params.map (·.1), result := "result", requires := [], ensures := [] },
    ctx := {} }

def arriveAt (xs : List (String × Held)) (input : Nat) : ArrivalAt px :=
  { store := storeOf xs, entry := storeOf xs, history := ([] : List Root), place := fun r => some (pl r),
    took := fun j => if j == "J" then some input else none }

def supply (a : ArrivalAt px) (base : List (String × Owned)) (own : List (String × Held)) : SValuation :=
  { base := fun x => base.lookup x, own := fun x => own.lookup x, took := a.took, place := a.place }

def problemsAt (st : Px) (a : ArrivalAt px) (v : SValuation) : List String :=
  (checkCovers px st a v (fun _ => "")).problems

/-- The bound a join recorded of a form, under the given variant of a value or
with no condition. -/
def boundOf (st : Px) (terms : List (Term × Int)) (route : Option (String × String)) : Option Int :=
  st.facts.findSome? fun f =>
    match f.stated with
    | .rel (.cmp .le t (.lit _ _ c)) =>
      if f.source == .join && f.route == route && f.cond.isEmpty &&
          (Term.lin setting t).any (fun l => l.sameAtoms { terms }) then some c
      else none
    | _ => none

def fork0 : Px := stateAtEntry px (pSig [])

/-! ## A payload's bound is under its variant -/

namespace Payload

def field (x : String) : Term := .payload (n x) "Branch" "t"

/-- An input whose `s` is a result `r` with `ensures when Branch(t): t <= hi`,
and `t >= 1`. -/
def bounded (r ver : String) (hi : Int) : Px :=
  (((fork0.addValue r .own T.insn).addRead (r ++ " high") [] (.rel (.cmp .le (field r) (lit hi))) .call
    (some (r, "Branch"))).addRead (r ++ " low") [] (.rel (.cmp .ge (field r) (lit 1))) .call
    (some (r, "Branch"))).declare "s" "s" r ver

/-- An input whose `s` is a result of which nothing is stated. -/
def unbounded : Px := (fork0.addValue "r2" .own T.insn).declare "s" "s" "r2" "s2"

/-- An input that builds `s` as `Jump`. -/
def built : Px := fork0.applyAll
  [.lit "one" (u 1) u64, .construct "j" 0 [(.payload "Jump" "t", "one")] T.insn, .declare "s" "s" "j" "s3"]

def joined : Px := join px "J" fork0 [bounded "r0" "s0" 7, bounded "r1" "s1" 5, built]
def whole : String := (joined.valueOf "J s").getD ""

#guard joinFormed "J" fork0 [bounded "r0" "s0" 7, bounded "r1" "s1" 5, built] && joined.WellFormed
#guard boundOf joined [(field whole, 1)] (some (whole, "Branch")) == some 7
#guard boundOf joined [(field whole, -1)] (some (whole, "Branch")) == some (-1)
#guard boundOf joined [(field whole, 1)] none == none
-- An input that may hold the variant and has no bound leaves the form none.
#guard
  let st := join px "J" fork0 [bounded "r0" "s0" 7, unbounded]
  boundOf st [(field ((st.valueOf "J s").getD ""), 1)] (some ((st.valueOf "J s").getD "", "Branch")) == none

def aBranch : ArrivalAt px := arriveAt [("s", .owned (branch 7 9))] 0
def vBranch : SValuation := supply aBranch [] [("r0", .owned (branch 7 9)), ("r1", .owned (branch 5 9))]
def aJump : ArrivalAt px := arriveAt [("s", .owned (jump 1))] 2
def vJump : SValuation := supply aJump [] [("r0", .owned (branch 7 9)), ("r1", .owned (branch 5 9))]

#guard problemsAt joined aBranch vBranch == []
#guard problemsAt joined aJump vJump == []

/-- The bound recorded without its variant. -/
def wrong : Px := joined.addFact "unrouted" [] (.rel (.cmp .le (field whole) (lit 7))) .join

#guard problemsAt wrong aBranch vBranch == []
#guard (problemsAt wrong aJump vJump).any (·.startsWith "the fact unrouted")

end Payload

/-! ## Two fields of one value -/

namespace Pair

/-- An input whose `s` has its two fields read, ordered where `ordered`. -/
def input (p ver : String) (ordered : Bool) : Px :=
  let st := fork0.applyAll [.own p T.pair, .declare "s" "s" p ver, .read (p ++ "lo") "s" [.field "lo"],
    .read (p ++ "hi") "s" [.field "hi"]]
  if ordered then st.addRead (p ++ " ordered") [] (.rel (.cmp .le (n (p ++ "lo")) (n (p ++ "hi")))) .call else st

def joinedOf (second : Bool) : Px := join px "J" fork0 [input "p0" "s0" true, input "p1" "s1" second]

/-- The bound of `lo - hi` at the join. -/
def order (st : Px) : Option Int := do
  let lo ← st.partAt? "J s" ([.field "lo"], none)
  let hi ← st.partAt? "J s" ([.field "hi"], none)
  boundOf st [(n lo, 1), (n hi, -1)] none

#guard joinFormed "J" fork0 [input "p0" "s0" true, input "p1" "s1" true] && (joinedOf true).WellFormed
#guard order (joinedOf true) == some 0
#guard order (joinedOf false) == none

def a : ArrivalAt px := arriveAt [("s", .owned (pairV 3 3 0))] 1
def v : SValuation := supply a [] [("p0", .owned (pairV 1 2 0)), ("p1", .owned (pairV 3 3 0))]

#guard problemsAt (joinedOf true) a v == []

end Pair

/-! ## Which part stands for a value that two parts pass -/

namespace Twice

/-- An input that passes `e` for the parts `v1` and `v2`, and `g` for `w1`
and `w2`, and states `e <= g`. -/
def st : Px :=
  ((fork0.addValue "e" .own u64).addValue "g" .own u64).addRead "ordered" [] (.rel (.cmp .le (n "e") (n "g"))) .call

def forms : List PartForm :=
  oncePart (partForms px fork0 st (fun _ => true) [("e", "v1"), ("e", "v2"), ("g", "w1"), ("g", "w2")] [])

def has (x y : String) : Bool :=
  forms.any fun f => f.route.isNone && f.F.sameAtoms { terms := [(n x, 1), (n y, -1)] }

-- Each part has a form with the other field's first part, and `v2 - w2`,
-- which names two parts that are not the first, is no form.
#guard has "v1" "w1" && has "v2" "w1" && has "v1" "w2" && !has "v2" "w2"
#guard (forms.filter fun f => f.F.terms.length == 2).length == 3

def lo : PartKey := ([.field "lo"], none)
def hi : PartKey := ([.field "hi"], none)

-- The parts are in the order of the fields as declared.
#guard [hi, lo].foldr (insertPart px T.pair) [] == [lo, hi]
#guard [lo, hi].foldr (insertPart px T.pair) [] == [lo, hi]

end Twice

/-! ## A container's own length below a parameter -/

namespace Length

def atFork : Px := (stateAtEntry px (pSig [("count", u64, false)])).applyAll [.read "vc" "count" []]

/-- An input whose `w` is a delivered container, with its length read and at
most `count`. -/
def input (w ver : String) : Px :=
  ((atFork.applyAll [.own w (T.arr u64), .declare "w" "w" w ver]).measureOf (w ++ "len") w "len").addRead
    (w ++ " bounded") [] (.rel (.cmp .le (n (w ++ "len")) (n "vc"))) .call

def joined : Px := join px "J" atFork [input "c0" "w0", input "c1" "w1"]
def length : String := (joined.measureAt? "J w" [] "len").getD ""

#guard joinFormed "J" atFork [input "c0" "w0", input "c1" "w1"] && joined.WellFormed
#guard boundOf joined [(n length, 1), (.name (atFork.canon "vc"), -1)] none == some 0

def a : ArrivalAt px := arriveAt [("count", o 2), ("w", .owned (arrV [4, 5]))] 0
def v : SValuation :=
  supply a [("entry count", u 2)] [("c0", .owned (arrV [4, 5])), ("c1", .owned (arrV [4]))]

#guard problemsAt joined a v == []
#guard (problemsAt (joined.addFact "strict" [] (.rel (.cmp .lt (n length) (.name (atFork.canon "vc")))) .join) a v).any
  (·.startsWith "the fact strict")

/-- An input whose `x` is an integer that is at most `count`. -/
def plain (x ver : String) : Px :=
  ((atFork.applyAll [.own x u64, .declare "x" "x" x ver]).addRead (x ++ " bounded") []
    (.rel (.cmp .le (n x) (n "vc"))) .call)

-- An integer that is no part of a value has no relative form.
#guard
  let st := join px "J" atFork [plain "x0" "x1", plain "x2" "x3"]
  (st.valueOf "J x").any fun x => boundOf st [(n x, 1), (.name (atFork.canon "vc"), -1)] none == none

end Length

/-! ## The parts past the ceiling -/

namespace Ceiling

/-- The setting, a join bounding the first `k` integers and measures of a
joined value's type. -/
def upTo (k : Nat) : StateSetting := { px with partCeiling := k }

def sig (k : Nat) : EntrySig (upTo k) :=
  { fn := "f", params := [("i", u64, false)],
    contract := { params := ["i"], result := "result", requires := [], ensures := [] },
    ctx := {} }

def atFork (k : Nat) : State (upTo k) := (stateAtEntry (upTo k) (sig k)).applyAll [.read "vi" "i" []]

/-- An input whose `s` has its first two fields read, and whose `g` has the
length of its row at `i` read, each with a bound. -/
def input (k : Nat) (p : String) (lo hi row : Int) : State (upTo k) :=
  let st := ((atFork k).applyAll [.own p T.pair, .declare "s" "s" p (p ++ "s"), .read (p ++ "lo") "s" [.field "lo"],
    .read (p ++ "hi") "s" [.field "hi"], .own (p ++ "g") (T.arr (T.arr u64)), .declare "g" "g" (p ++ "g") (p ++ "gs"),
    .read (p ++ "row") "g" [.index "vi"]]).measureOf (p ++ "len") (p ++ "row") "len"
  ((st.addRead (p ++ " lo") [] (.rel (.cmp .le (n (p ++ "lo")) (lit lo))) .call).addRead (p ++ " hi") []
    (.rel (.cmp .le (n (p ++ "hi")) (lit hi))) .call).addRead (p ++ " row") []
    (.rel (.cmp .le (n (p ++ "len")) (lit row))) .call

def joined (k : Nat) : State (upTo k) := join (upTo k) "J" (atFork k) [input k "p0" 3 7 4, input k "p1" 5 2 6]

/-- The bound the join recorded of `lo`, of `hi` and of the row's length. -/
def bounds (k : Nat) : List (Option Int) :=
  let st := joined k
  let boundOf := fun (x : String) => st.facts.findSome? fun f =>
    match f.stated with
    | .rel (.cmp .le t (.lit _ _ c)) =>
      if f.source == .join && f.route.isNone && f.cond.isEmpty &&
          (Term.lin setting t).any (fun l => l.sameAtoms { terms := [(n x, 1)] }) then some c
      else none
    | _ => none
  let index := (atFork k).canon "vi"
  [(st.partAt? "J s" ([.field "lo"], none)).bind boundOf, (st.partAt? "J s" ([.field "hi"], none)).bind boundOf,
    (st.measureAt? "J g" [.index index] "len").bind boundOf]

#guard joinFormed "J" (atFork 1) [input 1 "p0" 3 7 4, input 1 "p1" 5 2 6] && (joined 1).WellFormed
#guard bounds 2 == [some 5, some 7, some 6]
-- `lo` is at the last place a join bounds and `hi` at the next, while a
-- measure below a subscript has its bound at any ceiling.
#guard bounds 1 == [some 5, none, some 6]
#guard bounds 0 == [none, none, some 6]
-- The rule's ceiling, and the places of a type's parts: those of an enum's
-- payloads follow each other in the order of the variants.
#guard px.partCeiling == 512
#guard px.partPlace false T.insn [.payload "Branch" "c"] none == some 2
#guard px.partPlace false T.pair [.field "hi"] none == some 1
#guard px.partPlace false (T.arr u64) [] (some "len") == some 0

end Ceiling

end JoinPartBounds
