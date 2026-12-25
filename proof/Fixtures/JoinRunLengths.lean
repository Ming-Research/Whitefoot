import Fixtures.JoinPartBounds

/-!
# Probes of the length of a joined run reference

`#guard`s over `join` (STATE-4) where the inputs bind a reference to a run
again. `p` and `q` start as the run of the first `n` elements of `xs`; one join
binds `p` to another run in each of its inputs, a later one binds `q`. Where
every input states that its run is at least `n` long, the join states it of the
joined length, and the sum of the two lengths is at least `n + n`. An input that
states nothing of its run leaves the length without that bound, and a length
that no input names is no place of the join.

The theory step of this setting adds bounds of two or more values to a
relation while each shortens the sum, so it finds the contradiction of two
such bounds with a bound of their sum, which the interval stand-in of
`Whitefoot/IntervalTheory.lean` does not. Its least bound of a form is the one
`JoinPartBounds.lean` uses.
-/

namespace JoinRunLengths

open Kernel RelProbe StateProbe StateCounter

/-- Whether the first relation's bounds with the others' sum to a positive
constant that is at most 0. -/
def contraBySum : List Rel → Bool
  | [] => false
  | r :: rs =>
    let bounds := (rs.flatMap (Rel.asBounds setting)).filter (·.terms.length > 1)
    (Rel.asBounds setting r).any fun l =>
      let e := bounds.foldl (fun (e : Lin) b =>
        if (Lin.plus e b).terms.length < e.terms.length then Lin.plus e b else e) l
      e.terms.isEmpty && decide (e.k > 0)

def rx : StateSetting := cxWith tRowCmp contraBySum JoinPartBounds.supOf

abbrev Rx := State rx

def refTy : T := .ref (.arr u64)

/-- The formation of a reference to the elements of `xs` from 0 up to `hi`. -/
def run (r hi : String) : Act rx :=
  .formRange r (r ++ " len") "xs" [] refTy (.interval .contiguous "zero" hi none) (n hi)

def entrySig : EntrySig rx :=
  { fn := "f", params := [("n", u64, false), ("a", u64, false), ("b", u64, false)],
    contract := { params := ["n", "a", "b"], result := "result", requires := [], ensures := [] }, ctx := {} }

def startActs : List (Act rx) :=
  [.own "data" (.arr u64), .declare "xs" "xs" "data" "xs0", .lit "zero" (u 0) u64, .read "vn" "n" [],
    .read "va" "a" [], .read "vb" "b" [], run "w" "vn", .declare "p" "p" "w" "p0", .declare "q" "q" "w" "q0"]

def start : Rx := (stateAtEntry rx entrySig).applyAll startActs

def bindActs (x r hi : String) : List (Act rx) := [run r hi, .write x [] (.value r) (r ++ " " ++ x)]

/-- An input that binds `x` to a run up to `hi`, and states that the run is at
least `n` long where `long`. -/
def bindTo (st : Rx) (x r hi : String) (long : Bool) : Rx :=
  let st := st.applyAll (bindActs x r hi)
  if long then st.addRead (r ++ " long") [] (.rel (.cmp .le (n "vn") (n (r ++ " len")))) .call else st

def firstInputs (long : Bool) : List Rx := [bindTo start "p" "r1" "va" true, bindTo start "p" "r2" "vb" long]
def first (long : Bool) : Rx := join rx "J" start (firstInputs long)

def secondInputs (pLong qLong : Bool) : List Rx :=
  [bindTo (first pLong) "q" "r3" "va" true, bindTo (first pLong) "q" "r4" "vb" qLong]
def second (pLong qLong : Bool) : Rx := join rx "K" (first pLong) (secondInputs pLong qLong)

/-- `let lp = p^.len` and `let lq = q^.len` after the joins. -/
def lengthActs : List (Act rx) :=
  [.read "vp" "p" [], .lengthOf "len p" "vp", .declare "lp" "lp" "len p" "lp0",
    .read "vq" "q" [], .lengthOf "len q" "vq", .declare "lq" "lq" "len q" "lq0"]

def after (pLong qLong : Bool) : Rx := (second pLong qLong).applyAll lengthActs

/-- The greatest `n - x` the join states of a joined length `x`. -/
def boundOf (st : Rx) (x : String) : Option Int :=
  st.facts.findSome? fun f =>
    match f.stated with
    | .rel (.cmp .le t (.lit _ _ c)) =>
      if f.source == .join && f.route.isNone && f.cond.isEmpty &&
          (Term.lin setting t).any (fun l => l.sameAtoms { terms := [(n "vn", 1), (n x, -1)] }) then some c
      else none
    | _ => none

/-- Whether `n + n <= lp + lq` is derived. -/
def sumDerived (st : Rx) : Bool :=
  IntervalTheory.derives rx st
    (.holds .localInvariant 0 (.rel (.cmp .le (.add (n "n") (n "n")) (.add (n "lp") (n "lq")))) none)

#guard start.WellFormed && (first true).WellFormed && (second true true).WellFormed && (after true true).WellFormed
#guard joinFormed "J" start (firstInputs true) && joinFormed "K" (first true) (secondInputs true true)
#guard (stateAtEntry rx entrySig).actsFormed startActs && start.actsFormed (bindActs "p" "r1" "va")
#guard (second true true).actsFormed lengthActs
#guard (first true).extentOf? "J p" == some "J p value.len" && (after true true).canon "len p" == "J p value.len"
#guard (second true true).extentOf? "K q" == some "K q value.len"
#guard boundOf (first true) "J p value.len" == some 0 && boundOf (second true true) "K q value.len" == some 0
#guard sumDerived (after true true)

/-! ## An input that states nothing of its run -/

#guard (first false).extentOf? "J p" == some "J p value.len" && boundOf (first false) "J p value.len" == none
#guard !sumDerived (after false true)
#guard boundOf (second true false) "K q value.len" == none && !sumDerived (after true false)

/-! ## A length that some or no input names -/

/-- An input that binds `p` to a reference whose length it does not name. -/
def unnamed (r : String) : Rx := start.applyAll [.own r refTy, .write "p" [] (.value r) (r ++ " p")]

/-- Whether the join gives `p` a joined value. -/
def places (inputs : List Rx) : Bool := ((join rx "J" start inputs).valueOf "J p").isSome

#guard places (firstInputs true)
#guard joinFormed "J" start [unnamed "s1", unnamed "s2"] && !places [unnamed "s1", unnamed "s2"]
#guard !places [bindTo start "p" "r1" "va" true, unnamed "s2"]

/-! ## An arrival

`n` and `a` are 1 and `b` is 2, and the arrival took the first input of `J` and
the second of `K`. -/

def elements (k : Nat) : Held :=
  .range (pl "xs") ((List.range k).map fun i => (pl "xs").below [Layout.slots, i])

def a : ArrivalAt rx :=
  let store := storeOf [("n", o 1), ("a", o 1), ("b", o 2), ("xs", .owned (arrV [5, 6, 7])), ("p", elements 1),
    ("q", elements 2), ("lp", o 1), ("lq", o 2)]
  { store, entry := store, history := ([] : List Root), place := fun r => some (pl r),
    took := fun j => if j == "J" then some 0 else if j == "K" then some 1 else none }

def v : SValuation :=
  { base := fun x => [("entry n", u 1), ("entry a", u 1), ("entry b", u 2)].lookup x,
    own := fun x => [("data", Held.owned (arrV [5, 6, 7])), ("w", elements 1), ("r1", elements 1), ("r2", elements 2),
      ("r3", elements 1), ("r4", elements 2)].lookup x,
    took := a.took, place := a.place }

def problems (st : Rx) : List String := (checkCovers rx st a v (fun _ => "")).problems

#guard problems (after true true) == []

/-- A state that says the joined run is longer than `n`. -/
def wrong : Rx := (after true true).addFact "longer" [] (.rel (.cmp .lt (n "vn") (n "J p value.len"))) .join

#guard (problems wrong).any (·.startsWith "the fact longer")

end JoinRunLengths
