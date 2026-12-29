import Fixtures.StateCounterexamples

/-!
# What the inputs of a loop's header and of a join keep (part L8)

The header takes the version of a formal's referent the loop does not write,
and every node, from the state on entering the loop. Its write list says what
the loop writes. So `Into.formedIn` asks each next-header input for the same
version of each such referent and for the entering state's nodes, and the
entering state for each referent's root. The inputs here differ from a formed
one in one of the three alone, and all of them meet `HeaderInfo.formedIn`.

It also asks that the state before a header or a join has each root the state
there has, since an arrival is compared with the machine at every root of the
state at its point (`Reader.ValidIn`): the root of a counted binder on entering
the loop (`BinderInputs`), and, of an input the join leaves out, the roots its
other inputs share (`LeftOutInputs`).
-/

namespace StateCounter

open Kernel RelProbe StateProbe

namespace HeaderInputs

/-- The loop writes the referent of `p` alone. -/
def h : HeaderInfo := { name := "L", writes := [("p^", { path := [] })] }
def entry : Cx := stateAtEntry cx (sigOf [("p", T.ref u64, true), ("q", T.ref u64, true)])
def entering : Cx := entry.applyAll [.lit "k" (u 1) u64]
def body : List (Act cx) := [.lit "two" (u 2) u64, .write "p^" [] (.value "two") "w1"]
/-- A turn of the loop that writes the referent of `p`. -/
def kept : Cx := (header cx never entering h).applyAll body
/-- The turn writes the referent of `q` too, which the write list leaves out. -/
def rewritten : Cx := kept.applyAll [.write "q^" [] (.value "two") "w2"]
/-- The input has not the value `k` of the entering state. -/
def lost : Cx := (header cx never entry h).applyAll body

/-- An entering state without the root of `q`'s referent, and a turn from it
that writes the referent of `p`. -/
def unrooted : Cx := { entering with roots := entering.roots.filter (·.1 != "q^") }
def unrootedTurn : Cx :=
  (header cx never unrooted h).applyAll [.lit "two" (u 2) u64, .write "p^" [] (.value "two") "w1"]

def formedFrom (from_ next : Cx) : Bool :=
  Into.formedIn never (fun _ => some from_) [next] (.header 0 [] h : Into cx Nat)
def formed (next : Cx) : Bool := formedFrom entering next

#guard entering.WellFormed
#guard kept.WellFormed
#guard rewritten.WellFormed
#guard lost.WellFormed
#guard (entering.formal? "p^").isSome && (entering.formal? "q^").isSome
#guard kept.rootVer "p^" != entering.rootVer "p^" && rewritten.rootVer "q^" != entering.rootVer "q^"
#guard entering.has "k" && kept.has "k" && !lost.has "k"
#guard [kept, rewritten, lost].all fun next => h.formedIn entering [next]
#guard formed kept
#guard !formed rewritten
#guard !formed lost
#guard unrooted.WellFormed && unrootedTurn.WellFormed && h.formedIn unrooted [unrootedTurn]
#guard (unrooted.known.any (·.1 == "q^")) && !formedFrom unrooted unrootedTurn

end HeaderInputs

/-! ## The roots of the referents at a join

A state that knows a reference parameter's referent has its root: the two
leave scope together (`State.leave`). An input that lost the root alone would
give a join whose state reads the other referents beside fewer parameters
than an arrival by another input does. `joinFormed` alone admits it. -/
namespace JoinInputs

open HeaderInputs (entering unrooted)

def formed (inputs : List Cx) : Bool :=
  Into.formedIn never (fun i => if i = 0 then some entering else inputs[i - 1]?) []
    (.join "J" 0 ((List.range inputs.length).map fun i => (i + 1, [])) : Into cx Nat)

#guard joinFormed "J" entering [entering, entering] && joinFormed "J" entering [entering, unrooted]
#guard formed [entering, entering]
#guard !formed [entering, unrooted]

/-- Both inputs encountered the same earlier join. Only one required
another branch to get there. The fork itself has neither record. -/
private def prior (c : Cond) : Cx :=
  { joins := [([], "outer", [0, 1]), (c, "inner", [0, 1])]
    facts := [{ id := "test", cond := c, stated := .rel (.bare (.name "b")), source := .branch }] }

private def nested : Cond := [⟨"outer", 0⟩]

private def keeps (a b : Cond) : Bool :=
  let xs := [prior a, prior b]
  let live := joinInputs xs
  let st := joinBase "J" {} xs live live (prior a)
  let left := (⟨"J", 0⟩ : Took) :: a
  let right := (⟨"J", 1⟩ : Took) :: b
  joinFormed "J" {} xs &&
    st.joins == [([], "J", [0, 1]), ([], "outer", [0, 1]), (left, "inner", [0, 1]), (right, "inner", [0, 1])] &&
    st.facts.map (·.cond) == [left, right] && joinFormed "later" {} [st, st]

#guard keeps [] nested
#guard keeps nested []
#guard !joinFormed "J" {} [prior [], { prior nested with joins := [(nested, "inner", [1])] }]
#guard !joinFormed "J" {} [prior [], { prior nested with facts :=
  [{ id := "test", cond := nested, stated := .rel (.bare (.name "other")), source := .branch }] }]

end JoinInputs

/-! ## The root of a counted loop's binder

The header's state has the binder's root whether or not the entering state has
it, and `HeaderInfo.formedIn` admits both. -/
namespace BinderInputs

open Binder (h input6)

def bare : Cx := stateAtEntry cx (sigOf [("lo", u64, false), ("hi", u64, false)])
def declared : Cx := bare.applyAll [.lit "five" (u 5) u64, .declare "i" "i" "five" "i first"]
def turn : Cx :=
  declared.applyAll [.lit "six" (u 6) u64, .declare "i next" "i next" "six" "n0", .write "i" [] (.value "six") "i0"]

def formed (from_ next : Cx) : Bool :=
  Into.formedIn never (fun _ => some from_) [next] (.header 0 [] h : Into cx Nat)

#guard bare.WellFormed && declared.WellFormed && turn.WellFormed && input6.WellFormed
#guard h.formedIn declared [turn] && h.formedIn bare [input6]
#guard (bare.rootVer "i").isNone && ((header cx never bare h).rootVer "i").isSome
#guard formed declared turn
#guard !formed bare input6

end BinderInputs

/-! ## The roots of an input a join leaves out

The basis finds `leftOut` contradictory, so the join's state is made from the
other two inputs and has the root `y` they share. An input left out without
that root is one `joinFormed` admits. -/
namespace LeftOutInputs

open UntakenValue (cxI CxI neverI)
open UnclaimedBound (fork first second)

def shared : List (Act cxI) := [.lit "nine" (u 9) u64, .declare "y" "y" "nine" "y0"]
def absurd (st : CxI) : CxI := st.addFact "absurd" [] (.rel (.cmp .le (lit 1) (lit 0))) .branch
def inputs (leftOut : CxI) : List CxI := [first.applyAll shared, second.applyAll shared, leftOut]
def rooted : List CxI := inputs (absurd (fork.applyAll shared))
def unrooted : List CxI := inputs (absurd fork)

def formed (sts : List CxI) : Bool :=
  Into.formedIn neverI (fun i => if i = 0 then some fork else sts[i - 1]?) []
    (.join "J" 0 ((List.range sts.length).map fun i => (i + 1, [])) : Into cxI Nat)

#guard rooted.all (·.WellFormed) && unrooted.all (·.WellFormed)
#guard rooted.map (basisContradictory cxI) == [false, false, true]
#guard unrooted.map (basisContradictory cxI) == [false, false, true]
#guard joinFormed "J" fork rooted && joinFormed "J" fork unrooted
#guard ((join cxI "J" fork unrooted).rootVer "y").isSome
#guard formed rooted
#guard !formed unrooted

end LeftOutInputs
end StateCounter
