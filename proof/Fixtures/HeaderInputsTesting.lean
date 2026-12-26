import Fixtures.StateCounterexamples

/-!
# What the inputs of a loop's header and of a join keep (part L8)

The header takes the version of a formal's referent the loop does not write,
and every node, from the state on entering the loop. Its write list says what
the loop writes. So `Into.formedIn` asks each next-header input for the same
version of each such referent and for the entering state's nodes, and the
entering state for each referent's root. The inputs here differ from a formed
one in one of the three alone, and all of them meet `HeaderInfo.formedIn`.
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

end JoinInputs
end StateCounter
