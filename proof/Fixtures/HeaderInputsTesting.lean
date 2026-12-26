import Fixtures.StateCounterexamples

/-!
# What a loop's next-header inputs keep of the entering state (part L8)

The header takes the version of a formal's referent the loop does not write,
and every node, from the state on entering the loop. Its write list says what
the loop writes. So `Into.formedIn` asks each next-header input for the same
version of each such referent and for the entering state's nodes. The inputs
here differ from a formed one in one of the two alone, and all of them meet
`HeaderInfo.formedIn`.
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

def formed (next : Cx) : Bool :=
  Into.formedIn never (fun _ => some entering) [next] (.header 0 [] h : Into cx Nat)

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

end HeaderInputs
end StateCounter
