import Whitefoot.StateSourceCode
import Whitefoot.RootPlaces

/-!
# The valuation an activation's arrivals give (part L8)

A state covers an arrival when some valuation of its symbolic values makes
STATE-1 hold there (`Covers`, `State.lean`). This file gives the valuation
the library's checks read, from a source's symbolic code (`SrcCode`): at each
arrival over an edge of the code (`SrcCode.arrive`), each value of its own
the edge makes, a version with no cases among them, holds what the store
holds at the place of the root that holds it (`witnessOver`), the versions
its call's writes make among them (`writtenRoots`), and a parameter's
version at entry holds what the activation's entry store holds
(`entryBaseOf`). An activation's witness (`Wit`) keeps those contents from
one arrival to the next.

The witness bears on whether a check finds cover, not on what a check that
finds it proves: `checkCovers_covers` (`CoverCheck.lean`) takes any
valuation whose places and join choices are the arrival's, and
`witnessValuation` takes both from the arrival.

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L8's state, read by the facts check (`FactsStep.lean`)
and by the first case's fixture (`Fixtures/FirstCaseStates.lean`).
-/

namespace Kernel

/-- One activation's witness: the point it last arrived at, and the content
of each version with no cases and of each value of its own the edges it took
gave. -/
structure Wit where
  last : SourcePt
  base : List (String × Owned) := []
  own : List (String × Held) := []

/-- Each version an edge's call makes with an input of its own, one for each
path of the reference value the call writes through, and the root it is a
version of: the input is what the store holds of the whole root after the
call (`CallInputs`) [STATE-3, CALL-6]. `state` gives the state of each point,
and the paths are read in the one after the call (`Arrive.called`): the point
the arrival reaches need not have the reference value, as where the edge
passes a loop's header, whose state is built from the entering one. -/
def writtenRoots {σ : StateSetting} (state : SPt → Option (State σ)) (x : Arrive σ) : List (String × String) :=
  match x.writes with
  | [] => []
  | ws =>
    match x.called.bind state with
    | some st => ws.flatMap fun (ver, ref) =>
        (st.targetsOf st.nodes.length (st.canon ref)).zipIdx.map fun (t, i) => (State.writtenVersion ver i, t.root)
    | none => []

/-- The witness after an edge: each value of its own and each version with
no cases it makes, by the node's kind in the state `st` it reaches, and each
version its call's writes make (`writtenRoots`) holds what the store holds at
its root's place, none where it holds nothing. -/
def witnessOver {σ : StateSetting} (state : SPt → Option (State σ)) (st : State σ) (w : Wit) (x : Arrive σ)
    (place : String → Option Place) (store : Store) : Wit :=
  (x.owns ++ writtenRoots state x).foldl (fun (w : Wit) (nr : String × String) =>
    let (n, r) := nr
    let held := (place r).bind store.get?
    let isBase := match st.node? n with
      | some ⟨_, .ver .base, _⟩ => true
      | _ => false
    let bases := w.base.filter fun (p : String × Owned) => p.1 != n
    let owns := w.own.filter fun (p : String × Held) => p.1 != n
    if isBase then
      let base := match held with
        | some (.owned o) => (n, o) :: bases
        | _ => bases
      { w with base }
    else
      let own := match held with
        | some h => (n, h) :: owns
        | none => owns
      { w with own }) w

/-- The valuation an arrival of activation `act` at `pt` reads under the
witness `w`: a parameter's version at entry from the activation's entry store
(`entryBaseOf`, with the parameters of `pt`'s function in `src`), any other
version with no cases and each value of its own from the witness, and the
places and join choices of the arrival. -/
def witnessValuation {σ : StateSetting} (src : Source) (a : ArrivalAt σ) (act : ActId) (pt : SourcePt)
    (w : Wit) : SValuation :=
  let fn := src.fn? pt.fn
  let params := (fn.map fun (f : SourceFn) => f.params).getD []
  let refParams := (fn.map fun (f : SourceFn) => f.refParams).getD []
  { base := fun x =>
      match entryBaseOf a.entry act params refParams x with
      | some o => some o
      | none => w.base.lookup x,
    own := fun x => w.own.lookup x,
    took := a.took,
    place := a.place }

end Kernel
