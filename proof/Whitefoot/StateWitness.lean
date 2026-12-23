import Whitefoot.StateSourceCode
import Whitefoot.RootPlaces

/-!
# The valuation an activation's arrivals give (part L8)

A state covers an arrival when some valuation of its symbolic values makes
STATE-1 hold there (`Covers`, `State.lean`). This file gives the valuation
the library's checks read, from a source's symbolic code (`SrcCode`): at each
arrival over an edge of the code (`SrcCode.arrive`), each value of its own
the edge makes, a version with no cases among them, holds what the store
holds at the place of the root that holds it (`witnessOver`), what a call
wrote at a place holds the store's content there (`witnessArrive`), and a
parameter's version at entry holds what the activation's entry store holds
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

/-- The witness after an edge: each value of its own and each version with
no cases it makes, by the node's kind in the state it reaches, holds what
the store holds at its root's place, none where it holds nothing. -/
def witnessOver {σ : StateSetting} (st : State σ) (w : Wit) (x : Arrive σ) (place : String → Option Place)
    (store : Store) : Wit :=
  x.owns.foldl (fun (w : Wit) (nr : String × String) =>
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

/-- What a call left at each place it wrote, by the name of the version that
takes it: the store's content at the place the reference value selects, given
to the version of the path taken among the value's paths [STATE-3, CALL-6].
The place is read from the store, since the root's own new version has no
content before this value is known. `st` is the state after the call
(`Arrive.called`): the point the arrival reaches need not have the reference
value, as where the edge passes a loop's header, whose state is built from the
entering one. -/
def writtenHeld {σ : StateSetting} (st : State σ) (v : SValuation) (store : Store)
    (writes : List (String × String × SPath)) : List (String × Option Held) :=
  match writes with
  | [] => []
  | _ =>
    let memo := evalAll σ v st
    writes.flatMap fun (ver, ref, path) =>
      let r := st.canon ref
      let held : Option Held := do
        let h ← contentIn memo r
        let ty ← (st.tyOf r).bind σ.referent
        let p ← selectedPlace σ store (contentIndex memo) ty h (path.canonical st.canon)
        store.get? p
      (st.targetsOf st.nodes.length r).zipIdx.map fun (t, i) =>
        (State.writtenVersion ver i, if t.selected v memo then held else none)

/-- The witness after an edge of the code, `state` giving the state of each
point and `st` that of the point it reaches: the values the edge makes, then
what its call wrote (`writtenHeld`), then the header's own values
(`Arrive.headerStart`), since an offset in the call's reference reads the
header's versions of the iteration that made the call. -/
def witnessArrive {σ : StateSetting} (state : SPt → Option (State σ)) (st : State σ) (w : Wit) (x : Arrive σ)
    (place : String → Option Place) (v : Wit → SValuation) (store : Store) : Wit :=
  match x.writes with
  | [] => witnessOver st w x place store
  | ws =>
    let n := x.headerStart.getD x.owns.length
    let w := witnessOver st w { x with owns := x.owns.take n } place store
    let written := match x.called.bind state with
      | some after => writtenHeld after (v w) store ws
      | none => []
    let w := written.foldl (fun (w : Wit) (n, held) =>
      let own := w.own.filter (·.1 != n)
      { w with own := match held with
          | some h => (n, h) :: own
          | none => own }) w
    witnessOver st w { x with owns := x.owns.drop n } place store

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
