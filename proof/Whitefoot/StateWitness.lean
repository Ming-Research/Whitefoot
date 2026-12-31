module

public import Whitefoot.StateSourceCode
public import Whitefoot.RootPlaces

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
(`entryBaseOf`). A run of elements the edge forms holds what the state's own
base and endpoints select in the store (`Wit.withRuns`), and not what the
machine stored for it: a check then compares the two [REF-4]. So does the
result of a call that a row makes in place, which is what the operation gives of
the operands (`Wit.withApplied`) [OP-1]. An activation's witness (`Wit`) keeps those contents from
one arrival to the next.

The witness bears on whether a check finds cover, not on what a check that
finds it proves: `checkCovers_covers` (`CoverCheck.lean`) takes any
valuation whose places and join choices are the arrival's, and
`witnessValuation` takes both from the arrival.

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L8's state, read by the facts check (`FactsStep.lean`),
by the state monitor of `Runs.lean`
and by the first case's fixture (`Fixtures/FirstCaseStates.lean`).
-/

@[expose] public section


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
its root's place (`held`), none where it holds nothing. -/
def witnessOver {σ : StateSetting} (state : SPt → Option (State σ)) (st : State σ) (w : Wit) (x : Arrive σ)
    (held : String → Option Held) : Wit :=
  (x.owns ++ writtenRoots state x).foldl (fun (w : Wit) (nr : String × String) =>
    let (n, r) := nr
    let held := held r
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
version with no cases and each value of its own from the witness, the reference a
parameter received from the entry store (`entryRunOf`), and the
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
    own := fun x =>
      match w.own.lookup x with
      | some h => some h
      | none => entryRunOf a.entry act refParams x,
    took := a.took,
    place := a.place }

/-- The reference to a run an edge forms, as the state the
edge's acts make gives it under the valuation `v` [REF-4]: the elements
its endpoints select of the place it is taken of, whose descriptor `store`
holds, or of what the reference it is taken through names. A key set selects the
entries of the keys it holds in `store` [PRE-1]. Nothing where the operands
select none. -/
def RunFormed.held {σ : StateSetting} (x : RunFormed σ) (state : SPt → Option (State σ)) (v : SValuation)
    (store : Store) : Option Held := do
  let tc ← σ.rangeCells
  let st := (← state x.input.1).applyAll x.input.2
  let ⟨_, .val (.ref ts), _⟩ ← st.node? x.name | none
  let memo := evalAll σ v st
  let t ← ts.find? (RefTarget.selected v memo)
  if let .interval mode lo hi (some parent) := t.capture then
    return ← runPartOf tc store ((st.tyOf parent).bind σ.referent) mode (contentIn memo) parent lo hi
  if let .entries map set := t.capture then
    let some (.ref p ms) := contentIn memo map | none
    let some (.ref q ss) := contentIn memo set | none
    return (Sel.entries p (← (ownedAt store q).bind Prelude.KeySet.ofOwned)).capture (ms ++ ss ++ [q])
  let here := st.setRoot t.root t.ver
  let base ← if t.path.isEmpty then v.place t.root else placeAtPath σ here v t.root t.path
  let ty ← here.versionType t.root t.path
  let keys := ((here.formal? t.root).bind fun d => (contentIn memo d.capture).map Held.selectors).getD []
  selectionAt tc store base ty (contentIn memo) t.capture keys

/-- The witness with each run an edge forms, in the order
they are formed, a later one perhaps a part of an earlier: it has no
content where the state's operands select no run. `value` is the valuation
the arrival reads under a witness. -/
def Wit.withRuns {σ : StateSetting} (w : Wit) (state : SPt → Option (State σ)) (value : Wit → SValuation)
    (store : Store) (x : Arrive σ) : Wit :=
  x.formed.foldl (fun w run =>
    let own := w.own.filter fun p => p.1 != run.name
    match run.held state (value w) store with
    | some h => { w with own := (run.name, h) :: own }
    | none => { w with own }) w

/-- The witness with the result of a call that a row makes in place: what the
operation gives of the contents the call's arguments have under the valuation
`value` reads, and not what a root the edge gives it to holds: a check then
compares the two. It has no content where the operation gives nothing of them,
or one has none. -/
def Wit.withApplied {σ : StateSetting} (w : Wit) (state : SPt → Option (State σ)) (value : Wit → SValuation)
    (x : Arrive σ) : Wit :=
  match x.applied with
  | none => w
  | some (result, row, args, input) =>
    let given := do
      let st := (← state input.1).applyAll input.2
      let memo := evalAll σ (value w) st
      let ws ← args.mapM fun arg => contentValue memo (st.canon arg)
      σ.apply row ws
    let own := w.own.filter fun p => p.1 != result
    match given with
    | some o => { w with own := (result, .owned o) :: own }
    | none => { w with own }

/-- What the header an edge passes takes from the arrival for its summaries:
each holder's reference, the choice of its root and the value of each opaque
subscript [REF-1], as the state the edge brings there gives them under the
valuation `v`, read before the header's own values change. A name with no
value at the arrival has none. -/
def Arrive.summaryValues {σ : StateSetting} (x : Arrive σ) (state : SPt → Option (State σ)) (a : ArrivalAt σ)
    (v : SValuation) : List (String × Option Held) :=
  match x.passes with
  | none => []
  | some (h, _, p, acts) =>
    if h.summaries.isEmpty then []
    else
      match state p with
      | none => []
      | some st =>
        let input := st.applyAll acts
        let w := h.withSummaries input a v
        (h.summaries.flatMap fun (r, ls) => h.summaryName r :: h.choiceNames r ls).map (fun n => (n, w.own n)) ++
          h.indices.map fun key => (key, h.indexValues input v key)

/-- Whether the summaries of the header an edge passes hold at the arrival
under the valuation `v` after the edge (`SummaryHolds`): each holder's stored
reference is the one the state the edge brought gives, at a place the header
describes. STATE-1's own check takes the holder's reference from the store,
so it does not compare the two. -/
def Arrive.summariesHold {σ : StateSetting} (x : Arrive σ) (state : SPt → Option (State σ)) (a : ArrivalAt σ)
    (v : SValuation) : Bool :=
  match x.passes with
  | none => true
  | some (h, (p, acts), _) =>
    h.summaries.isEmpty || (state p).any fun st => summaryAgreement σ (st.applyAll acts) h v a

/-- The witness after an edge, whose values are set in the order the edge
makes them: the runs it forms, the result of a call its row makes in place, its
own values and its call's writes, then
what the header it passes takes from the state it brings there, and the
header's own values. `value` is the valuation the arrival `a` reads under a
witness, `held` what the store holds of a root. -/
def Wit.after {σ : StateSetting} (w : Wit) (state : SPt → Option (State σ)) (st : State σ) (x : Arrive σ)
    (a : ArrivalAt σ) (value : Wit → SValuation) (held : String → Option Held) : Wit :=
  let edge := x.headerStart.getD x.owns.length
  let w := (w.withRuns state value a.store x).withApplied state value x
  let w := witnessOver state st w { x with owns := x.owns.take edge } held
  let passed := x.summaryValues state a (value w)
  let w := witnessOver state st w { x with owns := x.owns.drop edge, writes := [] } held
  passed.foldl (fun w (n, h) =>
    let own := w.own.filter fun p => p.1 != n
    { w with own := match h with
        | some h => (n, h) :: own
        | none => own }) w

end Kernel
