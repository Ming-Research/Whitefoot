import Whitefoot.ContextParts
import Whitefoot.RowReasons.Defs
import Fixtures.ConcurrencyLemmas
import Fixtures.SiteViews

/-!
# The parts of what chapter 12 takes of an execution, on instances

`ContextParts.lean` and `RowReasons.lean` state what chapter 12 takes of an
execution part by part. Each part here has an instance that meets it and
one that breaks it: the cover of members' accesses, read at the launching
machine and its frame, along each way to a machine
(`MemberAccessesCovered`), the waits a view admits (`WaitsAreInTheView`), and
the joins, statements and guards (`JoinsAreDefined`, `StatementsAreDefined`,
`GuardsAreDefined`), which `SafetyProof.lean` proves of every accepted source.
Those of the places rows name (`RowsNameTheirPlaces`) are
`localWrite` in `ConcurrencyPremises.lean` and `foreignBinding` in
`ConcurrencyCounterexamples.lean`.

The first part shows why no relation between machines reached in different
orders compares the record of launches.
-/

namespace Probe.ContextParts

open Kernel Probe Probe.Concurrency Probe.ConcurrencyPremises Probe.ConcurrencyLemmas Probe.SiteViews

/-! ## Two orders of independent launches -/

/-- Two members each launch a site of two members of its own, which each
write the place their reference selects. -/
def innerWrites : Script := ⟨[
  [ fun a => .write (v a "A") (.owned fourZeros) (.finish (.goto (0, 1))),
    fun a => .finish (.overlap
      [((1, 0), [("r0", .ref (at' a "A" 0)), ("r1", .ref (at' a "A" 1))]),
       ((1, 0), [("r0", .ref (at' a "A" 2)), ("r1", .ref (at' a "A" 3))])] [] (0, 2)),
    fun _ => .finish (.ret [(statusOwned 0)]) ],
  [ fun a => .read (v a "r0") fun r0 => .read (v a "r1") fun r1 =>
      .finish (.overlap [((2, 0), [("r", r0)]), ((2, 0), [("r", r1)])] [] (1, 1)),
    fun _ => .finish (.ret []) ],
  [ fun a => .read (v a "r") fun r =>
      match r with
      | .ref p _ => .write p (.owned (u8 1)) (.finish (.ret []))
      | _ => .outside "not a reference" ]
]⟩

/-- The machine the strands' steps reach from the start, in the given
order. -/
def after (order : List StrandId) : Option (Machine Pt) :=
  order.foldlM (fun m s => stepAt innerWrites takeAll m (.strand s)) (Machine.start innerWrites)

-- The machines are alike and give each site one point, though the record
-- lists the two inner launches in the order they were made.
#guard match after [[], [], [0], [1]], after [[], [], [1], [0]] with
  | some m, some n =>
    alikeB m n && m.launches != n.launches && m.launches.length == 3 &&
      m.launches.all fun (k, pt) => n.sitePoint? innerWrites k.1 k.2 == some pt
  | _, _ => false

/-! ## The cover, read at the launch -/

/-- Launches, each with the machine and the frame that made it. -/
abbrev Launching := List ((StrandId × Nat) × Machine Pt × Frame Pt)

/-- The launch the step from `m` to `m'` makes, if it makes one. -/
def made (c : Script) (m m' : Machine Pt) : Launching :=
  match m'.launches with
  | [] => []
  | (k, _) :: _ =>
    if m'.launches.length == m.launches.length then []
    else
      (m.strands.findSome? fun st =>
        match st.frames with
        | [] => none
        | f :: _ => if f.origin == k.1 && (st.sitePoint? c m k.1).isSome then some f else none).toList.map
          fun f => (k, m, f)

/-- Every machine an execution passes through, with the launches on each way
to it. -/
def ways (c : Script) (env : Env) : Nat → Launching → Machine Pt → List (Launching × Machine Pt)
  | 0, l, m => [(l, m)]
  | n + 1, l, m =>
    (l, m) :: (Probe.Determinism.sources m).flatMap fun s =>
      match stepAt c env m s with
      | none => []
      | some m' => ways c env n (made c m m' ++ l) m'

/-- What a path of a view stands for in the store of `m`, for frame `f`: an
element of `A` at the subscript `i`, or the place a reference of the frame
selects, beside the constant paths. -/
def standsFor (m : Machine Pt) (f : Frame Pt) : Path' → Option Place
  | ["A", "i"] =>
    match m.store.get? (v f.act "i") with
    | some (.owned (.int _ _ n)) => some (at' f.act "A" n.toNat)
    | _ => none
  | ["r", x] =>
    match m.store.get? (v f.act x) with
    | some (.ref p _) => some p
    | _ => none
  | q => rootPlace q

/-- `CoveredIn` at `m`, each view read at its launch's point and its places in
the store `read` gives of the launching machine and `m`. -/
def coveredFrom (c : Script) (views : Pt → SiteView Path') (l : Launching) (m : Machine Pt)
    (read : Machine Pt → Machine Pt → Machine Pt := fun launching _ => launching) : Bool :=
  coveredInB { view := viewsAt c views m,
               place := fun o n _ q => (l.lookup (o, n)).bind fun x => standsFor (read x.1 m) x.2 q } m

/-- The machines of the run that takes the strands' steps in the given order
first. -/
def machinesAlong : List StrandId → Machine Pt → List (Machine Pt)
  | [], m => runOf innerWrites takeAll 80 m
  | s :: rest, m =>
    m :: match stepAt innerWrites takeAll m (.strand s) with
      | some m' => machinesAlong rest m'
      | none => []

/-- The cover at every machine of the runs in two orders, its places read at
the launches of either: a machine both orders reach may have its launch
chosen on the way the proof does not follow. -/
def coveredInTwoOrders (views : Pt → SiteView Path') : Bool :=
  let runs := [[[], [], [0], [1]], [[], [], [1], [0]]].map (machinesAlong · (Machine.start innerWrites))
  let launchings := runs.map fun ms => (ms.zip ms.tail).flatMap fun (m, m') => made innerWrites m m'
  launchings.all (·.length == 3) &&
    runs.all fun ms => ms.all fun m => launchings.all fun l => coveredFrom innerWrites views l m

/-- The views of `innerWrites`. The inner site has one point, and its places
are what the references of the frame that launches it select. -/
def innerViews : Pt → SiteView Path'
  | (0, 1) => .run [{ accesses := [wr ["A", "0"], wr ["A", "1"]] }, { accesses := [wr ["A", "2"], wr ["A", "3"]] }]
  | (1, 0) => .run [{ accesses := [wr ["r", "r0"]] }, { accesses := [wr ["r", "r1"]] }]
  | _ => .run []

/-- The same with the inner site's two members exchanged. -/
def exchangedViews : Pt → SiteView Path'
  | (1, 0) => .run [{ accesses := [wr ["r", "r1"]] }, { accesses := [wr ["r", "r0"]] }]
  | pt => innerViews pt

#guard coveredInTwoOrders innerViews
#guard !coveredInTwoOrders exchangedViews

/-- Two members each read `A[i]` into their own part of `B`; the starter then
gives `i` another value. -/
def subscriptRead : Script := ⟨[
  [ fun a => .write (v a "A") (.owned (pair 7 8)) (.finish (.goto (0, 1))),
    fun a => .write (v a "B") (.owned (pair 0 0)) (.finish (.goto (0, 2))),
    fun a => .write (v a "i") (.owned (u8 1)) (.finish (.goto (0, 3))),
    fun a => .finish (.overlap
      [((1, 0), [("r", .ref (at' a "B" 0)), ("i", .ref (v a "i")), ("a", .ref (v a "A"))]),
       ((1, 0), [("r", .ref (at' a "B" 1)), ("i", .ref (v a "i")), ("a", .ref (v a "A"))])] [] (0, 4)),
    fun a => .write (v a "i") (.owned (u8 0)) (.finish (.goto (0, 5))),
    fun a => .read (at' a "B" 1) fun x => .finish (.ret [(match x with
      | .owned (.int _ _ n) => statusOwned n
      | _ => statusOwned 0)]) ],
  [ fun a => .read (v a "i") fun i => .read (v a "a") fun b =>
      match i, b with
      | .ref p _, .ref q _ => .read p fun n =>
        match n with
        | .owned (.int _ _ k) => .read { q with path := q.path ++ [k.toNat] } fun x => writeThrough a x (1, 1)
        | _ => .outside "not a subscript"
      | _, _ => .outside "not a reference",
    fun _ => .finish (.ret []) ]
]⟩

/-- The cover at every machine an execution of `subscriptRead` that takes its
site passes through, along each way to it. -/
def subscriptCovered (views : Pt → SiteView Path')
    (read : Machine Pt → Machine Pt → Machine Pt := fun launching _ => launching) : Bool :=
  (ways subscriptRead takeAll 40 [] (Machine.start subscriptRead)).all fun (l, m) =>
    coveredFrom subscriptRead views l m read

/-- The view of `subscriptRead`'s site whose members make the reads `reads`
and each write their part of `B`. -/
def subscriptViews (reads : List (FootAccess Path')) : Pt → SiteView Path'
  | (0, 3) => .run [{ accesses := reads ++ [wr ["B", "0"]] }, { accesses := reads ++ [wr ["B", "1"]] }]
  | _ => .run []

#guard exitOf (run subscriptRead takeAll) == some 8
#guard subscriptCovered (subscriptViews [rd ["i"], rd ["A", "i"]])
-- A view that leaves out the element the subscript selects, or the operand.
#guard !subscriptCovered (subscriptViews [rd ["i"]])
#guard !subscriptCovered (subscriptViews [rd ["A", "i"]])
-- The place is the one of the launch: read at the machine at hand, the
-- subscript has the value the starter gave it since.
#guard !subscriptCovered (subscriptViews [rd ["i"], rd ["A", "i"]]) fun _ m => m

/-! ## Waits -/

/-- The views of `waitingMember`, whose first member makes a waiting call. -/
def waitingViews (mayWait : Bool) : Pt → SiteView Path'
  | (0, 1) => .run [{ accesses := [wr ["A", "0"]], mayWait }, { accesses := [wr ["A", "1"]] }]
  | _ => .run []

/-- `WaitsInViewIn` and the launches' fit at every machine of a run. -/
def waitsInView (mayWait : Bool) : Bool :=
  (runOf waitingMember outcomeOne 80 (Machine.start waitingMember)).all fun m =>
    sitesAtChoice outcomeOne pathJudges
      { view := viewsAt waitingMember (waitingViews mayWait) m, place := fun _ _ _ _ => none } waitingMember m

#guard waitsInView true
#guard !waitsInView false

/-! ## Joins, statements and guards -/

/-- Whether a strand of a run is stuck for one of the reasons. -/
def stopsWith (reasons : List String) (c : Script) : Bool :=
  (runOf c {} 80 (Machine.start c)).any fun m => m.strands.any fun st =>
    match stepStrand c {} m st.id with
    | .stop (.stuck why) => reasons.contains why
    | _ => false

/-- The root returns while the context it started is not joined. -/
def unjoined : Script := ⟨[
  [ fun _ => .finish (.start (1, 0) [] none (0, 1)),
    fun _ => .finish (.ret [(statusOwned 0)]) ],
  [ fun _ => .finish (.ret []) ]
]⟩

/-- An atomic statement on an object begins inside another on it. -/
def nestedStatement : Script := ⟨[[
  fun a => .finish (.create .shared Owned.handles (u8 0) (v a "s") (0, 1)),
  fun a => .read (v a "s") (handleOf fun o => .finish (.atomicBegin o {} (0, 2))),
  fun a => .read (v a "s") (handleOf fun o => .finish (.atomicBegin o {} (0, 3))),
  fun _ => .finish (.atomicEnd (0, 4)),
  fun _ => .finish (.ret [(statusOwned 0)])
]]⟩

/-- A guard reads, as a one-word cell's word, a binding. -/
def bindingAsWord : Script := ⟨[[
  fun a => .finish (.create .shared Owned.handles (u8 0) (v a "s") (0, 1)),
  fun a => .read (v a "s") (handleOf fun o => .finish (.atomicBegin o { words := [v a "s"] } (0, 2))),
  fun _ => .finish (.atomicEnd (0, 3)),
  fun _ => .finish (.ret [(statusOwned 0)])
]]⟩

#guard !stopsWith joinStops bindingJoin
#guard stopsWith joinStops unjoined
#guard !stopsWith statementStops consumer
#guard stopsWith statementStops nestedStatement
#guard !stopsWith guardStops consumer
#guard !stopsWith guardStops (guardOnWord true)
#guard stopsWith guardStops bindingAsWord

end Probe.ContextParts
