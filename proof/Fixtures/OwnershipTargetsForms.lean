import Whitefoot.WalkRealizes
import Fixtures.OwnershipTesting
import Fixtures.OwnershipHeaderTesting
import Fixtures.OwnershipProbes
import Whitefoot.OwnProofs.RowEdit
import Whitefoot.OwnProofs.RowPop
import Whitefoot.TypeProof.Segments

/-!
# What `Fixtures/OwnershipTargets.lean` evaluates

The invariant of target identities and its statements at a run's steps, in a
module of their own so that they run compiled: a module's own definitions run
interpreted while it is built.
-/

namespace OwnTargets

open Kernel OwnFixture OwnCounter

/-! ## The invariant -/

/-- What each target identity of each activation stands for: the selection
its reference variable held when the activation last arrived at its head. -/
abbrev Tgts := List ((ActId × (Nat × String)) × Sel)

/-- What a target identity of an activation stands for, if the activation
has arrived at its head. -/
def tgtOf (G : Tgts) (act : ActId) (t : Nat × String) : Option Sel :=
  (G.find? fun e => e.1 == (act, t)).map fun e => e.2

/-- The map of an activation's target identities (`TargetMap`). -/
def mapOf (G : Tgts) (act : ActId) : TargetMap := tgtOf G act

/-- A reference variable a state holds valid, at a frame: the reference it
holds, the places it selects, its locations that select it (`locHolds`), and
those among them that read below their target (`Loc.readsBelow`). -/
structure HolderAt where
  name : String
  held : Held
  targets : List Place
  weak : List (Loc T)
  strong : List (Loc T)

/-- The reference variables state `a` holds valid, at a frame. -/
def holdersAt (tc : TypeCells T) (val : Valuation) (st : Store) (act : ActId) (G : TargetMap) (a : AState T) :
    List HolderAt :=
  a.holders.filterMap fun h =>
    if h.invalid.isSome then none else
    match st.root? (.binding act h.name) with
    | some held =>
      match held.targets with
      | some ts =>
        let weak := h.targets.filter fun l => locHolds tc val st act l ts held.base
        some ⟨h.name, held, ts, weak, weak.filter fun l => l.readsBelow tc val st G held⟩
      | none => none
    | none => none

/-- Whether a location is a cover. -/
def isCover : Loc T → Bool
  | .cover _ _ _ _ => true
  | .path _ => false

/-- The analysis's state on entry to a point. -/
def stateIn (tc : TypeCells T) (L : Lowered) (pt : Pt) : Option (AState T) :=
  (L.prog[pt.1]?).bind fun b => ((analyzeBody tc (L.pr pt.1) b).pass.ins[pt.2]?).bind id

/-- Whether two valid reference variables hold covers of one target identity
that read below it, and whether the judgment says the first's is no proper
prefix of the second's while a place the first selects is one of a place the
second selects. -/
def pairAt (tc : TypeCells T) (pr : Query T → Bool) (g h : HolderAt) : Bool × Bool :=
  let same := g.strong.any fun l1 => h.strong.any fun l2 =>
    match l1, l2 with
    | .cover _ t _ _, .cover _ u _ _ => t == u
    | _, _ => false
  let bad := g.strong.any fun l1 => h.strong.any fun l2 =>
    match l1, l2 with
    | .cover _ t _ _, .cover _ u _ _ =>
      t == u && !mayProperPrefix tc pr l1 l2 &&
        g.targets.any fun w => h.targets.any fun x => machineRel.properPrefix w x
    | _, _ => false
  (same, bad)

/-- What the invariant gives at a frame, each a finding of a kind:
`TargetsShared`, a valid reference variable the model's `targetsShared` does
not hold of under the frame's map; `pointwise`, one with a location that
selects its reference and does not read below its target, beside one that
does; `SuffixPrefix`, two of one target identity the judgment keeps apart
whose places are not; and two counts, `cover` for a variable that reads below
a target identity and `pair` for two of one identity. -/
def frameTargets (tc : TypeCells T) (L : Lowered) (vals : Vals) (G : Tgts) (m : Machine Pt)
    (frames : List (Frame Pt)) (g : Frame Pt) : List Finding :=
  match stateIn tc L g.point, L.prog[g.point.1]? with
  | some a, some b =>
    let rt := frameTypes L frames m.store
    let val := valOf vals g.act
    let gm := mapOf G g.act
    let here := s!"function {g.point.1} node {g.point.2}"
    let hs := holdersAt tc val m.store g.act gm a
    let pr := L.pr g.point.1 g.point.2
    let shared : List Finding := a.holders.filterMap fun h =>
      if targetsShared tc val m.store rt b g.act gm { a with holders := [h] } then none
      else some ("TargetsShared", s!"{here}: {h.name}")
    let single : List Finding := hs.flatMap fun h =>
      (if !h.strong.isEmpty && h.strong.length != h.weak.length then [("pointwise", s!"{here}: {h.name}")]
        else []) ++
      (if h.strong.any isCover then [("cover", s!"{here}: {h.name}")] else [])
    let pairs : List Finding := hs.flatMap fun g1 => hs.flatMap fun g2 =>
      if g1.name == g2.name then [] else
      let (same, bad) := pairAt tc pr g1 g2
      (if same then [("pair", s!"{here}: {g1.name}, {g2.name}")] else []) ++
      (if bad then [("SuffixPrefix", s!"{here}: {g1.name} above {g2.name}")] else [])
    shared ++ single ++ pairs
  | _, _ => []

/-- The identities of a frame that arrives at a loop head take what their
reference variables hold in the store it arrives with. With `renew` false an
identity the map already has keeps what it stood for: the check of the
invariant must then fail where a variable is rebound around a loop. -/
def arriveAt (tc : TypeCells T) (L : Lowered) (st : Store) (G : Tgts) (g : Frame Pt) (renew : Bool := true) :
    Tgts :=
  match L.prog[g.point.1]?, stateIn tc L g.point with
  | some b, some a =>
    if (heads b).contains g.point.2 then
      a.holders.foldl (fun acc h =>
        let key : ActId × (Nat × String) := (g.act, (g.point.2, h.name))
        if !renew && acc.any (fun e => e.1 == key) then acc else
        let rest := acc.filter fun e => e.1 != key
        match (st.root? (.binding g.act h.name)).bind Held.sel? with
        | some sel => (key, sel) :: rest
        | none => rest) G
    else G
  | _, _ => G

/-! ## The statements at the steps a run takes -/

/-- Each frame of a strand with the places its agreement leaves out: the
running frame those whose releases the strand owes, and each frame waiting on
a call those the frames above it write on their return. -/
def framesWithHoles (st : Strand Pt) : List (Frame Pt × List Place × List Place) :=
  match st.frames with
  | [] => []
  | f :: rest =>
    (f, [], pendingPlaces st.pending) ::
      (rest.foldl (fun (acc : List (Frame Pt × List Place × List Place) × List Place × Frame Pt) g =>
        let holes := acc.2.1 ++ acc.2.2.dests
        (acc.1 ++ [(g, holes, [])], holes, g)) ([], [], f)).1

/-- `EdgeKeepsSharing` at the edges a step takes: for the frame of each strand
that takes a row step at `m` and is at machine `m'` at a node an edge of its
node reaches, where it agrees with the state after its node in `m'`'s store
and reads below its identities under the map before it arrived (`G`), both
under the frame's valuation for the step (`vals`), it reads below them under
the map after (`G'`) and the valuation at `m'` (`vals'`) with the state on
entry to the node reached. -/
def edgeSharing (tc : TypeCells T) (L : Lowered) (vals vals' : Vals) (G G' : Tgts) (m m' : Machine Pt) :
    List Finding :=
  m.strands.flatMap fun st =>
    match st.mode, st.pending, st.frames with
    | .run, [], f :: _ =>
      if st.completed then [] else
      m'.strands.flatMap fun st' =>
        (framesWithHoles st').filterMap fun (g, holes, releasing) =>
          if g.act != f.act || g.point.1 != f.point.1 then none else
          let (fn, j) := f.point
          let k := g.point.2
          match L.prog[fn]? with
          | none => none
          | some b =>
            match b.nodes[j]? with
            | none => none
            | some node =>
              if !(node.succ.contains k || node.back == some k) then none else
              let an := analyzeBody tc (L.pr fn) b
              match (an.pass.outs[j]?).bind id, (an.pass.ins[k]?).bind id with
              | some o, some a =>
                let val := valOf vals g.act
                let val' := valOf vals' g.act
                let rt := stackRootTy L.prog (fun p => some p) st'.frames m'.store
                if frameAgrees tc val m'.store m'.trace rt b g.act holes releasing o &&
                    targetsShared tc val m'.store rt b g.act (mapOf G g.act) o &&
                    !targetsShared tc val' m'.store rt b g.act (mapOf G' g.act) a then
                  some ("EdgeKeepsSharing", s!"function {fn} node {j} to {k}")
                else none
              | _, _ => none
    | _, _, _ => []

/-- The places a node's events write or read through a reference variable
(`holderOf`), and each reference argument of a call or an update. -/
def writtenPlaces (c : Ctx T) (a : AState T) (evs : List (Ev T)) : List (RPlace T) :=
  (evs.foldl (fun (acc : AState T × Nat × List (RPlace T)) e =>
    let (st, k, out) := acc
    let through : List (RPlace T) := (evAccesses (keyWidths Sym.own) c st k e).filterMap fun sa =>
      match sa.place with
      | some p => if (holderOf c p).isSome then some p else none
      | none => none
    let args : List (RPlace T) :=
      match e with
      | .call _ args .. | .update _ _ args _ =>
        args.filterMap (fun
          | .ref q => some q
          | .own _ => none)
      | _ => []
    ((evStep c st e).1, k + 1, out ++ through ++ args)) (a, 0, [])).2.2

/-- The checks of a row step of frame `f` of strand `st` at machine `m` that
realizes its node and agrees with the state on entry, under the map `G`:
`RowKeepsSharing`, where the frame reads below its identities on entry and
the state after its node does not in the store the row leaves; and
`SharedTargetsApart`, at each place the node writes or reads through a
reference variable and each reference argument it passes (`writtenPlaces`),
each resolved in the store the step starts from, through a reference variable
the state on entry holds valid, where the judgment keeps a valid reference
variable from every location of the place in that state (`resolve`) and the
place is a proper prefix of a place the variable selects or covers its range
base. -/
def rowSharing (tc : TypeCells T) (L : Lowered) (vals : Vals) (G : Tgts) (m : Machine Pt) (st : Strand Pt)
    (f : Frame Pt) : List Finding :=
  let (fn, j) := f.point
  match L.prog[fn]?, nodeAt? tc L.prog L.pr fn j with
  | some b, some (c, a, node) =>
    let val := valOf vals f.act
    let gm := mapOf G f.act
    let here := s!"function {fn} node {j}"
    let res := execRow st.reach (L.rowAt (fn, j) f.act) m.store []
    let realized := stepRealizes tc val L.prog (fun p => some p) L.pr fn j m.store f.act (rowStoreBefore L m st f) st.frames res
    let rt := stackRootTy L.prog (fun p => some p) st.frames m.store
    if !(realized && frameAgrees tc val m.store m.trace rt b f.act [] [] a && targetsShared tc val m.store rt b f.act gm a)
    then [] else
    let kept : List Finding :=
      match res, ((analyzeBody tc (L.pr fn) b).pass.outs[j]?).bind id with
      | .ok store _ _, some o =>
        if node.transfers || targetsShared tc val store (frameTypes L st.frames store) b f.act gm o then [] else [("RowKeepsSharing", here)]
      | _, _ => []
    let pr := L.pr fn j
    let validThrough := fun (p : RPlace T) =>
      (holderOf c p).all fun r => (a.holders.find? (·.name == r)).any (·.invalid.isNone)
    let apart : List Finding := (writtenPlaces c a node.evs).flatMap fun p =>
      match validThrough p, resolvePlaceWith (formationStep tc val m.store) b m.store f.act [] p with
      | true, some sel =>
        a.holders.filterMap fun h =>
          if h.invalid.isSome then none else
          match m.store.root? (.binding f.act h.name) with
          | some held =>
            match held.targets with
            | some ts =>
              if ((resolve a p).all fun lw => h.targets.all fun l => !mayProperPrefix tc pr lw l) &&
                  !(sel.places.all fun w =>
                    (ts.all fun q => !machineRel.properPrefix w q) && held.base.all fun cb => !w.covers cb)
              then some ("SharedTargetsApart", s!"{here}: {h.name}") else none
            | none => none
          | none => none
      | _, _ => []
    kept ++ apart
  | _, _ => []

/-- The findings of `frameTargets` at every frame of every machine of a run,
the identities kept beside it, and of the statements at the steps it takes
(`rowSharing` at each row step, `edgeSharing` at each edge): a frame arrives
at a node when its strand takes a row step, at the node the step leaves it
at, and when its activation begins. -/
def targetsFrom (tc : TypeCells T) (L : Lowered) (renew : Bool) :
    Nat → Machine Pt → Vals → Tgts → List Finding → List Finding
  | 0, _, _, _, acc => acc
  | n + 1, m, vals, G, acc =>
    if m.ended.isSome then acc else
    let now := stepVals L m vals
    let rows : List Finding := m.strands.flatMap fun st =>
      match st.mode, st.pending, st.frames with
      | .run, [], f :: _ => if st.completed then [] else rowSharing tc L now G m st f
      | _, _, _ => []
    let acc := acc ++ m.strands.flatMap (fun st => st.frames.flatMap fun g => frameTargets tc L now G m st.frames g) ++ rows
    match pick L {} m with
    | none => acc
    | some m' =>
      let moved : List ActId := m.strands.filterMap fun st =>
        match st.mode, st.pending, st.frames with
        | .run, [], f :: _ => if st.completed then none else some f.act
        | _, _, _ => none
      let old : List ActId := m.strands.flatMap fun st => st.frames.map fun f => f.act
      let G' := m'.strands.foldl (fun acc st => st.frames.foldl (fun acc g =>
        if moved.contains g.act || !old.contains g.act then arriveAt tc L m'.store acc g renew else acc) acc) G
      let edges := if m'.ended.isSome then [] else edgeSharing tc L now (stepVals L m' now) G G' m m'
      targetsFrom tc L renew n m' now G' (acc ++ edges)

/-- The identities at a run's start. -/
def startTgts (tc : TypeCells T) (L : Lowered) : Tgts :=
  let m : Machine Pt := Machine.start L
  m.strands.foldl (fun acc st => st.frames.foldl (fun acc g => arriveAt tc L m.store acc g) acc) []

/-- The findings of the invariant and of the statements at the steps of a
run; with `renew` false, a frame arriving at a head keeps what its map has. -/
def targetFindings (L : Lowered) (tc : TypeCells T := cells) (fuel : Nat := 400) (renew : Bool := true) :
    List Finding :=
  targetsFrom tc L renew fuel (Machine.start L) [] (startTgts tc L) []

/-- The findings of one kind. -/
def findingsOfKind (fs : List Finding) (kind : String) : List String :=
  (fs.filter fun f => f.1 == kind).map fun f => f.2

/-- The kinds of finding that say a statement fails. -/
def failingKinds : List String :=
  ["TargetsShared", "SuffixPrefix", "EdgeKeepsSharing", "RowKeepsSharing", "SharedTargetsApart"]

/-- The numbers of findings of each kind over a run: `TargetsShared`,
`SuffixPrefix`, `EdgeKeepsSharing`, `RowKeepsSharing`, `SharedTargetsApart`,
`pointwise`, `cover` and `pair`. -/
def kindCounts (L : Lowered) : List Nat :=
  let fs := targetFindings L
  (failingKinds ++ ["pointwise", "cover", "pair"]).map fun k => (findingsOfKind fs k).length

/-! ## The identities a state holds -/

/-- The target identities of the covers among locations, each with its
suffix. -/
def coverIds (ls : List (Loc T)) : List ((Nat × String) × List (StepR T)) :=
  ls.filterMap fun l =>
    match l with
    | .cover _ t s _ => some (t, s)
    | .path _ => none

/-- The identities a state at node `j` should not hold: one of a head after
`j`, and, on entry to a head, the head's own identity held by another
variable than its own or with a suffix. -/
def stateFaults (fn j : Nat) (entering : Bool) (a : AState T) : List String :=
  a.holders.flatMap fun h =>
    (coverIds h.targets).filterMap fun e =>
      if e.1.1 > j then some s!"function {fn} node {j}: {h.name} holds an identity of the later head {e.1.1}"
      else if entering && e.1.1 == j && (e.1.2 != h.name || !e.2.isEmpty) then
        some s!"function {fn} head {j}: {h.name} holds the head's identity of {e.1.2} with {e.2.length} steps"
      else none

/-- The identities the settled states of a program's bodies should not hold
(`stateFaults`), on entry to each node and after it. -/
def identityFaults (tc : TypeCells T) (L : Lowered) : List String :=
  (List.range L.prog.length).flatMap fun fn =>
    match L.prog[fn]? with
    | none => []
    | some b =>
      let an := analyzeBody tc (L.pr fn) b
      (List.range b.nodes.length).flatMap fun j =>
        (((an.pass.ins[j]?).bind id).map (stateFaults fn j true)).getD [] ++
          (((an.pass.outs[j]?).bind id).map (stateFaults fn j false)).getD []

/-- The number of cover locations the settled states on entry to a program's
nodes hold, and of those with a suffix. -/
def coversIn (tc : TypeCells T) (L : Lowered) : Nat × Nat :=
  let all : List ((Nat × String) × List (StepR T)) := (List.range L.prog.length).flatMap fun fn =>
    match L.prog[fn]? with
    | none => []
    | some b =>
      let an := analyzeBody tc (L.pr fn) b
      (List.range b.nodes.length).flatMap fun j =>
        (((an.pass.ins[j]?).bind id).map fun a => a.holders.flatMap fun h => coverIds h.targets).getD []
  (all.length, (all.filter fun e => !e.2.isEmpty).length)

/-- A run's rejections, the premises it misses, its first step that realizes
no node, and its exit. -/
def runVerdict (L : Lowered) : List String × List String × Option String × Option Nat :=
  (rejectionsOf L, premisesMissed L, firstUnrealized L, (checkRun L).exit)

/-- A run's first findings. -/
def findingsOf (L : Lowered) (n : Nat := 6) : List String :=
  ((checkRun L).findings.take n).map fun f => s!"{f.1} at {f.2}"

end OwnTargets
