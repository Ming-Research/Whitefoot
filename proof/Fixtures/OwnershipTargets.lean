import Whitefoot.WalkRealizes
import Fixtures.OwnershipTesting
import Fixtures.OwnershipHeaderTesting
import Fixtures.OwnershipProbes
import Whitefoot.OwnProofs.RowEdit
import Whitefoot.OwnProofs.RowPop
import Whitefoot.TypeProof.Segments

/-!
# What a target identity stands for in a frame (part L4, block D's part 5c)

A loop head describes a rebound reference variable by a cover with a target
identity of the head and the variable [REF-1], and two locations of one
identity are compared by their suffixes alone (`mayProperPrefix`, `judgeLoc`).
The frame invariant says of a cover only that the reference lies under its
anchor (`locSelects`). The model's second invariant says what the suffixes
are read from (`targetsShared`, `Realized.AllShare` in
`Whitefoot/OwnProofs/Interface.lean`): each activation has, for each target
identity, the selection the identity's reference variable held when the
activation last arrived at the identity's head (`Tgts`, kept beside the run as
the proof keeps it, `arriveAt`), and every reference variable the analysis
holds valid has a location that selects its reference (`locHolds`) and, where
the location is a cover, whose checked suffix steps from that selection
give the reference, with a held page retaining its captured prefix (`Loc.readsBelow`).

This file checks, over the accepted runs and programs that carry a reference
around a loop: the static fact the head's case rests on (`identityFaults`,
`TargetIdentitiesOwn`); the invariant at every frame of every machine
(`targetFindings`); and three of the statements part 5c's later parts prove,
at the steps a run takes: an edge keeps the invariant (`EdgeKeepsSharing`), a
row keeps the running frame's map (`RowKeepsSharing`), and where the judgment
keeps a valid reference variable from a written place's locations, the place
is no proper prefix of what the variable selects (`SharedTargetsApart`). It
also checks that the realization asks the bound of every written step of an
access and a formation (`ringPastLen`, `ringFormedPastLen`), and that the
check of the invariant fails where the map is not taken anew at a head.
`research/investigations/spec-redesign/LEAN-L4.md` records what the runs gave.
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
                let rt := stackRootTy L.prog { node := fun p => some p } st'.frames m'.store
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
    let realized := stepRealizes tc val L.prog { node := fun p => some p } L.pr fn j m.store f.act (rowStoreBefore L m st f) st.frames res
    let rt := stackRootTy L.prog { node := fun p => some p } st.frames m.store
    if !(realized && frameAgrees tc val m.store m.trace rt b f.act [] [] a && targetsShared tc val m.store rt b f.act gm a)
    then [] else
    let kept : List Finding :=
      match res, ((analyzeBody tc (L.pr fn) b).pass.outs[j]?).bind id with
      | .ok store _ _, some o =>
        if node.transfers || targetsShared tc val store (frameTypes L st.frames store) b f.act gm o then [] else [("RowKeepsSharing", here)]
      | _, _ => []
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
              if ((resolve a p).all fun lw => h.targets.all fun l => !mayProperPrefixAt c lw l) &&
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
def countsOf (fs : List Finding) : List Nat :=
  (failingKinds ++ ["pointwise", "cover", "pair"]).map fun k => (findingsOfKind fs k).length

/-- `countsOf` the findings of a run of `L`. -/
def kindCounts (L : Lowered) : List Nat := countsOf (targetFindings L)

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

/-! ## Programs -/

/-- `staleTarget` with `y = &x^[1].0` formed in each iteration before the
assignment `x^[0] = ...` and read after it, before `x` is rebound: from the
second iteration `x` and `y` are covers of the head's identity for `x`, and
the assignment keeps `y` by their suffixes. -/
def freshTarget : Lowered :=
  { prog := [{
      locals := [("arr", "Array<Outer>", .own), ("other", "Array<Outer>", .own), ("spare", "Inner", .own),
        ("first", "bool", .own), ("a1", "bool", .own), ("a2", "bool", .own),
        ("x", "Range<Outer>", .ref), ("y", "Inner", .ref)],
      nodes := [
        nd [.init "arr" (.leaf (lit (full [outerOf 1, outerOf 2, outerOf 3])))] [1],
        nd [.init "other" (.leaf (lit (full [outerOf 4, outerOf 5])))] [2],
        nd [.init "spare" (.leaf (lit (strct [u 0])))] [3],
        nd [.init "first" (.leaf (lit (bool true)))] [4],
        nd [.init "a1" (.leaf (lit (bool true)))] [5],
        nd [.init "a2" (.leaf (lit (bool true)))] [6],
        nd [.formRange "x" (B "other") 0 2] [7],
        nd [.formRef "y" (B "spare")] [8],
        nd [.branch (B "a1")] [9, 19],
        nd [.formRef "y" (via "x" [.index "Range<Outer>" 1, .field 0])] [10],
        nd [.assign (via "x" [.index "Range<Outer>" 0]) (.leaf (lit (outerOf 9))), .scopeExit []] [11],
        nd [.read (via "y")] [12],
        nd [.branch (B "first")] [13, 15],
        nd [.formRange "x" (B "arr") 0 2] [14],
        nd [.assign (B "first") (.leaf (lit (bool false))), .scopeExit []] [] (some 8),
        nd [.formRange "x" (at_ "arr" [.range "Array<Outer>" 1 3]) 0 2] [16],
        nd [.branch (B "a2")] [17, 18],
        nd [.assign (B "a2") (.leaf (lit (bool false))), .scopeExit []] [] (some 8),
        nd [.assign (B "a1") (.leaf (lit (bool false))), .scopeExit []] [] (some 8),
        nd [.scopeExit [["arr", "other", "spare", "first", "a1", "a2", "x", "y"]]] [20],
        nd [retStatus 0] []] }],
    facts := [(0, .ne 0 1), (0, .le 0 2), (0, .leLen 2 (B "other")), (0, .leLen 2 (B "arr")),
      (0, .le 1 3), (0, .leLen 3 (B "arr")), (0, .leLen 2 (at_ "arr" [.range "Array<Outer>" 1 3]))] }

/-- `x` is a range of `arr` rebound around a loop, to `arr[0..2]` and to
`arr[1..3][0..2]`, which selects `arr[1..3]`: two static shapes that share the
range step `[ι0..ι1]` of the head's identities, so a cover anchored at
`arr[ι0..ι1]` [REF-1]. In the first iteration `y = &arr[0].0`, in the second
`y = &x^[1].0`; the two edges join before `y` is read. After the first, `y`
holds `arr[0].0`, which its path selects, and which lies under the anchor of
its cover of `x`'s identity, `arr[0..2]` then, while `x^[1].0` is `arr[1].0`:
a location that selects the reference and does not read below its target. -/
def joinedTarget : Lowered :=
  { prog := [{
      locals := [("arr", "Array<Outer>", .own), ("spare", "Inner", .own), ("first", "bool", .own),
        ("a1", "bool", .own), ("direct", "bool", .own), ("x", "Range<Outer>", .ref), ("y", "Inner", .ref)],
      nodes := [
        nd [.init "arr" (.leaf (lit (full [outerOf 1, outerOf 2, outerOf 3])))] [1],
        nd [.init "spare" (.leaf (lit (strct [u 0])))] [2],
        nd [.init "first" (.leaf (lit (bool true)))] [3],
        nd [.init "a1" (.leaf (lit (bool true)))] [4],
        nd [.init "direct" (.leaf (lit (bool true)))] [5],
        nd [.formRange "x" (B "arr") 0 2] [6],
        nd [.formRef "y" (B "spare")] [7],
        nd [.branch (B "a1")] [8, 18],
        nd [.branch (B "direct")] [9, 10],
        nd [.formRef "y" (at_ "arr" [.index "Array<Outer>" 0, .field 0])] [11],
        nd [.formRef "y" (via "x" [.index "Range<Outer>" 1, .field 0])] [11],
        nd [.read (via "y")] [12],
        nd [.branch (B "first")] [13, 16],
        nd [.formRange "x" (B "arr") 0 2] [14],
        nd [.assign (B "direct") (.leaf (lit (bool false))), .scopeExit []] [15],
        nd [.assign (B "first") (.leaf (lit (bool false))), .scopeExit []] [] (some 7),
        nd [.formRange "x" (at_ "arr" [.range "Array<Outer>" 1 3]) 0 2] [17],
        nd [.assign (B "a1") (.leaf (lit (bool false))), .scopeExit []] [] (some 7),
        nd [.scopeExit [["arr", "spare", "first", "a1", "direct", "x", "y"]]] [19],
        nd [retStatus 0] []] }],
    facts := [(0, .le 0 2), (0, .leLen 2 (B "arr")), (0, .le 1 3), (0, .leLen 3 (B "arr")),
      (0, .leLen 2 (at_ "arr" [.range "Array<Outer>" 1 3]))] }

/-- A ring of two filled slots of `Outer`. -/
def outerRing : Owned := storage 2 2 0 [some (outerOf 1), some (outerOf 2)]

/-- `x` is rebound between two rings of one owner around a loop, so a cover
of the owner. The body forms `y = &x^[formed].0`, assigns `x^[written]` and
reads `y^`; the derivation answers that the two subscripts differ. -/
def ringLoop (formed written : Sym) : Lowered :=
  { prog := [{
      locals := [("top", "Rings", .own), ("spare", "Inner", .own), ("again", "bool", .own),
        ("x", "Ring<Outer>", .ref), ("y", "Inner", .ref)],
      nodes := [
        nd [.init "top" (.leaf (lit (strct [outerRing, outerRing])))] [1],
        nd [.init "spare" (.leaf (lit (strct [u 0])))] [2],
        nd [.init "again" (.leaf (lit (bool true)))] [3],
        nd [.formRef "x" (at_ "top" [.field 0])] [4],
        nd [.formRef "y" (B "spare")] [5],
        nd [.branch (B "again")] [6, 11],
        nd [.formRef "y" (via "x" [.index "Ring<Outer>" formed, .field 0])] [7],
        nd [.assign (via "x" [.index "Ring<Outer>" written]) (.leaf (lit (outerOf 9))), .scopeExit []] [8],
        nd [.read (via "y")] [9],
        nd [.formRef "x" (at_ "top" [.field 1])] [10],
        nd [.assign (B "again") (.leaf (lit (bool false))), .scopeExit []] [] (some 5),
        nd [.scopeExit [["top", "spare", "again", "x", "y"]]] [12],
        nd [retStatus 0] []] }],
    facts := [(0, .ne formed written)] }

/-- Both subscripts below the ring's length. -/
def ringWithin : Lowered := ringLoop 0 1

/-- The assignment's subscript is the ring's capacity, whose slot is slot 0,
the one `y` is formed in. -/
def ringPastLen : Lowered := ringLoop 0 2

/-- The formation's subscript is the ring's capacity, whose slot is slot 0,
the one the assignment replaces. -/
def ringFormedPastLen : Lowered := ringLoop 2 0

/-- `ringWithin` with a call between the formation of `y` and the assignment:
the callee writes `flag` through its reference parameter while the caller's
frame waits at node 9 holding `x` and `y`, two covers of one target identity. -/
def ringCall : Lowered :=
  { prog := [{
      locals := [("top", "Rings", .own), ("spare", "Inner", .own), ("again", "bool", .own), ("flag", "bool", .own),
        ("x", "Ring<Outer>", .ref), ("y", "Inner", .ref)],
      nodes := [
        nd [.init "top" (.leaf (lit (strct [outerRing, outerRing])))] [1],
        nd [.init "spare" (.leaf (lit (strct [u 0])))] [2],
        nd [.init "again" (.leaf (lit (bool true)))] [3],
        nd [.init "flag" (.leaf (lit (bool true)))] [4],
        nd [.formRef "x" (at_ "top" [.field 0])] [5],
        nd [.formRef "y" (B "spare")] [6],
        nd [.branch (B "again")] [7, 13],
        nd [.formRef "y" (via "x" [.index "Ring<Outer>" 0, .field 0])] [8],
        nd [.call 1 [.ref (B "flag")] [B "flag"] [] false] [9],
        nd [.assign (via "x" [.index "Ring<Outer>" 1]) (.leaf (lit (outerOf 9))), .scopeExit []] [10],
        nd [.read (via "y")] [11],
        nd [.formRef "x" (at_ "top" [.field 1])] [12],
        nd [.assign (B "again") (.leaf (lit (bool false))), .scopeExit []] [] (some 6),
        nd [.scopeExit [["top", "spare", "again", "flag", "x", "y"]]] [14],
        nd [retStatus 0] []] },
    { params := [("p", "bool", .ref)], row := [rowWrites "p"],
      nodes := [
        nd [.assign (via "p") (.leaf (lit (bool false))), .scopeExit []] [1],
        nd [retUnit] []] }],
    facts := [(0, .ne 0 1)] }

/-- `ringCall` with the call passing `&x^[1]`, which the callee assigns, while
the caller's frame waits at node 9 holding `x` and `y = &x^[0].0`, two covers
of one target identity: the callee writes beside the place `y`'s suffix
keeps. -/
def ringArgument : Lowered :=
  { prog := [{
      locals := [("top", "Rings", .own), ("spare", "Inner", .own), ("again", "bool", .own), ("flag", "bool", .own),
        ("x", "Ring<Outer>", .ref), ("y", "Inner", .ref)],
      nodes := [
        nd [.init "top" (.leaf (lit (strct [outerRing, outerRing])))] [1],
        nd [.init "spare" (.leaf (lit (strct [u 0])))] [2],
        nd [.init "again" (.leaf (lit (bool true)))] [3],
        nd [.init "flag" (.leaf (lit (bool true)))] [4],
        nd [.formRef "x" (at_ "top" [.field 0])] [5],
        nd [.formRef "y" (B "spare")] [6],
        nd [.branch (B "again")] [7, 13],
        nd [.formRef "y" (via "x" [.index "Ring<Outer>" 0, .field 0])] [8],
        nd [.call 1 [.ref (via "x" [.index "Ring<Outer>" 1])] [via "x" [.index "Ring<Outer>" 1]] [] false] [9],
        nd [.assign (via "x" [.index "Ring<Outer>" 1]) (.leaf (lit (outerOf 9))), .scopeExit []] [10],
        nd [.read (via "y")] [11],
        nd [.formRef "x" (at_ "top" [.field 1])] [12],
        nd [.assign (B "again") (.leaf (lit (bool false))), .scopeExit []] [] (some 6),
        nd [.scopeExit [["top", "spare", "again", "flag", "x", "y"]]] [14],
        nd [retStatus 0] []] },
    { params := [("p", "Outer", .ref)], row := [rowWrites "p"],
      nodes := [
        nd [.assign (via "p") (.leaf (lit (outerOf 9))), .scopeExit []] [1],
        nd [retUnit] []] }],
    facts := [(0, .ne 0 1)] }

/-- A run's rejections, the premises it misses, its first step that realizes
no node, and its exit. -/
def verdictOf (L : Lowered) (r : Report) : List String × List String × Option String × Option Nat :=
  (rejectionsOf L, premisesMissed L, (r.of "realizes").head?, r.exit)

/-- `verdictOf` a run of `L`. -/
def runVerdict (L : Lowered) : List String × List String × Option String × Option Nat := verdictOf L (checkRun L)

/-- A run's first findings. -/
def findingsIn (r : Report) (n : Nat) : List String :=
  (r.findings.take n).map fun f => s!"{f.1} at {f.2}"

/-- `findingsIn` a run of `L`. -/
def findingsOf (L : Lowered) (n : Nat := 6) : List String := findingsIn (checkRun L) n

/-- Programs whose bodies carry a reference around a loop, each with the
cells it is judged under. -/
def cursorPrograms : List (String × TypeCells T × Lowered) :=
  [("writeThroughCover", cells, writeThroughCover), ("staleTarget", cells, staleTarget),
   ("freshTarget", cells, freshTarget), ("joinedTarget", cells, joinedTarget),
   ("ringWithin", cells, ringWithin), ("ringPastLen", cells, ringPastLen),
   ("ringFormedPastLen", cells, ringFormedPastLen), ("ringCall", cells, ringCall),
   ("ringArgument", cells, ringArgument),
   ("insideLoop", cells, insideLoop), ("afterLoop", cells, afterLoop), ("entryLoop", cells, entryLoop),
   ("resliced", cells, resliced), ("rangeThroughCover", cells, rangeThroughCover),
   ("probeDescent", OwnProbe.pcells, OwnProbe.probeDescent),
   ("probeCoverRange", OwnProbe.pcells, OwnProbe.probeCoverRange),
   ("probeInnerKeeps", OwnProbe.pcells, OwnProbe.probeInnerKeeps),
   ("probeLaterKeeps", OwnProbe.pcells, OwnProbe.probeLaterKeeps),
   ("deepCursor", OwnHeaderTesting.hcells, OwnHeaderTesting.deepCursor),
   ("staleKey", OwnHeaderTesting.hcells, OwnHeaderTesting.staleKey),
   ("nestedEnd", cells, OwnHeaderTesting.nestedEnd), ("chainEnd", cells, OwnHeaderTesting.chainEnd),
   ("regainLoop", cells, OwnHeaderTesting.regainLoop)]

/-- Programs the lowering runs, beside the accepted cases: those above that
are accepted and whose every step realizes its node, and programs with calls,
whose frames wait. -/
def runPrograms : List (String × Lowered) :=
  [("writeThroughCover", writeThroughCover), ("freshTarget", freshTarget), ("joinedTarget", joinedTarget),
   ("ringWithin", ringWithin), ("ringCall", ringCall), ("ringArgument", ringArgument), ("insideLoop", insideLoop),
   ("entryLoop", entryLoop),
   ("resliced", resliced), ("emptyBeside", emptyBeside), ("regainLoop", OwnHeaderTesting.regainLoop),
   ("deepDelegate", OwnTesting.deepDelegate), ("rebindToOther", OwnTesting.rebindToOther),
   ("callOnBackedge", OwnTesting.callOnBackedge), ("joinedCall", OwnTesting.joinedCall),
   ("rebindAndCall", OwnTesting.rebindAndCall), ("waitingUpdate", OwnTesting.waitingUpdate)]

/-! ## What the runs give -/

#eval expectNone "transcribed cases with a target identity no head on the way gave"
  (labeled.flatMap fun e => (identityFaults cells e.2.low).map fun s => s!"{e.1}: {s}")

#eval expectNone "cursor programs with a target identity no head on the way gave"
  (cursorPrograms.flatMap fun e => (identityFaults e.2.1 e.2.2).map fun s => s!"{e.1}: {s}")

#eval expectNone "accepted cases and programs with a valid reference rooted at a dead own-mode binding"
  ((((labeled.filter (·.2.kind == "accept")).map fun e => (e.1, cells, e.2.low)) ++
      (cursorPrograms.filter fun e => accepted e.2.1 e.2.2.pr e.2.2.prog && programFormed e.2.1 e.2.2.pr e.2.2.prog) ++
      ((runPrograms ++ rowStatementRuns).map fun e => (e.1, cells, e.2))).flatMap fun e =>
    (rootFaults e.2.1 e.2.2).map fun s => s!"{e.1}: {s}")

/-- The cover locations the states of the cursor program of a name hold, and
those with a suffix (`coversIn`). -/
def coversOf (name : String) : Nat × Nat :=
  ((cursorPrograms.find? fun e => e.1 == name).map fun e => coversIn e.2.1 e.2.2).getD (0, 0)

#eval expectEq "writeThroughCover, staleTarget: cover locations on entry to their nodes, and those with a suffix"
  (["writeThroughCover", "staleTarget"].map coversOf) [(4, 0), (20, 7)]

#eval expectNone "programs written to hold a cover with a suffix that hold none"
  (["staleTarget", "freshTarget", "joinedTarget", "ringWithin", "ringPastLen", "ringFormedPastLen", "ringArgument"].filter
    fun n => (coversOf n).2 == 0)

-- Both checks read one run of each accepted case.
#eval show IO Unit from do
  let found : List (String × List Finding) := acceptedRuns.map fun e => (e.1, targetFindings e.2.1.low)
  expectNone "accepted cases where the invariant or a statement at a step fails"
    (found.filterMap fun e =>
      let bad := e.2.filter fun f => failingKinds.contains f.1
      if bad.isEmpty then none else some s!"{e.1}: {bad.take 4}")
  expectEq "accepted cases: the counts of pointwise, cover and pair findings, where there are any"
    (found.filterMap fun e =>
      let k := (countsOf e.2).drop 5
      if k == [0, 0, 0] then none else some (e.1, k)) []

-- The checks of the run programs read one checked run and one run of the
-- invariant of each.
#eval show IO Unit from do
  let checked : List (String × Lowered × Report) := runPrograms.map fun e => (e.1, e.2, checkRun e.2)
  let ran : List (String × List Finding) := runPrograms.map fun e => (e.1, targetFindings e.2)
  let foundIn (name : String) : List Finding := ((ran.find? (·.1 == name)).map (·.2)).getD []
  let verdictIn (name : String) := (checked.find? (·.1 == name)).map fun e => verdictOf e.2.1 e.2.2
  expectNone "run programs that are not accepted, realized throughout and ended with status 0"
    (checked.filterMap fun e => if verdictOf e.2.1 e.2.2 == ([], [], none, some 0) then none else some e.1)
  expectNone "run programs with a statement that fails"
    (checked.filterMap fun e =>
      let fs := findingsIn e.2.2 2
      if fs.isEmpty then none else some s!"{e.1}: {fs}")
  expectNone "run programs where the invariant or a statement at a step fails"
    (ran.filterMap fun e =>
      let k := (countsOf e.2).take 5
      if k == [0, 0, 0, 0, 0] then none else some s!"{e.1}: {k}")
  expectNone "programs written to reach two reference variables of one target identity that reach none"
    (["freshTarget", "ringWithin", "ringArgument"].filter fun n => (findingsOfKind (foundIn n) "pair").isEmpty)
  expectEq "writeThroughCover: the counts of each kind" (countsOf (foundIn "writeThroughCover"))
    [0, 0, 0, 0, 0, 0, 7, 0]
  expectEq "ringCall: verdict" (verdictIn "ringCall") (some ([], [], none, some 0))
  expectEq "ringCall: pairs of one identity while its frame is at the call's resume node"
    (((findingsOfKind (foundIn "ringCall") "pair").filter fun w => w.startsWith "function 0 node 9:").length) 8
  expectEq "ringArgument: verdict" (verdictIn "ringArgument") (some ([], [], none, some 0))
  expectEq "ringArgument: pairs of one identity while its frame is at the call's resume node"
    (((findingsOfKind (foundIn "ringArgument") "pair").filter fun w => w.startsWith "function 0 node 9:").length)
    8
  expectEq "run programs 1 to 9: cover and pair counts"
    ((ran.take 9).map fun e => (countsOf e.2).drop 6)
    [[7, 0], [39, 20], [27, 6], [17, 8], [25, 16], [25, 16], [0, 0], [0, 0], [5, 0]]
  expectNone "run programs 10 to 17 that reach a reference variable reading below a target identity"
    ((ran.drop 9).filterMap fun e => if (countsOf e.2).drop 6 == [0, 0] then none else some e.1)
  expectEq "joinedTarget: the first nodes where a location selects y's reference and reads below no target"
    (((findingsOfKind (foundIn "joinedTarget") "pointwise").eraseDups).take 3)
    ["function 0 node 11: y", "function 0 node 12: y", "function 0 node 13: y"]

/-! ## A map not taken anew at a head

The check of the invariant, and of an edge's statement, fails in
`freshTarget` when a frame that arrives at the loop head keeps what its map
had: `x` is rebound around the loop, so from the second arrival its cover of
the head's identity reads below a selection it no longer holds. -/

#eval show IO Unit from do
  let kept : List Finding := targetFindings freshTarget (renew := false)
  expectEq "freshTarget, the map not taken anew: the first frame with a variable that reads below no target"
    ((findingsOfKind kept "TargetsShared").head?) (some "function 0 node 8: x")
  expectEq "freshTarget, the map not taken anew: the first edge that loses the invariant"
    ((findingsOfKind kept "EdgeKeepsSharing").head?) (some "function 0 node 14 to 8")

/-! ## A captured subscript in a cover's suffix

On edge 6 to 7 of `ringWithin`, `y = &x^[0].0` shares the target of `x`.
Only the suffix of `y` names symbol 0. Giving it value 2 on arrival loses
sharing because the ring has length 2. The step must also fail the premise
that preserves the captured index [REF-1]. -/

def ringSuffixMoved : Option (List Finding × List Finding) := do
  let ms := machinesFrom ringWithin 400 (Machine.start ringWithin) []
  let (head, vals) ← ms.find? fun (m, _) => stepsAt m (· == (0, 5))
  let (_, h) ← rootFrame head
  let G := arriveAt cells ringWithin head.store [] h
  let m ← pick ringWithin {} head
  guard (stepsAt m (· == (0, 6)))
  let before := stepVals ringWithin m vals
  let m' ← pick ringWithin {} m
  let (_, f) ← rootFrame m'
  guard (f.point == (0, 7))
  let now := stepVals ringWithin m' before
  let check := fun vs => capturesMoved ringWithin m' before vs [f.act] ++
    edgeSharing cells ringWithin before vs G G m m'
  return (check now, check (((f.act, 0), 2) :: now))

#eval expectEq "ringWithin: edge 6 to 7 as run and with only the suffix subscript changed"
  ringSuffixMoved (some ([], [("CapturesKept", "function 0 node 7: symbol 0"),
    ("EdgeKeepsSharing", "function 0 node 6 to 7")]))

-- At node 7 there is no rebinding. The premise itself keeps the index
-- in y's suffix even though its anchor, top, names no symbol.
example {a : AState T} {y : Holder T} {v v' : Valuation} {st : Store} {act : ActId}
    (hy : y ∈ a.holders) (hv : y.invalid = none)
    (hl : Loc.cover (B "top") (5, "x") [.index "Ring<Outer>" 0, .field 0] {} ∈ y.targets)
    (hc : CapturesCarried cells [] a v v' st act) : v' 0 = v 0 :=
  ((hc y hy hv).2 (by simp)).1 _ hl 0 (by decide)

/-! ## A subscript past a ring's length below a cover

Each program is accepted and meets every premise part L6 discharges, and the
analysis keeps `y` across the assignment by the suffixes. The realization
asks every written step of an access and of a formation to be within the
`len` it steps from (`formationStep`), so the step that writes or forms past
the ring's length realizes no node. -/

#eval expectEq "ringPastLen: verdict, the assignment past the ring's length realizing no node"
  (runVerdict ringPastLen) ([], [], some "function 0 node 7", some 0)
#eval expectEq "ringPastLen: y after the assignment, by the analysis and by the trace"
  (validAfter ringPastLen (0, 7) "y") (some (true, false))
#eval expectEq "ringPastLen: the counts of each kind" (kindCounts ringPastLen) [0, 0, 0, 0, 0, 0, 17, 8]

#eval expectEq "ringFormedPastLen: verdict, the formation past the ring's length realizing no node"
  (runVerdict ringFormedPastLen) ([], [], some "function 0 node 6: what it leaves", some 0)
#eval expectEq "ringFormedPastLen: where y reads below no target, its suffix step past the ring's length"
  ((findingsOfKind (targetFindings ringFormedPastLen) "TargetsShared").eraseDups)
  ["function 0 node 7: y", "function 0 node 8: y", "function 0 node 9: y", "function 0 node 10: y"]

/-! ## Which places and stores the prefix comparison can use

Check the local hypotheses with the actual entry state, valuation and trace.
The written place and the store in the comparison are independent arguments
of the statement. A hole may exempt an entire window from the fit test. -/

private def prefixProbe (L : Lowered) (pt : Pt) (name : String) (p : RPlace T)
    (G : ActId → TargetMap) (edit : Store → ActId → Option (Store × List Place)) :
    Option (Bool × Bool × Bool) := do
  let (m, f, _) ← stepAt L pt
  let (st, _) ← rootFrame m
  let (c, a, _) ← nodeAt? cells L.prog L.pr pt.1 pt.2
  let val := ownAt L pt
  let (s, holes) ← edit m.store f.act
  let rt := stackRootTy L.prog { node := fun q => some q } st.frames s
  guard (frameAgrees cells val s m.trace rt c.body f.act holes [] a)
  guard (targetsShared cells val s rt c.body f.act (G f.act) a)
  guard (L.facts.all fun (fn, q) => fn != pt.1 || q.holds cells val s f.act)
  guard ((holderOf c p).all fun r => (a.holders.find? (·.name == r)).any (·.invalid.isNone))
  let sel ← resolvePlaceWith (formationStep cells val s) c.body s f.act [] p
  let h ← a.holders.find? (·.name == name)
  guard h.invalid.isNone
  let held ← s.root? (.binding f.act name)
  let ts ← held.targets
  let ws := resolve a p
  guard (!ws.isEmpty && !h.targets.isEmpty)
  let passed := ws.all fun w => h.targets.all fun l => !mayProperPrefixAt c w l
  let ancestor := sel.places.any fun w => ts.any (machineRel.properPrefix w)
  return (layoutTyped cells c.body p && stepsTyped cells c.body p, passed, ancestor)

-- The array's slots field and the index each count as one logical level.
-- The array layout admits the index and has no such field.
#eval expectEq "heldIndex, node 2: typed, judged no proper prefix, actual proper prefix"
  ([at_ "a" [.field Layout.slots], at_ "a" [.index "Array<u64>" 1], B "a"].map fun p =>
    prefixProbe heldIndex (0, 2) "r" p (fun _ _ => none) (fun s _ => some (s, [])))
  [some (false, false, true), some (true, true, false), some (true, false, true)]

-- The parameter already holds a range. Indexing it reaches one of the
-- same places, while re-slicing it to zero elements keeps its base.
private def capturedPaths : Bool :=
  let act : ActId := ([], 1)
  let base := Place.binding ([], 0) "x"
  let slot := base.below [Layout.slots, 0]
  let st : Store := { roots := [(.binding act (entryName "p"), .range base.run [slot])] }
  let p : RPlace T := ⟨.refParam "p", []⟩
  let i := p.extend [.index "Range<u64>" 0]
  let e := p.extend [.range "Range<u64>" 1 1]
  let pr := fun q => Query.holds cells Sym.own st act q
  (concretize cells Sym.own st act i).map Sel.places == some [slot] &&
    (concretize cells Sym.own st act e).map Sel.places == some [] &&
    (concretize cells Sym.own st act e).bind Sel.base? == some base.run &&
    mayPrefixOrSelf cells pr (.path i) (.path p) &&
    !mayProperPrefix cells pr (.path i) (.path p) &&
    !mayPrefixOrSelf cells pr (.path i) (.path e)

#eval expectEq "captured range, exact paths to an element and an empty slice" capturedPaths true

private def ringHole (change : Bool) : Option (Bool × Bool × Bool) :=
  let ring := fun act => (Place.binding act "top").below [0]
  prefixProbe ringWithin (0, 7) "y" (via "x" [.index "Ring<Outer>" 1])
    (fun act t => if t == (5, "x") then some (.one (ring act)) else none)
    (fun s act => do
      let q := ring act
      let now ← if change then s.put (q.below [Layout.cap]) (some (.owned (u 1))) else some s
      return (now, [q]))

-- Both indices are below len. With cap reduced to one the write reaches
-- slot zero, a proper ancestor of y, even with the same map and trace.
#eval expectEq "ringWithin, node 7: the same comparison with cap 2 and cap 1 in a hole"
  ([false, true].map ringHole) [some (true, true, false), none]

-- The raw address is still available when the descriptor is inconsistent.
-- A missing value at the other slot does not change either bound [WIN-1].
private def ringSelection (v : Owned) : Option (Nat × Bool × Bool × Bool) := do
  let act : ActId := ([], 0)
  let q := Place.binding act "ring"
  let st : Store := { roots := [(q.root, .owned v)] }
  let s : StepR T := .index "Ring<Outer>" 1
  let p := at_ "ring" [s]
  let some (.one slot) := selStep cells Sym.own st (.one q) s | none
  let i ← slot.path.getLast?
  guard (slot == q.below [Layout.slots, i])
  let a : Access := { kind := .read, place := slot }
  return (i, (formationStep cells Sym.own st (.one q) s).isSome,
    accessMatches cells Sym.own st st act [] a ⟨.read, [.path p], false, some p, none⟩,
    (stepsFrom cells Sym.own st (.one q) [s]).isSome)

#eval expectEq "ring: raw slot, formation, access and replay with a hole or short capacity"
  ([outerRing, storage 2 2 0 [none, some (outerOf 2)],
    storage 2 1 0 [some (outerOf 1), some (outerOf 2)]].map ringSelection)
  [some (1, true, true, true), some (1, true, true, true), some (0, false, false, false)]

/-! ## An intermediate descriptor

The ring starts and ends with two slots. In between, a row of its own
installs another ring, and the next row forms y through x, writes through x
and reads through y before replacing the ring. The installation overwrites
x's descriptor, the model has no fact about the length it gives (OP-4), and so
the formation is judged at the next row's entry. The installation row ends
with its scope exit, which releases the ring it displaces. Compare the trace and the
analysis just before that read, while y is still needed. The last replacement
invalidates y in both runs. -/

private def middleRing (cap : Nat) : Lowered :=
  let mid := storage 2 cap 0 [some (outerOf 1), some (outerOf 2)]
  let install := nd [.assign (via "x") (.leaf (lit mid)), .scopeExit []] [7]
  let body := nd [
    .formRef "y" (via "x" [.index "Ring<Outer>" 0, .field 0]),
    .assign (via "x" [.index "Ring<Outer>" 1]) (.leaf (lit (outerOf 9))),
    .read (via "y"),
    .assign (via "x") (.leaf (lit outerRing)), .scopeExit []] [8]
  { ringWithin with prog := ringWithin.prog.map fun b =>
      { b with nodes := b.nodes.take 5 ++ [
          nd [.branch (B "again")] [6, 10], install, body,
          nd [.formRef "x" (at_ "top" [.field 1])] [9],
          nd [.assign (B "again") (.leaf (lit (bool false))), .scopeExit []] [] (some 5),
          nd [.scopeExit [["top", "spare", "again", "x", "y"]]] [11],
          nd [retStatus 0] []] } }

private def beforeRead (L : Lowered) : Option (Bool × Bool × Bool) := do
  let (m, f, .ok _ es _) ← stepAt L (0, 7) | none
  let (st, _) ← rootFrame m
  let (c, a, node) ← nodeAt? cells L.prog L.pr 0 7
  let pre := node.evs.take 2
  let sa := pre.foldl (fun u e => (evStep c u e).1) a
  let y ← sa.holders.find? (·.name == "y")
  let n := (nodeAccesses (keyWidths Sym.own) c a pre).length
  let xs := rowAccesses st.reach f.point (L.rowAt f.point f.act) m.store (RowEvent.accesses es).length
  let x ← xs[n]?
  let s := x.before
  let sel ← (s.root? (.binding f.act "x")).bind Held.sel?
  guard (y.targets.any isCover)
  return (sel.lenShaped cells s "Ring<Outer>", y.invalid.isNone,
    refValid (m.afterRow st.id s x.prior).trace (.binding f.act "y"))

private def firstRingSelection (L : Lowered) : Option (Nat × Nat × Bool) := do
  let (m, f, _) ← stepAt L (0, 7)
  let some (.ref q _) := m.store.root? (.binding f.act "x") | none
  let (n, _, cap) ← descriptor m.store q
  let s : StepR T := .index "Ring<Outer>" 0
  guard ((selStep cells Sym.own m.store (.one q) s).map Sel.places == some [q.below [Layout.slots, 0]])
  return (n, cap, (formationStep cells Sym.own m.store (.one q) s).isSome)

#eval expectEq "first selection after installing the ring: length, capacity and formation of y"
  ([2, 1].map fun cap => firstRingSelection (middleRing cap))
  [some (2, 2, true), some (2, 1, false)]
-- The shortened ring's literal holds two elements in one slot, no value of
-- its type, which the event typing refuses at that write alone
-- (`srcTyped`); the run's own check refuses what the row leaves.
#eval expectEq "intermediate ring, ordinary and shortened capacity: program and row checks"
  ([2, 1].map fun cap => runVerdict (middleRing cap))
  [([], [], none, some 0), ([], ["callsTyped"], some "function 0 node 6: what it leaves", some 0)]
#guard untypedEventsIn cells (middleRing 1) == [(0, 6, 0)] && untypedEventsIn cells (middleRing 2) == []
#eval expectEq "before reading through y: shape, analysis validity and trace validity"
  ([2, 1].map fun cap => beforeRead (middleRing cap))
  [some (true, true, true), some (false, true, false)]

/-! ## A segment selected after a join

At node 7, z can be a direct path or a cover through cur. The run takes
the direct arm. The cover's anchor includes both runs, but its identity
denotes only the first one. Use the fixed boundaries of SegmentCall and
supply the segment step, which the fixture lowering does not implement. -/

private def joinedSegment (i : Nat) : Lowered :=
  let run := boxed (segmentRunOf 2 [0, 1, 2] [u 0, u 0])
  let form : Row Pt → Row Pt := fun
    | .read r _ =>
      match r.root with
      | .binding act _ => .read r fun
        | .ref q ks => .read (q.below [Layout.bounds]) fun _ =>
          .write (Place.binding act "y") (.range q.run [q.below [Layout.slots, 0]] ks) (.finish (.goto (0, 8)))
        | _ => .outside "z holds no place"
      | _ => .outside "expected a binding"
    | _ => .outside "the formation did not read z"
  { prog := [{
      locals := [("runs", "Runs", .own), ("more", "bool", .own), ("cur", "Segments<u64>", .ref),
        ("z", "Segments<u64>", .ref), ("y", "Range<u64>", .ref)],
      nodes := [
        nd [.init "runs" (.leaf (lit (strct [run, run])))] [1],
        nd [.init "more" (.leaf (lit (bool true)))] [2],
        nd [.formRef "cur" (at_ "runs" [.field 0, .field 0])] [3],
        nd [.branch (B "more")] [4, 11],
        nd [.branch (B "more")] [5, 6],
        nd [.formRef "z" (at_ "runs" [.field i, .field 0])] [7],
        nd [.formRef "z" (via "cur")] [7],
        nd [.formRef "y" (via "z" [.segment "Segments<u64>" 0])] [8],
        nd [.scopeExit [["z", "y"]]] [9],
        nd [.formRef "cur" (at_ "runs" [.field 1, .field 0])] [10],
        nd [.assign (B "more") (.leaf (lit (bool false))), .scopeExit []] [] (some 3),
        nd [.scopeExit [["runs", "more", "cur"]]] [12],
        nd [retStatus 0] []] }],
    patch := [((0, 7), form)] }

private def segmentChoices (i : Nat) : Option (Bool × Bool × Bool × Bool × Bool) := do
  let L := joinedSegment i
  let tc := OwnTesting.SegmentCall.table false
  let (m, _) ← arrival L (0, 8)
  let (st, f) ← rootFrame m
  let b ← L.prog[0]?
  let a ← stateIn tc L (0, 8)
  let h ← a.holders.find? (·.name == "y")
  guard h.invalid.isNone
  let held ← m.store.root? (.binding f.act "y")
  let ts ← held.targets
  let q := (Place.binding f.act "runs").below [i, 0]
  guard (ts == [q.below [Layout.slots, 0]] && held.base == some q.run)
  let path ← h.targets.find? (fun l => !isCover l)
  let cover ← h.targets.find? isCover
  let g : TargetMap := fun t =>
    if t == (3, "cur") then some (.one ((Place.binding f.act "runs").below [0, 0])) else none
  return (locSelects tc Sym.own m.store f.act path ts held.base, path.boundedAt tc Sym.own m.store f.act,
    locHolds tc Sym.own m.store f.act cover ts held.base, cover.readsBelow tc Sym.own m.store g held,
    targetsShared tc Sym.own m.store (frameTypes L st.frames m.store) b f.act g a)

#eval expectEq "joined segment, acceptance and program premises"
  ([0, 1].map fun i =>
    let L := joinedSegment i
    let tc := OwnTesting.SegmentCall.table false
    (judgedPremisesHold L tc, (dischargedPremises L tc).filterMap fun (p, ok) => if ok then none else some p))
  [(true, []), (true, [])]
#eval expectEq "joined segment, runs and frames"
  ([0, 1].map fun i =>
    let L := joinedSegment i
    let r := checkRun L (cells := OwnTesting.SegmentCall.table false)
    (OwnTesting.traceChecks L r, r.findings.take 2))
  [(true, []), (true, [])]
#eval expectEq "joined segment, path selects and bounded, cover holds and reads below, sharing"
  ([0, 1].map segmentChoices) [some (true, true, true, true, true), some (true, true, true, false, true)]
#eval expectEq "joined segment, rows losing the last witness"
  ([0, 1].map fun i => findingsOfKind (targetFindings (joinedSegment i) (OwnTesting.SegmentCall.table false))
    "RowKeepsSharing") [[], []]

/-! ## Segment count and element total [TYPE-12, OP-4, OP-13, REF-4] -/

private def runCells (ns : List Nat) : TypeCells T :=
  { OwnTesting.SegmentCall.table false with
    segmentExtent := fun _ => L3.checkedExtent (fun _ => some ns) }

-- Exercise the prefix question separately from the actual cell result.
-- Check the base even for an empty segment and the order of every slot.
private def segmentStep (tc : TypeCells T) (v : Owned) (s : StepR T) (slots : List Nat) :
    Bool × Bool × Bool × Bool :=
  let act : ActId := ([], 0)
  let base := Place.binding act "s"
  let st : Store := { roots := [(base.root, .owned v)] }
  let p := at_ "s" [s]
  let expected := fun (x : Sel) =>
    x.base? == some base.run && x.places == slots.map (fun i => base.below [Layout.slots, i])
  (boundedIn (fun q => q.holds tc Sym.own st act) p,
   (selStep tc Sym.own st (.one base) s).any expected,
   (Loc.path p).boundedAt tc Sym.own st act,
   (stepsFrom tc Sym.own st (.one base) [s]).any expected)

private def threeSegments := segmentRunOf 3 [0, 0, 2, 2] [u 6, u 7]

private def seg (i : Nat) : StepR T := .segment "Segments<u64>" i

#eval expectEq "one long segment, empty first and last segments, middle segment and all"
  [segmentStep (runCells [3]) (segmentRunOf 1 [0, 3] [u 5, u 6, u 7]) (seg 0) [0, 1, 2],
   segmentStep (runCells [0, 2, 0]) threeSegments (seg 0) [],
   segmentStep (runCells [0, 2, 0]) threeSegments (seg 2) [],
   segmentStep (runCells [0, 2, 0]) threeSegments (seg 1) [0, 1],
   segmentStep (runCells [0, 2, 0]) threeSegments (.segAll "Segments<u64>") [0, 1]]
  (List.replicate 5 (true, true, true, true))

private def editedSegment : Option (Bool × Bool × Bool × Bool) := do
  let v ← threeSegments.setAt [Layout.slots, 0] (some (u 9))
  guard (decide (v.at? [Layout.slots, 0] = some (u 9)))
  guard (decide (L3.segmentMetadata v = L3.segmentMetadata threeSegments))
  return segmentStep (runCells [0, 2, 0]) v (seg 1) [0, 1]

#eval expectEq "editing a slot keeps segment boundaries and selection"
  editedSegment (some (true, true, true, true))

private def segmentPositions : Option (List (Option T)) := do
  let q := Place.binding ([], 0) "s"
  let st : Store := { roots := [(q.root, .owned threeSegments)] }
  let after ← st.put (q.below [Layout.slots, 0]) none
  let atPath := RowEdit.route (runCells [0, 2, 0]) after q "Segments<u64>"
  return [[Layout.slots, 0], [Layout.slots, 0, 1], [Layout.len], [Layout.head],
    [Layout.cap], [Layout.slots + 1, 0]].map atPath

#eval expectEq "vacant element, child of a primitive, descriptor and boundary positions"
  segmentPositions (some [some "u64", none, none, none, none, none])

-- A table can supply an extent even where the selector must refuse it.
private def badSegment (i : Nat) (extent : Option (Nat × Nat)) (slots : List Nat) :=
  segmentStep { runCells [0, 2, 0] with segmentExtent := fun _ _ _ => extent }
    threeSegments (seg i) slots

#eval expectEq "index at count, reversed extent, end past total and missing extent: index, raw, bound, replay"
  [badSegment 3 (some (2, 2)) [], badSegment 1 (some (2, 1)) [],
   badSegment 1 (some (0, 3)) [0, 1, 2], badSegment 1 none []]
  [(false, true, false, false), (true, true, false, false),
   (true, true, false, false), (true, false, false, false)]

private def sliceSteps (lo hi : Nat) : Bool × Bool × Bool :=
  let act : ActId := ([], 0)
  let q := Place.binding act "v"
  let st : Store := { roots := [(q.root, .owned (full [u 0, u 1]))] }
  let s : StepR T := .range "Slots<u64>" lo hi
  let captured := Sel.elems q.run [q.below [Layout.slots, 1]]
  ((Loc.path (at_ "v" [s])).boundedAt cells Sym.own st act,
   (formationStep cells Sym.own st (.one q) s).isSome,
   (formationStep cells Sym.own st captured s).isSome)

#eval expectEq "range and re-slice: empty at end, captured length, reversed and past the base"
  [sliceSteps 1 1, sliceSteps 0 2, sliceSteps 1 0, sliceSteps 0 3]
  [(true, true, true), (true, true, false), (false, false, false), (false, false, false)]

/-! ## Window parts, ranges and pages under a descriptor's length [WIN-1, WIN-2, REF-4]

A selection by length needs `len <= cap`. Past the capacity a ring's
slot map `(head + i) mod cap` gives one slot twice, so a part or a range
would hold a slot twice, and a slots or paged window would select a slot
at or past its capacity. A wrapped ring, an append slot that does not
exist at full length and a vacant free slot are lawful. Each result is
the raw slots, the slots formation gives, the exact path's bound and the
replay of the step. -/

private def windowStep (v : Owned) (s : StepR T) :
    Option (List (List Nat)) × Option (List (List Nat)) × Bool × Bool :=
  let act : ActId := ([], 0)
  let q := Place.binding act "w"
  let st : Store := { roots := [(q.root, .owned v)] }
  let slots := fun (x : Sel) => x.places.map fun p => p.path.drop q.path.length
  ((selStep cells Sym.own st (.one q) s).map slots,
   (formationStep cells Sym.own st (.one q) s).map slots,
   (Loc.path (at_ "w" [s])).boundedAt cells Sym.own st act,
   (stepsFrom cells Sym.own st (.one q) [s]).isSome)

private def slotList (ks : List Nat) : List (List Nat) := ks.map fun k => [Layout.slots, k]

private def pageWindow (len : Nat) : Owned :=
  storage len 8 0 ((List.range len).map (fun k => some (u k)) ++ List.replicate (8 - len) none)

private def page (k : Nat) : StepR T := .page "Paged<u64>" k

private def pageBinding (len k : Nat) : Lowered :=
  { prog := [{
      locals := [("w", "Paged<u64>", .own), ("s", "Range<u64>", .ref)],
      nodes := [
        nd [.init "w" (.leaf (lit (pageWindow len)))] [1],
        nd [.formRef "s" (at_ "w" [page k])] [2],
        nd [.scopeExit [["w", "s"]]] [3],
        nd [retStatus 0] []] }] }

#eval expectEq "page index at the initialized page count: formation, bounds and replay"
  ([(0, 0), (4, 1), (5, 2)].map fun (len, k) =>
    let (_, formed, bounded, replayed) := windowStep (pageWindow len) (page k)
    (formed, bounded, replayed))
  (List.replicate 3 (none, false, false))

#eval expectEq "page binding records and final store at the page count"
  ([(0, 0), (4, 1), (5, 2)].map fun (len, k) => OwnTesting.bindingChecks 1 (pageBinding len k))
  (List.replicate 3 (some (false, false)))

#eval expectEq "page binding records and final store at the last full and partial pages"
  ([(4, 0), (5, 1)].map fun (len, k) => OwnTesting.bindingChecks 1 (pageBinding len k))
  (List.replicate 2 (some (true, true)))

#eval expectEq "last initialized page, full and partial, through formation and replay"
  ([(4, 0), (5, 1)].map fun (len, k) =>
    let (_, formed, bounded, replayed) := windowStep (pageWindow len) (page k)
    (formed, bounded, replayed))
  [(some (slotList [0, 1, 2, 3]), true, true), (some (slotList [4]), true, true)]

#eval expectEq "existing page with no proof of its index bound"
  (boundedIn (fun _ => false) (at_ "w" [page 0])) false

#eval expectEq "an element bound alone cannot discharge the page bound"
  (boundedIn (fun q => q == .ltLen 2 (B "w")) (at_ "w" [page 2])) false

#eval expectEq "a page bound is asked of its immediate base"
  (let p := at_ "box" [.field 0, page 1]
   let answer := Query.ltPageCount "Paged<u64>" 1
   (boundedIn (· == answer (p.take 1)) p, boundedIn (· == answer (B "box")) p))
  (true, false)

private def unavailablePage : Bool × Bool :=
  let act : ActId := ([], 0)
  let p := at_ "w" [page 0]
  let root := Place.binding act "w"
  let wrongCells := { cells with pageSize := fun _ => 0 }
  let st : Store := { roots := [(root.root, .owned (pageWindow 1))] }
  ((Loc.path p).boundedAt cells Sym.own {} act,
   (Loc.path p).boundedAt wrongCells Sym.own st act)

#eval expectEq "a page requires available storage of positive page size" unavailablePage (false, false)

-- At length six a new page must record both slots, even though slot 4
-- alone is the right capture for a reference formed before the append.
private def shortPageRecord : Lowered :=
  { pageBinding 6 1 with patch := [((0, 1), patchRow (fun _ h => match h with
      | .range b es ks => .range b (es.take 1) ks
      | _ => h) id)] }

#eval expectEq "fresh page, complete and shortened binding records and final stores"
  ([pageBinding 6 1, shortPageRecord].map (OwnTesting.bindingChecks 1))
  [some (true, true), some (false, false)]

private def afterPageAppend : Option (Store × ActId × Ctx T × AState T) := do
  let L := pageBinding 5 1
  let (_, f, .ok store _ _) ← stepAt L (0, 1) | none
  let (c, input, _) ← nodeAt? cells L.prog L.pr 0 2
  let w := Place.binding f.act "w"
  let grown ← store.put (w.below [Layout.slots, 5]) (some (.owned (u 5)))
  let grown ← grown.put (w.below [Layout.len]) (some (.owned (u 6)))
  return (grown, f.act, c, input)

private def pageWindowType (act : ActId) (r : Root) : Option T :=
  if r == .binding act "w" then some "Paged<u64>" else none

private def capturedPageAfterAppend : Option (List (List Nat) × List (List Nat) × Bool) := do
  let (grown, act, c, input) ← afterPageAppend
  let holder ← input.holders.find? (·.name == "s")
  guard holder.invalid.isNone
  let direct ← resolveFormation c Sym.own grown act [] (at_ "w" [page 1])
  let captured ← resolveFormation c Sym.own grown act [] (via "s")
  return (direct.places.map (·.path), captured.places.map (·.path),
    holderSelected cells Sym.own grown act holder)

#eval expectEq "a page held across an end placement keeps its captured extent"
  capturedPageAfterAppend (some (slotList [4, 5], slotList [4], true))

-- Use the same binding first with its exact path and then with a loop
-- target at the window and the page step in the suffix [REF-1, REF-4].
private def pageWitnesses : Option (Bool × Bool × Bool) := do
  let (s, act, c, a) ← afterPageAppend
  let h ← a.holders.find? (·.name == "s")
  guard h.invalid.isNone
  let target := (2, "cur")
  let g : TargetMap := fun t => if t == target then some (.one (Place.binding act "w")) else none
  let check := targetsShared cells Sym.own s (pageWindowType act) c.body act g
  let shared := fun (k : Nat) =>
    let l := Loc.cover (B "w") target [page k] {}
    check { a with holders := [{ h with targets := [l] }] }
  return (check a, shared 1, shared 0)

#eval expectEq "page after append, exact path, cover suffix and wrong page"
  pageWitnesses (some (true, true, false))

private def pageReplayControls : Option (List (Bool × Bool)) := do
  let (s, act, _, _) ← afterPageAppend
  let w := Place.binding act "w"
  let x := w.below [Layout.slots, 4]
  let y := w.below [Layout.slots, 5]
  let check := fun (step : StepR T) (base : Place) (ts : List Place) =>
    let cover := Loc.cover (B "w") (2, "cur") [step] {}
    (locHolds cells Sym.own s act (.path (at_ "w" [step])) ts (some base.run),
     cover.readsBelow cells Sym.own s (fun _ => some (.one w)) (.range base.run ts))
  return [check (page 1) w [], check (page 1) w [y], check (page 1) w [y, x],
    check (page 1) (Place.binding act "other") [x],
    check (.range "Paged<u64>" 4 6) w [x], check (.range "Paged<u64>" 6 6) w []]

#eval expectEq "page replay, empty, shifted, reversed, wrong base, short range and empty range"
  pageReplayControls (some (List.replicate 5 (false, false) ++ [(true, true)]))

private def pageAccesses : Option (List (Bool × Bool)) := do
  let (s, act, c, a) ← afterPageAppend
  let readAt := fun (p : RPlace T) (i : Nat) =>
    let read : Access := { kind := .read, place := (Place.binding act "w").below [Layout.slots, i] }
    let sa : SAccess T := ⟨.read, resolve a p, false, some p, none⟩
    (accessMatches cells Sym.own s s act [] read sa,
     accessHeld c Sym.own s s (pageWindowType act) act [] read sa)
  let atIndex := fun (i : Sym) => StepR.index "Range<u64>" i
  return [readAt (at_ "w" [page 1, atIndex 1]) 5, readAt (at_ "w" [page 2, atIndex 0]) 4,
    readAt (via "s" [atIndex 0]) 4, readAt (via "s" [atIndex 1]) 5]

-- The resolved path can cover the new slot. The written access through
-- s must still use the old extent, even when the same direct access works.
#eval expectEq "page accesses, fresh, past the count, held and past the capture"
  pageAccesses (some [(true, true), (false, false), (true, true), (true, false)])

-- For a newly written page, supply just the indicated OP-4 fact and
-- check independently that it holds at the source of the formation.
private def provedPage (st : Store) (act : ActId) (x : String) (k : Nat) : Bool :=
  let site : SubscriptSite :=
    { base := Ty.prelude "Paged" [Ty.u64], offset := Ty.u64, run := true, use := .borrowPlace,
      offsetTerm := .lit 64 false k, baseTerm := .name x }
  let answer : Rel → DerivedAs := fun
    | .cmp .lt (.lit 64 false i) (.measure (.name b) "pages.len") =>
      if b == x && i == (k : Int) then .derived else .unproved
    | _ => .unproved
  (judgeOp4 (Inventory.of []) answer site).accepts &&
    (wordAt st (Place.binding act x) Layout.len).any fun n =>
      decide (k < Kernel.pageCount (cells.pageSize "Paged<u64>") n)

private def pageArguments : Option (List Bool) := do
  let (store, act, c, a) ← afterPageAppend
  let w := Place.binding act "w"
  let slots := [w.below [Layout.slots, 4], w.below [Layout.slots, 5]]
  guard (provedPage store act "w" 1)
  let direct := at_ "w" [page 1]
  let held := via "s"
  let ctx := { c with pr := fun _ _ => false }
  let check := fun p es => argsMatch ctx Sym.own store act a ["Range<u64>"] [.ref p] [.range w.run es]
  return [check direct slots, check direct (slots.take 1),
    (formationRejection ctx a held).isNone && check held (slots.take 1), check held slots]

#eval expectEq "page argument, complete fresh selection and unextended held capture"
  pageArguments (some [true, false, true, false])

private def pageTemporaryRecords : Option (List Bool × List Bool) := do
  let (store, act, c, a) ← afterPageAppend
  let w := Place.binding act "w"
  let slots := [w.below [Layout.slots, 4], w.below [Layout.slots, 5]]
  guard (provedPage store act "w" 1)
  let direct := at_ "w" [page 1]
  let captured := via "s"
  let root := Root.binding act (tempName "arg" 0)
  let prepare := fun es => store.setRoot root (some (.range w.run es))
  let check := fun p es =>
    preparedRefsMatch c Sym.own act [.ref p] store (prepare es)
  let call : Ev T := .call 0 [.ref direct] [] [] true
  let evs := [call, call]
  let first := (evAccesses (keyWidths Sym.own) c a 0 call).length
  let second := (nodeAccesses (keyWidths Sym.own) c a evs).length
  let final := prepare slots
  guard (tailArgsHeld c Sym.own final act a evs)
  -- Only the first temporary differs between these two preparations.
  let checkEvents := fun es =>
    let before := fun i =>
      some (if i < first then store else if i < second then prepare es else final)
    eventSelectionsMatch c Sym.own act before [] a 0 0 evs
  return ([check direct slots, check direct (slots.take 1),
    check captured (slots.take 1), check captured slots], [checkEvents slots, checkEvents (slots.take 1)])

#eval expectEq "each tail preparation must match its written operand"
  pageTemporaryRecords (some ([true, false, true, false], [true, false]))

-- At entry s still holds slot 4. Rebinding it to the same written page
-- within the node captures both slots. Give only facts true at entry,
-- and compare the static obligation with selection at the use [REF-4].
private def pageSliceProof (rebind : Bool) (hi : Sym) (factBase : RPlace T) :
    Option (Bool × Bool) := do
  let (store, act, c, a) ← afterPageAppend
  guard (!rebind || provedPage store act "w" 1)
  let pre : List (Ev T) := if rebind then [.formRef "s" (at_ "w" [page 1])] else []
  let evs := pre ++ [.formRange "s" (via "s") 0 hi]
  let body := { c.body with nodes := c.body.nodes.set c.node (nd evs [3]) }
  let facts : List (Query T) := [.le 0 hi, .leLen hi factBase]
  guard (facts.all fun q => q.holds cells Sym.own store act)
  let ctx := { c with body, pr := fun _ q => facts.contains q }
  let captures := capturesThrough ctx Sym.own act (fun _ => some store) a evs
  let last ← captures.rev.head?
  return ((passEvents ctx a evs).2.isEmpty, last.formed.isSome)

#eval expectEq "page re-slice, proof about the captured length"
  (pageSliceProof false 1 (via "s")) (some (true, true))
#eval expectEq "page re-slice, proof about the extended page alone"
  (pageSliceProof false 2 (at_ "w" [page 1])) (some (false, false))
#eval expectEq "page re-slice, same page formed again before use"
  (pageSliceProof true 2 (at_ "w" [page 1])) (some (true, true))

-- At entry r names x. In this node r is rebound to y, s takes page 0
-- through r, then s is sliced. In both cases the only upper bound given
-- is true at entry. In the second it is true of the old source alone.
private def reboundPageSlice (oldLong : Bool) : Option (Bool × Bool) := do
  let original := OwnTesting.pageAfterRebind
  let b ← original.prog[0]?
  let node ← b.nodes[2]?
  let init := nd [.init "x" (.leaf (lit (full [u 1, u 2]))),
                  .init "y" (.leaf (lit (full [u 3])))] [1]
  let nodes := if oldLong then b.nodes.set 0 init else b.nodes
  let evs := node.evs ++ [.formRange "s" (via "s") 0 2]
  let body := { b with nodes := nodes.set 2 { node with evs } }
  let L := { original with prog := [body] }
  let (m, f, .ok _ _ _) ← stepAt L (0, 2) | none
  let (c, a, _) ← nodeAt? cells L.prog L.pr 0 2
  let before := stepStoreBefore L m
  let rebound ← before 1
  guard (lenOf cells Sym.own m.store f.act (via "r") == some (if oldLong then 2 else 1))
  guard (lenOf cells Sym.own rebound f.act (via "r") == some (if oldLong then 1 else 2))
  guard (provedPage rebound f.act "y" 0)
  let source := if oldLong then via "r" [page 0] else at_ "y" [page 0]
  let facts : List (Query T) := [.le 0 2, .leLen 2 source]
  guard (facts.all fun q => q.holds cells Sym.own m.store f.act)
  let ctx := { c with pr := fun _ q => facts.contains q }
  let captures := capturesThrough ctx Sym.own f.act before a evs
  let last ← captures.rev.head?
  return ((passEvents ctx a evs).2.isEmpty, last.formed.isSome)

#eval expectEq "page through rebound r, upper bound on y or on entry r alone"
  ([false, true].map reboundPageSlice) [some (true, true), some (false, false)]

private def pageAliasSlice (suffix : Option (List (StepR T))) : Option (Bool × Bool × Bool × Bool) := do
  let (store, act, c, a) ← afterPageAppend
  let h ← a.holders.find? (·.name == "s")
  let h := match suffix with
    | none => h
    | some suf => { h with targets := [.cover (B "w") (2, "cur") suf {}] }
  let input := { a with holders := [h] }
  guard (provedPage store act "w" 1)
  let body := { c.body with locals := c.body.locals ++ [("q", "Range<u64>", .ref)] }
  let binds : List (Ev T) := [.formRef "q" (via "s"), .formRef "s" (at_ "w" [page 1])]
  let slice : Ev T := .formRange "q" (via "q") 0 1
  let ctx := { c with body, pr := fun _ q => q == .le 0 1 || q == .leLen 1 (via "s") }
  guard ((Query.leLen (Ty := T) 1 (via "s")).holds cells Sym.own store act)
  let captures := capturesThrough ctx Sym.own act (fun _ => some store) input (binds ++ [slice])
  let last ← captures.rev.head?
  let before := (passEvents ctx input binds).1
  let next := { ctx with node := c.node + 1, pr := fun _ q => q == .le 0 1 || q == .leLen 1 (via "q") }
  let nextEntry := (passInput next [before] []).1
  let held ← store.root? (.binding act "s")
  let nextStore ← store.put (Place.binding act "q") (some held)
  let sameNode := (passEvents ctx input (binds ++ [slice])).2.isEmpty
  let nextNode := (passEvents next nextEntry [slice]).2.isEmpty
  return (sameNode, last.formed.isSome, nextNode,
    (resolveFormation next Sym.own nextStore act [] (via "q" [.range "Range<u64>" 0 1])).isSome)

#eval expectEq "an alias keeps its extent after rebinding through an exact path or cover"
  ([none, some [page 1], some []].map pageAliasSlice) (List.replicate 3 (some (true, true, true, true)))

-- At entry s has the old page and q has the extended page. Rebinding q
-- to a slice of s gives q the shorter extent, even when the page step
-- is hidden in the cover's target.
private def coveredPageReslice (suffix : List (StepR T)) (useCapture : Bool) : Option (List String × Bool) := do
  let (store, act, c, a) ← afterPageAppend
  let w := Place.binding act "w"
  let store := store.setRoot (.binding act "q")
    (some (.range w.run [w.below [Layout.slots, 4], w.below [Layout.slots, 5]]))
  guard (lenOf cells Sym.own store act (via "s") == some 1)
  guard (lenOf cells Sym.own store act (via "q") == some 2)
  let body := { c.body with locals := c.body.locals ++ [("q", "Range<u64>", .ref)] }
  let direct := at_ "w" [page 1]
  guard (provedPage store act "w" 1)
  let seed := (passEvents { c with body } a [.formRef "s" direct, .formRef "q" direct]).1
  let names := ["s", "q"]
  let holders := if suffix.isEmpty then
      let bound := [Query.le 0 1, Query.leLen 1 direct]
      let backCtx := { c with body, pr := fun _ q => bound.contains q }
      let back := (passEvents backCtx seed [.formRange "s" (via "s") 0 1,
        .formRange "q" (via "q") 0 1]).1
      let entries := (seed.atHeader 2 names).holders
      let backs := [(back.atHeader 2 names)]
      (enterHolders 2 ("w" :: seed.live) entries (headerHolders [] entries 2 backs)).map (Holder.atHeader 2 names)
    else seed.holders.map fun h => { h with targets := [.cover (B "w") (2, h.name) suffix {}] }
  let expected := names.map fun n =>
    let anchor := if suffix.isEmpty then direct.atHeader 2 n else B "w"
    [Loc.cover anchor (2, n) suffix {}]
  guard (holders.map (·.targets) == expected)
  let input := { a with holders }
  let slice := StepR.range "Range<u64>" 0 1
  let hi : Sym := if useCapture then 1 else 2
  let source := if useCapture then via "s" [slice] else via "q"
  let facts : List (Query T) := [.le 0 1, .leLen 1 (via "s"), .le 0 hi, .leLen hi source]
  guard (facts.all fun q => q.holds cells Sym.own store act)
  let ctx := { c with body, pr := fun _ q => facts.contains q }
  let bind : Ev T := .formRange "q" (via "s") 0 1
  let evs := [bind, .formRange "q" (via "q") 0 hi]
  guard ((passEvents ctx input [bind]).2.isEmpty)
  let [first, last] := nodeCaptures ctx Sym.own act (fun _ => some store) input evs | none
  let (_, firstSel, _) ← first.formed
  guard (firstSel.places == [w.below [Layout.slots, 4]])
  return ((passEvents ctx input evs).2.map (·.rule), last.formed.isSome)

#eval expectEq "a covered page re-slice uses the saved slice extent"
  (coveredPageReslice [page 1] true) (some ([], true))
#eval expectEq "a covered page re-slice cannot use the old extent of the rebound name"
  (coveredPageReslice [page 1] false) (some (["REF-4"], false))
#eval expectEq "a re-slice of an opaque page uses the saved slice extent"
  (coveredPageReslice [] true) (some ([], true))
#eval expectEq "a re-slice of an opaque page cannot use the old extent of the rebound name"
  (coveredPageReslice [] false) (some (["REF-4"], false))

private def pageSliceAfterDescriptorEdit : Option (Bool × Bool) := do
  let (entry, act, c, a) ← afterPageAppend
  let len := (Place.binding act "w").below [Layout.len]
  let now ← entry.put len (some (.owned (u 5)))
  let base := at_ "w" [page 1]
  guard (provedPage now act "w" 1)
  let facts : List (Query T) := [.le 0 2, .leLen 2 base]
  guard (facts.all fun q => q.holds cells Sym.own entry act)
  let ctx := { c with pr := fun _ q => facts.contains q }
  let evs := [.formRange "s" base 0 2]
  let capture ← (capturesThrough ctx Sym.own act (fun _ => some now) a evs).rev.head?
  return ((passEvents ctx a evs).2.isEmpty, capture.formed.isSome)

#eval expectEq "re-slicing reads the descriptor from its formation snapshot"
  pageSliceAfterDescriptorEdit (some (true, false))

-- A loop cover with no page step. At entry q holds two slots and s and u
-- four. In the node s is rebound to a
-- slice of q (and u to an alias of s), then sliced again. The upper bound
-- is a fact true at entry about the old name, or about the slice the name
-- now holds [REF-4: `hi <= len` in the state before the step].
private def coverRebindSlice (viaAlias : Bool) (hi : Sym) (entryProof : Bool) :
    Option (List String × Bool) := do
  let (store, act, c, a) ← afterPageAppend
  let w := Place.binding act "w"
  let slots := fun (ks : List Nat) => ks.map fun k => w.below [Layout.slots, k]
  let store := store.setRoot (.binding act "q") (some (.range w.run (slots [4, 5])))
  let store := store.setRoot (.binding act "s") (some (.range w.run (slots [0, 1, 2, 3])))
  let store := store.setRoot (.binding act "u") (some (.range w.run (slots [0, 1, 2, 3])))
  guard (lenOf cells Sym.own store act (via "q") == some 2)
  guard (lenOf cells Sym.own store act (via "s") == some 4)
  let body := { c.body with locals := c.body.locals ++
    [("q", "Range<u64>", .ref), ("u", "Range<u64>", .ref), ("t", "Range<u64>", .ref)] }
  let direct := at_ "w" [page 1]
  let seed := (passEvents { c with body } a
    [.formRef "s" direct, .formRef "q" direct, .formRef "u" direct]).1
  let holders := seed.holders.map fun h =>
    { h with targets := [.cover (B "w") (2, h.name) [] {}] }
  let input := { seed with holders, refSubjects := [] }
  let sliced := if viaAlias then "u" else "s"
  let slice := StepR.range "Range<u64>" 0 2
  let source : RPlace T := if entryProof then via sliced else via "q" [slice]
  let facts : List (Query T) := [.le 0 2, .leLen 2 (via "q"), .le 0 hi, .leLen hi source]
  guard (facts.all fun f => f.holds cells Sym.own store act)
  let ctx := { c with body, pr := fun _ f => facts.contains f }
  let evs : List (Ev T) := [.formRange "s" (via "q") 0 2] ++
    (if viaAlias then [.formRef "u" (via "s")] else []) ++
    [.formRange "t" (via sliced) 0 hi]
  let last ← (capturesThrough ctx Sym.own act (fun _ => some store) input evs).rev.head?
  return ((passEvents ctx input evs).2.map (·.rule), last.formed.isSome)

#eval expectEq "an ordinary cover re-slice cannot use the entry extent of a name rebound in the node"
  ([false, true].map fun viaAlias => coverRebindSlice viaAlias 3 true)
  (List.replicate 2 (some (["REF-4"], false)))
#eval expectEq "an ordinary cover re-slice may use the extent of the slice the name now holds"
  ([false, true].map fun viaAlias => coverRebindSlice viaAlias 2 false)
  (List.replicate 2 (some ([], true)))

-- Two edges join, one holding s as it was at entry and one holding the
-- page formed afresh with both slots. The proof about the direct page
-- is true on both and cannot support the entry capture of the join.
private def joinedPageSlice (hi : Sym) (source : RPlace T) : Option (List String) := do
  let (store, act, c, a) ← afterPageAppend
  guard (provedPage store act "w" 1)
  let fresh := (passEvents c a [.formRef "s" (at_ "w" [page 1])]).1
  let facts : List (Query T) := [.le 0 hi, .leLen hi source]
  guard (facts.all fun f => f.holds cells Sym.own store act)
  let ctx := { c with node := c.node + 1, pr := fun _ f => facts.contains f }
  let (entry, _) := passInput ctx [fresh, a] []
  guard (entry.refSubjects.isEmpty)
  return (passEvents ctx entry [.formRange "s" (via "s") 0 hi]).2.map (·.rule)

#eval expectEq "a join of a fresh page and a held page asks the extent held at its entry"
  [joinedPageSlice 2 (at_ "w" [page 1]), joinedPageSlice 1 (via "s")]
  [some ["REF-4"], some []]

-- s is bound to the whole page, sliced to one slot and sliced again to
-- two. The fact is about the whole page, which no longer is its extent.
private def repeatedRebind : Option (List String × Bool) := do
  let (store, act, c, a) ← afterPageAppend
  guard (provedPage store act "w" 1)
  let direct := at_ "w" [page 1]
  let evs : List (Ev T) :=
    [.formRef "s" direct, .formRange "s" (via "s") 0 1, .formRange "s" (via "s") 0 2]
  let facts : List (Query T) := [.le 0 1, .leLen 1 direct, .le 0 2, .leLen 2 direct]
  guard (facts.all fun f => f.holds cells Sym.own store act)
  let ctx := { c with pr := fun _ f => facts.contains f }
  let last ← (capturesThrough ctx Sym.own act (fun _ => some store) a evs).rev.head?
  return ((passEvents ctx a evs).2.map (·.rule), last.formed.isSome)

#eval expectEq "a slice rebound twice keeps the extent of its last binding"
  repeatedRebind (some (["REF-4"], false))

private def shortRing : Owned := storage 2 1 0 [some (u 1), some (u 2)]

#eval expectEq "len past cap: ring filled and last parts, slots range, paged page"
  [windowStep shortRing (.part "Ring<u64>" .filled), windowStep shortRing (.part "Ring<u64>" .last),
   windowStep (storage 2 1 0 [some (u 1), some (u 2)]) (.range "Slots<u64>" 0 2),
   windowStep (storage 5 4 0 ((List.range 5).map fun k => some (u k))) (.page "Paged<u64>" 1)]
  [(some (slotList [0, 0]), none, false, false), (some (slotList [0]), none, false, false),
   (some (slotList [0, 1]), none, false, false), (some (slotList [4]), none, false, false)]

private def wrappedRing : Owned := storage 2 2 1 [some (u 1), some (u 2)]

private def roomyRing : Owned := storage 2 3 2 [some (u 2), none, some (u 1)]

#eval expectEq "lawful: wrapped ring, full ring's next, vacant free slot, page within capacity"
  [windowStep wrappedRing (.index "Ring<u64>" 0), windowStep wrappedRing (.index "Ring<u64>" 1),
   windowStep wrappedRing (.part "Ring<u64>" .filled), windowStep wrappedRing (.part "Ring<u64>" .next),
   windowStep roomyRing (.part "Ring<u64>" .filled), windowStep roomyRing (.part "Ring<u64>" .free),
   windowStep (storage 5 8 0 ((List.range 5).map fun k => some (u k))) (.page "Paged<u64>" 1)]
  ([[1], [0], [1, 0], [], [2, 0], [1], [4]].map fun ks =>
    (some (slotList ks), some (slotList ks), true, true))

/-! ## One edit below a ring or a run of segments -/

private def editSelections (tc : TypeCells T) (ty : T) (v : Owned)
    (edit : Path) (replacement : Option Nat) (steps : List (StepR T)) :
    Option (Bool × List (Option (Bool × List Nat))) := do
  let act : ActId := ([], 0)
  let q := Place.binding act "base"
  let rt := fun r => if r == q.root then some ty else none
  let before : Store := { roots := [(q.root, .owned v)], acts := [act] }
  let dest := q.below edit
  let stop : Row Unit := .finish (.goto ())
  let row := match replacement with
    | some n => Row.write dest (.owned (u n)) stop
    | none => Row.consume dest (fun _ => stop)
  let .ok after [.access a _] _ := execRow {} row before [] | none
  guard (a.place == dest && after.get? dest == replacement.map (fun n => .owned (u n)))
  let selection := fun s step => do
    let known ← concretize tc Sym.own s act (at_ "base" [step])
    let mapped ← stepsFrom tc Sym.own s (.one q) [step]
    guard (known.base? == mapped.base? && known.places == mapped.places)
    guard (known.base?.all (· == q))
    let slots ← known.places.mapM fun p => do
      let k ← p.path.getLast?
      guard (p == q.below (Layout.slotPath k))
      pure k
    return (known.base?.isSome, slots)
  return ((RowEdit.addressTy tc before rt dest).isSome,
    steps.map (selection before) ++ steps.map (selection after))

#eval expectEq "one ring edit: rewriting or clearing a sibling slot, or writing the head"
  [editSelections cells "Ring<u64>" roomyRing (Layout.slotPath 0) (some 9) [.index "Ring<u64>" 0],
   editSelections cells "Ring<u64>" roomyRing (Layout.slotPath 0) none [.index "Ring<u64>" 0],
   editSelections cells "Ring<u64>" roomyRing [Layout.head] (some 0) [.index "Ring<u64>" 0]]
  [some (true, [some (false, [2]), some (false, [2])]),
   some (true, [some (false, [2]), some (false, [2])]),
   some (false, [some (false, [2]), some (false, [0])])]

private def editSegmentSelections (edit : Path) (replacement : Option Nat) :=
  let tc := { (runCells []) with segmentExtent := fun _ => L3.checkedExtent L3.segmentsLengths }
  editSelections tc "Segments<u64>" (L3.segmentsMake [0, 1, 1] (u 6)) edit replacement [seg 0, seg 1]

#eval expectEq "one segment edit: rewriting or clearing a slot, or writing a boundary"
  [editSegmentSelections (Layout.slotPath 1) (some 9), editSegmentSelections (Layout.slotPath 1) none,
   editSegmentSelections [Layout.slots + 1, 1] (some 1)]
  [some (true, [some (true, []), some (true, [0]), some (true, []), some (true, [0])]),
   some (true, [some (true, []), some (true, [0]), some (true, []), some (true, [0])]),
   some (false, [some (true, []), some (true, [0]), some (true, [0]), some (true, [])])]

/-! ## An empty range at the end of a window [WIN-2, REF-4, OP-10]

As in `emptyUnderWrite`, the second parameter need have no entry in the
row. The range selects no elements. The take consumes the last slot
and changes the length, leaving the range's base in place. The callee
returns in the node of the take so that the function-wide answer about
the length at formation is asked at no later node. -/

private def endRange : RPlace T := ⟨.refParam "q", [.range "Slots<u64>" 1 1]⟩

private def endApart : Query T :=
  .apart endRange ⟨.refParam "p", [.part "Slots<u64>" .filled]⟩

private def emptyAtTake (same answer : Bool) (compareBoth : Bool := false) : Lowered :=
  { prog := [{
      locals := [("x", "Slots<u64>", .own), ("y", "Slots<u64>", .own)],
      nodes := [
        nd [.init "x" (.leaf (lit (full [u 1])))] [1],
        nd [.init "y" (.leaf (lit (full [u 2])))] [2],
        nd [.call 1 [.ref (B "x"), .ref (B (if same then "x" else "y"))] [B "x"] [] false] [3],
        nd [.scopeExit [["x", "y"]]] [4],
        nd [retStatus 0] []] },
    { params := [("p", "Slots<u64>", .ref), ("q", "Slots<u64>", .ref)],
      locals := [("r", "Range<u64>", .ref), ("last", "u64", .own)],
      row := [rowWrites "p"] ++ (if same && !compareBoth then [] else [rowReads "q"]),
      nodes := [
        nd [.formRange "r" (via "q") 1 1] [1],
        nd [.pop (via "p") "last", retUnit] []] }],
    facts := [(1, .le 1 1), (1, .leLen 1 ⟨.refParam "q", []⟩)] ++
      (if answer then [(1, endApart)] else []) }

-- Remove just the answer on the same window, then use a separate
-- window with both parameters in the row the caller compares.
private def takeCases : List Lowered :=
  [emptyAtTake true true, emptyAtTake true false, emptyAtTake false true]

private def takeGround (L : Lowered) : Option (Bool × Bool × Bool × Bool) := do
  let (m, f, _) ← stepAt L (1, 1)
  let (c, _, _) ← nodeAt? cells L.prog L.pr 1 1
  let p : RPlace T := ⟨.refParam "p", []⟩
  let q : RPlace T := ⟨.refParam "q", []⟩
  let val := ownAt L (1, 1)
  let some (.one x) := concretize cells val m.store f.act p | none
  let some (.one y) := concretize cells val m.store f.act q | none
  guard (x == Place.binding ([], 0) "x" && (y == x || y == Place.binding ([], 0) "y"))
  let covered := underRow cells c.proves c.body.row false (.path endRange) &&
    underRow cells c.proves c.body.row true (.path (p.extend [.part "Slots<u64>" .filled]))
  return (c.proves endApart, covered, (Query.apart q p).holds cells val m.store f.act,
    refArgsApart cells L.pr L.prog)

#eval expectEq "end take: answer, covering entries, actual windows apart, caller comparison"
  ((takeCases ++ [emptyAtTake true true true]).map takeGround)
  [some (true, false, false, true), some (false, false, false, true),
   some (true, true, true, true), some (true, true, false, false)]

#eval expectEq "end take: running nodes with an unsupported separation answer"
  ((takeCases ++ [emptyAtTake true true true]).map fun L => (checkRun L).of "ApartGround")
  [["function 1 node 0", "function 1 node 1"], [], [], ["function 1 node 0", "function 1 node 1"]]

-- A shorter cut cannot borrow the comparison of two longer paths.
-- At a constant the compared parameter must be written [CONST-2].
private def comparedCuts : List Bool :=
  let act : ActId := ([], 1)
  let x := Place.binding ([], 0) "x"
  let st : Store := { roots := [(.binding act (entryName "p"), .ref x),
    (.binding act (entryName "q"), .ref x)] }
  let p : RPlace T := ⟨.refParam "p", []⟩
  let q : RPlace T := ⟨.refParam "q", [.field 1]⟩
  let k : RPlace T := ⟨.constant "k", []⟩
  let w := p.extend [.field 0]
  let row := [rowWrites "p" [.field 0], rowReads "q" [.field 1]]
  let reads := [rowReads "p" [.field 0], rowReads "q" [.field 1]]
  let test := fun (r : List RowEntry) => apartGround cells (fun _ => false)
    { params := [("p", "u64", .ref), ("q", "u64", .ref), ("o", "u64", .own)], row := r,
      nodes := [nd [.atomicBegin "s" (B "h") []] []] } Sym.own st act
  [test row w q, test row q w, test row p q, test row (p.extend [.field 1]) q,
   test reads w q, test row w k, test row k w, test reads k w,
   test row w ⟨.state "s", []⟩, test [] w ⟨.state "s", []⟩, test [] ⟨.state "s", []⟩ w,
   test row w ⟨.state "t", []⟩, test row ⟨.refParam "o", []⟩ ⟨.state "s", []⟩,
   test [] (w.extend [.deref]) ⟨.state "s", []⟩]

#eval expectEq "separation grounds at cuts, read pairs, constants and state" comparedCuts
  [true, true, false, false, false, true, true, false,
    true, true, true, false, false, false]

-- Two slices of one array have a common base. The caller compares the
-- actual slices, and the parameters name just the captured elements.
private def adjacentRanges : Lowered :=
  let left := at_ "a" [.range "Array<u64>" 0 1]
  let right := at_ "a" [.range "Array<u64>" 1 2]
  { prog := [{
      locals := [("a", "Array<u64>", .own)],
      nodes := [
        nd [.init "a" (.leaf (lit (full [u 1, u 2])))] [1],
        nd [.call 1 [.ref left, .ref right] [left] [] false] [2],
        nd [.scopeExit [["a"]]] [3],
        nd [retStatus 0] []] },
    { params := [("p", "Range<u64>", .ref), ("q", "Range<u64>", .ref)],
      row := [rowWrites "p", rowReads "q"],
      nodes := [nd [retUnit] []] }],
    facts := [(0, .le 0 1), (0, .le 1 1), (0, .le 1 2),
      (0, .leLen 1 (B "a")), (0, .leLen 2 (B "a")),
      (1, .apart ⟨.refParam "p", []⟩ ⟨.refParam "q", []⟩)] }

private def adjacentSelections : Option (Bool × Bool × Bool) := do
  let L := adjacentRanges
  let (m, f, _) ← stepAt L (1, 0)
  let some (.elems x [p]) := rootSel m.store f.act (.refParam "p") | none
  let some (.elems y [q]) := rootSel m.store f.act (.refParam "q") | none
  guard (x == y && p == x.below [Layout.slots, 0] && q == x.below [Layout.slots, 1])
  return (refArgsApart cells L.pr L.prog, (apartFailing L).isEmpty, ((checkRun L).of "ApartGround").isEmpty)

#eval expectEq "adjacent ranges: caller comparison, listed answer and its ground"
  adjacentSelections (some (true, true, true))

private def takeSelection (L : Lowered) : Option (Bool × Bool × Bool × Bool × Bool) := do
  let (m, f, .ok store events _) ← stepAt L (1, 1) | none
  let (st, _) ← rootFrame m
  let (c, a, node) ← nodeAt? cells L.prog L.pr 1 1
  let some (.pop window dest) := node.evs.head? | none
  let out ← ((analyzeBody cells (L.pr 1) c.body).pass.outs[1]?).bind id
  let h ← out.holders.find? (·.name == "r")
  let some (.ref p _) := m.store.root? (.binding f.act "p") | none
  let some (.range q [] _) := m.store.root? (.binding f.act "r") | none
  let some (.range q' [] _) := store.root? (.binding f.act "r") | none
  guard (q == q')
  let val := ownAt L (1, 1)
  let steps := rowAccesses st.reach f.point (L.rowAt f.point f.act) m.store (RowEvent.accesses events).length
  let [_, _, _, take, shorten, put] := steps.drop (resolveAccesses (keyWidths Sym.own) c a window).length | none
  let last := p.below [Layout.slots, 0]
  guard (take.access.kind == .consume && take.access.place == last &&
    take.before.holds last && !take.after.holds last &&
    put.access.kind == .write && put.access.place == Place.binding f.act dest)
  guard (shorten.access.kind == .write && shorten.access.place == p.below [Layout.len] &&
    wordAt take.after p Layout.len == some 1 && wordAt shorten.before p Layout.len == some 1 &&
    wordAt shorten.after p Layout.len == some 0 &&
    shorten.before.root? (.binding f.act "r") == some (.range q []) &&
    (Loc.path endRange).boundedAt cells val shorten.before f.act)
  guard (targetsShared cells val m.store (frameTypes L st.frames m.store) c.body f.act (fun _ => none) a)
  let kept := targetsShared cells val store (frameTypes L st.frames store) c.body f.act (fun _ => none) out
  return (p == q, endApart.holds cells val m.store f.act, h.invalid.isNone,
    (Loc.path endRange).boundedAt cells val store f.act, kept)

#eval expectEq "end take: verdict, missing premises, first unrealized step and exit"
  (takeCases.map runVerdict) (List.replicate 3 ([], [], none, some 0))
#eval expectEq "end take: program, trace, all answers, frame on entry, off-row answers"
  (takeCases.map fun L => (premisesHold L, OwnTesting.runChecks L, factsHoldAt L (fun _ => true),
    agreesIn L (1, 1) (fun _ s => s), apartOffRowIn L))
  [(true, true, true, true, 1), (true, true, true, true, 0), (true, true, true, true, 0)]
#eval expectEq "end take: same base, apart holds, valid in analysis, bound after take, sharing kept"
  (takeCases.map takeSelection)
  [some (true, true, true, false, false), some (true, true, false, false, true),
    some (false, true, true, true, true)]
#eval expectEq "end take: rows losing the last witness"
  (takeCases.map fun L => findingsOfKind (targetFindings L) "RowKeepsSharing")
  [["function 1 node 1"], [], []]

example {C P Ty : Type} [Code C P] [DecidableEq Ty] {d : RowContext C P Ty}
    {pre post : List (Ev Ty)} {p : RPlace Ty} {dest : String} {s : Store} {prior : List RowEvent}
    {G : TargetMap} {h : Holder Ty} {y : Sel}
    (k : d.toRowRun.TakeAccesses pre p dest s prior)
    (events : d.node.evs = pre ++ .pop p dest :: post) (boundary : d.boundary pre s prior)
    (shared : targetsShared d.R.tc (d.R.val d.m d.f) s (d.R.rootTy d.st.frames s) d.b d.f.act G
      (d.captures pre).input = true)
    (member : h ∈ (d.captures pre).input.holders)
    (survives : h ∈ (evStep d.context (d.captures pre).input (.pop p dest)).1.holders)
    (valid : h.invalid = none)
    (selected : (s.root? (.binding d.f.act h.name)).bind Held.sel? = some y) :
    (∃ i < Layout.slots, y = .one (k.window.below [i])) ∨ RowComparison.NoProper (.one k.window) y :=
  RowPop.window_noProper k events boundary shared member survives valid selected

/-! ## A temporary overwritten before handoff

The loop gives cur a cover of p. Two preparations in one node write the
same temporaries. This is a graph of the ownership model, not a source
return [FN-10]. Change the first write of the argument reached through
cur. The second preparation leaves exactly the ordinary arguments. The
node's form lets only scope exits come after a self-tail call
(`tailCallEnds`), so these graphs are not formed (`premisesHold` false); the
realization checks below are read of their steps all the same. -/

private def changeFirstArgument (sibling : Bool) : Row Pt → Row Pt
  | .read p k => .read p fun h => changeFirstArgument sibling (k h)
  | .write p (.ref q ks) next =>
    let slot := q.below [Layout.slots, 0]
    let h := if sibling then Held.ref ⟨q.root, [1]⟩ ks else .range q.run [slot, slot] ks
    .write p h next
  | .write p h next => .write p h (changeFirstArgument sibling next)
  | row => row

private def twicePrepared (change : Bool) (rebind : Bool := false) : Lowered :=
  let prepare : Ev T := .call 1 [.own (lit (bool false)), .ref (via "cur"), .ref (via "p")] [] [] true
  let between : List (Ev T) := if rebind then [.formRef "cur" (via "p" [.field 1])] else []
  { prog := [{
      locals := [("x", "Pair", .own)],
      nodes := [
        nd [.init "x" (.agg false 0 [lit (u 1), lit (u 2)])] [1],
        nd [.call 1 [.own (lit (bool true)), .ref (at_ "x" [.field 0]), .ref (B "x")] [] [] false] [2],
        nd [.scopeExit [["x"]]] [3], nd [retStatus 0] []] },
    { params := [("more", "bool", .own), ("r", "u64", .ref), ("p", "Pair", .ref)],
      locals := [("cur", "u64", .ref)], row := [rowReads "p"],
      nodes := [
        nd [.branch (B "more")] [1, 6],
        nd [.formRef "cur" (via "p" [.field 0])] [2],
        nd [.branch (B "more")] [3, 5],
        nd ([prepare] ++ between ++ [prepare, .scopeExit [["more", "r", "p", "cur"]]]) [4],
        nd [.transfer 1 3] [],
        nd [.formRef "cur" (via "p" [.field 1]), .scopeExit []] [] (some 2),
        nd [retUnit] []] }],
    patch := if change then [((1, 3), changeFirstArgument false)] else [] }

private def otherField : Lowered :=
  { (twicePrepared false) with patch := [((1, 3), changeFirstArgument true)] }

private def preparationChecks (L : Lowered) : Option (List Bool) := do
  let pt := (1, 3)
  let (m, f, .ok store events _) ← stepAt L pt | none
  let (st, _) ← rootFrame m
  let (c, a, node) ← nodeAt? cells L.prog L.pr 1 3
  let cur ← (m.store.root? (.binding f.act "cur")).bind Held.sel?
  let G : TargetMap := fun t => if t == (2, "cur") then some cur else none
  let n := (nodeAccesses (keyWidths Sym.own) c a (node.evs.take 1)).length
  let now ← stepStoreBefore L m n
  let next ← (RowEvent.accesses events)[n]?
  return [premisesHold L, coveredAt L 1 3 "cur", agreesIn L pt (fun _ s => s),
    targetsShared cells (ownAt L pt) m.store (frameTypes L st.frames m.store) c.body f.act G a,
    next.place == Place.binding f.act "cur", heldWellFormed now f.act, heldWellFormed store f.act,
    OwnTesting.runChecks L]

#eval expectEq "argument preparations, program and execution" (runVerdict (twicePrepared false))
  ([], [], none, some 0)
#eval expectEq "argument preparations, the nodes not formed"
  ([twicePrepared false, twicePrepared false true].map unformedNodes) [[(1, 3)], [(1, 3)]]
#eval expectEq "argument preparations, ordinary prefix" (preparationChecks (twicePrepared false))
  (some [false, true, true, true, true, true, true, true])
#eval expectEq "repeated slot, prefix before the second preparation" (preparationChecks (twicePrepared true))
  (some [false, true, true, true, true, false, true, false])
#eval expectEq "repeated slot, first unrealized row" (firstUnrealized (twicePrepared true))
  (some "function 1 node 3: what it leaves")

private def firstArgumentChecks (L : Lowered) : Option (List Bool) := do
  let (m, f, .ok store _ _) ← stepAt L (1, 3) | none
  let (c, a, node) ← nodeAt? cells L.prog L.pr 1 3
  let now ← stepStoreBefore L m (nodeAccesses (keyWidths Sym.own) c a (node.evs.take 1)).length
  let selects := fun s => tailArgsHeld c (ownAt L (1, 3)) s f.act a node.evs
  return [tailCallsTransfer L.prog, heldWellFormed now f.act, selects now, selects store]

#eval expectEq "two preparations, order, distinct slots and selection at first and last write"
  ([twicePrepared false, twicePrepared true, otherField].map firstArgumentChecks)
  [some [false, true, true, true], some [false, false, false, true], some [false, true, false, true]]
#eval expectEq "other field, prefix before the second preparation" (preparationChecks otherField)
  (some [false, true, true, true, true, true, true, false])
#eval expectEq "other field, first unrealized row" (firstUnrealized otherField)
  (some "function 1 node 3: what it leaves")

-- A check against the last temporary alone would conflate the two
-- selections when a source binding changes between preparations.
private def differentPreparations : Option (List Bool) := do
  let L := twicePrepared false true
  let (m, f, .ok store _ _) ← stepAt L (1, 3) | none
  let (c, a, node) ← nodeAt? cells L.prog L.pr 1 3
  let now ← stepStoreBefore L m (nodeAccesses (keyWidths Sym.own) c a (node.evs.take 1)).length
  let r := Root.binding f.act (tempName "arg" 1)
  let some (.ref first []) := now.root? r | none
  let some (.ref last []) := store.root? r | none
  return [first.root == last.root, first.path == [0], last.path == [1],
    premisesHold L, OwnTesting.runChecks L]

#eval expectEq "rebind between preparations" differentPreparations
  (some [true, true, true, false, true])

-- Under the loop cover of sliceArgument, prepare cur^[0..1], cur^[2..2],
-- cur^[0..2] and cur^[0..1] in one node. Only the middle two writes can
-- change. Each must keep its own base and element order [REF-4, FN-10].
-- The node's form refuses the later preparations (`tailCallEnds`).
private def rangePreparations (moveBase reverseSlots repeatSlot : Bool) : IO Unit := do
  let l := sliceArgument .tail 2
  let b := l.prog.getD 1 {}
  let prepare (lo hi : Nat) : Ev T :=
    .call 1 [.own (lit (bool false)), .ref (via "cur" [.range "Range<u64>" lo hi])] [] [] true
  let node := nd [prepare 0 1, prepare 2 2, prepare 0 2, prepare 0 1,
    .scopeExit [["x", "cur"], ["more", "p"]]] [5]
  let change (_ : Place) (h : Held) : Held := match h with
    | .range base [] ks => if moveBase then .range (base.below [Layout.slots, 0]).run [] ks else h
    | .range base [x, y] ks =>
      if repeatSlot then .range base [x, x] ks else if reverseSlots then .range base [y, x] ks else h
    | _ => h
  let l := { l with
    prog := l.prog.set 1 { b with nodes := b.nodes.set 4 node }
    facts := (1, .le 2 2) :: l.facts
    patch := [((1, 4), patchRow change id)] }
  expectEq "covered range preparations" (premisesHold l, unformedNodes l, coveredAt l 1 4 "cur",
    factsHoldAt l (· == 4)) (false, [(1, 4)], true, true)
  let some (m, f, .ok store rows _) := stepAt l (1, 4) | throw (IO.userError "no preparation step")
  let some (.range base [x, y] []) := m.store.root? (.binding f.act "cur") |
    throw (IO.userError "expected the two input slots")
  let arg := Root.binding f.act (tempName "arg" 1)
  let writes := rows.filterMap fun
    | .refBind r es ⟨some q, []⟩ => if r == arg then some (q, es) else none
    | _ => none
  let emptyBase := if moveBase then x.run else base
  let both := if repeatSlot then [x, x] else if reverseSlots then [y, x] else [x, y]
  expectEq "all four temporary records"
    (writes == [(base, [x]), (emptyBase, []), (base, both), (base, [x])]) true
  let some (c, a, _) := nodeAt? cells l.prog l.pr 1 4 |
    throw (IO.userError "no preparation node")
  let some wellFormed := ([1, 2, 3, 4] : List Nat).mapM (fun n => do
    let count := (nodeAccesses (keyWidths Sym.own) c a (node.evs.take n)).length
    let s ← stepStoreBefore l m count
    return heldWellFormed s f.act)
    | throw (IO.userError "no preparation prefix store")
  expectEq "held ranges after each preparation" wellFormed [true, true, !repeatSlot, true]
  let some (.range q es []) := store.root? arg | throw (IO.userError "no final range")
  let run := checkRun l
  expectEq "unchanged handoff" (q == base && es == [x], run.exit) (true, some 0)
  expectEq "range preparation at an interior event" (run.of "realizes").head?
    (if moveBase || reverseSlots || repeatSlot then some "function 1 node 4: what it leaves" else none)

#eval rangePreparations false false false
#eval rangePreparations true false false
#eval rangePreparations false true false
#eval rangePreparations false false true

/-! ## A take through a ring [OP-10]

The lowering saves the selected window. To test the relation on other
code, let the length write, which follows the consumption at once, land at
the length of window `slot` of the ring. With slot zero the write is at the
window the take read, and with slot one at the other window. -/

private def moveLength (slot : Nat) : Row Pt → Row Pt
  | .read p k => .read p fun h => moveLength slot (k h)
  | .consume p k mark => .consume p (fun h => moveLength slot (k h)) mark
  | .write _ len next => .write ((Place.binding oneAct "w").below [Layout.slots, slot, Layout.len]) len next
  | row => row

private def nestedTake (change : Option Nat) : Lowered :=
  let ring := "Ring<Slots<u64>>"
  let base := at_ "w" [.index ring 0]
  { prog := [{
      locals := [("w", ring, .own), ("x", "u64", .own)],
      nodes := [
        nd [.init "w" (.leaf (lit (full [full [u 1], full [u 2]])))] [1],
        nd [.pop base "x"] [2],
        nd [.scopeExit [["w", "x"]]] [3],
        nd [retStatus 0] []] }],
    patch := change.toList.map fun i => ((0, 1), moveLength i) }

private def windowChecks (L : Lowered) : Option (List Bool) := do
  let pt := (0, 1)
  let (m, f, .ok _ events _) ← stepAt L pt | none
  let (st, _) ← rootFrame m
  let (c, a, node) ← nodeAt? cells L.prog L.pr 0 1
  let [.pop p dest] := node.evs | none
  let n := (resolveAccesses (keyWidths Sym.own) c a p).length
  let [len, head, cap, take, shorten, put] := (RowEvent.accesses events).drop n | none
  let some (.one q) := resolveFormation c Sym.own m.store f.act [] p | none
  guard (len.place == q.below [Layout.len] && head.place == q.below [Layout.head] &&
    cap.place == q.below [Layout.cap] && take.kind == .consume &&
    take.place == q.below [Layout.slots, 0] && put.place == Place.binding f.act dest &&
    shorten.kind == .write)
  let before ← stepStoreBefore L m (n + 4)
  let some (.one q') := resolveFormation c Sym.own before f.act [] p | none
  return [premisesHold L, agreesIn L pt (fun _ s => s),
    targetsShared cells Sym.own m.store (frameTypes L st.frames m.store) c.body f.act (fun _ => none) a,
    OwnTesting.traceChecks L (checkRun L), len.place == shorten.place,
    q'.below [Layout.len] == shorten.place, OwnTesting.runChecks L]

#eval expectEq "take, lowering and length write at the window read, or at the other window"
  ([none, some 0, some 1].map fun change => windowChecks (nestedTake change))
  [some [true, true, true, true, true, true, true], some [true, true, true, true, true, true, true],
   some [true, true, true, true, false, false, false]]
#eval expectEq "take, changing the window at the length write"
  (runVerdict (nestedTake (some 1))) ([], [], some "function 0 node 1", some 0)

-- `held = &w[j]`, then `x = take_back(w[i])` and a read of `held`'s length.
-- `i` and `j` are two bindings with no fact relating them, so the judgment
-- does not know whether `held` names the window the take shortens. It names a
-- window either way and stays valid [OP-10, OWN-7].
private def takeBesideHeld (i j : Nat) : Lowered :=
  let ring := "Ring<Slots<u64>>"
  { prog := [{
      locals := [("w", ring, .own), ("i", "u64", .own), ("j", "u64", .own), ("held", "Slots<u64>", .ref),
        ("x", "u64", .own)],
      syms := [(100, "i"), (101, "j")],
      nodes := [
        nd [.init "w" (.leaf (lit (full [full [u 1, u 2], full [u 3, u 4]]))),
          .init "i" (.leaf (lit (u i))), .init "j" (.leaf (lit (u j)))] [1],
        nd [.formRef "held" (at_ "w" [.index ring 101])] [2],
        nd [.pop (at_ "w" [.index ring 100]) "x"] [3],
        nd [.read (via "held" [.measure Layout.len])] [4],
        nd [.scopeExit [["w", "i", "j", "held", "x"]]] [5],
        nd [retStatus 0] []] }] }

-- The length at the window `held` names, before and after the take.
private def heldLengths (L : Lowered) : Option (Option Nat × Option Nat) := do
  let (m, f, .ok after _ _) ← stepAt L (0, 2) | none
  let [q] := (← m.store.root? (Place.binding f.act "held").root).targets.getD [] | none
  return (wordAt m.store q Layout.len, wordAt after q Layout.len)

#eval expectEq "take beside a reference to a window at another index: accepted and realized"
  ([(0, 0), (1, 1), (0, 1), (1, 0)].map fun (i, j) => runVerdict (takeBesideHeld i j))
  (List.replicate 4 ([], [], none, some 0))
#eval expectEq "take beside a reference to a window at another index: the length it reads"
  ([(0, 0), (1, 1), (0, 1), (1, 0)].map fun (i, j) => heldLengths (takeBesideHeld i j))
  [some (some 2, some 1), some (some 2, some 1), some (some 2, some 2), some (some 2, some 2)]

-- Read the other window's length first. That event itself reads the
-- ring's head and capacity. Its length address must not be used for
-- the take, even when it matches the final write [OP-10].
private def takeAfterRead (i : Nat) : Lowered :=
  let l := nestedTake (some i)
  let b := l.prog.getD 0 {}
  let ring := "Ring<Slots<u64>>"
  let node := nd [.read (at_ "w" [.index ring 1, .measure Layout.len]),
    .pop (at_ "w" [.index ring 0]) "x"] [2]
  { l with prog := [{ b with nodes := b.nodes.set 1 node }] }

#eval expectEq "take after a length read of the other window"
  (runVerdict (takeAfterRead 0)) ([], [], none, some 0)
#eval expectEq "take writing the length read by the preceding event"
  (runVerdict (takeAfterRead 1)) ([], [], some "function 0 node 1", some 0)

-- Logical slots 0 and 1 of roomyRing occupy physical slots 2 and 0.
-- The length reads on either side delimit the take within the row.
private def wrappedTake : Lowered :=
  let len := at_ "w" [.measure Layout.len]
  { prog := [{
      locals := [("w", "Ring<u64>", .own), ("x", "u64", .own)],
      nodes := [
        nd [.init "w" (.leaf (lit roomyRing))] [1],
        nd [.read len, .pop (B "w") "x", .read len] [2],
        nd [.scopeExit [["w", "x"]]] [3],
        nd [retStatus 0] []] }] }

private def wrappedTakeAccesses : Bool :=
  match stepAt wrappedTake (0, 1) with
  | some (m, f, .ok after events _) =>
    let w := Place.binding f.act "w"
    let len := w.below [Layout.len]
    let last := w.below [Layout.slots, 0]
    let first := w.below [Layout.slots, 2]
    decide (RowEvent.accesses events = [
      ⟨.read, len, false, false⟩,
      ⟨.read, len, false, false⟩,
      ⟨.read, w.below [Layout.head], false, false⟩,
      ⟨.read, w.below [Layout.cap], false, false⟩,
      ⟨.consume, last, false, false⟩,
      ⟨.write, len, false, false⟩,
      ⟨.write, Place.binding f.act "x", false, false⟩,
      ⟨.read, len, false, false⟩]) &&
      wordAt m.store w Layout.len == some 2 && wordAt after w Layout.len == some 1 &&
      after.holds first && !after.holds last
  | _ => false

#eval expectEq "take inside a row: six accesses of a wrapped take" wrappedTakeAccesses true
#eval expectEq "take inside a row: the wrapped take realizes its node"
  (runVerdict wrappedTake) ([], [], none, some 0)

/-! ## A take whose window lies under its destination [OP-10]

`x = take_back(x.w)` hands over the last node of `x`'s window and writes the
window's length, and the result then replaces `x`. The length belongs to the
window the take shortened, so it is written before the result replaces `x`
[SET-1]: the new `x`, the node that was handed over, keeps the window it had,
two slots and length 2. The second program takes through a reference to the
same window. -/

private def winLeaf : Owned := strct [storage 0 0 0 []]
private def winInner : Owned := strct [storage 2 2 0 [some winLeaf, some winLeaf]]
private def winOuter : Owned := strct [storage 1 1 0 [some winInner]]

private def takeUnderDestination : Lowered :=
  { prog := [{
      locals := [("x", "WinNode", .own)],
      nodes := [
        nd [.init "x" (.leaf (lit winOuter))] [1],
        nd [.pop (at_ "x" [.field 0]) "x"] [2],
        nd [.scopeExit [["x"]]] [3],
        nd [retStatus 0] []] }] }

private def takeUnderDestinationViaRef : Lowered :=
  { prog := [{
      locals := [("x", "WinNode", .own), ("r", "Slots<WinNode>", .ref)],
      nodes := [
        nd [.init "x" (.leaf (lit winOuter))] [1],
        nd [.formRef "r" (at_ "x" [.field 0])] [2],
        nd [.pop (via "r") "x"] [3],
        nd [.scopeExit [["x", "r"]]] [4],
        nd [retStatus 0] []] }] }

/-- The length of the window the take leaves in `x` and whether its two
slots are held. -/
private def windowAfterTake (L : Lowered) (pt : Pt) : Option (Option Nat × Bool × Bool) := do
  let (_, f, .ok after _ _) ← stepAt L pt | none
  let w := (Place.binding f.act "x").below [0]
  return (wordAt after w Layout.len, after.holds (w.below [Layout.slots, 0]),
    after.holds (w.below [Layout.slots, 1]))

#eval expectEq "take under its destination: formed, accepted and realized"
  ([takeUnderDestination, takeUnderDestinationViaRef].map
    fun L => (programFormed cells L.pr L.prog, runVerdict L))
  [(true, ([], [], none, some 0)), (true, ([], [], none, some 0))]
#eval expectEq "take under its destination: the handed-over node keeps its window"
  (windowAfterTake takeUnderDestination (0, 1)) (some (some 2, true, true))
#eval expectEq "take under its destination through a reference: the node keeps its window"
  (windowAfterTake takeUnderDestinationViaRef (0, 2)) (some (some 2, true, true))

/-! ## The second write of an exchange [OP-11]

The patched code intentionally gives an exchange a whole ring and a slot of
that ring, so the program misses exactly what OP-11 asks of the two places:
one type (`callsTyped`), and neither a possible proper ancestor of the other
(`programArgsApart`). It meets every other premise. The first write
installs a ring of the declared type and may advance its head. The second
write uses either the slot read earlier or the slot selected by the changed
head. A preceding read in the same node exercises the exchange's access
offset. Neither write leaves the value the exchange read at the other operand,
so no such step realizes its node (`writesMatchSources`), and the two checks
of its addresses are read on their own. -/

private def exchangeSlot (head slot : Nat) (precedingRead : Bool := false) : Lowered :=
  let ring := "Ring<Slots<u64>>"
  let left := B "w"
  let right := at_ "w" [.index ring 0]
  let w := Place.binding oneAct "w"
  let readSlot := w.below [Layout.slots, 0]
  let writeSlot := w.below [Layout.slots, slot]
  let replacement := storage 2 2 head [some (full [u 3]), some (full [u 4])]
  let swapEvents := (if precedingRead then [.read left] else []) ++ [.swap left right]
  let exchange : Row Pt :=
    .read (w.below [Layout.head]) fun _ =>
    .read (w.below [Layout.cap]) fun _ =>
    .read w fun _ =>
    .read readSlot fun value =>
    .write w (.owned replacement) (.write writeSlot value (.finish (.goto (0, 2))))
  { prog := [{
      locals := [("w", ring, .own)],
      nodes := [
        nd [.init "w" (.leaf (lit (full [full [u 1], full [u 2]])))] [1],
        nd swapEvents [2],
        nd [.scopeExit [["w"]]] [3],
        nd [retStatus 0] []] }],
    patch := [((0, 1), fun _ => if precedingRead then .read w (fun _ => exchange) else exchange)] }

/-- Of the step at node 1: whether each access is at the place its event
selects in the store before it (`stepActs`), and whether each write is at the
place its event's read selected (`eventSelectionsMatch`). -/
private def exchangeAddresses (L : Lowered) : Option (Bool × Bool) := do
  let (m, f, .ok store events ctl) ← stepAt L (0, 1) | none
  let (st, _) ← rootFrame m
  let (c, a, node) ← nodeAt? cells L.prog L.pr 0 1
  return (stepActs c 0 L.prog { node := fun p => some p } st.frames Sym.own m.store f.act (stepStoreBefore L m) a node
      store events ctl,
    eventSelectionsMatch c Sym.own f.act (stepStoreBefore L m) (RowEvent.accesses events) a 0 0 node.evs)

/-- For the exchange at node 1: whether the program misses its equal types and
its targets' exclusion of ancestry, both of which OP-11 needs, and nothing
else; whether the second operand is read and written at one address; and its
`exchangeAddresses`. -/
private def exchangeSlots (L : Lowered) : Option (Bool × Bool × Bool × Bool) := do
  let (_, _, .ok _ events _) ← stepAt L (0, 1) | none
  let [p, q, w, x] := (RowEvent.accesses events).drop 2 | none
  guard (p.kind == .read && q.kind == .read && w.kind == .write && x.kind == .write && p.place == w.place)
  return ((rejectionsOf L).isEmpty && programFormed cells L.pr L.prog && premisesMissed L == ["callsTyped"] &&
      !programArgsApart cells L.pr L.prog,
    q.place == x.place, (← exchangeAddresses L))

#eval expectEq "exchange: premises but the equal types and the targets' relation, second operand at the same address, selected addresses, saved addresses"
  ([exchangeSlot 0 0, exchangeSlot 1 0, exchangeSlot 1 1].map exchangeSlots)
  [some (true, true, true, true), some (true, true, false, true), some (true, false, true, false)]

#eval expectEq "exchange: a redirected second write fails the saved-address check"
  (exchangeAddresses (exchangeSlot 1 1), firstUnrealized (exchangeSlot 1 1))
  (some (true, false), some "function 0 node 1: what it writes")

#eval expectEq "exchange after a read: the saved address passes, the redirected write fails"
  ([exchangeSlot 0 0 true, exchangeSlot 1 1 true].map exchangeAddresses)
  [some (true, true), some (true, false)]

private def exchangeBindings (same : Bool) : Lowered :=
  let rhs := if same then "x" else "y"
  let p := Place.binding oneAct "x"
  let q := Place.binding oneAct rhs
  { prog := [{
      locals := [("x", "Slots<u64>", .own), ("y", "Slots<u64>", .own)],
      nodes := [
        nd [.init "x" (.leaf (lit (full [u 1]))), .init "y" (.leaf (lit (full [u 2])))] [1],
        nd [.swap (B "x") (B rhs)] [2],
        nd [.scopeExit [["x", "y"]]] [3],
        nd [retStatus 0] []] }],
    patch := [((0, 1), fun _ => .read p fun x => .read q fun y =>
      .write p y (.write q x (.finish (.goto (0, 2)))))] }

private def exchangedBindings (same : Bool) : Option (Bool × Bool) := do
  let L := exchangeBindings same
  guard (premisesHold L)
  let (_, f, .ok store _ _) ← stepAt L (0, 1) | none
  let expected := if same then [1, 2] else [2, 1]
  return ((firstUnrealized L).isNone,
    (["x", "y"].map fun x => store.root? (.binding f.act x)) ==
      (expected.map fun i => some (.owned (full [u i]))))

#eval expectEq "exchange: same place and disjoint places"
  ([true, false].map exchangedBindings) [some (true, true), some (true, true)]

-- Both alternatives of r are disjoint from z [OP-11]. The branch taken
-- binds r to x, so the exchange must write back to x even though y is
-- another possible target in the static state at the join. A write to y
-- fails the check of the row's actions against the resolved referent.
private def exchangeAfterJoin (redirect : Bool) : Lowered :=
  { prog := [{
      locals := [("x", "Slots<u64>", .own), ("y", "Slots<u64>", .own),
        ("z", "Slots<u64>", .own), ("choose", "bool", .own), ("r", "Slots<u64>", .ref)],
      nodes := [
        nd [.init "x" (.leaf (lit (full [u 1]))), .init "y" (.leaf (lit (full [u 2]))),
          .init "z" (.leaf (lit (full [u 3]))), .init "choose" (.leaf (lit (bool true))),
          .branch (B "choose")] [1, 2],
        nd [.formRef "r" (B "x")] [3],
        nd [.formRef "r" (B "y")] [3],
        nd [.read (B "choose"), .swap (B "z") (via "r")] [4],
        nd [.scopeExit [["x", "y", "z", "choose", "r"]]] [5],
        nd [retStatus 0] []] }],
    patch := [((0, 3), fun _ =>
      let root := Place.binding oneAct
      .read (root "choose") fun _ => .read (root "r") fun _ =>
      .read (root "z") fun left => .read (root "x") fun right =>
      .write (root "z") right (.write (root (if redirect then "y" else "x")) left
        (.finish (.goto (0, 4)))))] }

private def exchangeAfterJoinResult (redirect : Bool) : Option (Bool × Option String) := do
  let L := exchangeAfterJoin redirect
  let (m, f, .ok after _ _) ← stepAt L (0, 3) | none
  let root := Place.binding f.act
  guard (premisesHold L && m.store.get? (root "r") == some (.ref (root "x")))
  let expected := if redirect then [1, 3, 1] else [3, 2, 1]
  return ((["x", "y", "z"].map fun name => after.get? (root name)) ==
    (expected.map fun i => some (.owned (full [u i]))), firstUnrealized L)

#eval expectEq "exchange at a join: the actions must use the resolved referent"
  ([false, true].map exchangeAfterJoinResult)
  [some (true, none), some (true, some "function 0 node 3")]

/-! ## Two payloads selected through a loop cursor [GRAM-8, OWN-13]

The fixture lowering has no selectRef row. Read the cursor once and
write the two payload references from that snapshot. When both fields
name r, give both records the field that formedPlace finds first. -/

private def payloadNames (same : Bool) : Lowered :=
  let second := if same then "r" else "s"
  let win := full [strct [u 7, u 9]]
  let bind : Row Pt := .read (Place.binding oneAct "cur") fun
    | .ref q ks =>
      let field := fun i => Held.ref (q.below [Layout.slots, 0, i]) ks
      .write (Place.binding oneAct "r") (field 0)
        (.write (Place.binding oneAct second) (field (if same then 0 else 1)) (.finish (.goto (0, 5))))
    | _ => .outside "expected a window reference"
  { prog := [{
      locals := [("x", "Top", .own), ("again", "bool", .own), ("cur", "Slots<E>", .ref),
        ("r", "u64", .ref), ("s", "u64", .ref)],
      nodes := [
        nd [.init "x" (.leaf (lit (strct [win, win])))] [1],
        nd [.init "again" (.leaf (lit (bool true)))] [2],
        nd [.formRef "cur" (at_ "x" [.field 0])] [3],
        nd [.branch (B "again")] [4, 8],
        nd [.selectRef (via "cur" [.index "Slots<E>" 0]) 0 [("r", 0), (second, 1)]] [5],
        nd [.scopeExit [if same then ["r"] else ["r", "s"]]] [6],
        nd [.formRef "cur" (at_ "x" [.field 1])] [7],
        nd [.assign (B "again") (.leaf (lit (bool false))), .scopeExit []] [] (some 3),
        nd [.scopeExit [["x", "again", "cur"]]] [9],
        nd [retStatus 0] []] }],
    patch := [((0, 4), fun _ => bind)] }

private def payloadWitness (L : Lowered) : Option (Bool × Bool × Bool × Bool) := do
  let (m, f, .ok store events _) ← stepAt L (0, 4) | none
  let (c, a, node) ← nodeAt? cells L.prog L.pr 0 4
  let [e] := node.evs | none
  let (st, _) ← rootFrame m
  let before := rowStoreBefore L m st f
  let first := capturesThrough c Sym.own f.act before a []
  let last := capturesThrough c Sym.own f.act before a [e]
  guard (last.accesses == (RowEvent.accesses events).length)
  guard (e.boundRefs.all fun name =>
    match e.formedPlace c name, captureSelection c Sym.own f.act first (some m.store) e name with
    | some source, some (_, sel, _) =>
      let same := fun (other : Sel) => other.places == sel.places && other.base? == sel.base?
      (resolveFormation c Sym.own m.store f.act (boundSoFar f.act []) source).any same &&
        (last.refs.lookup name).any (·.any same) &&
        ((boundSoFar f.act events).lookup name).any (·.any same)
    | _, _ => false)
  let out := (evStep c a e).1
  let h ← out.holders.find? (·.name == "r")
  let [l] := h.targets | none
  let p ← e.formedPlace c "r"
  let held ← store.root? (.binding f.act "r")
  let ts ← held.targets
  let some (.ref q []) := m.store.root? (.binding f.act "cur") | none
  let g : TargetMap := fun t => if t == (3, "cur") then some (.one q) else none
  guard (h.invalid.isNone && isCover l && targetsShared cells Sym.own m.store (frameTypes L st.frames m.store) c.body f.act g a)
  guard (held == .ref (q.below [Layout.slots, 0, 0]))
  return (locHolds cells Sym.own store f.act l ts held.base, (resolve a p).contains l,
    l.readsBelow cells Sym.own store g held, targetsShared cells Sym.own store (frameTypes L st.frames store) c.body f.act g out)

private def selectionChecks (L : Lowered) : Option (Bool × Bool × Bool) := do
  let (c, _, node) ← nodeAt? cells L.prog L.pr 0 4
  let [e] := node.evs | none
  return (evTyped cells L.prog 0 c.body e, e.places.all (stepsTyped cells c.body),
    e.places.all (layoutTyped cells c.body))

#eval expectEq "selection names, slot paths and operand layouts"
  ([false, true].map fun same => selectionChecks (payloadNames same))
  [some (true, true, true), some (false, true, true)]
#eval expectEq "payload bindings through a cover, program premises and raw execution"
  ([false, true].map fun same =>
    let L := payloadNames same
    (missesOnly L (if same then ["callsTyped"] else []), runVerdict L, findingsOf L))
  [(true, ([], [], none, some 0), []), (true, ([], ["callsTyped"], none, some 0), [])]
#eval expectEq "payload bindings through a cover, anchor, source, suffix and sharing"
  ([false, true].map fun same => payloadWitness (payloadNames same))
  [some (true, true, true, true), some (true, false, false, false)]
#eval expectEq "payload bindings through a cover, rows losing sharing"
  ([false, true].map fun same => findingsOfKind (targetFindings (payloadNames same)) "RowKeepsSharing")
  [[], ["function 0 node 4"]]

-- The second formation reads the reference written by the first.
-- There is no r on entry, and the final binding names y instead.
private def successiveBindings : Option (List Bool) := do
  let b ← OwnTesting.bindTwice.prog[0]?
  let binds := nd [.formRef "r" (B "x"), .formRef "r" (via "r"), .formRef "r" (B "y")] [2]
  let L : Lowered := { prog := [{ b with nodes := b.nodes.set 1 binds }] }
  let (m, f, .ok _ events _) ← stepAt L (0, 1) | none
  let (st, _) ← rootFrame m
  let (c, a, node) ← nodeAt? cells L.prog L.pr 0 1
  let before := rowStoreBefore L m st f
  let xs := rowAccesses st.reach f.point (L.rowAt f.point f.act) m.store (RowEvent.accesses events).length
  guard ((m.store.root? (.binding f.act "r")).isNone && premisesHold L && firstUnrealized L == none)
  ["x", "x", "y"].zipIdx.mapM fun (name, i) => do
    let e ← node.evs[i]?
    let pre := capturesThrough c Sym.own f.act before a (node.evs.take i)
    let next := capturesThrough c Sym.own f.act before a (node.evs.take (i + 1))
    let x ← xs[pre.accesses]?
    let write ← xs[next.accesses - 1]?
    let after ← before next.accesses
    let p ← e.formedPlace c "r"
    let held := Held.ref (Place.binding f.act name)
    let (_, sel, _) ← captureSelection c Sym.own f.act pre (before pre.accesses) e "r"
    let [.access _ _, .refBind root targets support] := write.added | none
    let (t, .ref) ← c.body.decl? "r" | none
    let check := sourceTyped c Sym.own m.store x.before (frameTypes L st.frames x.before) f.act
    return held.selects sel && root == .binding f.act "r" && targets == sel.places &&
      support == ⟨sel.base?, []⟩ &&
      (after.root? root).any (·.selects sel) &&
      check pre.refs pre.selectors p t && check (boundSoFar f.act x.prior) (boundSelectors f.act x.prior) p t &&
      (resolveFormation c Sym.own x.before f.act (boundSoFar f.act x.prior) p).any held.selects

#eval expectEq "successive bindings agree at formation, in the write record and at the next boundary"
  successiveBindings (some [true, true, true])

/-! ## A primitive write under a variant [REF-1, REF-2]

Variant zero holds a window. Variant one would hold a word at the
same offset. Replace the whole enum after the assignment so both rows
leave the same well-shaped value and both end the reference. -/

private def payloadWrite (other : Bool) : Lowered :=
  let L := armThenRead eitherWindow
  let dst := if other then at_ "e" [.payload 1 0] else via "r" [.index "Slots<u8>" 0]
  let v := if other then u 7 else Owned.int 8 false 7
  { L with prog := L.prog.map fun b =>
    { b with locals := b.locals ++ [("elt", "u8", .ref)]
             nodes := b.nodes.take 3 ++ [
               nd [.formRef "elt" (via "r" [.index "Slots<u8>" 0])] [4],
               nd [.assign dst (.leaf (lit v)), .assign (B "e") (.leaf (lit eitherWindow)), .scopeExit []] [5],
               nd [.scopeExit [["e", "p", "r", "elt"]]] [6],
               nd [retStatus 0] []] } }

-- For the requested write, the only change since entry is an owned
-- temporary. The roots supplying any reference parameter are unchanged.
private def editPremises (L : Lowered) (m : Machine Pt) (st : Strand Pt) (f : Frame Pt)
    (ctl : Control Pt) (c : Ctx T) (a : AState T) (e : Ev T) (x : RowStepAt)
    (admitted : Bool) : Bool := Id.run do
  let accesses := evAccesses (keyWidths Sym.own) c a 0 e
  let n := (RowEvent.accesses x.prior).length
  let some sa := accesses[n]? | return false
  let some snapshot := rowStoreBefore L m st f n | return false
  let root := Root.binding f.act (tempName "old" 0)
  let some (.owned old) := x.before.root? root | return false
  let expected := m.store.setRoot root (some (.owned old))
  return n + 1 == accesses.length && snapshot.roots == x.before.roots && snapshot.acts == x.before.acts &&
    m.store.root? root == none && x.before.roots == expected.roots && x.before.acts == expected.acts &&
    heldWellFormed m.store f.act && heldWellFormed x.before f.act &&
    (boundSoFar f.act x.prior).isEmpty &&
    accessMatches c.tc Sym.own m.store x.before f.act ctl.pendingDest x.access sa &&
    accessHeld c Sym.own m.store x.before (frameTypes L st.frames x.before) f.act x.prior x.access sa == admitted

private def payloadEdit (other : Bool) : Option (Bool × Bool × Bool × Bool) := do
  let L := payloadWrite other
  let (m, f, .ok store es ctl) ← stepAt L (0, 4) | none
  let (st, _) ← rootFrame m
  let (c, a, node) ← nodeAt? cells L.prog L.pr 0 4
  let some e := node.evs.head? | none
  let h ← a.holders.find? (·.name == "elt")
  let [l] := h.targets | none
  let n := (evAccesses (keyWidths Sym.own) c a 0 e).length
  let xs := rowAccesses st.reach f.point (L.rowAt f.point f.act) m.store (RowEvent.accesses es).length
  let x ← xs[n - 1]?
  guard (editPremises L m st f ctl c a e x (!other))
  let held ← x.before.root? (.binding f.act h.name)
  let ts ← held.targets
  let g : TargetMap := fun _ => none
  guard (x.access.kind == .write && h.invalid.isNone && targetsShared cells Sym.own m.store (frameTypes L st.frames m.store) c.body f.act g a)
  guard (locHolds cells Sym.own x.before f.act l ts held.base && l.readsBelow cells Sym.own x.before g held)
  guard (store.root? (.binding f.act "e") == some (.owned eitherWindow))
  return ((evStep c a e).1.holders.contains h,
    keepsAccess cells Sym.own x.before (frameTypes L st.frames x.before) f.act st.id (m.originOf st.id) h.name
      x.access ⟨held, ts, l⟩,
    locHolds cells Sym.own x.after f.act l ts held.base,
    targetsShared cells Sym.own x.after (frameTypes L st.frames x.after) c.body f.act g (evStep c a e).1)

#eval expectEq "primitive write, program premises, entry frame and execution"
  ([false, true].map fun other =>
    let L := payloadWrite other
    (premisesHold L, agreesIn L (0, 4) (fun _ s => s), runVerdict L))
  [(true, true, ([], [], none, some 0)), (true, true, ([], [], some "function 0 node 4", some 0))]
#eval expectEq "primitive write, holder retained, access kept, location and sharing before replacement"
  ([false, true].map payloadEdit)
  [some (true, true, true, true), some (true, false, false, false)]

private def editType (L : Lowered) : Option (Bool × Bool) := do
  let (m, f, .ok _ es _) ← stepAt L (0, 4) | none
  let (st, _) ← rootFrame m
  let (c, a, node) ← nodeAt? cells L.prog L.pr 0 4
  let some (.assign dst src) := node.evs.head? | none
  let t ← c.body.placeTy cells dst
  let n := (evAccesses (keyWidths Sym.own) c a 0 (.assign dst src)).length
  let xs := rowAccesses st.reach f.point (L.rowAt f.point f.act) m.store (RowEvent.accesses es).length
  let x ← xs[n - 1]?
  let u ← typeUnder cells x.before "Either" (Place.binding f.act "e") x.access.place
  guard (RowEdit.route cells x.before (Place.binding f.act "e") "Either" x.access.place.path == some u)
  return (cells.primitive t, t == u)

#eval expectEq "distinct names in the same arm"
  ([false, true].map fun same => ((payloadNames same).prog[0]?.bind fun b =>
    b.nodes[4]?.bind fun node => node.evs.head?.map fun e => decide e.boundRefs.Nodup))
  [some true, some false]
#eval expectEq "declared primitive and type at the physical destination before the write"
  ([false, true].map fun other => editType (payloadWrite other))
  [some (true, true), some (true, false)]

-- Both variants of E have a u64 at offset zero. Access through p after
-- changing the tag in this very row, then restore the entry value.
private def sameTypeWrite (tag : Nat) : Lowered :=
  let value := fun v => Owned.agg false v (Parts.ofList [some (u 1), some (u 2)])
  { prog := [{
      locals := [("e", "E", .own), ("p", "E", .ref)],
      nodes := [
        nd [.init "e" (.leaf (lit (value 0)))] [1],
        nd [.formRef "p" (B "e")] [2],
        nd [.assign (B "e") (.leaf (lit (value 1))),
            .assign (via "p" [.payload tag 0]) (.leaf (lit (u 7))),
            .assign (B "e") (.leaf (lit (value 0))), .scopeExit []] [3],
        nd [.scopeExit [["e", "p"]]] [4],
        nd [retStatus 0] []] }] }

#eval expectEq "same field type through a reference, variant after the earlier assignment"
  ([1, 0].map fun tag => runVerdict (sameTypeWrite tag))
  [([], [], none, some 0), ([], [], some "function 0 node 2", some 0)]

/-! ## A joined location that reads a field as a length

The third and fourth fields of x are records. Each ends in a pair at
the same offsets as two slots. The branch taken binds y through recRef
to the first member of the pair. The other branch would bind y through
cur to a slot. Both cursors are rebound before the write. Compare
the actual map with one that gives cur's old identity a record and
leaves recRef's old identity undefined. -/

private def recordCells : TypeCells T :=
  { cells with fields := fun t =>
      if t == "Mixed" then ["Slots<u64>", "Slots<u64>", "Record", "Record"]
      else if t == "Record" then ["u64", "u64", "u64", "Pair"]
      else cells.fields t }

private def joinedRecord : Lowered :=
  let win := full [u 5, u 6]
  let recVal := strct [u 2, u 2, u 0, strct [u 7, u 8]]
  { prog := [{
      locals := [("x", "Mixed", .own), ("more", "bool", .own), ("cur", "Slots<u64>", .ref),
        ("y", "u64", .ref), ("count", "u64", .ref), ("recRef", "Record", .ref)],
      nodes := [
        nd [.init "x" (.leaf (lit (strct [win, win, recVal, recVal])))] [1],
        nd [.init "more" (.leaf (lit (bool true)))] [2],
        nd [.formRef "cur" (at_ "x" [.field 0]), .formRef "recRef" (at_ "x" [.field 2])] [3],
        nd [.branch (B "more")] [4, 12],
        nd [.branch (B "more")] [5, 6],
        nd [.formRef "y" (via "recRef" [.field 3, .field 0])] [7],
        nd [.formRef "y" (via "cur" [.index "Slots<u64>" 0])] [7],
        nd [.formRef "cur" (at_ "x" [.field 1]), .formRef "recRef" (at_ "x" [.field 3])] [8],
        nd [.formRef "count" (at_ "x" [.field 2, .field 0])] [9],
        nd [.assign (via "count") (.leaf (lit (u 0))), .scopeExit []] [10],
        nd [.scopeExit [["y", "count"]]] [11],
        nd [.assign (B "more") (.leaf (lit (bool false))), .scopeExit []] [] (some 3),
        nd [.scopeExit [["x", "more", "cur", "recRef"]]] [13],
        nd [retStatus 0] []] }] }

private def recordEdit (actual : Bool) : Option (List Bool) := do
  let L := joinedRecord
  let tc := recordCells
  let (m, f, .ok _ es ctl) ← stepAt L (0, 9) | none
  let (st, _) ← rootFrame m
  let (c, a, node) ← nodeAt? tc L.prog L.pr 0 9
  let e ← node.evs.head?
  let h ← a.holders.find? (·.name == "y")
  let l ← h.targets.find? fun
    | .cover _ t _ _ => t == (3, "cur")
    | _ => false
  let p ← h.targets.find? fun
    | .cover _ t _ _ => t == (3, "recRef")
    | _ => false
  let held ← m.store.root? (.binding f.act h.name)
  let ts ← held.targets
  let n := (evAccesses (keyWidths Sym.own) c a 0 e).length
  let xs := rowAccesses st.reach f.point (L.rowAt f.point f.act) m.store (RowEvent.accesses es).length
  let x ← xs[n - 1]?
  guard (editPremises L m st f ctl c a e x true)
  let root := Place.binding f.act "x"
  let q := root.below [2]
  let start := if actual then root.below [0] else q
  let g : TargetMap := fun t =>
    if t == (3, "cur") then some (.one start)
    else if actual && t == (3, "recRef") then some (.one q) else none
  guard (x.access.kind == .write && x.access.place == q.below [Layout.len] &&
    ts == [q.below [Layout.slots, 0]] && h.invalid.isNone && (evStep c a e).1.holders.contains h)
  guard (wordAt x.before q Layout.len == some 2 && wordAt x.after q Layout.len == some 0)
  guard (RowEdit.route tc x.before root "Mixed" start.path == some (if actual then "Slots<u64>" else "Record"))
  guard (RowEdit.route tc x.before root "Mixed" x.access.place.path == some "u64")
  return [frameAgrees tc Sym.own m.store m.trace (frameTypes L st.frames m.store) c.body f.act [] [] a,
    targetsShared tc Sym.own m.store (frameTypes L st.frames m.store) c.body f.act g a, locHolds tc Sym.own x.before f.act l ts held.base,
    typeUnder tc x.before "Mixed" root start == some "Slots<u64>",
    l.readsBelow tc Sym.own x.before g held, p.readsBelow tc Sym.own x.before g held,
    keepsAccess tc Sym.own x.before (frameTypes L st.frames x.before) f.act st.id (m.originOf st.id) h.name
      x.access ⟨held, ts, l⟩,
    l.readsBelow tc Sym.own x.after g held, p.readsBelow tc Sym.own x.after g held,
    targetsShared tc Sym.own x.after (frameTypes L st.frames x.after) c.body f.act g (evStep c a e).1]

#eval expectEq "record field write, map at the window or at the record"
  ([true, false].map recordEdit)
  [some [true, true, true, true, false, true, true, false, true, true],
   some [true, false, true, false, true, false, true, false, false, false]]

-- The entry range can be a page or an array slice. Even when the
-- re-slice is empty, its base must supply the declared element type.
private def capturedRange (t : T) (hi : Nat) : Bool × Bool :=
  let q := Place.binding ([], 0) "base"
  let act : ActId := ([], 1)
  let es := (List.range 2).map fun k => q.below [Layout.slots, k]
  let s : Store := { roots := [(q.root, .owned (full [u 1, u 2])),
    (.binding act (entryName "p"), .range q.run es), (.binding act "r", .range q.run (es.take hi))] }
  let a : AState T := { holders := [{ name := "r", targets :=
    [.path ⟨.refParam "p", [.range "Range<u64>" 0 hi]⟩] }] }
  let rootTy := fun r => if r == q.root then some t else none
  (bindingTyped recordCells s rootTy act "Range<u64>" "r",
    targetsShared recordCells Sym.own s rootTy {locals := [("r", "Range<u64>", .ref)]} act (fun _ => none) a)

#eval expectEq "range element positions and sharing, including an empty re-slice"
  ([("Array<u64>", 1), ("Paged<u64>", 1), ("Paged<u64>", 0), ("Array<u8>", 0), ("Record", 0)].map
    fun (t, hi) => capturedRange t hi)
  [(true, true), (true, true), (true, true), (true, false), (true, false)]

/-! ## Premises beyond a single run

Use the walk of all schedules with the same valuation at every node.
For a holder rebound at a loop head, selection is independent of that
valuation when its known steps mention no symbols (locHolds_congr).
Check the absence of creations separately from stepRealizes. -/

private def rowWalk (tc : TypeCells T) (L : Lowered) : List Bool :=
  let ins := fun fn b => (analyzeBody tc (L.pr fn) b).pass.ins
  let nodes := fun m =>
    envFree L m && m.record && realizedAt L tc L.prog L.pr { node := fun p => some p } Sym.own ins m &&
    m.strands.all fun st => st.frames.all fun f =>
      match execRow st.reach (L.rowAt f.point f.act) m.store [] with
      | .ok _ _ (.create ..) => false
      | _ => true
  let stable := (List.range L.prog.length).all fun fn =>
    match L.prog[fn]? with
    | none => false
    | some b =>
      (List.range (ins fn b).length).all fun j =>
        match (ins fn b)[j]? with
        | some (some a) => a.holders.all fun h =>
          h.invalid.isSome || !(reboundAt b j).contains h.name ||
            h.targets.all fun l => (l.known.steps.flatMap StepR.syms).isEmpty
        | _ => true
  [staticPremises tc L.pr L.prog, L.facts.isEmpty, constantsHeld tc L.prog (Machine.start L).store,
    stable, walk L ({} : Env).unordered nodes (fun _ _ => ()) (fun _ _ => true) 24 () (Machine.start L)]

#eval expectEq "payload binding and write, program, answers, constants, captures and walk"
  ([payloadNames false, payloadNames true, payloadWrite false, payloadWrite true].map (rowWalk cells))
  [List.replicate 5 true, [false, true, true, true, true],
   List.replicate 5 true, [true, true, true, true, false]]
#eval expectEq "payload binding, entry agreement at the selection"
  ([false, true].map fun same => agreesIn (payloadNames same) (0, 4) (fun _ s => s)) [true, true]
#eval expectEq "record field write, program, answers, constants, captures and walk"
  (rowWalk recordCells joinedRecord) (List.replicate 5 true)
#eval expectEq "record field write, run findings" (checkRun joinedRecord (cells := recordCells)).findings []

/-! ## The parent at formation

Both executions run the same declared program. Change only the first
write of x. The binding of r selects x.0 before the row restores x. The
changed write is not its source's value, which realization now refuses
before the formation's source (`writesMatchSources`). -/

private def middlePair (wrong : Bool) : Lowered :=
  let pair : Src T := .agg false 0 [lit (u 1), lit (u 2)]
  { prog := [{
      locals := [("x", "Pair", .own), ("r", "u64", .ref)],
      nodes := [
        nd [.init "x" pair, .formRef "r" (at_ "x" [.field 0]),
          .assign (B "x") pair, .scopeExit []] [1],
        nd [.scopeExit [["x", "r"]]] [2],
        nd [retStatus 0] []] }],
    patch := if wrong then [((0, 0), fun
      | .write q _ next => .write q (.owned (u 7)) next
      | row => row)] else [] }

private def pairFormation (L : Lowered) : Option (List Bool) := do
  let (m, f, .ok finalStore events ctl) ← stepAt L (0, 0) | none
  let (st, _) ← rootFrame m
  let (c, a, node) ← nodeAt? cells L.prog L.pr 0 0
  let first :: binding :: _ := node.evs | none
  let before := rowStoreBefore L m st f
  let pre := capturesThrough c Sym.own f.act before a [first]
  let now ← before pre.accesses
  let xs := rowAccesses st.reach f.point (L.rowAt f.point f.act) m.store (RowEvent.accesses events).length
  let atBind ← xs[pre.accesses]?
  let p ← binding.formedPlace c "r"
  let q := Place.binding f.act "x"
  let field := q.below [0]
  let r := Root.binding f.act "r"
  let out := (evStep c pre.input binding).1
  let h ← out.holders.find? (·.name == "r")
  let [l] := h.targets | none
  let G : TargetMap := fun _ => none
  guard (pre.accesses == 1 && now.root? r == none && h.invalid.isNone &&
    (resolve pre.input p).contains l && (resolveAccesses (keyWidths Sym.own) c pre.input p).isEmpty &&
    atBind.access.place == Place.binding f.act "r" && atBind.after.root? r == some (.ref field) &&
    targetsShared cells Sym.own now (frameTypes L st.frames now) c.body f.act G pre.input &&
    finalStore.root? q.root == some (.owned (strct [u 1, u 2])))
  let typed := fun s => RowEdit.route cells s q "Pair" field.path == some "u64"
  let captured := captureSelection c Sym.own f.act pre (some now) binding "r"
  let source := resolveFormation c Sym.own now f.act (boundSoFar f.act atBind.prior) p
  let check := sourceTyped c Sym.own m.store now (frameTypes L st.frames now) f.act
  guard (check pre.refs pre.selectors p "u64" == typed now &&
    check (boundSoFar f.act atBind.prior) (boundSelectors f.act atBind.prior) p "u64" == typed now)
  return [captured.any (fun (_, sel, _) => (Held.ref field).selects sel),
    source.any (fun sel => (Held.ref field).selects sel),
    targetsShared cells Sym.own atBind.after (frameTypes L st.frames atBind.after) c.body f.act G out,
    typed now, typed atBind.after, typed finalStore, fitsAfter c finalStore f.act a node.evs ctl.pendingDest]

#eval expectEq "field binding between writes, program premises, entry and execution"
  ([false, true].map fun wrong =>
    let L := middlePair wrong
    (premisesHold L, agreesIn L (0, 0) (fun _ s => s), runVerdict L, rowWalk cells L))
  [(true, true, ([], [], none, some 0), List.replicate 5 true),
   (true, true, ([], [], some "function 0 node 0: what it writes", some 0), [true, true, true, true, false])]
#eval expectEq "capture, resolution, sharing, type before and after binding, final type and fit"
  ([false, true].map fun wrong => pairFormation (middlePair wrong))
  [some [true, true, true, true, true, true, true],
   some [true, true, false, false, false, true, true]]

/-! ## Replay requires resolved steps

Compare an ordinary field with a trailing referent step in its
known path or in a mapped suffix. These are inputs to the local walk. -/

private def referentWalks : List (List Bool) :=
  let q := Place.binding oneAct "x"
  let p := q.below [0]
  let s : Store := { roots := [(q.root, .owned (strct [u 1, u 2])), (.binding oneAct "r", .ref p)] }
  let G : TargetMap := fun _ => some (.one q)
  let rt := fun r => if r == q.root then some "Pair" else none
  let body : Body T := {locals := [("x", "Pair", .own), ("r", "u64", .ref)]}
  let write : Access := { kind := .write, place := p }
  let locs : List (Loc T) := [.path (at_ "x" [.field 0]), .path (at_ "x" [.field 0, .deref]),
    .cover (B "x") (1, "cur") [.field 0] {}, .cover (B "x") (1, "cur") [.field 0, .deref] {}]
  locs.map fun l =>
    let w : RowSelection T := ⟨.ref p, [p], l⟩
    [locHolds cells Sym.own s oneAct l [p] none, l.readsBelow cells Sym.own s G w.held,
      w.held.qualified cells s rt body { name := "r", targets := [l] } && l.knownTyped cells Sym.own s rt oneAct &&
        l.typedBelow cells Sym.own s rt G w.held,
      keepsTests [] [] write w, wordsKept cells Sym.own s oneAct "r" write w,
      argLocHolds cells Sym.own s oneAct l [p] none]

#eval expectEq "known and mapped fields, selection, replay, types, target tests, reads and resolution"
  referentWalks
  [[true, true, true, true, true, true], [true, true, true, true, false, false],
   [true, true, true, true, true, true], [true, true, true, true, true, false]]

/-! ## Fresh payloads with identical physical positions [REF-1]

The static answer names variant one. Change only the tag in the store.
Both variants of E have two u64 fields at the same offsets. -/

private def pairVariant (tag : Nat) : Owned :=
  .agg false tag (Parts.ofList [some (u 7), some (u 9)])

-- p is already bound in this row when r is formed. The last write
-- to r removes all evidence of its first target from the final store.
private def replacedPayload (tag : Nat) : Lowered :=
  let elem := at_ "w" [.index "Slots<E>" 1]
  { prog := [{
      locals := [("w", "Slots<E>", .own), ("p", "E", .ref), ("r", "u64", .ref), ("y", "u64", .own)],
      nodes := [
        nd [.init "w" (.leaf (lit (full [pairVariant 0, pairVariant tag]))),
            .init "y" (.leaf (lit (u 3)))] [1],
        nd [.formRef "p" elem, .formRef "r" (via "p" [.payload 1 0]), .formRef "r" (B "y")] [2],
        nd [.scopeExit [["w", "p", "r", "y"]]] [3],
        nd [retStatus 0] []] }],
    facts := [(0, .variant elem 1)] }

private def payloadRecords (L : Lowered) : Option (List (String × Path)) := do
  let (_, f, .ok s es _) ← stepAt L (0, 1) | none
  guard (s.root? (.binding f.act "r") == some (.ref (Place.binding f.act "y")))
  return es.filterMap fun
    | .refBind (.binding _ "r") [⟨.binding _ x, path⟩] ⟨none, []⟩ => some (x, path)
    | _ => none

-- The reference follows the take of the old value [OP-12]. Its
-- parameter is second even though it is the first explicit argument.
private def updatePayload (tag : Nat) : Lowered :=
  let field := at_ "e" [.payload 1 0]
  { prog := {
      locals := [("o", "Inner", .own), ("e", "E", .own)],
      nodes := [
        nd [.init "o" (.leaf (lit (strct [u 1]))), .init "e" (.leaf (lit (pairVariant tag)))] [1],
        nd [.update (B "o") 1 [.ref field] [field]] [2],
        nd [.scopeExit [["o", "e"]]] [3],
        nd [retStatus 0] []] } :: OwnTesting.updateWithWrite.prog.drop 1,
    facts := [(0, .variant (B "e") 1)] }

#guard [0, 1].all fun tag =>
  let bind := replacedPayload tag
  let update := updatePayload tag
  premisesHold bind && premisesHold update &&
    payloadRecords bind == some [("w", [Layout.slots, 1, 0]), ("y", [])] &&
    OwnTesting.exactArgument update (0, 1) 0 == some (true, true)

#eval expectEq "current payload before rebinding and in an update argument"
  ([replacedPayload 1, updatePayload 1].map runVerdict)
  (List.replicate 2 ([], [], none, some 0))
#eval expectEq "wrong payload before rebinding"
  (runVerdict (replacedPayload 0)) ([], [], some "function 0 node 1: what it forms", some 0)
/-- Whether the update's argument has its payload's variant in the store the
call is made in (`variantsProved`, which `argsMatch` checks, #930). -/
private def argumentVariant (L : Lowered) : Bool :=
  match stepAt L (0, 1) with
  | some (_, f, .ok store _ _) =>
    variantsProved (fun q => q.holds cells (valOf [] f.act) store f.act) (at_ "e" [.payload 1 0])
  | _ => false

-- The argument check proves the variant of each new payload step of a
-- reference argument in the call store (#930), so the step with the other
-- variant fails at what it leaves before its formation is compared.
#guard argumentVariant (updatePayload 1) && !argumentVariant (updatePayload 0)
#eval expectEq "wrong payload in an update argument"
  (runVerdict (updatePayload 0)) ([], [], some "function 0 node 1: what it leaves", some 0)

/-! ## One location must justify both walks [REF-1, REF-4]

An array holds a window. Both inner types give the same addresses and
element type. Only Slots agrees with the declared inner storage. The
two partial matches disagree on which walk uses Array instead. -/

private def nestedAlternatives (empty : Bool) : List Bool :=
  let outer := "Array<Slots<u64>>"
  let tc := { cells with elem := fun t => if t == outer then some "Slots<u64>" else cells.elem t }
  let q := Place.binding oneAct "a"
  let inner := q.below [Layout.slots, 0]
  let ts := if empty then [] else [inner.below [Layout.slots, 0]]
  let held := if empty then Held.range inner.run [] else Held.ref (inner.below [Layout.slots, 0])
  let s : Store := { roots := [(q.root, .owned (full [full [u 4]])), (.binding oneAct "r", held)] }
  let rt := fun root => if root == q.root then some outer else none
  let ty := if empty then "Range<u64>" else "u64"
  let b : Body T := { locals := [("a", outer, .own), ("r", ty, .ref)] }
  let G : TargetMap := fun _ => some (.one q)
  let steps := fun t => [StepR.index outer 0, if empty then .range t 1 1 else .index t 0]
  let alternative := fun t u => Loc.cover (at_ "a" (steps t)) (1, "cur") (steps u) {}
  let partials := [alternative "Slots<u64>" "Array<u64>", alternative "Array<u64>" "Slots<u64>"]
  let good := alternative "Slots<u64>" "Slots<u64>"
  let shared := fun ls => targetsShared tc Sym.own s rt b oneAct G
    { holders := [{ name := "r", targets := ls }] }
  [(good :: partials).all fun l =>
      locHolds tc Sym.own s oneAct l ts held.base && l.readsBelow tc Sym.own s G held,
    shared (partials ++ [good]), shared partials]

#eval expectEq "nested element and empty range need one compatible alternative"
  ([false, true].map nestedAlternatives) (List.replicate 2 [true, true, false])

end OwnTargets
