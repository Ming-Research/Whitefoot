import Fixtures.OwnershipTesting
import Fixtures.OwnershipHeaderTesting
import Fixtures.OwnershipProbes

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
  | .cover _ _ _ => true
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
    | .cover _ t _, .cover _ u _ => t == u
    | _, _ => false
  let bad := g.strong.any fun l1 => h.strong.any fun l2 =>
    match l1, l2 with
    | .cover _ t _, .cover _ u _ =>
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
def frameTargets (tc : TypeCells T) (L : Lowered) (vals : Vals) (G : Tgts) (m : Machine Pt) (g : Frame Pt) :
    List Finding :=
  match stateIn tc L g.point with
  | none => []
  | some a =>
    let val := valOf vals g.act
    let gm := mapOf G g.act
    let here := s!"function {g.point.1} node {g.point.2}"
    let hs := holdersAt tc val m.store g.act gm a
    let pr := L.pr g.point.1 g.point.2
    let shared : List Finding := a.holders.filterMap fun h =>
      if targetsShared tc val m.store g.act gm { a with holders := [h] } then none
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
                    targetsShared tc val m'.store g.act (mapOf G g.act) o &&
                    !targetsShared tc val' m'.store g.act (mapOf G' g.act) a then
                  some ("EdgeKeepsSharing", s!"function {fn} node {j} to {k}")
                else none
              | _, _ => none
    | _, _, _ => []

/-- The places a node's events write or read through a reference variable
(`holderOf`), and each reference argument of a call or an update. -/
def writtenPlaces (c : Ctx T) (a : AState T) (evs : List (Ev T)) : List (RPlace T) :=
  (evs.foldl (fun (acc : AState T × Nat × List (RPlace T)) e =>
    let (st, k, out) := acc
    let through : List (RPlace T) := (evAccesses c st k e).filterMap fun sa =>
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
    let realized := stepRealizes tc val L.prog (fun p => some p) L.pr fn j m.store f.act (rowStoreBefore L m st f) res
    let rt := stackRootTy L.prog (fun p => some p) st.frames m.store
    if !(realized && frameAgrees tc val m.store m.trace rt b f.act [] [] a && targetsShared tc val m.store f.act gm a)
    then [] else
    let kept : List Finding :=
      match res, ((analyzeBody tc (L.pr fn) b).pass.outs[j]?).bind id with
      | .ok store _ _, some o =>
        if node.transfers || targetsShared tc val store f.act gm o then [] else [("RowKeepsSharing", here)]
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
    let acc := acc ++ m.strands.flatMap (fun st => st.frames.flatMap fun g => frameTargets tc L now G m g) ++ rows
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
    | .cover _ t s => some (t, s)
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
        nd [.call 1 [.ref (B "flag")] [B "flag"] none false] [9],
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
        nd [.call 1 [.ref (via "x" [.index "Ring<Outer>" 1])] [via "x" [.index "Ring<Outer>" 1]] none false] [9],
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
def runVerdict (L : Lowered) : List String × List String × Option String × Option Nat :=
  (rejectionsOf L, premisesMissed L, firstUnrealized L, (checkRun L).exit)

/-- A run's first findings. -/
def findingsOf (L : Lowered) (n : Nat := 6) : List String :=
  ((checkRun L).findings.take n).map fun f => s!"{f.1} at {f.2}"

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

/-- The cover locations the states of the cursor program of a name hold, and
those with a suffix (`coversIn`). -/
def coversOf (name : String) : Nat × Nat :=
  ((cursorPrograms.find? fun e => e.1 == name).map fun e => coversIn e.2.1 e.2.2).getD (0, 0)

#eval expectEq "writeThroughCover, staleTarget: cover locations on entry to their nodes, and those with a suffix"
  (["writeThroughCover", "staleTarget"].map coversOf) [(4, 0), (20, 7)]

#eval expectNone "programs written to hold a cover with a suffix that hold none"
  (["staleTarget", "freshTarget", "joinedTarget", "ringWithin", "ringPastLen", "ringFormedPastLen", "ringArgument"].filter
    fun n => (coversOf n).2 == 0)

#eval expectNone "accepted cases where the invariant or a statement at a step fails"
  (acceptedRuns.filterMap fun e =>
    let bad := (targetFindings e.2.1.low).filter fun f => failingKinds.contains f.1
    if bad.isEmpty then none else some s!"{e.1}: {bad.take 4}")

#eval expectEq "accepted cases: the counts of pointwise, cover and pair findings, where there are any"
  (acceptedRuns.filterMap fun e =>
    let k := (kindCounts e.2.1.low).drop 5
    if k == [0, 0, 0] then none else some (e.1, k)) []

#eval expectNone "run programs that are not accepted, realized throughout and ended with status 0"
  (runPrograms.filterMap fun e => if runVerdict e.2 == ([], [], none, some 0) then none else some e.1)

#eval expectNone "run programs with a statement that fails"
  (runPrograms.filterMap fun e =>
    let fs := findingsOf e.2 2
    if fs.isEmpty then none else some s!"{e.1}: {fs}")

#eval expectNone "run programs where the invariant or a statement at a step fails"
  (runPrograms.filterMap fun e =>
    let k := (kindCounts e.2).take 5
    if k == [0, 0, 0, 0, 0] then none else some s!"{e.1}: {k}")

/-- The number of findings of a kind over a run. -/
def countOf (L : Lowered) (kind : String) : Nat := (findingsOfKind (targetFindings L) kind).length

#eval expectNone "programs written to reach two reference variables of one target identity that reach none"
  ([("freshTarget", freshTarget), ("ringWithin", ringWithin), ("ringArgument", ringArgument)].filterMap fun e =>
    if countOf e.2 "pair" == 0 then some e.1 else none)

#eval expectEq "writeThroughCover: the counts of each kind" (kindCounts writeThroughCover) [0, 0, 0, 0, 0, 0, 7, 0]

#eval expectEq "ringCall: verdict" (runVerdict ringCall) ([], [], none, some 0)
#eval expectEq "ringCall: pairs of one identity while its frame is at the call's resume node"
  (((findingsOfKind (targetFindings ringCall) "pair").filter fun w => w.startsWith "function 0 node 9:").length) 8

#eval expectEq "ringArgument: verdict" (runVerdict ringArgument) ([], [], none, some 0)
#eval expectEq "ringArgument: pairs of one identity while its frame is at the call's resume node"
  (((findingsOfKind (targetFindings ringArgument) "pair").filter fun w => w.startsWith "function 0 node 9:").length)
  8

#eval expectEq "run programs 1 to 9: cover and pair counts"
  ((runPrograms.take 9).map fun e => (kindCounts e.2).drop 6)
  [[7, 0], [39, 20], [27, 6], [17, 8], [25, 16], [25, 16], [0, 0], [0, 0], [5, 0]]
#eval expectNone "run programs 10 to 17 that reach a reference variable reading below a target identity"
  ((runPrograms.drop 9).filterMap fun e => if (kindCounts e.2).drop 6 == [0, 0] then none else some e.1)

#eval expectEq "joinedTarget: the first nodes where a location selects y's reference and reads below no target"
  (((findingsOfKind (targetFindings joinedTarget) "pointwise").eraseDups).take 3)
  ["function 0 node 11: y", "function 0 node 12: y", "function 0 node 13: y"]

/-! ## A map not taken anew at a head

The check of the invariant, and of an edge's statement, fails in
`freshTarget` when a frame that arrives at the loop head keeps what its map
had: `x` is rebound around the loop, so from the second arrival its cover of
the head's identity reads below a selection it no longer holds. -/

#eval expectEq "freshTarget, the map not taken anew: the first frame with a variable that reads below no target"
  ((findingsOfKind (targetFindings freshTarget (renew := false)) "TargetsShared").head?)
  (some "function 0 node 8: x")
#eval expectEq "freshTarget, the map not taken anew: the first edge that loses the invariant"
  ((findingsOfKind (targetFindings freshTarget (renew := false)) "EdgeKeepsSharing").head?)
  (some "function 0 node 14 to 8")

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
    (hl : Loc.cover (B "top") (5, "x") [.index "Ring<Outer>" 0, .field 0] ∈ y.targets)
    (hc : CapturesCarried cells [] a v v' st act) : v' 0 = v 0 :=
  (hc y hy hv).2 (by simp) _ hl 0 (by decide)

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
  let rt := stackRootTy L.prog (fun q => some q) st.frames s
  guard (frameAgrees cells val s m.trace rt c.body f.act holes [] a)
  guard (targetsShared cells val s f.act (G f.act) a)
  guard (L.facts.all fun (fn, q) => fn != pt.1 || q.holds cells val s f.act)
  guard ((holderOf c p).all fun r => (a.holders.find? (·.name == r)).any (·.invalid.isNone))
  let sel ← resolvePlaceWith (formationStep cells val s) c.body s f.act [] p
  let h ← a.holders.find? (·.name == name)
  guard h.invalid.isNone
  let held ← s.root? (.binding f.act name)
  let ts ← held.targets
  let ws := resolve a p
  guard (!ws.isEmpty && !h.targets.isEmpty)
  let passed := ws.all fun w => h.targets.all fun l => !mayProperPrefix cells c.proves w l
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
  let st : Store := { roots := [(.binding act (entryName "p"), .range base [slot])] }
  let p : RPlace T := ⟨.refParam "p", []⟩
  let i := p.extend [.index "Range<u64>" 0]
  let e := p.extend [.range "Range<u64>" 1 1]
  let pr := fun q => Query.holds cells Sym.own st act q
  (concretize cells Sym.own st act i).map Sel.places == some [slot] &&
    (concretize cells Sym.own st act e).map Sel.places == some [] &&
    (concretize cells Sym.own st act e).bind Sel.base? == some base &&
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
    accessMatches cells Sym.own st st act [] a ⟨.read, [.path p], false, some p⟩,
    (stepsFrom cells Sym.own st (.one q) [s]).isSome)

#eval expectEq "ring: raw slot, formation, access and replay with a hole or short capacity"
  ([outerRing, storage 2 2 0 [none, some (outerOf 2)],
    storage 2 1 0 [some (outerOf 1), some (outerOf 2)]].map ringSelection)
  [some (1, true, true, true), some (1, true, true, true), some (0, false, false, false)]

/-! ## An intermediate descriptor

The row starts and ends with two slots. In between, form y through x,
write through x and read through y before replacing the ring. Compare
the trace and the analysis just before that read, while y is still needed.
The last replacement invalidates y in both runs. -/

private def middleRing (cap : Nat) : Lowered :=
  let mid := storage 2 cap 0 [some (outerOf 1), some (outerOf 2)]
  let body := nd [
    .assign (via "x") (.leaf (lit mid)),
    .formRef "y" (via "x" [.index "Ring<Outer>" 0, .field 0]),
    .assign (via "x" [.index "Ring<Outer>" 1]) (.leaf (lit (outerOf 9))),
    .read (via "y"),
    .assign (via "x") (.leaf (lit outerRing)), .scopeExit []] [7]
  { ringWithin with prog := ringWithin.prog.map fun b =>
      { b with nodes := b.nodes.take 5 ++ [
          nd [.branch (B "again")] [6, 9], body,
          nd [.formRef "x" (at_ "top" [.field 1])] [8],
          nd [.assign (B "again") (.leaf (lit (bool false))), .scopeExit []] [] (some 5),
          nd [.scopeExit [["top", "spare", "again", "x", "y"]]] [10],
          nd [retStatus 0] []] } }

private def beforeRead (L : Lowered) : Option (Bool × Bool × Bool) := do
  let (m, f, .ok _ es _) ← stepAt L (0, 6) | none
  let (st, _) ← rootFrame m
  let (c, a, node) ← nodeAt? cells L.prog L.pr 0 6
  let pre := node.evs.take 3
  let sa := pre.foldl (fun u e => (evStep c u e).1) a
  let y ← sa.holders.find? (·.name == "y")
  let n := (nodeAccesses c a pre).length
  let xs := rowAccesses st.reach f.point (L.rowAt f.point f.act) m.store (RowEvent.accesses es).length
  let x ← xs[n]?
  let s := x.before
  let sel ← (s.root? (.binding f.act "x")).bind Held.sel?
  guard (y.targets.any isCover)
  return (sel.lenShaped cells s "Ring<Outer>", y.invalid.isNone,
    refValid (m.afterRow st.id s x.prior).trace (.binding f.act "y"))

private def firstRingSelection (L : Lowered) : Option (Nat × Nat × Bool) := do
  let (m, f, _) ← stepAt L (0, 6)
  let (c, a, node) ← nodeAt? cells L.prog L.pr 0 6
  let now ← stepStoreBefore L m (nodeAccesses c a (node.evs.take 1)).length
  let some (.ref q) := now.root? (.binding f.act "x") | none
  let (n, _, cap) ← descriptor now q
  let s : StepR T := .index "Ring<Outer>" 0
  guard ((selStep cells Sym.own now (.one q) s).map Sel.places == some [q.below [Layout.slots, 0]])
  return (n, cap, (formationStep cells Sym.own now (.one q) s).isSome)

#eval expectEq "first selection after installing the ring: length, capacity and formation of y"
  ([2, 1].map fun cap => firstRingSelection (middleRing cap))
  [some (2, 2, true), some (2, 1, false)]
#eval expectEq "intermediate ring, ordinary and shortened capacity: program and row checks"
  ([2, 1].map fun cap => runVerdict (middleRing cap))
  [([], [], none, some 0), ([], [], some "function 0 node 6", some 0)]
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
        | .ref q => .write (Place.binding act "y") (.range q [q.below [Layout.slots, 0]]) (.finish (.goto (0, 8)))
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
  let (_, f) ← rootFrame m
  let a ← stateIn tc L (0, 8)
  let h ← a.holders.find? (·.name == "y")
  guard h.invalid.isNone
  let held ← m.store.root? (.binding f.act "y")
  let ts ← held.targets
  let q := (Place.binding f.act "runs").below [i, 0]
  guard (ts == [q.below [Layout.slots, 0]] && held.base == some q)
  let path ← h.targets.find? (fun l => !isCover l)
  let cover ← h.targets.find? isCover
  let g : TargetMap := fun t =>
    if t == (3, "cur") then some (.one ((Place.binding f.act "runs").below [0, 0])) else none
  return (locSelects tc Sym.own m.store f.act path ts held.base, path.boundedAt tc Sym.own m.store f.act,
    locHolds tc Sym.own m.store f.act cover ts held.base, cover.readsBelow tc Sym.own m.store g held,
    targetsShared tc Sym.own m.store f.act g a)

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
    x.base? == some base && x.places == slots.map (fun i => base.below [Layout.slots, i])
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
  let captured := Sel.elems q [q.below [Layout.slots, 1]]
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
      | .range b es => .range b (es.take 1)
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
  let (s, act, _, a) ← afterPageAppend
  let h ← a.holders.find? (·.name == "s")
  guard h.invalid.isNone
  let target := (2, "cur")
  let g : TargetMap := fun t => if t == target then some (.one (Place.binding act "w")) else none
  let shared := fun (k : Nat) =>
    let l := Loc.cover (B "w") target [page k]
    targetsShared cells Sym.own s act g { a with holders := [{ h with targets := [l] }] }
  return (targetsShared cells Sym.own s act g a, shared 1, shared 0)

#eval expectEq "page after append, exact path, cover suffix and wrong page"
  pageWitnesses (some (true, true, false))

private def pageReplayControls : Option (List (Bool × Bool)) := do
  let (s, act, _, _) ← afterPageAppend
  let w := Place.binding act "w"
  let x := w.below [Layout.slots, 4]
  let y := w.below [Layout.slots, 5]
  let check := fun (step : StepR T) (base : Place) (ts : List Place) =>
    let cover := Loc.cover (B "w") (2, "cur") [step]
    (locHolds cells Sym.own s act (.path (at_ "w" [step])) ts (some base),
     cover.readsBelow cells Sym.own s (fun _ => some (.one w)) (.range base ts))
  return [check (page 1) w [], check (page 1) w [y], check (page 1) w [y, x],
    check (page 1) (Place.binding act "other") [x],
    check (.range "Paged<u64>" 4 6) w [x], check (.range "Paged<u64>" 6 6) w []]

#eval expectEq "page replay, empty, shifted, reversed, wrong base, short range and empty range"
  pageReplayControls (some (List.replicate 5 (false, false) ++ [(true, true)]))

private def pageAccesses : Option (List (Bool × Bool)) := do
  let (s, act, c, a) ← afterPageAppend
  let readAt := fun (p : RPlace T) (i : Nat) =>
    let read : Access := { kind := .read, place := (Place.binding act "w").below [Layout.slots, i] }
    let sa : SAccess T := ⟨.read, resolve a p, false, some p⟩
    (accessMatches cells Sym.own s s act [] read sa, accessHeld c Sym.own s s act [] read sa)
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
  let check := fun p es => argsMatch ctx Sym.own store act a ["Range<u64>"] [.ref p] [.range w es]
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
  let prepare := fun es => store.setRoot root (some (.range w es))
  let check := fun p es =>
    preparedRefsMatch c Sym.own act [.ref p] store (prepare es)
  let call : Ev T := .call 0 [.ref direct] [] none true
  let evs := [call, call]
  let first := (evAccesses c a 0 call).length
  let second := (nodeAccesses c a evs).length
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
    | some suf => { h with targets := [.cover (B "w") (2, "cur") suf] }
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
    (some (.range w [w.below [Layout.slots, 4], w.below [Layout.slots, 5]]))
  guard (lenOf cells Sym.own store act (via "s") == some 1)
  guard (lenOf cells Sym.own store act (via "q") == some 2)
  let loc := fun name => Loc.cover (B "w") (2, name) suffix
  let input := { a with holders := [{ name := "s", targets := [loc "s"] }, { name := "q", targets := [loc "q"] }] }
  let body := { c.body with locals := c.body.locals ++ [("q", "Range<u64>", .ref)] }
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
        nd [.call 1 [.ref (B "x"), .ref (B (if same then "x" else "y"))] [B "x"] none false] [3],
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
  let test := fun r => apartGround cells (fun _ => false) r Sym.own st act
  [test row w q, test row q w, test row p q, test row (p.extend [.field 1]) q,
   test reads w q, test row w k, test row k w, test reads k w, test row w ⟨.state "s", []⟩]

#eval expectEq "separation grounds at cuts, read pairs, constants and state" comparedCuts
  [true, true, false, false, false, true, true, false, false]

-- Two slices of one array have a common base. The caller compares the
-- actual slices, and the parameters name just the captured elements.
private def adjacentRanges : Lowered :=
  let left := at_ "a" [.range "Array<u64>" 0 1]
  let right := at_ "a" [.range "Array<u64>" 1 2]
  { prog := [{
      locals := [("a", "Array<u64>", .own)],
      nodes := [
        nd [.init "a" (.leaf (lit (full [u 1, u 2])))] [1],
        nd [.call 1 [.ref left, .ref right] [left] none false] [2],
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
  let (m, f, .ok store _ _) ← stepAt L (1, 1) | none
  let (c, a, _) ← nodeAt? cells L.prog L.pr 1 1
  let out ← ((analyzeBody cells (L.pr 1) c.body).pass.outs[1]?).bind id
  let h ← out.holders.find? (·.name == "r")
  let some (.ref p) := m.store.root? (.binding f.act "p") | none
  let some (.range q []) := m.store.root? (.binding f.act "r") | none
  let some (.range q' []) := store.root? (.binding f.act "r") | none
  guard (q == q')
  guard (wordAt m.store p Layout.len == some 1 && wordAt store p Layout.len == some 0)
  let val := ownAt L (1, 1)
  guard (targetsShared cells val m.store f.act (fun _ => none) a)
  let kept := targetsShared cells val store f.act (fun _ => none) out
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

/-! ## A temporary overwritten before handoff

The loop gives cur a cover of p. Two preparations in one node write the
same temporaries. This is a graph of the ownership model, not a source
return [FN-10]. Change the first write of the argument reached through
cur. The second preparation leaves exactly the ordinary arguments. -/

private def changeFirstArgument (sibling : Bool) : Row Pt → Row Pt
  | .read p k => .read p fun h => changeFirstArgument sibling (k h)
  | .write p (.ref q) next =>
    let slot := q.below [Layout.slots, 0]
    let h := if sibling then Held.ref ⟨q.root, [1]⟩ else .range q [slot, slot]
    .write p h next
  | .write p h next => .write p h (changeFirstArgument sibling next)
  | row => row

private def twicePrepared (change : Bool) (rebind : Bool := false) : Lowered :=
  let prepare : Ev T := .call 1 [.own (lit (bool false)), .ref (via "cur"), .ref (via "p")] [] none true
  let between : List (Ev T) := if rebind then [.formRef "cur" (via "p" [.field 1])] else []
  { prog := [{
      locals := [("x", "Pair", .own)],
      nodes := [
        nd [.init "x" (.agg false 0 [lit (u 1), lit (u 2)])] [1],
        nd [.call 1 [.own (lit (bool true)), .ref (at_ "x" [.field 0]), .ref (B "x")] [] none false] [2],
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
  let (c, a, node) ← nodeAt? cells L.prog L.pr 1 3
  let cur ← (m.store.root? (.binding f.act "cur")).bind Held.sel?
  let G : TargetMap := fun t => if t == (2, "cur") then some cur else none
  let n := (nodeAccesses c a (node.evs.take 1)).length
  let now ← stepStoreBefore L m n
  let next ← (RowEvent.accesses events)[n]?
  return [premisesHold L, coveredAt L 1 3 "cur", agreesIn L pt (fun _ s => s),
    targetsShared cells (ownAt L pt) m.store f.act G a,
    next.place == Place.binding f.act "cur", heldWellFormed now f.act, heldWellFormed store f.act,
    OwnTesting.runChecks L]

#eval expectEq "argument preparations, program and execution" (runVerdict (twicePrepared false))
  ([], [], none, some 0)
#eval expectEq "argument preparations, ordinary prefix" (preparationChecks (twicePrepared false))
  (some [true, true, true, true, true, true, true, true])
#eval expectEq "repeated slot, prefix before the second preparation" (preparationChecks (twicePrepared true))
  (some [true, true, true, true, true, false, true, false])
#eval expectEq "repeated slot, first unrealized row" (firstUnrealized (twicePrepared true))
  (some "function 1 node 3: what it leaves")

private def firstArgumentChecks (L : Lowered) : Option (List Bool) := do
  let (m, f, .ok store _ _) ← stepAt L (1, 3) | none
  let (c, a, node) ← nodeAt? cells L.prog L.pr 1 3
  let now ← stepStoreBefore L m (nodeAccesses c a (node.evs.take 1)).length
  let selects := fun s => tailArgsHeld c (ownAt L (1, 3)) s f.act a node.evs
  return [tailCallsTransfer L.prog, heldWellFormed now f.act, selects now, selects store]

#eval expectEq "two preparations, order, distinct slots and selection at first and last write"
  ([twicePrepared false, twicePrepared true, otherField].map firstArgumentChecks)
  [some [false, true, true, true], some [false, false, false, true], some [false, true, false, true]]
#eval expectEq "other field, prefix before the second preparation" (preparationChecks otherField)
  (some [true, true, true, true, true, true, true, false])
#eval expectEq "other field, first unrealized row" (firstUnrealized otherField)
  (some "function 1 node 3: what it leaves")

-- A check against the last temporary alone would conflate the two
-- selections when a source binding changes between preparations.
private def differentPreparations : Option (List Bool) := do
  let L := twicePrepared false true
  let (m, f, .ok store _ _) ← stepAt L (1, 3) | none
  let (c, a, node) ← nodeAt? cells L.prog L.pr 1 3
  let now ← stepStoreBefore L m (nodeAccesses c a (node.evs.take 1)).length
  let r := Root.binding f.act (tempName "arg" 1)
  let some (.ref first) := now.root? r | none
  let some (.ref last) := store.root? r | none
  return [first.root == last.root, first.path == [0], last.path == [1],
    premisesHold L, OwnTesting.runChecks L]

#eval expectEq "rebind between preparations" differentPreparations
  (some [true, true, true, true, true])

-- Under the loop cover of sliceArgument, prepare cur^[0..1], cur^[2..2],
-- cur^[0..2] and cur^[0..1] in one node. Only the middle two writes can
-- change. Each must keep its own base and element order [REF-4, FN-10].
private def rangePreparations (moveBase reverseSlots : Bool) : IO Unit := do
  let l := sliceArgument .tail 2
  let b := l.prog.getD 1 {}
  let prepare (lo hi : Nat) : Ev T :=
    .call 1 [.own (lit (bool false)), .ref (via "cur" [.range "Range<u64>" lo hi])] [] none true
  let node := nd [prepare 0 1, prepare 2 2, prepare 0 2, prepare 0 1,
    .scopeExit [["x", "cur"], ["more", "p"]]] [5]
  let change (_ : Place) (h : Held) : Held := match h with
    | .range base [] => if moveBase then .range (base.below [Layout.slots, 0]) [] else h
    | .range base [x, y] => if reverseSlots then .range base [y, x] else h
    | _ => h
  let l := { l with
    prog := l.prog.set 1 { b with nodes := b.nodes.set 4 node }
    facts := (1, .le 2 2) :: l.facts
    patch := [((1, 4), patchRow change id)] }
  expectEq "covered range preparations" (premisesHold l, coveredAt l 1 4 "cur", factsHoldAt l (· == 4))
    (true, true, true)
  let some (m, f, .ok store rows _) := stepAt l (1, 4) | throw (IO.userError "no preparation step")
  let some (.range base [x, y]) := m.store.root? (.binding f.act "cur") |
    throw (IO.userError "expected the two input slots")
  let arg := Root.binding f.act (tempName "arg" 1)
  let writes := rows.filterMap fun
    | .refBind r es (some q) => if r == arg then some (q, es) else none
    | _ => none
  let emptyBase := if moveBase then x else base
  let both := if reverseSlots then [y, x] else [x, y]
  expectEq "all four temporary records"
    (writes == [(base, [x]), (emptyBase, []), (base, both), (base, [x])]) true
  let some (.range q es) := store.root? arg | throw (IO.userError "no final range")
  let run := checkRun l
  expectEq "unchanged handoff" (q == base && es == [x], run.exit) (true, some 0)
  expectEq "range preparation at an interior event" (run.of "realizes").head?
    (if moveBase || reverseSlots then some "function 1 node 4: what it leaves" else none)

#eval rangePreparations false false
#eval rangePreparations true false
#eval rangePreparations false true

/-! ## A take through a ring [OP-10]

The lowering saves the selected window. To test the relation on other
code, let the destination write replace the ring itself. The replacement
holds two empty windows. With head one, following offset zero again
selects the second window. The two length writes put the same zero. -/

private def replaceRing (head slot : Nat) : Row Pt → Row Pt
  | .read p k => .read p fun h => replaceRing head slot (k h)
  | .consume p k mark => .consume p (fun h => replaceRing head slot (k h)) mark
  | .write p _ (.write _ len next) =>
    let empty := storage 0 1 0 [none]
    .write p (.owned (storage 2 2 head [some empty, some empty]))
      (.write (p.below [Layout.slots, slot, Layout.len]) len next)
  | row => row

private def nestedTake (change : Option (Nat × Nat)) : Lowered :=
  let ring := "Ring<Slots<u64>>"
  let base := at_ "w" [.index ring 0]
  let dest := if change.isSome then "w" else "x"
  { prog := [{
      locals := [("w", ring, .own), ("x", "u64", .own)],
      nodes := [
        nd [.init "w" (.leaf (lit (full [full [u 1], full [u 2]])))] [1],
        nd [.pop base dest] [2],
        nd [.scopeExit [if change.isSome then ["w"] else ["w", "x"]]] [3],
        nd [retStatus 0] []] }],
    patch := change.toList.map fun (h, i) => ((0, 1), replaceRing h i) }

private def windowChecks (L : Lowered) : Option (List Bool) := do
  let pt := (0, 1)
  let (m, f, .ok _ events _) ← stepAt L pt | none
  let (c, a, node) ← nodeAt? cells L.prog L.pr 0 1
  let [.pop p dest] := node.evs | none
  let n := (resolveAccesses c a p).length
  let [len, head, cap, take, put, shorten] := (RowEvent.accesses events).drop n | none
  let some (.one q) := resolveFormation c Sym.own m.store f.act [] p | none
  guard (len.place == q.below [Layout.len] && head.place == q.below [Layout.head] &&
    cap.place == q.below [Layout.cap] && take.kind == .consume &&
    take.place == q.below [Layout.slots, 0] && put.place == Place.binding f.act dest &&
    shorten.kind == .write)
  let before ← stepStoreBefore L m (n + 5)
  let some (.one q') := resolveFormation c Sym.own before f.act [] p | none
  return [premisesHold L, agreesIn L pt (fun _ s => s),
    targetsShared cells Sym.own m.store f.act (fun _ => none) a,
    OwnTesting.traceChecks L (checkRun L), len.place == shorten.place,
    q'.below [Layout.len] == shorten.place, OwnTesting.runChecks L]

#eval expectEq "take, lowering and replacement by head and length address"
  ([none, some (0, 0), some (1, 0), some (1, 1)].map fun change => windowChecks (nestedTake change))
  [some [true, true, true, true, true, true, true], some [true, true, true, true, true, true, true],
   some [true, true, true, true, true, false, false], some [true, true, true, true, false, true, false]]
#eval expectEq "take, changing the window at the length write"
  (runVerdict (nestedTake (some (1, 1)))) ([], [], some "function 0 node 1: what it leaves", some 0)

-- Read the other window's length first. That event itself reads the
-- ring's head and capacity. Its length address must not be used for
-- the take, even when it matches the final write [OP-10].
private def takeAfterRead (i : Nat) : Lowered :=
  let l := nestedTake (some (i, i))
  let b := l.prog.getD 0 {}
  let ring := "Ring<Slots<u64>>"
  let node := nd [.read (at_ "w" [.index ring 1, .measure Layout.len]),
    .pop (at_ "w" [.index ring 0]) "w"] [2]
  { l with prog := [{ b with nodes := b.nodes.set 1 node }] }

#eval expectEq "take after a length read of the other window"
  (runVerdict (takeAfterRead 0)) ([], [], none, some 0)
#eval expectEq "take writing the length read by the preceding event"
  (runVerdict (takeAfterRead 1)) ([], [], some "function 0 node 1: what it leaves", some 0)

end OwnTargets
