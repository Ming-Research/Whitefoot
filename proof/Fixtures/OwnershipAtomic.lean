import Fixtures.OwnershipStrands

/-!
# Realization for several strands: a further handle and atomic statements (#1223)

Programs that share a handle [EXEC-2] and run atomic statements [SHARE-2,
SHARE-3], written as the bodies chapter 7 judges and run through the
fixtures' lowering at every machine of every interleaving (`checkWalk`). A
strand whose atomic statement has begun and not taken effect is judged by its
frames' agreement with the state on entry to the begin's node, and every
machine by the shape of its strands, which `Strands.reached_strands` proves.

The first case, `tests/programs/bound_context_block_end.wf`, transcribed by
hand in the construct table's order, with the table's binding names
(`binderName`): `main` creates the object, and its counted loop, run once,
shares the handle, starts `wait_until_set` with it, runs its own atomic
statement, joins the started context at the loop body's end and closes the
body's scope; `wait_until_set` runs its atomic statement, whose guard waits for
the state to be set, and releases its handle. Each assignment's node ends with a
scope exit that leaves no binding's scope, which releases the value the
assignment displaced, as chapter 7's bodies release it. The loop's header test is a
flag, since chapter 7's events have no comparison; the counted binder
`index` is not written.

The witness of the state root's defect: a block that moves its handle away,
then writes the state through its binding, is accepted with no finding, since
the binding names the state and the handle forms no path [SHARE-2].

The refused programs, each by what must refuse it: (a) a begin node that also
initializes a binding with release work, by `nodeFormed`, without which the
only finding is at the strand waiting at the statement; (b) an end not
followed by its binding's scope exit, and that scope exit before the end, by
`atomicsFormed`; (c) a lowering whose further handle writes another binding,
by `stepRealizes`; (d) a binding not of the state type, by `callsTyped`,
without which a frame finding; (e) a rebinding of the statement's binding,
by `atomicsFormed`; (f) a reference to the state used after the binding's
scope exit, by the analysis, and a written state root, by `atomicsFormed`;
(h) a creation whose value is not of its handle's state type, by `callsTyped`,
without which a frame finding. And (g), accepted with no finding: a block
that drops its handle, so the statement holds the object's last one and its
end ends the object's life before the binding leaves scope.

The real rows: `controlMatches` holds of the further handle, the begin, the
end and the binding's scope exit the construct table's rows of the first case
end with, against the transcription, and not of the further handle against a
body that names another binding. The begin with its own object named a second
time beside its target matches a body whose begin names two bindings, and
neither a body with one nor one where the second binding holds nothing.
-/

namespace OwnFixture

open Kernel

/-! ## The first case -/

/-- `main`'s bindings, by the construct table's names. -/
def cellM : String := binderName "cell" [0]
def handleM : String := binderName "handle" [1, 0, 0]
def pendingM : String := binderName "pending" [1, 0, 1]
def valueM : String := binderName "value" [1, 0, 2, 0]

/-- `wait_until_set`'s statement binding, by the construct table's name. -/
def valueW : String := binderName "value" [0, 0]

/-- `main`, transcribed: node 3 shares the handle, node 4 starts the call,
nodes 5 to 8 are the atomic statement, its block, its end and its binding's
scope exit, node 9 joins `pending`, and node 10 closes the loop body's scope
and returns to the header. `handle` names the binding of the further handle. -/
def firstMain (handle : String := handleM) : Body T :=
  { locals := [(cellM, "Shared", .own), ("index", "u64", .own), ("more", "bool", .own),
      (handle, "Shared", .own), (pendingM, "unit", .own), (valueM, "u64", .ref)],
    nodes := [
      nd [.share cellM (.leaf (lit (u 0))) "u64"] [1],
      nd [.init "index" (.leaf (lit (u 0))), .init "more" (.leaf (lit (bool true)))] [2],
      nd [.branch (B "more")] [3, 11] none (some "index"),
      nd [.handle handle (B cellM)] [4],
      nd [.start 1 [mv (B handle)] (some pendingM)] [5],
      nd [.atomicBegin valueM (B cellM) {}] [6],
      nd [.assign (via valueM) (.leaf (lit (u 1))), .scopeExit []] [7],
      nd [.atomicEnd valueM] [8],
      nd [.scopeExit [[valueM]]] [9],
      nd [.joinOne pendingM] [10],
      nd [.assign (B "more") (.leaf (lit (bool false))), .scopeExit [[handle, pendingM]]] [] (some 2),
      nd [.scopeExit [[cellM, "index", "more"]]] [12],
      nd [retStatus 0] []] }

/-- `wait_until_set`, transcribed: its atomic statement with the guard
`value^`, its block, its end, its binding's scope exit, the release of
`cell`, and the return. -/
def firstWait : Body T :=
  { params := [("cell", "Shared", .own)], locals := [(valueW, "u64", .ref)], results := ["unit"],
    nodes := [
      nd [.atomicBegin valueW (B "cell") { guard := [via valueW] }] [1],
      nd [.assign (via valueW) (.leaf (lit (u 2))), .scopeExit []] [2],
      nd [.atomicEnd valueW] [3],
      nd [.scopeExit [[valueW]]] [4],
      nd [.scopeExit [["cell"]]] [5],
      nd [retUnit] []] }

/-- The guard `value^ != 0_u64`, over the value its one place holds. -/
def nonzero : List Held → Bool
  | [.owned (.int _ _ n)] => n != 0
  | _ => false

/-- The first case, transcribed and lowered, with the states on entry to its
nodes as literals (`Lowered.ins`). -/
def firstAtomic : Lowered :=
  { prog := [firstMain, firstWait], guards := [((1, valueW), nonzero)],
    ins := [(0, lit% (analyzeBody cells (noFacts 0) firstMain).pass.ins),
      (1, lit% (analyzeBody cells (noFacts 1) firstWait).pass.ins)] }

-- The rows read the analysis from the list (`Lowered.ins`), which agrees
-- with the analysis of each body.
#guard firstAtomic.insAgree

-- The walk is clean, and not vacuously: it meets a machine with a strand
-- waiting at an atomic statement, one with two strands that have not completed
-- and one with a strand holding the object, along more than one interleaving.
-- Both are read of one walk.
#eval do
  let r := checkWalk firstAtomic
  expectNone "the first case's walk" (walkProblems "first case" firstAtomic r)
  expectNone "the first case's walk, not vacuous"
    (problem r.atomic "no strand waiting at an atomic statement" ++
     problem r.twoLive "no machine with two live strands" ++
     problem r.holding "no strand holding the object" ++
     problem (decide (1 < r.paths)) s!"one interleaving: {r.text}")

/-! ## The state root's defect -/

/-- A release function of a handle. -/
def dropHandle : Body T := releaseFn "Shared"

/-- A block that moves its handle into `g`, then writes the state through its
binding [SHARE-2]. -/
def movedHandle : Lowered := { prog := [
  { locals := [("h", "Shared", .own), ("g", "Shared", .own), ("v", "u64", .ref)],
    nodes := [
      nd [.share "h" (.leaf (lit (u 0))) "u64"] [1],
      nd [.atomicBegin "v" (B "h") {}] [2],
      nd [.init "g" (.leaf (mv (B "h")))] [3],
      nd [.assign (via "v") (.leaf (lit (u 1))), .scopeExit []] [4],
      nd [.atomicEnd "v"] [5],
      nd [.scopeExit [["v"]]] [6],
      nd [.scopeExit [["h", "g"]]] [7],
      nd [retStatus 0] []] }] }

#eval expectNone "the moved handle" (walksClean "moved handle" movedHandle)

/-! ## Refused -/

/-- (a): the begin's node also initializes `b`, whose type has release work. -/
def atomicA : Lowered := { prog := [
  { locals := [("h", "Shared", .own), ("b", "Box<u64>", .own), ("v", "u64", .ref)],
    nodes := [
      nd [.share "h" (.leaf (lit (u 0))) "u64"] [1],
      nd [.init "b" (.leaf (lit (boxed (u 1)))), .atomicBegin "v" (B "h") {}] [2],
      nd [.assign (via "v") (.leaf (lit (u 1))), .scopeExit []] [3],
      nd [.atomicEnd "v"] [4],
      nd [.scopeExit [["v"]]] [5],
      nd [.scopeExit [["h", "b"]]] [6],
      nd [retStatus 0] []] }] }

#eval expectNone "(a), a begin's node that initializes a binding"
  (let r := checkWalk atomicA
   problem (match nodeAt? cells atomicA.prog atomicA.pr 0 1 with
     | some (c, st0, node) => !nodeFormed c st0 node.evs
     | none => false) "the begin's node is formed" ++
     problem (accepted cells atomicA.pr atomicA.prog && callsTyped cells atomicA.prog) "refused otherwise" ++
     problem (!r.findings.isEmpty && r.findings.all (·.1 == "FrameAgrees atomic"))
       s!"not only the waiting strand's finding: {r.text}")

/-- (b): the end followed by an initialization before the binding's scope
exit, or the binding's scope exit before the end. -/
def atomicB (exitFirst : Bool) : Body T :=
  { locals := [("h", "Shared", .own), ("z", "u64", .own), ("v", "u64", .ref)],
    nodes := [
      nd [.share "h" (.leaf (lit (u 0))) "u64"] [1],
      nd [.atomicBegin "v" (B "h") {}] [2],
      if exitFirst then nd [.scopeExit [["v"]]] [3] else nd [.atomicEnd "v"] [3],
      nd [.init "z" (.leaf (lit (u 1)))] [4],
      if exitFirst then nd [.atomicEnd "v"] [5] else nd [.scopeExit [["v"]]] [5],
      nd [.scopeExit [["h", "z"]]] [6],
      nd [retStatus 0] []] }

#eval expectNone "(b), an end apart from its binding's scope exit"
  (problem (!(atomicB false).atomicsFormed) "an initialization between the end and the scope exit" ++
    problem (!(atomicB true).atomicsFormed) "the scope exit before the end" ++
    problem (!programFormed cells noFacts [atomicB false]) "formed")

/-- A further handle shared into `g`. -/
def shareOnce : Lowered := { prog := [
  { locals := [("h", "Shared", .own), ("g", "Shared", .own)],
    nodes := [
      nd [.share "h" (.leaf (lit (u 0))) "u64"] [1],
      nd [.handle "g" (B "h")] [2],
      nd [.scopeExit [["h", "g"]]] [3],
      nd [retStatus 0] []] }] }

/-- (c): the further handle writes `z`, not `g`. -/
def atomicC : Lowered := patched shareOnce (0, 1) fun
  | .share o _ n => .share o (Place.binding ([], 0) "z") n
  | c => c

#eval expectNone "(c), a further handle written to another binding"
  (problem (walksClean "shared once" shareOnce).isEmpty s!"{walksClean "shared once" shareOnce}" ++
    let r := checkWalk atomicC
    problem ((r.of "realizes").any (at_node 0 1)) s!"no realization finding at the share: {r.text}")

/-- (d): the binding `v` is declared a `Box<u64>`, and the state is a `u64`. -/
def atomicD : Lowered := { prog := [
  { locals := [("h", "Shared", .own), ("v", "Box<u64>", .ref)],
    nodes := [
      nd [.share "h" (.leaf (lit (u 0))) "u64"] [1],
      nd [.atomicBegin "v" (B "h") {}] [2],
      nd [.atomicEnd "v"] [3],
      nd [.scopeExit [["v"]]] [4],
      nd [.scopeExit [["h"]]] [5],
      nd [retStatus 0] []] }] }

#eval expectNone "(d), a binding not of the state type"
  (let r := checkWalk atomicD
   problem (!callsTyped cells atomicD.prog) "typed" ++
     problem (accepted cells atomicD.pr atomicD.prog && programFormed cells atomicD.pr atomicD.prog)
       "refused otherwise" ++
     problem (!(r.findings.filter (·.1.startsWith "FrameAgrees")).isEmpty)
       s!"no frame finding without the typing: {r.text}")

/-- (e): the block forms a reference into the statement's binding. -/
def atomicE : Body T :=
  { locals := [("h", "Shared", .own), ("z", "u64", .own), ("v", "u64", .ref)],
    nodes := [
      nd [.share "h" (.leaf (lit (u 0))) "u64"] [1],
      nd [.init "z" (.leaf (lit (u 1)))] [2],
      nd [.atomicBegin "v" (B "h") {}] [3],
      nd [.formRef "v" (B "z")] [4],
      nd [.atomicEnd "v"] [5],
      nd [.scopeExit [["v"]]] [6],
      nd [.scopeExit [["h", "z"]]] [7],
      nd [retStatus 0] []] }

#eval expectNone "(e), a rebinding of the statement's binding"
  (problem (!atomicE.atomicsFormed) "formed")

/-- (f): `r = &value^` in the block, used after the binding's scope exit. -/
def atomicF : Body T :=
  { locals := [("h", "Shared", .own), ("v", "u64", .ref), ("r", "u64", .ref), ("y", "u64", .own)],
    nodes := [
      nd [.share "h" (.leaf (lit (u 0))) "u64"] [1],
      nd [.atomicBegin "v" (B "h") {}] [2],
      nd [.formRef "r" (via "v")] [3],
      nd [.atomicEnd "v"] [4],
      nd [.scopeExit [["v"]]] [5],
      nd [.init "y" (.leaf (bare (via "r")))] [6],
      nd [.scopeExit [["h", "r", "y"]]] [7],
      nd [retStatus 0] []] }

/-- (f): a formation whose place is written rooted at an object's state. -/
def atomicFState : Body T :=
  { locals := [("h", "Shared", .own), ("r", "u64", .ref)],
    nodes := [
      nd [.share "h" (.leaf (lit (u 7))) "u64"] [1],
      nd [.formRef "r" ⟨.state "h", []⟩] [2],
      nd [.scopeExit [["h", "r"]]] [3],
      nd [retStatus 0] []] }

#eval expectNone "(f), a reference to the state after its binding's scope"
  (problem ((analyzeBody cells (noFacts 0) atomicF).rejections.any (·.node == 5))
      s!"not rejected at the use: {((checkOwnership cells noFacts [atomicF]).map (·.rule)).take 2}" ++
    problem (!atomicFState.atomicsFormed) "a written state root is formed")

/-- (g): the block passes its handle to a function that releases it, so the
statement holds the object's last handle and its end ends the object's life,
before its binding leaves scope. -/
def atomicG : Lowered := { prog := [
  { locals := [("h", "Shared", .own), ("v", "u64", .ref)],
    nodes := [
      nd [.share "h" (.leaf (lit (u 0))) "u64"] [1],
      nd [.atomicBegin "v" (B "h") {}] [2],
      nd [.call 1 [.own (mv (B "h"))] [] [] false] [3],
      nd [.assign (via "v") (.leaf (lit (u 1))), .scopeExit []] [4],
      nd [.atomicEnd "v"] [5],
      nd [.scopeExit [["v"]]] [6],
      nd [.scopeExit [["h"]]] [7],
      nd [retStatus 0] []] },
  dropHandle] }

#eval expectNone "(g), the statement holds the last handle" (walksClean "last handle" atomicG)

/-- (h): a `Shared` handle, whose state type is `u64`, created with a box. -/
def atomicH : Lowered := { prog := [
  { locals := [("h", "Shared", .own), ("v", "u64", .ref)],
    nodes := [
      nd [.share "h" (.leaf (lit (boxed (u 1)))) "Box<u64>"] [1],
      nd [.atomicBegin "v" (B "h") {}] [2],
      nd [.atomicEnd "v"] [3],
      nd [.scopeExit [["v"]]] [4],
      nd [.scopeExit [["h"]]] [5],
      nd [retStatus 0] []] }] }

#eval expectNone "(h), a creation whose value is not of the state type"
  (let r := checkWalk atomicH
   problem (!callsTyped cells atomicH.prog) "typed" ++
     problem (accepted cells atomicH.pr atomicH.prog && programFormed cells atomicH.pr atomicH.prog)
       "refused otherwise" ++
     problem (!(r.findings.filter (·.1.startsWith "FrameAgrees")).isEmpty)
       s!"no frame finding without the typing: {r.text}")

/-! ## The construct table's rows of the first case -/

/-- The points of the first case's code the transcription's nodes stand for,
by hand: the next point of the further handle, of the begin, of the end and
of the binding's scope exit. -/
def atomicNodeOf (p : SourcePt) : Option (Nat × Nat) :=
  if p == FirstCaseProbe.sp "main" [1, 0, 1] then some (0, 4)
  else if p == FirstCaseProbe.sp "main" [1, 0, 2, 0, 0] then some (0, 6)
  else if p == FirstCaseProbe.sp "main" [1, 0, 2] 8 then some (0, 8)
  else if p == FirstCaseProbe.sp "main" [1, 0, 1] 5 then some (0, 9)
  else none

/-- The control the row at point `pt` of the root context ends with, in a
machine of the first case's execution, with the activation of the frame that
runs it and the store the row leaves. -/
def realAt (pt : SourcePt) : Option (ActId × Store × Control SourcePt) :=
  FirstCaseProbe.firstMachines.findSome? fun m =>
    match m.strand? [] with
    | some st =>
      match st.mode, st.pending, st.frames with
      | .run, [], f :: _ =>
        if f.point == pt then
          match execRow st.reach (Code.rowAt firstCaseCode f.point f.act) m.store [] with
          | .ok store _ ctl => some (f.act, store, ctl)
          | _ => none
        else none
      | _, _, _ => none
    | none => none

/-- `controlMatches` of a control at node `j` of the transcription's `main`,
whose further handle binds `handle`. -/
def atomicMatches (handle : String) (j : Nat) : ActId × Store × Control SourcePt → Bool
  | (act, store, ctl) =>
    let prog : OwnProgram T := [firstMain handle, firstWait]
    match nodeAt? cells prog noFacts 0 j with
    | some (c, st0, node) => controlMatches c 0 prog atomicNodeOf (fun _ => 0) st0 node.evs store act ctl
    | none => false

/-- The begin of node 5 against `main` with the bindings `beside` beside its target. -/
def besideMatches (beside : List (String × RPlace T)) (s : ActId × Store × Control SourcePt) : Bool :=
  let (act, store, ctl) := s
  let whole := firstMain handleM
  let named := fun (e : Ev T) => match e with
    | .atomicBegin x h g => .atomicBegin x h { g with beside }
    | e => e
  let main := { whole with nodes := whole.nodes.map fun n => { n with evs := n.evs.map named } }
  let prog : OwnProgram T := [main, firstWait]
  match nodeAt? cells prog noFacts 0 5 with
  | some (c, st0, node) => controlMatches c 0 prog atomicNodeOf (fun _ => 0) st0 node.evs store act ctl
  | none => false

/-- The same begin, naming its own object a second time beside its target. -/
def besideItself : ActId × Store × Control SourcePt → ActId × Store × Control SourcePt
  | (act, store, .atomicBegin o h n) => (act, store, .atomicBegin o { h with beside := [o] } n)
  | s => s

/-- The name of a control's kind, for a message. -/
def ctlKind : Control SourcePt → String
  | .share .. => "share"
  | .atomicBegin .. => "atomicBegin"
  | .atomicEnd _ => "atomicEnd"
  | .scopeExit .. => "scopeExit"
  | .goto _ => "goto"
  | _ => "another control"

/-- A machine root, for a message. -/
def rootText : Root → String
  | .binding _ x => x
  | _ => "a root that is no binding"

/-- A point, for a message. -/
def ptText (p : SourcePt) : String := s!"{p.fn} {p.pos} {p.phase}"

/-- A control's bindings and next point, for a message. -/
def ctlText : Control SourcePt → String
  | .share _ dest n => s!"share to {rootText dest.root}, next {ptText n}"
  | .atomicBegin _ _ n => s!"atomicBegin, next {ptText n}"
  | .atomicEnd n => s!"atomicEnd, next {ptText n}"
  | .scopeExit es rs n =>
    s!"scopeExit of {es} with {rs.length} releases, next {ptText n}"
  | c => ctlKind c

#eval expectNone "the first case's rows"
  (match realAt (FirstCaseProbe.sp "main" [1, 0, 0]), realAt (FirstCaseProbe.sp "main" [1, 0, 2]),
      realAt (FirstCaseProbe.sp "main" [1, 0, 2] 7), realAt (FirstCaseProbe.sp "main" [1, 0, 2] 8) with
   | some s, some b, some e, some x =>
     problem (ctlKind s.2.2 == "share" && ctlKind b.2.2 == "atomicBegin" && ctlKind e.2.2 == "atomicEnd" &&
         ctlKind x.2.2 == "scopeExit")
       s!"the rows end with {ctlKind s.2.2}, {ctlKind b.2.2}, {ctlKind e.2.2}, {ctlKind x.2.2}" ++
     problem (atomicMatches handleM 3 s) s!"the further handle does not match: {ctlText s.2.2}" ++
     problem (!atomicMatches "other" 3 s) "the further handle matches another binding" ++
     problem (atomicMatches handleM 5 b) s!"the begin does not match: {ctlText b.2.2}" ++
     problem (!atomicMatches handleM 5 (besideItself b)) "a begin that names an object beside its target matches a body without it" ++
     problem (besideMatches [(valueM, B cellM)] (besideItself b)) "a begin that names its object twice matches no body with two bindings" ++
     problem (!besideMatches [(valueM, B cellM)] b) "a begin on one object matches a body with two bindings" ++
     problem (!besideMatches [("other", B cellM)] (besideItself b)) "a binding that holds nothing matches the object beside" ++
     problem (atomicMatches handleM 7 e) s!"the end does not match: {ctlText e.2.2}" ++
     problem (atomicMatches handleM 8 x) s!"the binding's scope exit does not match: {ctlText x.2.2}"
   | _, _, _, _ => ["no row at a point"])

/-! ## Two names for one cancellation before the target [SHARE-2]

Holding an object once still requires a read per handle and a binding
record per name, even if the store already contains the right references. -/

private def targetLast : Ev T :=
  .atomicBegin "v" (B "h") { beside := [("c", B "k"), ("d", B "k")], before := 2 }

#guard targetLast.places.map (·.root) == [.binding "k", .binding "k", .binding "h"]
#guard targetLast.refBounds.1 == ["c", "d", "v"]

#eval expectNone "records of repeated cancellation bindings" (
  let act : ActId := ([], 0)
  let state := fun (i : Nat) => (⟨.state ([], i), []⟩ : Place)
  let record := fun (x : String) (i : Nat) =>
    RowEvent.refBind (.binding act x) [state i] ⟨none, []⟩
  let store : Store := { acts := [act], roots := [
    (.binding act "v", .ref (state 0)), (.binding act "c", .ref (state 1)), (.binding act "d", .ref (state 1))] }
  let matchesRecords := atomicBindingRecorded act [targetLast] store
  let c := record "c" 1
  let d := record "d" 1
  let v := record "v" 0
  problem (matchesRecords [c, d, v]) "complete records refused" ++
    problem (!matchesRecords [c, c, v]) "a second record of c counted for d" ++
    problem (!matchesRecords [c, record "d" 0, v]) "d recorded the target instead of the cancellation")

end OwnFixture
