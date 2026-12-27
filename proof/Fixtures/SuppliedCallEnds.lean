import Fixtures.SuppliedCallConditions
import Whitefoot.DescribeStatements

/-!
# Where a call of a library or host function ends (#2023)

`CallEnds` says in which machine of an execution the call a row made has ended.
Its cases for a function with no source body are met here on runs of the code
linked with the definitions the calls name:

- `body`: a definition that runs in its caller's strand, by its last row;
- `joined`: a definition that runs in a strand of its own, by its last row, which
  can come before the row that joins it;
- `host`: a host call, by the machine that has what the host wrote (`HostWrote`).

`CallEnds` is stated of `Reader.code`, which links no definition yet
(`whyUnlinked`, #1872), so `endsOf` lists the machines that meet the case of a
row over the linked code's own machines. Each call has one, what it holds is what
the caller reads next, and the machine the caller's row leaves before the call
does anything is none of them.
-/

namespace SuppliedCallEnds

open Kernel Fixture CallForms CallFormsTesting SuppliedCallStates SuppliedCallConditions

/-- A call a row of the caller made: the case of `CallEnds` its control is of,
the machine it was made in, the row's own events made, and what the caller goes
on from. -/
structure Made where
  kind : String
  after : Machine SourcePt
  ends : List (Machine SourcePt)
  moment : Machine SourcePt

/-- The machines after the last row of each strand and frame of which `is` holds
(`FrameReturns`). -/
def returnsIn (l : Linked) (ms : List (Machine SourcePt)) (is : StrandId → Strand SourcePt → Bool) :
    List (Machine SourcePt) :=
  ms.flatMap fun n => (readyOf n).filterMap fun (t, h) => do
    let under ← n.strand? t
    guard (is t under)
    match rowOf l n t h with
    | some (.ok store events (.ret _)) => some (n.afterRow t store events)
    | _ => none

/-- The calls of functions with no source body that rows of `main` made, each
with the machines in which it ended. -/
def endsOf (p : Prog) (l : Linked) (outcome : Option Held := none) (written : Option (List Held) := none) :
    List Made :=
  let ms := p.run l
  let at_ := fun (s : StrandId) (act : ActId) (n : Machine SourcePt) => (readyOf n).any fun (t, f) => t == s && f.act == act
  ms.zipIdx.flatMap fun (made, i) => (readyOf made).filterMap fun (s, g) => do
    guard (g.point.fn == "main")
    let strand ← made.strand? s
    let later := ms.drop (i + 1)
    let during := later.takeWhile fun n => !at_ s g.act n
    let moment ← later.find? (at_ s g.act)
    match rowOf l made s g with
    | some (.ok store events (.call (.enter _) _ _ _)) =>
      some { kind := "body", after := made.afterRow s store events, moment
             ends := returnsIn l during fun t under => t == s && match under.frames with
               | _ :: below :: _ => below.act == g.act
               | _ => false }
    | some (.ok store events (.joinOne dest _)) =>
      some { kind := "joined", after := made.afterRow s store events, moment
             ends := returnsIn l (ms.take (i + 1) ++ during) fun t under =>
               g.children.contains t && under.frames.length == 1 && under.resultTo == some dest }
    | some (.ok store events (.host fn args waits dest writes _)) =>
      let call := (made.counts g.origin).hostCalls
      let v := outcome.getD (p.env.inputs.hostOutcome g.origin call)
      let values := written.getD (p.env.inputs.hostWrites g.origin call)
      let given := (writes.map strand.reached).zip values
      let ends := if waits then
          ((during.zip (during.drop 1)).filter fun (before, end_) =>
            (before.strand? s).any (fun st => match st.mode with
              | .host k d _ _ none => k == call && d == dest
              | _ => false) &&
            (end_.strand? s).any (fun st => match st.mode with
              | .host k d _ _ (some w) => k == call && d == dest && w == v
              | _ => false) &&
            (end_.trace[before.trace.size]? == some { strand := s, origin := g.origin, byHost := true,
              kind := .hostProduce call v (given.map Prod.snd) }) &&
            given.all fun (q, _) => end_.store.get? q == (hostWritten before.store given).get? q).map (·.2)
        else
          (later.head?.bind fun seen =>
            hostNowEnd? (made.afterRow s store events) seen s g.origin strand events fn args v given).toList
      some { kind := if waits then "host, waiting" else "host", after := made.afterRow s store events, ends, moment }
    | _ => none

/-- What fails of the `n`-th call of a program: its case, that it has one end,
that the caller goes on with what that end holds at `place`, and that the
machine after the caller's row is another, which at `place` holds what was there
before (`changes`) or has fewer events. -/
def endProblems (p : Prog) (n : Nat) (kind : String) (place : Place) (changes : Bool := true) : List String :=
  let problem := fun ok why => FirstCaseCorners.problem ok s!"{p.what}, call {n}: {why}"
  match p.linked.bind fun l => (endsOf p l)[n]? with
  | none => [s!"{p.what}: no call {n}"]
  | some made =>
    problem (made.kind == kind) s!"it is of the case {made.kind}" ++
      match made.ends with
      | [atEnd] =>
        problem (atEnd.store.get? place == made.moment.store.get? place) "the caller goes on with another value" ++
          problem (atEnd.trace.size != made.after.trace.size) "the call ends in its caller's row" ++
          problem (!changes || atEnd.store.get? place != made.after.store.get? place)
            "the caller's row holds what the call wrote"
      | found => [s!"{p.what}, call {n}: {found.length} ends"]

private def inMain (x : String) (i : Nat) : Place := .binding ([], 0) (binderName x [i])

private def form (what : String) : Prog := (forms.find? (·.what == what)).getD { what, text := "" }

-- `slots_new` and `place_back`; the second writes through its reference.
#eval FirstCaseCorners.expectNone "a definition in its caller's strand" <|
  endProblems (placing 1) 1 "body" (inMain "w" 0)

-- `shared_new`, then the join of the close, whose definition writes nothing the
-- caller reads. Its end is found by its result's destination.
#eval FirstCaseCorners.expectNone "a started definition" <|
  endProblems (form "a started close") 1 "joined" (inMain "h" 0) (changes := false)

#eval FirstCaseCorners.expectNone "host calls" <|
  endProblems stirred 0 "host" (inMain "y" 1) ++
    endProblems (form "a waiting host call of three results") 0 "host, waiting" (inMain "y" 1)

-- Propose other well-typed answers for the same execution. Only the actual
-- answer can end the call, with its number used before the outcome is stored.
private def immediate (v : Option Held) (ws : Option (List Held)) : Option (List Nat) := do
  let l ← stirred.linked
  let first ← (endsOf stirred l v ws).head?
  return first.ends.map fun m => (m.counts []).hostCalls

#guard immediate none none == some [1]
#guard immediate (some (.owned (codeV 5))) none == some []
#guard immediate none (some [.owned (codeV 51)]) == some []
#guard immediate none (some []) == some []

open Kernel.Prelude

private def u8 : Ty := .int 8 false

-- The row consumes the ticket. The call of renew returns, and passes both
-- the ticket and the increment in its control.
private def movedArgument : Option Bool := do
  let p ← forms.find? (·.what == "in-place updates by host functions")
  let l ← p.linked
  (p.run l).findSome? fun m => (readyOf m).findSome? fun (s, f) => do
    let .ok store _ (.host fn args _ _ _ _) ← rowOf l m s f | none
    guard (fn == "std::probe::renew")
    let q := Place.binding f.act (binderName "t" [1])
    guard (m.store.get? q == some (.owned (ticketV 1)) && (store.get? q).isNone)
    let d ← p.declared l.src fn
    let ticket ← m.store.get? q
    let ps : List (RootEntry p.setting.toRelSetting) :=
      (d.ctx.params.zip [ticket, .owned (codeV 6)]).map fun ((x, ty), h) => ⟨x, .binding f.act x, h, ty⟩
    return decide (HostValuesAgree ps args) && !decide (HostValuesAgree ps (args.drop 1)) &&
      args == [ticketV 1, codeV 6]

#guard movedArgument == some true

-- Two plain writes followed by a range, as for read_at. Check the type
-- at every selected place, including the last one of a partial answer.
private def rangeWrites (n : Nat) (values : List Held) : Bool :=
  let base := Place.binding ([], 0) "bytes"
  let cells := (List.range n).map fun i => base.below [i]
  let a := Place.binding ([], 0) "a"
  let b := Place.binding ([], 0) "b"
  let ps : List (RootEntry stirred.setting.toRelSetting) :=
    [⟨"a", a.root, .ref a, MT.ref (.one u8)⟩, ⟨"b", b.root, .ref b, MT.ref (.one u8)⟩,
     ⟨"dest", base.root, .range base.run cells, MT.ref (.run false u8)⟩]
  let names := ["a", "b", "dest"]
  (hostTargets? stirred.setting ps names).any fun targets =>
    targets.map Prod.fst == [a, b] ++ cells && hostWritesFit stirred.setting targets values

private def bytes (n : Nat) := List.replicate n (Held.owned (codeV 1))
#guard rangeWrites 0 (bytes 2)
#guard rangeWrites 3 []
#guard rangeWrites 3 (bytes 5)
#guard rangeWrites 3 (bytes 4)
#guard !rangeWrites 3 (bytes 4 ++ [.owned .unit])
#guard !rangeWrites 3 (bytes 3 ++ [.owned .unit])
#guard !rangeWrites 3 (bytes 2 ++ [.ref (inMain "x" 0)])

end SuppliedCallEnds
