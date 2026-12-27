import Fixtures.MapMeasures
import Fixtures.OwnershipPayloadWrites
import Whitefoot.CallReadStatements

/-!
# What a caller may still read when its callee has returned

Chapter 7 judges what may be read after a call in the state the calling node
leaves. The binding is read at the machine where the caller runs again, and
the node there may be a join whose state no longer holds the reference valid.
Each program below runs with every call followed: the bindings usable in the
state the calling node leaves (`usable`) are looked up at the first machine at
which the caller's activation runs again (`stands`).

The programs hold a reference into the payload of one variant while the row of
the callee writes a primitive of the other, whose place is above the
reference's. The write runs only while that variant is current. They follow the
call by a join or a loop head that drops the reference, so that the state the
frame waits with says nothing of it.
-/

namespace CallKeepsReads

open Kernel OwnFixture OwnCounter OwnershipPayloadWrites MapMeasures

/-- Whether the analysis's state lets a relation read a binding: an own-mode
one is live, and a reference variable has a valid holder. -/
def usable (b : Body T) (a : AState T) (x : String) : Bool :=
  (b.isOwn x && a.live.contains x) || (b.isRef x && a.holders.any fun h => h.name == x && h.invalid.isNone)

/-- Whether a machine has what `usable` promises: a value, or a reference that
no event ended since it was bound. -/
def stands (s : Store) (t : History) (b : Body T) (act : ActId) (x : String) : Bool :=
  (b.isOwn x && match s.root? (.binding act x) with
    | some (.owned _) => true
    | _ => false) ||
  (b.isRef x && match s.root? (.binding act x) with
    | some h => h.targets.isSome && refValid t (.binding act x)
    | none => false)

/-- `usable` is `Usable`, as `CallsKeepReads` has it. -/
theorem usable_iff {b : Body T} {a : AState T} {x : String} :
    usable b a x = true ↔ DescribeProof.RootsLive.Usable b a x := by
  simp only [usable, DescribeProof.RootsLive.Usable, Bool.or_eq_true, Bool.and_eq_true, List.contains_iff_mem,
    List.any_eq_true, beq_iff_eq, Option.isNone_iff_eq_none]

/-- `stands` is `Stands`. -/
theorem stands_iff {s : Store} {t : History} {b : Body T} {act : ActId} {x : String} :
    stands s t b act x = true ↔ DescribeProof.RootsLive.Stands s t b act x := by
  unfold stands DescribeProof.RootsLive.Stands
  cases s.root? (.binding act x) with
  | none => simp
  | some h => cases h <;> simp [Held.targets]

/-- The state of function `fn` at node `j`, on entry or after its events. -/
def stateOf (L : Lowered) (after : Bool) (fn j : Nat) : Option (AState T) := do
  let b ← L.prog[fn]?
  let pass := (analyzeBody cells (L.pr fn) b).pass
  ((if after then pass.outs else pass.ins)[j]?).bind id

/-- A call that has not returned: the strand, the caller's activation, the
calling point, and the bindings to look up. -/
structure Waited where
  strand : StrandId
  act : ActId
  point : Pt
  names : List String

/-- The calls the step from `m` to `m'` makes: a strand whose running frame
now waits below another. -/
def callsMade (L : Lowered) (after : Bool) (m m' : Machine Pt) : List Waited :=
  m.strands.filterMap fun st => do
    let f ← st.frames.head?
    let st' ← m'.strand? st.id
    if st'.frames.length ≤ st.frames.length then none else
    let b ← L.prog[f.point.1]?
    let a ← stateOf L after f.point.1 f.point.2
    return ⟨st.id, f.act, f.point, ((b.params.map (·.1)) ++ b.locals.map (·.1)).filter (usable b a)⟩

/-- Whether the strand runs in the caller's activation again. -/
def Waited.over (w : Waited) (m : Machine Pt) : Bool :=
  match m.strand? w.strand with
  | some st =>
    match st.mode, st.frames with
    | .run, f :: _ => f.act == w.act
    | _, _ => false
  | none => false

/-- What a run found of one binding at the return of one call. -/
abbrev Found := Pt × String × Bool

/-- Run `L`, and at the return of each call look up the bindings the state on
entry to the calling node, or the one `after` its events, lets be read. -/
def followFrom (L : Lowered) (after : Bool) : Nat → Machine Pt → List Waited → List Found → List Found
  | 0, _, _, acc => acc
  | n + 1, m, waited, acc =>
    if m.ended.isSome then acc else
    let (over, still) := waited.partition (·.over m)
    let acc := acc ++ over.flatMap fun w =>
      match L.prog[w.point.1]? with
      | some b => w.names.map fun x => (w.point, x, stands m.store m.trace b w.act x)
      | none => []
    match pick L {} m with
    | some m' => followFrom L after n m' (callsMade L after m m' ++ still) acc
    | none => acc

def follow (L : Lowered) (after : Bool := true) : List Found := followFrom L after 400 (Machine.start L) [] []

/-- The bindings that do not stand. -/
def lost (L : Lowered) (after : Bool := true) : List Found := (follow L after).filter (!·.2.2)

/-- Whether `x` is usable in the state node `j` of the entry leaves and not on
entry to node `k`, where the entry resumes. -/
def dropped (L : Lowered) (j k : Nat) (x : String) : Bool :=
  match L.prog[0]?, stateOf L true 0 j, stateOf L false 0 k with
  | some b, some o, some a => usable b o x && !usable b a x
  | _, _, _ => false

/-- Whether the program is clean, the call at node `j` returns to node `k`,
which drops `x`, `x` stands at the return, and every other binding does. -/
def keptAcross (L : Lowered) (j k : Nat) (x : String) : Bool :=
  clean L && dropped L j k x && (follow L).contains ((0, j), x, true) && (lost L).isEmpty

/-- What `keptAcross` read, for a failing check. -/
def shown (L : Lowered) (j k : Nat) (x : String) :=
  (rejectionsOf L, premisesMissed L, (checkRun L).findings.take 3, (checkRun L).exit, dropped L j k x, follow L)

/-! ## A join after the call -/

/-- A reference `r` to `held` of `e`, which holds `value`, is formed. One arm
calls function 1, and the other replaces `e`, which ends `r`. Both go on at
node 5. -/
def beforeJoin (value : Owned) (variant : Nat) (ty : T) (form : Ev T) (args : List (Arg T)) (writes : List (RPlace T))
    (callees : List (Body T)) (facts : List (Nat × Query T) := []) : Lowered :=
  { prog := { locals := [("e", "Either", .own), ("c", "bool", .own), ("r", ty, .ref)],
              nodes := [
                nd [.init "e" (.leaf (lit value)), .init "c" (.leaf (lit (bool true)))] [1],
                nd [form] [2],
                nd [.branch (B "c")] [3, 4],
                nd [.call 1 args writes [] false] [5],
                nd [.assign (B "e") (.leaf (lit value)), .scopeExit []] [5],
                nd [.scopeExit [["e", "c", "r"]]] [6],
                nd [retStatus 0] []] } :: callees,
    facts,
    nodeFacts := [((0, 1), .variant (B "e") variant)] ++
      [0, 1, 2, 3, 4].flatMap fun j =>
        [((1, j), .variant (via "p") 1), ((1, j), .variant ⟨.refParam "p", []⟩ 1)] }

/-- `r` names an element of the window, or the word. -/
def element : Ev T := .formRef "r" (at_ "e" [.payload 0 0, .index "Slots<u8>" 0])
def word : Ev T := .formRef "r" (at_ "e" [.payload 1 0])

def otherRow : List RowEntry := [rowReads "p", rowWrites "p" [.payload 1 0]]

/-- The callee with `body` where the word is current. -/
def ifWord (evs : List (Ev T)) : Body T :=
  { params := [("p", "Either", .ref)], row := otherRow,
    nodes := [nd [.test (via "p") 1] [1, 2], nd evs [2], nd [retUnit] []] }

/-- It writes the word itself. -/
def writes : List (Body T) := [ifWord [.assign (via "p" [.payload 1 0]) (.leaf (lit (u 9))), .scopeExit []]]

/-- It passes the word to a function that writes it. -/
def passes : List (Body T) :=
  [ifWord [.call 2 [.ref (via "p" [.payload 1 0])] [via "p" [.payload 1 0]] [] false],
   { params := [("q", "u64", .ref)], row := [rowWrites "q"],
     nodes := [nd [.assign (via "q") (.leaf (lit (u 9))), .scopeExit []] [1], nd [retUnit] []] }]

/-- `fn(old: u64) -> u64 { return 9; }` -/
def nine : Body T :=
  { params := [("old", "u64", .own)], results := ["u64"],
    nodes := [nd [.scopeExit [["old"]]] [1], nd [.ret [.leaf (lit (u 9))] none] []] }

/-- It updates the word, so the place a nested call saves is the word's. -/
def updates : List (Body T) := [ifWord [.update (via "p" [.payload 1 0]) 2 [] []], nine]

/-- It transfers to itself once and then writes the word. -/
def transfers : List (Body T) :=
  [{ params := [("more", "bool", .own), ("p", "Either", .ref)], row := otherRow,
     nodes := [
       nd [.branch (B "more")] [1, 3],
       nd [.call 1 [.own (lit (bool false)), .ref (via "p")] [via "p" [.payload 1 0]] [] true,
         .scopeExit [["more", "p"]]] [2],
       nd [.transfer 1 2] [],
       nd [.test (via "p") 1] [4, 5],
       nd [.assign (via "p" [.payload 1 0]) (.leaf (lit (u 9))), .scopeExit []] [5],
       nd [.scopeExit [["more", "p"]]] [6],
       nd [retUnit] []] }]

def wordArgs : List (Arg T) := [.ref (B "e")]
def written : List (RPlace T) := [at_ "e" [.payload 1 0]]

/-- The programs, each with the window current, so that the callee's write
does not run, and with the word current, so that it does. -/
def joins : List (String × Lowered) :=
  [("a write", writes, wordArgs), ("a nested call", passes, wordArgs), ("a nested update", updates, wordArgs),
   ("a self transfer", transfers, .own (lit (bool true)) :: wordArgs)].flatMap fun (n, callees, args) =>
    [(s!"{n} beside an element", beforeJoin eitherWindow 0 "u8" element args written callees),
     (s!"{n} at the word", beforeJoin eitherWord 1 "u64" word args written callees)]

#eval expectEq "references dropped by the join after a call"
  (joins.filterMap fun (n, L) => if keptAcross L 3 5 "r" then none else some (n, shown L 3 5 "r")) []

/-- `r` names a range of the window's elements. -/
def rangeJoin : Lowered :=
  beforeJoin eitherWindow 0 "Range<u8>" (.formRange "r" (at_ "e" [.payload 0 0]) 0 2) wordArgs written writes
    [(0, .le 0 2), (0, .leLen 2 (at_ "e" [.payload 0 0]))]

#eval expectEq "a range dropped by the join after a call"
  (if keptAcross rangeJoin 3 5 "r" then none else some (shown rangeJoin 3 5 "r")) none

/-- The call returns to the head of a loop whose other backedge ends `r`. -/
def loopHead : Lowered :=
  { prog := { locals := [("e", "Either", .own), ("c", "bool", .own), ("more", "bool", .own), ("r", "u8", .ref)],
              nodes := [
                nd [.init "e" (.leaf (lit eitherWindow)), .init "c" (.leaf (lit (bool true))),
                  .init "more" (.leaf (lit (bool true)))] [1],
                nd [element] [2],
                nd [.branch (B "more")] [3, 8],
                nd [.assign (B "more") (.leaf (lit (bool false))), .scopeExit []] [4],
                nd [element] [5],
                nd [.branch (B "c")] [6, 7],
                nd [.call 1 wordArgs written [] false] [] (some 2),
                nd [.assign (B "e") (.leaf (lit eitherWindow)), .scopeExit []] [] (some 2),
                nd [.scopeExit [["e", "c", "more", "r"]]] [9],
                nd [retStatus 0] []] } :: writes,
    nodeFacts := [((0, 1), .variant (B "e") 0), ((0, 4), .variant (B "e") 0), ((1, 1), .variant (via "p") 1),
      ((1, 1), .variant ⟨.refParam "p", []⟩ 1)] }

#eval expectEq "a reference dropped by the loop head after a call"
  (if keptAcross loopHead 6 2 "r" then none else some (shown loopHead 6 2 "r")) none

/-! ## A key set beside the places returns write -/

/-- `one` names an entry `keys` selected. The callee updates its parameter, so
a return inside the call writes a place, and the caller's `n` and `m` take the
two results. The other arm writes `keys`, which ends `one`. -/
def keyedJoin : Lowered :=
  { prog := [{
      locals := [("table", "Map<u8>", .own), ("keys", "KeySet", .own), ("x", "u64", .own), ("c", "bool", .own),
        ("picked", "Entries<u8>", .ref), ("one", "Option<u8>", .ref), ("n", "u64", .own), ("m", "u64", .own)],
      syms := [(9, "keys")],
      nodes := [
        nd [.init "table" (.leaf (lit (.emptyMap 0))), .init "keys" (.leaf (lit twoKeys.owned)),
          .init "x" (.leaf (lit (u 1))), .init "c" (.leaf (lit (bool true)))] [1],
        nd [.formEntries "picked" (B "table") (B "keys") 9] [2],
        nd [.formRef "one" (via "picked" [.index "Entries<u8>" 0])] [3],
        nd [.branch (B "c")] [4, 5],
        nd [.call 1 [.ref (B "x")] [B "x"] ["n", "m"] false] [6],
        nd [.assign (B "keys") (.leaf (lit oneKey.owned)), .init "n" (.leaf (lit (u 0))),
          .init "m" (.leaf (lit (u 0))), .scopeExit []] [6],
        nd [.scopeExit [["table", "keys", "x", "c", "picked", "one", "n", "m"]]] [7],
        nd [retStatus 0] []] },
    { params := [("p", "u64", .ref)], row := [rowWrites "p"], results := ["u64", "u64"],
      nodes := [nd [.update (via "p") 2 [] []] [1], nd [.ret [.leaf (lit (u 9)), .leaf (lit (u 8))] none] []] },
    nine] }

#eval expectEq "references that depend on a key set, dropped by the join after a call"
  (["one", "picked"].filterMap fun x => if keptAcross keyedJoin 4 6 x then none else some (shown keyedJoin 4 6 x)) []
#guard (follow keyedJoin).contains ((0, 4), "n", true)
#guard (follow keyedJoin).contains ((0, 4), "m", true)
#guard (follow keyedJoin).any fun (pt, _) => pt == (1, 0)

/-! ## A callee that replaces the enum

The analysis ends `r` at the call, so nothing is asked of it. Looked up from
the state before the call, where `r` is usable, it is found lost: the check
sees a reference that a callee ended. -/

def replaced : Lowered :=
  beforeJoin eitherWindow 0 "u8" element wordArgs [B "e"]
    [{ params := [("p", "Either", .ref)], row := [rowWrites "p"],
       nodes := [nd [.assign (via "p") (.leaf (lit eitherWord)), .scopeExit []] [1], nd [retUnit] []] }]

#eval expectEq "a callee that replaces the enum"
  (rejectionsOf replaced, premisesMissed replaced, (checkRun replaced).findings.take 3,
    (follow replaced).map (·.2.1), lost replaced, lost replaced (after := false))
  ([], [], [], ["e", "c"], [], [((0, 3), "r", false)])

/-! ## The other programs of the ownership fixtures -/

/-- Accepted programs whose calls take an owned argument, give a result or
update a place, and the programs of `OwnershipPayloadWrites`. -/
def others : List (String × Lowered) :=
  (labeled.filter (·.2.kind == "accept")).map (fun (n, c) => (n, c.low)) ++
    [("otherArm", otherArm), ("nested word", nested eitherWord 1 "u64" [.payload 1 0]),
     ("nested window", nested eitherWindow 0 "u8" [.payload 0 0, .index "Slots<u8>" 0]),
     ("besideHeld", besideHeld), ("openedBelow", openedBelow), ("openedUpdate", openedUpdate)]

#eval expectEq "bindings lost at a return"
  (others.filterMap fun (n, L) => if (lost L).isEmpty then none else some (n, lost L)) []
#guard (follow updateRuns.low).contains ((0, 2), "cell", true)
#guard (follow selfTransfer.low).contains ((0, 2), "seen", true)

end CallKeepsReads
