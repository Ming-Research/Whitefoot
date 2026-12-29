import Fixtures.OwnershipStuckRows
import Fixtures.OwnershipTargets

/-!
# Keys in the other events, and several keys in one

`KeyReads.lean` forms and assigns one entry. Here the specification's
sentences on a map's key are asked of the remaining events: evaluating a
subscript's offset reads the bytes its reference names [OP-4], a target after
the right side [SET-1], both places of an exchange before its writes [OP-11],
an update's target once, at the call's first argument [OP-12], and a guard's
places as accesses of its statement [SHARE-2].
-/

namespace KeyReadsTesting

open Kernel OwnFixture OwnCounter OwnTargets

private def byte (n : Nat) : Owned := .int 8 false n
private def noneV : Owned := .agg false 0 .nil
private def someV (v : Owned) : Owned := .agg false 1 (.full v .nil)
private def some7 : Owned := someV (byte 7)
private def source : Owned := full [byte 7, byte 97, byte 255, byte 0]

private def main : ActId := ([], 0)

/-- The entries of `table` under the keys `k` and `l` name. -/
private def one : RPlace T := at_ "table" [.key 5]
private def two : RPlace T := at_ "table" [.key 6]

/-- `k` names the bytes 97, 255 of `bytes`, and `l` the byte 7 of `other`.
The entry under `k` holds 7. Then the events `between`, then `use` at node 5. -/
private def keys (use : List (Ev T)) (between : List (Ev T) := []) (callees : List (Body T) := []) : Lowered :=
  { prog := {
      locals := [("table", "Map<u8>", .own), ("bytes", "Array<u8>", .own), ("other", "Array<u8>", .own),
        ("k", "Range<u8>", .ref), ("l", "Range<u8>", .ref), ("x", "Option<u8>", .own), ("b", "u8", .own),
        ("e", "Option<u8>", .ref), ("f", "Option<u8>", .ref)],
      syms := [(5, "k"), (6, "l")],
      nodes := [
        nd [.init "table" (.leaf (lit (.emptyMap 0)))] [1],
        nd [.init "bytes" (.leaf (lit source)), .init "other" (.leaf (lit source))] [2],
        nd [.formRange "k" (B "bytes") 1 3, .formRange "l" (B "other") 0 1] [3],
        nd [.assign one (.leaf (lit some7)), .scopeExit []] [4],
        nd (between ++ [.scopeExit []]) [5],
        nd use [6],
        nd [.scopeExit [["table", "bytes", "other", "k", "l", "x", "b", "e", "f"]]] [7],
        nd [retStatus 0] []] } :: callees,
    facts := [(0, .le 1 3), (0, .leLen 3 (B "bytes")), (0, .le 0 1), (0, .leLen 1 (B "other")),
      (0, .le 0 2), (0, .leLen 2 (B "bytes")), (0, .ltLen 1 (B "bytes"))] }

/-- A callee that returns its last parameter. -/
private def last (n : Nat) : Body T :=
  let names := ["p", "q"].take n
  { params := names.map fun x => (x, "Option<u8>", .own), results := ["Option<u8>"],
    nodes := [nd [.ret [.leaf (bare (B (names.getD (n - 1) "p")))] none] []] }

/-- A callee that takes two references and a value and does nothing. -/
private def idle : Body T :=
  { params := [("p", "Option<u8>", .ref), ("q", "Option<u8>", .own), ("r", "Option<u8>", .ref)],
    nodes := [nd [.scopeExit [["p", "q", "r"]]] [1], nd [retUnit] []] }

private def copied := keys [.assign two (.leaf (bare one)), .scopeExit []]
private def swapped := keys [.swap one two, .scopeExit []]
private def formed := keys [.formRef "e" one, .formRef "f" two]
private def readBoth := keys [.read one, .init "x" (.leaf (bare two)), .scopeExit []]
private def updated := keys [.update one 1 [] []] [] [last 1]
private def updatedBy := keys [.update one 1 [.own (bare two)] []] [] [last 2]
private def called := keys [.call 1 [.ref one, .own (bare one), .ref two] [] [] false] [] [idle]

#eval expectEq "several keys, and keys in the other events: rejections, premises, unrealized, exit"
  ([copied, swapped, formed, readBoth, updated, updatedBy, called].map runVerdict)
  (List.replicate 7 ([], [], none, some 0))
#eval expectEq "several keys, and keys in the other events: findings"
  ([copied, swapped, formed, readBoth, updated, updatedBy, called].map findingsOf) (List.replicate 7 [])

/-- What the entries under the two keys hold after the step at node 5. -/
private def entriesAfter (L : Lowered) : Option (List (Option Held)) := do
  let (_, _, .ok s _ _) ← stepAt L (0, 5) | none
  let at' := fun (k : List (Fin 256)) => s.get? ((Place.binding main "table").below [Layout.slots, Sparse.index k])
  return [at' [97, 255], at' [7]]

#guard entriesAfter copied == some [some (.owned some7), some (.owned some7)]
#guard entriesAfter swapped == some [some (.owned noneV), some (.owned some7)]

/-- Whether the step at node 5 realizes its node where the two symbols have
the codes of `k` and `l`. -/
private def realizedAs (L : Lowered) (k l : List (Fin 256)) : Option Bool := do
  let (m, f, res) ← stepAt L (0, 5)
  let (st, _) ← rootFrame m
  let val : Valuation := fun s => if s == 5 then Sparse.index k else if s == 6 then Sparse.index l else s.own
  return stepRealizes cells val L.prog { node := some } L.pr 0 5 m.store f.act (stepStoreBefore L m) st.frames res

-- Each key is compared with its own bytes, not with the other's.
#eval expectEq "two keys under their own values, and exchanged"
  ([copied, swapped, formed].map fun L => (realizedAs L [97, 255] [7], realizedAs L [7] [97, 255]))
  (List.replicate 3 (some true, some false))

/-! ## The bytes are those the reference names at the read -/

private def rebound := keys [.formRange "k" (B "bytes") 0 2, .formRef "e" one]
private def rewritten := keys
  [.assign (at_ "bytes" [.index "Array<u8>" 1]) (.leaf (lit (byte 9))), .formRef "e" one, .scopeExit []]

#eval expectEq "a key's reference rebound earlier in the node, or its bytes written: rejections and premises"
  ([rebound, rewritten].map fun L => (rejectionsOf L, premisesMissed L)) (List.replicate 2 ([], []))
#eval expectEq "the new range, and the old" (realizedAs rebound [7, 97] [7], realizedAs rebound [97, 255] [7])
  (some true, some false)
#eval expectEq "the new bytes, and the old" (realizedAs rewritten [9, 255] [7], realizedAs rewritten [97, 255] [7])
  (some true, some false)

/-- Two rounds of a loop that forms its key and an entry's reference anew,
the second after a write of the key's first byte. -/
private def looped : Lowered :=
  { prog := [{
      locals := [("table", "Map<u8>", .own), ("bytes", "Array<u8>", .own), ("more", "bool", .own),
        ("again", "bool", .own), ("k", "Range<u8>", .ref), ("e", "Option<u8>", .ref)],
      syms := [(5, "k")],
      nodes := [
        nd [.init "table" (.leaf (lit (.emptyMap 0))), .init "bytes" (.leaf (lit source))] [1],
        nd [.init "more" (.leaf (lit (bool true))), .init "again" (.leaf (lit (bool true)))] [2],
        nd [.branch (B "more")] [3, 8],
        nd [.formRange "k" (B "bytes") 1 3] [4],
        nd [.formRef "e" one] [5],
        nd [.assign (via "e") (.leaf (lit some7)), .scopeExit []] [6],
        nd [.assign (at_ "bytes" [.index "Array<u8>" 1]) (.leaf (lit (byte 9))), .assign (B "more") (.leaf (bare (B "again"))),
          .assign (B "again") (.leaf (lit (bool false))), .scopeExit []] [7],
        nd [.scopeExit [["k", "e"]]] [] (some 2),
        nd [.scopeExit [["table", "bytes", "more", "again"]]] [9],
        nd [retStatus 0] []] }],
    facts := [(0, .le 1 3), (0, .leLen 3 (B "bytes")), (0, .ltLen 1 (B "bytes"))] }

#eval expectEq "a key formed anew in each round" (runVerdict looped, findingsOf looped) (([], [], none, some 0), [])
#guard match stepAt looped (0, 8) with
  | some (m, _, _) => [[97, 255], [9, 255]].all fun k =>
      m.store.get? ((Place.binding main "table").below [Layout.slots, Sparse.index k]) == some (.owned some7)
  | none => false

/-! ## An assignment that displaces an owner -/

/-- The second assignment keeps the entry's old box to release it. -/
private def displaced : Lowered :=
  let box := fun n => Src.leaf (lit (someV (boxed (u n))))
  { prog := [{
      locals := [("table", "Map<Box<u64>>", .own), ("bytes", "Array<u8>", .own), ("k", "Range<u8>", .ref)],
      syms := [(5, "k")],
      nodes := [
        nd [.init "table" (.leaf (lit (.emptyMap 0))), .init "bytes" (.leaf (lit source))] [1],
        nd [.formRange "k" (B "bytes") 1 3] [2],
        nd [.assign one (box 1), .scopeExit []] [3],
        nd [.assign one (box 2), .scopeExit []] [4],
        nd [.scopeExit [["table", "bytes", "k"]]] [5],
        nd [retStatus 0] []] }],
    facts := [(0, .le 1 3), (0, .leLen 3 (B "bytes"))] }

#eval expectEq "an entry's owner displaced" (runVerdict displaced, findingsOf displaced) (([], [], none, some 0), [])
#guard OwnTesting.cleanRun displaced

/-! ## A stale key in every event [REF-2] -/

private def endK : List (Ev T) := [.assign (B "bytes") (.leaf (lit source))]
private def endL : List (Ev T) := [.assign (B "other") (.leaf (lit source))]
private def refused : List String := ["REF-2 at node 5"]

#eval expectEq "the first key ended, in events that use it"
  ([[.read one], [.init "x" (.leaf (bare one))], [.test one 1], [.select (bare one) 1 [("b", 0)] []],
      [.formRef "e" one], [.assign two (.leaf (bare one))], [.assign one (.leaf (bare two))], [.swap one two],
      [.swap two one], [.update one 1 [] []], [.update two 1 [.own (bare one)] []],
      [.call 1 [.own (bare one)] [] [] false], [.call 1 [.ref one] [] [] false]].map fun (use : List (Ev T)) =>
    (rejectionsOf (keys use endK), rejectionsOf (keys use)))
  (List.replicate 13 (refused, []))
-- The end of one key's reference says nothing of the other's.
#eval expectEq "the other key ended"
  ([[.read one], [.assign one (.leaf (lit some7))], [.formRef "e" one]].map fun (use : List (Ev T)) =>
    rejectionsOf (keys use endL)) (List.replicate 3 [])

/-- The target is evaluated after the right side [SET-1], which here moves
the window the key's bytes are in, or a window beside it. -/
private def rightSide (moved : String) : Lowered :=
  { prog := [{
      locals := [("table", "Map<u8>", .own), ("w", "Slots<u8>", .own), ("v", "Slots<u8>", .own), ("k", "Range<u8>", .ref)],
      syms := [(5, "k")],
      nodes := [
        nd [.init "table" (.leaf (lit (.emptyMap 0)))] [1],
        nd [.init "w" (.leaf (lit source)), .init "v" (.leaf (lit source))] [2],
        nd [.formRange "k" (B "w") 1 3] [3],
        nd [.assign one (.op "Option<u8>" [mv (B moved)]), .scopeExit []] [4],
        nd [.scopeExit [["table", "w", "v", "k"]]] [5],
        nd [retStatus 0] []] }],
    facts := [(0, .le 1 3), (0, .leLen 3 (B "w"))] }

#eval expectEq "a right side that moves the key's bytes, or others" (["w", "v"].map (rejectionsOf ∘ rightSide))
  [["REF-2 at node 3"], []]

/-! ## The row covers a key's bytes wherever they are read [EFF-1, EFF-2] -/

/-- The callee takes the key `q = &k^[0..1]` of a parameter's bytes. -/
private def resliced (readsKey : Bool) : Lowered :=
  { prog := [{
      locals := [("table", "Map<u8>", .own), ("bytes", "Array<u8>", .own)],
      nodes := [
        nd [.init "table" (.leaf (lit (.emptyMap 0)))] [1],
        nd [.init "bytes" (.leaf (lit source))] [2],
        nd [.call 1 [.ref (B "table"), .ref (at_ "bytes" [.range "Array<u8>" 1 3])] [B "table"] [] false] [3],
        nd [.scopeExit [["table", "bytes"]]] [4],
        nd [retStatus 0] []] },
    { params := [("m", "Map<u8>", .ref), ("k", "Range<u8>", .ref)],
      row := rowWrites "m" :: (if readsKey then [rowReads "k"] else []),
      locals := [("q", "Range<u8>", .ref)],
      syms := [(5, "q")],
      nodes := [
        nd [.formRange "q" (via "k") 0 1] [1],
        nd [.assign (via "m" [.key 5]) (.leaf (lit some7)), .scopeExit [["m", "k", "q"]]] [2],
        nd [retUnit] []] }],
    facts := [(0, .le 1 3), (0, .leLen 3 (B "bytes")), (1, .le 0 1), (1, .leLen 1 ⟨.refParam "k", []⟩)] }

#eval expectEq "a key that is part of a parameter's bytes" (runVerdict (resliced true), findingsOf (resliced true))
  (([], [], none, some 0), [])
#eval expectEq "the same under a row without the read" (rejectionsOf (resliced false), premisesMissed (resliced false))
  ([], ["rowsCover"])

/-- `atomic v = h when v^[k^] ...`, whose object is a map and whose key is a
parameter. A statement's accesses are its guard's too, without the paths that
start at its state [SHARE-2], so the row owes `reads(k)`. -/
private def guardedBy (readsKey : Bool) : Lowered :=
  { prog := [{ nodes := [nd [retStatus 0] []] },
    { params := [("h", "Shared<Map<u8>>", .ref), ("k", "Range<u8>", .ref)],
      row := rowReads "h" :: (if readsKey then [rowReads "k"] else []),
      locals := [("v", "Map<u8>", .ref)],
      syms := [(5, "k")],
      nodes := [
        nd [.atomicBegin "v" (via "h") { guard := [via "v" [.key 5]] }] [1],
        nd [.atomicEnd "v"] [2],
        nd [.scopeExit [["v"]]] [3],
        nd [.scopeExit [["h", "k"]]] [4],
        nd [retUnit] []] }] }

#eval expectEq "a guard's key under a row that reads it" (rejectionsOf (guardedBy true), premisesMissed (guardedBy true))
  ([], [])
#eval expectEq "a guard's key under a row that leaves the read out"
  (rejectionsOf (guardedBy false), premisesMissed (guardedBy false)) ([], ["rowsCover"])

/-- The same guard under a key `q = &k^[0..1]`, a local reference that names
part of the parameter's bytes, which the row owes as `reads(k)` [REF-1]. -/
private def guardedByPart (readsKey : Bool) : Lowered :=
  { prog := [{ nodes := [nd [retStatus 0] []] },
    { params := [("h", "Shared<Map<u8>>", .ref), ("k", "Range<u8>", .ref)],
      row := rowReads "h" :: (if readsKey then [rowReads "k"] else []),
      locals := [("q", "Range<u8>", .ref), ("v", "Map<u8>", .ref)],
      syms := [(5, "q")],
      nodes := [
        nd [.formRange "q" (via "k") 0 1] [1],
        nd [.atomicBegin "v" (via "h") { guard := [via "v" [.key 5]] }] [2],
        nd [.atomicEnd "v"] [3],
        nd [.scopeExit [["v"]]] [4],
        nd [.scopeExit [["h", "k", "q"]]] [5],
        nd [retUnit] []] }],
    facts := [(1, .le 0 1), (1, .leLen 1 ⟨.refParam "k", []⟩)] }

#eval expectEq "a guard's key that is part of a parameter's bytes, and a row that leaves it out"
  ([true, false].map fun reads => (rejectionsOf (guardedByPart reads), premisesMissed (guardedByPart reads)))
  [([], []), ([], ["rowsCover"])]

/-- `atomic v = h when p^ == 0_u64 and v^ == 0_u64`: the guard reads the
target of a parameter, which the row owes, and its object's state, which it
does not [SHARE-2]. -/
private def guardedByNumber (readsTarget : Bool) : Lowered :=
  { prog := [{ nodes := [nd [retStatus 0] []] },
    { params := [("h", "Shared", .ref), ("p", "u64", .ref)],
      row := rowReads "h" :: (if readsTarget then [rowReads "p"] else []),
      locals := [("v", "u64", .ref)],
      nodes := [
        nd [.atomicBegin "v" (via "h") { guard := [via "p", via "v"] }] [1],
        nd [.atomicEnd "v"] [2],
        nd [.scopeExit [["v"]]] [3],
        nd [.scopeExit [["h", "p"]]] [4],
        nd [retUnit] []] }] }

#eval expectEq "a guard's read of a parameter's target, and a row that leaves it out"
  ([true, false].map fun reads => (rejectionsOf (guardedByNumber reads), premisesMissed (guardedByNumber reads)))
  [([], []), ([], ["rowsCover"])]

/-! ## A guard's reads of a key -/

/-- `atomic v = h when v^[k^] is None`, its guard's test written here from
the reference `v` holds, the two bytes and the object's place. -/
private def guardTests (test : Place → Place → (Held → Test) → Test) (entry : List (Fin 256)) : Lowered :=
  { prog := [{
      locals := [("h", "Shared<Map<u8>>", .own), ("bytes", "Array<u8>", .own), ("k", "Range<u8>", .ref),
        ("v", "Map<u8>", .ref)],
      syms := [(5, "k")],
      nodes := [
        nd [.init "bytes" (.leaf (lit source))] [1],
        nd [.formRange "k" (B "bytes") 1 3] [2],
        nd [.share "h" (.leaf (lit (.emptyMap 0))) "Map<u8>"] [3],
        nd [.atomicBegin "v" (B "h") { guard := [via "v" [.key 5]] }] [4],
        nd [.atomicEnd "v"] [5],
        nd [.scopeExit [["v"]]] [6],
        nd [.scopeExit [["h", "bytes", "k"]]] [7],
        nd [retStatus 0] []] }],
    facts := [(0, .le 1 3), (0, .leLen 3 (B "bytes"))],
    patch := [((0, 3), fun _ =>
      .read (Place.binding main "h") fun
        | .owned (.handle o) =>
          .write (Place.binding main "v") (.ref ⟨.state o, []⟩)
            (.finish (.atomicBegin o
              { test := fun _ => .read (Place.binding main "v") fun
                  | .ref q _ => .read (Place.binding main "k") fun
                    | .range _ [a, b] _ => test a b fun _ =>
                        .read (q.below [Layout.slots, Sparse.index entry]) fun v => .result (v == .owned noneV)
                    | _ => .result false
                  | _ => .result false } (0, 4)))
        | _ => .outside "a handle's place that holds no handle")] }

/-- Whether some machine of the run evaluates the guard, and whether every
read it attempts is its statement's (`guardRealizes`), the key's symbol
having the code of `key`. -/
private def guardReadsMatch (L : Lowered) (key : List (Fin 256)) : Bool × Bool :=
  let ms := (List.range 40).filterMap (OwnStuck.after L)
  let results := ms.flatMap fun m => m.strands.filterMap fun st =>
    match st.pending, st.mode, st.frames with
    | [], .atomic o h seen _, f :: _ =>
      (nodeAt? cells L.prog L.pr f.point.1 f.point.2).map fun (c, a, node) =>
        (h.test (seen.map (·.1))).attemptsAll [o]
          (guardRealizes c L.prog { node := some } st.frames (fun s => if s == 5 then Sparse.index key else s.own)
            m.store f.act a node) m.store []
    | _, _, _ => none
  (!results.isEmpty, results.all id)

private def inOrder (a b : Place) (k : Held → Test) : Test := .read a fun _ => .read b k

#eval expectEq "a guard that reads its key in order: rejections, premises, its reads, exit"
  (let L := guardTests inOrder [97, 255]
   (rejectionsOf L, premisesMissed L, guardReadsMatch L [97, 255], (checkRun L).exit))
  ([], [], (true, true), some 0)
#eval expectEq "a guard that swaps the bytes, leaves one out, or reads another entry"
  ([guardReadsMatch (guardTests (fun a b k => .read b fun _ => .read a k) [97, 255]) [97, 255],
    guardReadsMatch (guardTests (fun a _ k => .read a k) [97, 255]) [97, 255],
    guardReadsMatch (guardTests inOrder [97]) [97, 255], guardReadsMatch (guardTests inOrder [97]) [97]])
  (List.replicate 4 (true, false))

end KeyReadsTesting
