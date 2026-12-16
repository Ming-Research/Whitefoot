import Whitefoot.Execution
import Whitefoot.TypeCells
import Whitefoot.Prelude.MapRows

/-! # PRE-1 scans over the machine's actual map entries -/

namespace MapScans
open Kernel Kernel.Prelude

-- The six keys of share-pos-map-scan-short-and-prefix-keys-one-object.
private def short : List MapKey := [[], [97], [97,98], [0], [0,255], [255]]
private def sorted : List MapKey := [[], [0], [0,255], [97], [97,98], [255]]

private def filled (keys : List MapKey) : Option Owned :=
  keys.foldlM (fun v key =>
    v.setAt [Layout.slots, Sparse.index key] (some (.agg false 1 (.full (.int 8 false 42) .nil))))
    (Owned.emptyMap 1)

-- A possible allocation history, with temporary storage live across the
-- allocation retained by the set. The model must not prescribe these sizes.
private def trial : Inputs :=
  { maps := { position := fun k => if k == [255] then 8 else 3
              cost := fun _ keys =>
                let n := keys.length * 5
                if keys.isEmpty then {} else
                  { required := [7, n], moves := [.acquire 7, .acquire n, .free 7] } } }

private def scan (cursor extent : Nat) (limit : Option Nat) (ks : KeySet := {})
    (input : Inputs := trial) : Option (KeySet × ScanStep) := do
  let m ← filled short
  input.maps.scan m cursor extent limit ks

private def firstGroup : KeySet := { keys := sorted.take 5, bytes := 25 }
private def entire : KeySet := { keys := sorted, bytes := 30 }

#guard (filled short).bind mapCount == some 6
#guard (filled []).bind mapCount == some 0
#guard scan 0 3 none == some ({}, .next 3)
#guard scan 0 4 none == some (firstGroup, .next 4)
#guard scan 4 (2^64) none firstGroup == some (entire, .next 0)
#guard scan 0 (2^64) none == some (entire, .next 0)
#guard (scan 0 0 none).isNone
#guard (scan 4 3 none).isNone
#guard (scan 0 (2^64 + 1) none).isNone
#guard scan (2^64 - 1) (2^64) none == some ({}, .next 0)
#guard scan 9 (2^64) (some 0) firstGroup == some (firstGroup, .next 0)

-- A bounded scan must include the first position in full, even on retry.
-- The peak of the first group is 32, the retained bytes are only 25.
#guard scan 0 4 (some 31) == some ({}, .needs 32)
#guard scan 0 4 (some 32) == some (firstGroup, .next 4)
#guard (scan 0 3 (some 32)).isNone
#guard (scan 0 9 (some 36)).isNone
#guard scan 0 9 (some 37) == some (entire, .next 9)
#guard scan 0 4 (some 0) firstGroup == some (firstGroup, .next 4)
#guard scan 0 9 (some 12) firstGroup == some (entire, .next 9)
#guard trial.maps.insert firstGroup [97] == some (firstGroup, 3)
#guard trial.maps.insert firstGroup [255] == some (entire, 5)
#guard (scan 0 4 none { keys := [[97],[97]] }).isNone

-- A change of the execution's position input, independent of the map's
-- layout. Both maps put the singleton [255] before the remaining keys.
private def reordered : Inputs :=
  { trial with maps := { trial.maps with position := fun k => if k == [255] then 0 else 3 } }
private def reverseScan : Option (KeySet × ScanStep) := do
  let m ← filled short.reverse
  reordered.maps.scan m 0 1 none {}
#guard reverseScan == some ({ keys := [[255]], bytes := 5 }, .next 1)
#guard scan 0 1 none {} reordered == reverseScan

-- The allocation account is an execution input. An inconsistent witness
-- is inadmissible even if the final number of bytes would fit.
private def witness (c : StorageCost) : Inputs :=
  { trial with maps := { trial.maps with cost := fun _ _ => c } }
#guard (scan 0 4 (some 100) {} (witness { required := [5] })).isNone
#guard (scan 0 4 (some 100) {} (witness { moves := [.free 1] })).isNone
#guard (scan 0 4 (some 100) { bytes := 1 } (witness { moves := [.free 1] })).isNone
#guard (scan 0 4 (some 100) {} (witness { required := [5], moves := [.acquire 3] })).isNone

private def copies : Bool := Id.run do
  let some (ks, .next 0) := scan 0 (2^64) none | return false
  let some (n, bs) := ks.readKey 4 1 | return false
  let some (m, cs) := ks.readKey 2 4 | return false
  return n == 2 && bs == [97] && m == 2 && cs ++ [7,7] == [0,255,7,7] &&
    (ks.readKey 6 1).isNone && (ks.keys.map List.length).sum == 7 &&
    (short.all fun k => ks.keys[(ks.keys.idxOf k)]? == some k)
#guard copies

-- share-pos-map-scan-within-byte-account-one-object subtracts the actual
-- retained increase from 4096 after inserting the one key [97].
private def account : Option (Nat × ScanStep) := do
  let m ← filled [[97]]
  let (after, step) ← trial.maps.scan m 0 (2^64) (some 4096) {}
  pure (after.bytes, step)
#guard account == some (5, .next 0)

-- The same bounded operation through actual references. A short budget
-- leaves the store alone. Retry with the exact peak and read one key into
-- a caller's range, including the case where a byte must stay untouched.
private def retryAndCopy (size : Nat) : Bool := Id.run do
  let a : ActId := ([], 0)
  let p := Place.binding a "map"
  let q := Place.binding a "keys"
  let dst := Place.binding a "out"
  let bytes := [0, 1, 2].map fun i => dst.below [Layout.slots, i]
  let data := Owned.agg false 0 (Parts.ofList (List.replicate 3 (some (.int 8 false 7))))
  let out := Owned.agg false 0 (Parts.ofList
    [some (.int 64 false 3), some (.int 64 false 3), some (.int 64 false 0), some data])
  let some m := filled short | return false
  let empty : KeySet := {}
  let st : Store := { acts := [a], roots := [(p.root, .owned m), (q.root, .owned empty.owned),
                                             (dst.root, .owned out)] }
  let run (n : Nat) : Row Unit := .mapScan trial.maps (.ref p) (.ref q) 0 4 (some n) fun answer =>
    match answer with
    | .needs 32 => .finish (.goto ())
    | .next 4 => .keySetReadKey (.ref q) 4 (.range dst (bytes.take size)) fun len =>
        .finish (.ret [.int 64 false (Int.ofNat len)])
    | _ => .outside "unexpected scan step"
  let .ok before failed (.goto ()) := execRow {} (run 31) st [] | return false
  let .ok after passed (.ret [.int 64 false 2]) := execRow {} (run 32) before [] | return false
  let written := ((RowEvent.accesses passed).filter (·.writes)).map (·.place)
  let want : List Int := ([97, 98].take size) ++ List.replicate (3 - min size 2) 7
  return before.roots == st.roots && !(RowEvent.accesses failed).any (·.writes) &&
    after.get? q == some (.owned firstGroup.owned) && written == q :: bytes.take (min size 2) &&
    bytes.map after.get? == want.map (fun n => some (.owned (.int 8 false n)))

#guard retryAndCopy 0
#guard retryAndCopy 1
#guard retryAndCopy 3

end MapScans
