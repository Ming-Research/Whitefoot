import Fixtures.ChapterSetting
import Fixtures.Concurrency

/-!
# What a call's reference arguments select is typed where the call begins and ends

A caller passes a run of segments, one of them empty, and a ring whose head is
2 of capacity 4, and the callee takes the ring's front element. `typed`, which
a contract reads, holds of both at the call and at the return. It is chapter
7's one judgment, `fitsTy`, so nothing beside it is asked of what a reference
selects.
-/

namespace PassedValues

open Kernel Probe ChapterSettingCases

/-- `typed` is the fit, over the same cells. -/
theorem typed_is_fit (I : ChapterInput) (w : Owned) (t : Ty) : I.typed w (.owned t) = fitsTy I.cells t w := rfl

private def runs (a : ActId) : Place := .binding a "runs"
private def around (a : ActId) : Place := .binding a "ring"
private def word (n : Int) : Held := .owned (.int 64 false n)

/-- The caller binds the two values and passes a reference to each. The callee
takes the element at the ring's head, and writes the head and the length one
after the other. -/
private def passes (segs start : Owned) : Script := ⟨[
  [ fun a => .write (runs a) (.owned segs) (.write (around a) (.owned start) (.finish (.goto (0, 1)))),
    fun a => .finish (.call (1, 0) [("s", .ref (runs a)), ("r", .ref (around a))] [] (0, 2)),
    fun _ => .finish (.ret [(statusOwned 0)]) ],
  [ fun a => .read (.binding a "r") fun r =>
      match r with
      | .ref q _ => .read (q.below [Layout.len]) fun len => .read (q.below [Layout.head]) fun head =>
          match len, head with
          | .owned (.int _ _ n), .owned (.int _ _ h) =>
            .consume (q.below [Layout.slots, h.toNat]) fun _ =>
              .write (q.below [Layout.head]) (word ((h + 1) % 4))
                (.write (q.below [Layout.len]) (word (n - 1)) (.finish (.goto (1, 1))))
          | _, _ => .outside "not a ring"
      | _ => .outside "not a reference",
    fun _ => .finish (.ret []) ]]⟩

private def after (c : Script) (n : Nat) : Option (Machine Pt) :=
  (List.range n).foldl (fun m _ => m.bind fun m => stepBy c {} m []) (some (Machine.start c))

private def depth (m : Machine Pt) : Nat := ((m.strand? []).map (·.frames.length)).getD 0

/-- What the two references select in the machines from the one the call's row
leaves to the one the return's leaves, in order. -/
private def selected (c : Script) : List (Option Owned × Option Owned) :=
  let ms := (List.range 12).filterMap (after c)
  let started := ms.dropWhile fun m => depth m != 2
  let inside := started.takeWhile fun m => depth m == 2
  (inside ++ (started.drop inside.length).take 1).map fun m =>
    (ownedAt m.store (runs ([], 0)), ownedAt m.store (around ([], 0)))

private def bothTyped : Option Owned × Option Owned → Bool
  | (some s, some r) => typed segmentsT s && typed ringT r
  | _ => false

/-- The head and the length of the ring. -/
private def ringWords (x : Option Owned × Option Owned) : Option (Nat × Nat) :=
  x.2.bind fun r => (r.wordAt Layout.head).bind fun h => (r.wordAt Layout.len).map fun n => (h, n)

-- The call, the callee's row and the return each leave both typed, with a head
-- that is not 0.
#guard (selected (passes segments ring)).map ringWords == [some (2, 3), some (3, 2), some (3, 2)]
#guard (selected (passes segments ring)).all bothTyped
#guard (selected (passes hollow ring)).map bothTyped == [true, true, true]
-- A caller that holds boundaries that go back, or a head past the capacity,
-- passes what is no value of the type.
#guard ((selected (passes (run 3 3 0 (full [5, 6, 7]) (words [0, 2, 1, 3])) ring)).head?.map bothTyped) == some false
#guard ((selected (passes segments
  (storage 3 4 6 [some (byte 7), none, some (byte 5), some (byte 6)]))).head?.map bothTyped) == some false

end PassedValues
