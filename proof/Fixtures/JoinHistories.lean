import Fixtures.StartedArguments

/-!
# The references a caller has at a join

A started call can end long before its caller joins it [WAIT-3], and the
caller can bind a reference in between. So the arrival after a join has the
history of the machine that made the join's row (`Control.goesOnFrom`), and not
that of the machine in which the call ended, as after a call that ran in the
caller's strand.

In `bound` the context of `a` has ended when `main` binds `p`. The end of the
call counts `p` as invalid, since it is not bound yet. The act that takes the
result keeps the validity of every other root's reference (`declare_keeps`),
and the caller's arrival after the join has to count each as the moment does
(`Reader.validAt`), which counts `p` as valid. The machine that made the join's
row counts every root as the moment does.
-/

namespace JoinHistories

open Kernel Fixture DeclaredPlaces

/-! ## Taking the result keeps what the history says of another reference -/

theorem declare_keeps {σ : StateSetting} {st : State σ} {v : SValuation} {a b : ArrivalAt σ}
    {y root x ver r w : String} {q : Place} {held : Held}
    (taken : ActTaken σ st v a b (.declare y root x ver)) (mem : (r, w) ∈ st.roots) (place : a.place r = some q)
    (other : b.place root ≠ some q) (content : a.store.get? q = some held) (refers : held.targets.isNone = false)
    (ended : σ.refValid a.history q.root = false) : σ.refValid b.history q.root = false := by
  obtain ⟨p, at_, _, _, _, _, _, _, _, after⟩ := taken
  have apart : (q == p) = false := beq_eq_false_iff_ne.2 fun eq => other (eq ▸ at_)
  unfold historyAfter validAfter at after
  have one := List.all_eq_true.mp (Bool.and_eq_true_iff.mp after.1).1 (r, w) mem
  simpa [place, content, refers, ended, apart] using one

/-! ## A reference bound between the end of a call and its join -/

/-- While `main` waits for `b`, the context of `a` runs to its end. -/
def bound : String := StartedArguments.program ["  let seed = 7_u8;", "  let x = 1_u8;",
  "  let a = spawn keep(x: seed);", "  let b = spawn keep(x: seed);", "  let s = b;", "  let p = &x;",
  "  let t = a;", "  let u = p^;"]

/-- The machine after the events of the last row of strand `s`, which returns
(`FrameReturns`). -/
def returnedAt (code : SourceCode) (ms : List (Machine SourcePt)) (s : StrandId) : Option (Machine SourcePt) :=
  ms.findSome? fun n => do
    let g ← (readyOf n).lookup s
    let strand ← n.strand? s
    guard (strand.frames.length == 1)
    match execRow strand.reach (Code.rowAt code g.point g.act) n.store [] with
    | .ok store events (.ret _) => some (n.afterRow s store events)
    | _ => none

/-- What is seen of a root of the caller's state after a join: its name, and
whether the reference it holds counts as valid in the machine in which the
started call ended, in the one that made the join's row, and in the first one
after it at which the caller executes a row, the join's moment. -/
structure Counted where
  root : String
  atEnd : Bool
  atJoin : Bool
  atMoment : Bool
  deriving BEq, Repr

/-- The roots after the join, at point `pos` of `main`, of the call that ran in
strand `s`. -/
def countedAt (text : String) (pos : SPos) (s : StrandId) : Option (List Counted) := do
  let tree ← treeOf text
  let code : SourceCode := { source := readSource tree, params := DeclaredPlaces.params }
  let ms := machines code
  let ended ← returnedAt code ms s
  let here := fun (n : Machine SourcePt) =>
    (StartedArguments.ready n).any fun g => g.point.pos == pos && g.point.phase == 5
  let made ← ms.find? here
  let moment ← ((ms.dropWhile (!here ·)).drop 1).find? fun n => (StartedArguments.ready n).isSome
  let f ← StartedArguments.ready moment
  let st ← stateAt (symOf tree) srcDerives (SPt.of f.point)
  let counts := fun (n : Machine SourcePt) (r : String) => Kernel.refValid n.trace (.binding f.act r)
  return st.roots.map fun (r, _) =>
    { root := r, atEnd := counts ended r, atJoin := counts made r, atMoment := counts moment r }

#eval StartedArguments.expect "the run of `bound`" (problems "bound" bound ++ unfinished "bound" bound) []

-- `p` is the one root the end of the call counts otherwise than the moment.
#eval StartedArguments.expect "the roots counted otherwise at the call's end"
  ((countedAt bound [2] [0]).map (·.filter fun c => c.atEnd != c.atMoment))
  (some [{ root := binderName "p" [5], atEnd := false, atJoin := true, atMoment := true }])

-- The machine that made the join's row counts each as the moment does.
#eval StartedArguments.expect "the roots counted otherwise at the join"
  ((countedAt bound [2] [0]).map (·.filter fun c => c.atJoin != c.atMoment)) (some [])

end JoinHistories
