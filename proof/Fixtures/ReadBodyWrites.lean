import Fixtures.ReadBodies
import Whitefoot.ReadBodies.Releases

/-!
# Writes over dead places, and liveness without the derivation (SET-1, OWN-17)

A write to a place of a dead binding is refused unless it is the whole
binding, whose value it gives back. A record gives every assignment a live
target, since liveness is chapter 7's to judge, so these programs show that
the bodies read from a source have each refusal.
-/

namespace Kernel.ReadBodies.Fixtures

open Kernel
open OwnFixture (expectEq expectNone)

local instance writeTyDecEq : DecidableEq Ty := Ty.decEq

/-- Two owners in a struct, one in an enum, and a function that takes each. -/
def owners : String :=
  "struct Two { left: Box<u64>; right: Box<u64>; } enum Held { None(); One(v: Box<u64>); } " ++
  "fn drop_two(p: Two) -> result: unit pure { return unit; } " ++
  "fn drop_held(p: Held) -> result: unit pure { return unit; } " ++
  "fn drop_run(p: Slots<u64, 4>) -> result: unit pure { return unit; } "

/-- Programs by what they show, their text and the rule of the first
rejection, if there is one. -/
def writes : List (String × String × List String) := [
  ("a field of a moved binding", owners ++
    "fn f(p: Two, q: Box<u64>) -> result: unit pure { drop_two(p: move p); set p.left = move q; return unit; }", ["OWN-17"]),
  ("a payload field of a moved binding", owners ++
    "fn f(p: Held, q: Box<u64>) -> result: unit pure { drop_held(p: move p); set p.One.v = move q; return unit; }", ["OWN-17"]),
  ("an element of a moved binding", owners ++
    "fn f(p: Slots<u64, 4>) -> result: unit pure { drop_run(p: move p); set p[0_u64] = 1_u64; return unit; }", ["OWN-17"]),
  ("a field of a binding a part was moved out of", owners ++
    "fn f(p: Two, q: Box<u64>) -> result: Box<u64> pure { let l = move p.left; set p.right = move q; return move l; }", ["OWN-17"]),
  ("a field of a binding moved on one branch", owners ++
    "fn f(p: Two, q: Box<u64>, a: u64) -> result: unit pure { if a < 1_u64 { drop_two(p: move p); } set p.left = move q; return unit; }",
    ["LIV-1"]),
  ("a whole moved binding", owners ++
    "fn f(p: Two, q: Two) -> result: unit pure { drop_two(p: move p); set p = move q; return unit; }", []),
  ("a whole binding a part was moved out of", owners ++
    "fn f(p: Two, q: Two) -> result: Box<u64> pure { let l = move p.left; set p = move q; return move l; }", [])]

#eval expectNone "writes whose verdict is not the specification's" <| writes.filterMap fun (what, text, rules) =>
  let v := (verdictOf text).take 1
  if v == rules then none else some s!"{what}: {v}\n"

/-! ## Liveness takes no answer of the derivation

`r` stays valid across the write of another element only by the answer that
the two offsets differ. An analysis without that answer refuses the use of `r`
and stops at it, before the update consumes `s`. The rows' releases are asked
of the pass that has no answers (`lifeOf`), which knows `s` is gone. -/

def apartElements : String :=
  "struct Item { body: Box<u64>; } " ++
  "fn join(old: Box<u64>, extra: Box<u64>) -> result: Box<u64> pure { return move old; } " ++
  "fn f(xs: &Slots<Item, 4>, i: u64, j: u64, s: Box<u64>, t: Item) -> result: unit reads(xs), writes(xs) { " ++
  "let r = &xs^[i].body; set xs^[j] = move t; set r^ = join(old: move r^, extra: move s); return unit; }"

/-- The verdict under an answer to every question, and whether `s` is live at
the return for the analysis and for the pass without answers. -/
def liveAtReturn (answer : Bool) : List String × Option Bool × Option Bool :=
  match inputsOf apartElements with
  | none => (["no program"], none, none)
  | some inp =>
    match readBodies inp with
    | .error us => ([showUnread us], none, none)
    | .ok r =>
      let at_ := do
        let (fn, j) ← r.nodeAt "f" ([3], 0)
        let b ← r.prog[fn]?
        return (b, j)
      ((checkOwnership inp.tc (fun _ _ _ => answer) r.prog).map (·.rule) ++
        (if !answer || programFormed inp.tc (fun _ _ _ => answer) r.prog then [] else ["unformed"]),
        at_.bind fun (b, j) => (((analyzeBody inp.tc (fun _ _ => answer) b).pass.ins[j]?).bind id).map (·.live.contains "s"),
        at_.bind fun (b, j) => (((lifeOf b).ins[j]?).bind id).map (·.live.contains "s"))

#eval expectEq "liveness with the answer that the elements are apart" (liveAtReturn true) ([], some false, some false)
#eval expectEq "liveness without it" ((liveAtReturn false).2) (some true, some false)

/-- The actual release parameter on every scope exit of f. The owned
arguments s and t have been consumed. Only j and i remain at return. -/
def releaseEdges : Option (List (SPos × Nat × List String)) := do
  let inp ← inputsOf apartElements
  let r ← (readBodies inp).toOption
  let b ← (r.parts.lookup "f").bind id
  let prm := r.params inp.tc inp.prm
  let act : ActId := ([], 0)
  return b.points.flatMap fun ((pos, phase), j) =>
    ((b.body.nodes[j]?).elim [] (·.evs)).filterMap fun
      | .scopeExit scopes =>
        let rs := prm.release { fn := "f", pos, phase } act scopes.flatten
        some (pos, phase, rs.map fun (p, _) => match p.root with
          | .binding _ x => x
          | _ => "not a binding")
      | _ => none

#eval expectEq "releases after the update" releaseEdges (some [([1], 0, []), ([3], 0, ["j", "i"])])

end Kernel.ReadBodies.Fixtures
