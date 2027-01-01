import Fixtures.OwnershipStopsTesting

/-!
# When a reference may be prepared, against the paths of a body (#2408)

A copy of a reference variable before a launch takes the value the variable
holds [PAR-1], so it needs one on every way there, whether or not the reference
is still valid [REF-1, REF-2]. The reference here is that sentence itself: a
search of the ways through a body, which knows only at which nodes the variable
is bound or leaves scope and nothing of the analysis. Every body of a few forms
is judged both ways, so a refusal with no such way and an acceptance with one
both show.
-/

namespace BoundPathsTesting

open Kernel OwnFixture

/-- What a node does to `r`. -/
inductive Act where
  | keep
  /-- Binds `r` to `x`, which lives as long as the body does. -/
  | bind
  /-- Binds `r` to a local of the node, so that `r` ends and holds its value. -/
  | bindEnded
  /-- Ends the scope of `r`. -/
  | leave
  deriving DecidableEq, Repr

def acts : List Act := [.keep, .bind, .bindEnded, .leave]

def Act.evs : Act → List (Ev T)
  | .keep => []
  | .bind => [.formRef "r" (B "x")]
  | .bindEnded => [.init "y" (.leaf (lit (u 1))), .formRef "r" (B "y"), .scopeExit [["y"]]]
  | .leave => [.scopeExit [["r"]]]

/-- A node of a form: a preparation of `r`, or a node that does one of the acts. -/
inductive Slot where
  | prepare
  | act (a : Act)

/-- Whether `r` is bound after a node, given whether it was before. -/
def Slot.after (before : Bool) : Slot → Bool
  | .act .bind | .act .bindEnded => true
  | .act .leave => false
  | .prepare | .act .keep => before

structure Form where
  /-- `r` is a parameter, bound on entry. -/
  param : Bool := false
  nodes : List (Slot × List Nat × Option Nat)

def Form.prepares (f : Form) : List Nat :=
  (f.nodes.zipIdx.filter fun ((s, _), _) => s matches .prepare).map (·.2)

def Form.body (f : Form) : Body T :=
  { params := [("x", "u64", .own)] ++ if f.param then [("r", "u64", .ref)] else []
    results := ["Status"]
    locals := [("y", "u64", .own)] ++ if f.param then [] else [("r", "u64", .ref)]
    nodes := f.nodes.map fun (s, succ, back) =>
      nd (match s with | .prepare => [.prepareRef "r"] | .act a => a.evs) succ back }

/-- The nodes some way reaches, each with whether that way leaves `r` bound. -/
def Form.ways (f : Form) : List (Nat × Bool) :=
  let step := fun (seen : List (Nat × Bool)) =>
    (seen ++ seen.flatMap fun (j, bound) =>
      match f.nodes[j]? with
      | none => []
      | some (s, succ, back) => (succ ++ back.toList).map (·, s.after bound)).eraseDups
  (List.range (2 * f.nodes.length)).foldl (fun seen _ => step seen) [(0, f.param)]

/-- The preparations a way reaches with `r` not bound. -/
def Form.unbound (f : Form) : List Nat := f.prepares.filter fun j => f.ways.contains (j, false)

/-- The preparations the analysis refuses, and whether its summaries settled. -/
def Form.refused (f : Form) : List Nat × Bool :=
  let an := analyzeBody cells (fun _ _ => true) f.body
  (f.prepares.filter fun j => an.rejections.any fun r => r.rule == "REF-1" && r.node == j, an.converged)

/-- Three ways that join, before a preparation. -/
def joined : List Form := acts.flatMap fun a => acts.flatMap fun b => acts.flatMap fun c => acts.map fun d =>
  { nodes := [(.act a, [1, 2, 3], none), (.act b, [4], none), (.act c, [4], none), (.act d, [4], none),
      (.prepare, [5], none), (.act .keep, [], none)] }

/-- A loop in a loop, with a preparation at each head and one after both. -/
def nested : List Form :=
  acts.flatMap fun a => acts.flatMap fun b => acts.flatMap fun c => acts.flatMap fun d => acts.map fun e =>
    { nodes := [(.act a, [1], none), (.prepare, [2], none), (.act b, [3], none), (.prepare, [4], none),
        (.act .keep, [5, 6], none), (.act c, [], some 3), (.act d, [7, 8], none), (.act e, [], some 1),
        (.prepare, [9], none), (.act .keep, [], none)] }

/-- A loop entered from two ways and repeated from two. -/
def repeated : List Form :=
  acts.flatMap fun a => acts.flatMap fun b => acts.flatMap fun c => acts.map fun d =>
    { nodes := [(.act .keep, [1, 2], none), (.act a, [3], none), (.act b, [3], none), (.prepare, [4], none),
        (.act .keep, [5, 6], none), (.act c, [], some 3), (.act d, [7, 8], none), (.act .keep, [], some 3),
        (.prepare, [9], none), (.act .keep, [], none)] }

/-- A reference parameter prepared at the entry, which is a loop's head. -/
def entry : List Form := acts.flatMap fun a => acts.map fun b =>
  { param := true
    nodes := [(.prepare, [1], none), (.act a, [2, 3], none), (.act b, [], some 0), (.prepare, [4], none),
      (.act .keep, [], none)] }

def forms : List Form := joined ++ nested ++ repeated ++ entry

def describe (f : Form) : String :=
  toString (f.nodes.map fun (s, _) => match s with | .prepare => "prepare" | .act a => reprStr a)

#eval expectEq "bodies whose preparations the analysis judges otherwise than their paths do"
  (((forms.filter fun f => f.refused != (f.unbound, true)).take 5).map fun f =>
    (describe f, f.refused, f.unbound)) []

-- Each group has preparations of both kinds, so neither answer passes for all.
#guard [joined, nested, repeated, entry].all fun fs =>
  fs.any (fun f => f.unbound.isEmpty) && fs.any fun f => !f.unbound.isEmpty

end BoundPathsTesting
