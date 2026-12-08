import Fixtures.L2Ms
import Whitefoot

/-!
# Checks of part L2's statements before their proofs, second round

Research probes of item 504. Each `#eval` fails with the values it computed,
so that the summary of the failed build shows them.
-/

namespace L2Check2

open Kernel

def report (s : String) : IO Unit := throw (IO.userError s)

def flag (b : Bool) : String := if b then "1" else "0"

def cut (n : Nat) (s : String) : String := charsText (s.toList.take n)

/-! ## The literal elaborator -/

def smallLit : List Nat := nats% ([1, 2, 3].map (· + nLa))

#eval report ("N1 " ++ toString smallLit)

/-! ## Recognition from a decision's name -/

def toksOf (s : String) : List Tok :=
  match formSegment 0 (bytesOf s) with
  | .ok ts => ts
  | .error _ => []

#eval report ("R2 derive program# " ++
  (match derive "program#" (toksOf "program no_heap;") with
   | .ok n => "ok:" ++ n.prod
   | .error e => "err:" ++ cut 30 e.what) ++
  " production " ++ flag (production? "program#").isSome ++
  " derive program " ++
  (match derive "program" (toksOf "program no_heap;") with
   | .ok n => "ok:" ++ n.prod
   | .error e => "err:" ++ cut 30 e.what))

/-! ## A token whose shape is not the raw shape of its bytes -/

def copyTok : Tok := { shape := .upper, text := "copy", start := 0, stop := 0 }
def entryTok : Tok := { shape := .opname, text := "entry", start := 0, stop := 0 }

#eval report ("O1 copy: fixed " ++ flag (satisfies copyTok (.fixed "copy")) ++ " typeid " ++
  flag (satisfies copyTok .typeid) ++ " overlap " ++
  flag (laOverlap (termIndex (.fixed "copy")) (termIndex .typeid)) ++ " sats " ++
  toString (tokSats copyTok).length ++ "; entry: fixed " ++ flag (satisfies entryTok (.fixed "entry")) ++
  " opname " ++ flag (satisfies entryTok .opname) ++ " overlap " ++
  flag (laOverlap (termIndex (.fixed "entry")) (termIndex .opname)))

/-! ## A decimal that rounds to zero -/

def denotes (s : String) : Option (String × Bool × Option FloatBits) :=
  (numericShape s).bind floatDenotes

def legalNum (s : String) : Bool :=
  match numericShape s with
  | some sh => sh.legal
  | none => false

#eval report ("Z1 1.0e-400 denotes " ++ toString (repr (denotes "1.0e-400_f64")) ++ " legal " ++
  flag (legalNum "1.0e-400_f64") ++ " canonical of it " ++
  charsText (canonicalFloat ⟨53, -1022, 1023⟩ ⟨false, 0, 0⟩) ++ " denotes of 0.0 " ++
  toString (repr (denotes "0.0_f64")))

/-! ## The delivery statement with a chain read as one initializer -/

mutual
/-- `stmtPaths` with the branches of a binding's value initializer taken over
its whole chain. -/
def stmtPathsC : Nat → List (Option String) → Tree → List (Nat × PathEnd)
  | 0, _, _ => []
  | fuel + 1, loops, n =>
    let s := n.stmt
    match s.prod with
    | "give_stmt" => [(1, .delivers)]
    | "return_stmt" => [(0, .leaves)]
    | "break_stmt" =>
      match loopDepth (labelOf s.kids) loops with
      | some d => [(0, .breakTo d)]
      | none => [(0, .leaves)]
    | "continue_stmt" =>
      match loopDepth (labelOf s.kids) loops with
      | some d => [(0, .continueTo d)]
      | none => [(0, .leaves)]
    | "if_stmt" =>
      let bs := formBlocks s
      let elsePaths := if bs.length ≥ 2 then [] else [(0, PathEnd.through)]
      bs.flatMap (blockPathsC fuel loops) ++ elsePaths
    | "match_stmt" | "atomic_stmt" => (formBlocks s).flatMap (blockPathsC fuel loops)
    | "loop_stmt" | "for_stmt" =>
      let body := (formBlocks s).flatMap (blockPathsC fuel (labelOf s.kids :: loops))
      let out := body.filterMap fun (k, e) =>
        match e with
        | .delivers => some (k, PathEnd.delivers)
        | .leaves => some (k, .leaves)
        | .breakTo 0 => some (k, .through)
        | .breakTo (d + 1) => some (k, .breakTo d)
        | .continueTo 0 => none
        | .continueTo (d + 1) => some (k, .continueTo d)
        | .through => none
      if s.prod == "for_stmt" then (0, .through) :: out else out
    | "let_stmt" =>
      match valueForm? s with
      | some v =>
        (initBranches fuel v).flatMap (blockPathsC fuel loops) |>.filterMap fun (_, e) =>
          match e with
          | .delivers => some (0, PathEnd.through)
          | .through => none
          | e => some (0, e)
      | none => [(0, .through)]
    | _ => [(0, .through)]

def blockPathsC : Nat → List (Option String) → List Tree → List (Nat × PathEnd)
  | 0, _, _ => []
  | _ + 1, _, [] => [(0, .through)]
  | fuel + 1, loops, s :: rest =>
    (stmtPathsC fuel loops s).flatMap fun (k, e) =>
      if e == .through then (blockPathsC fuel loops rest).map fun (j, e') => (k + j, e') else [(k, e)]
end

def pathsDeliverC (fuel : Nat) (v : Tree) : Bool :=
  let ps := (initBranches fuel v).flatMap (blockPathsC fuel [])
  ps.all (fun (k, e) => (e == .delivers && k == 1) || e == .leaves) && ps.any (fun (_, e) => e == .delivers)

/-- The value initializers bindings hold: a chain's else-position conditional
is no initializer of its own. -/
def initializersC (t : Tree) : List Tree := t.subtrees.filterMap valueForm?

def reachableC (t : Tree) : Bool :=
  let fuel := (t.tokens.length + 1) * 128
  t.subtrees.all fun n =>
    (bracedBlocks n.kids).all fun b =>
      b.dropLast.all fun s =>
        s.stmt.prod == "give_stmt" || (stmtPathsC fuel [] s).any (·.2 == .through)

def simple : List String :=
  ["give 1_u8;", "return 1_u8;", "break;", "break @a;", "continue;", "let z = 1_u8;"]

def blk (ss : List String) : String := "{\n" ++ String.join (ss.map (· ++ "\n")) ++ "}"

def upToOne : List (List String) := [[]] ++ simple.map ([·])

def upToTwo : List (List String) := upToOne ++ simple.flatMap fun a => simple.map fun b => [a, b]

def compound : List String :=
  (upToTwo.map fun b => "if c " ++ blk b) ++
  (upToOne.flatMap fun a => upToOne.map fun b => "if c " ++ blk a ++ " else " ++ blk b) ++
  (upToTwo.map fun b => "loop " ++ blk b) ++
  (upToTwo.map fun b => "loop @a " ++ blk b) ++
  (upToTwo.map fun b => "for (i in 0_u64..n) " ++ blk b) ++
  (upToOne.flatMap fun a => upToOne.map fun b => "let y = if c " ++ blk a ++ " else " ++ blk b) ++
  (upToOne.flatMap fun a => upToOne.flatMap fun b => upToOne.map fun k =>
    "let y = if c " ++ blk a ++ " else if d " ++ blk b ++ " else " ++ blk k) ++
  (upToOne.flatMap fun a => upToOne.map fun b =>
    "match e {\nA() => " ++ blk a ++ "\nB() => " ++ blk b ++ "\n}")

def depthOne : List String := simple ++ compound

def nested : List String :=
  depthOne.flatMap fun s =>
    ["loop " ++ blk [s], "loop @a " ++ blk [s], "for (i in 0_u64..n) " ++ blk [s],
     "if c " ++ blk [s] ++ " else " ++ blk ["give 2_u8;"]]

def tails : List String := ["give 3_u8;", "return 3_u8;", "break;", "let w = 2_u8;"]

def branches : List (List String) :=
  (depthOne ++ nested).map ([·]) ++ depthOne.flatMap fun s => tails.map fun t => [s, t]

def program (inLoop : Bool) (b : List String) : String :=
  "fn f(c: Bool, d: Bool, n: u64, e: E) -> r: u8 pure {\n" ++ (if inLoop then "loop @a {\n" else "") ++
  "let x = if c " ++ blk b ++ " else " ++ blk ["give 9_u8;"] ++ "\n" ++ (if inLoop then "}\n" else "") ++
  "return 1_u8;\n}\n"

structure Tally where
  programs : Nat := 0
  derived : Nat := 0
  reachable : Nat := 0
  accepted : Nat := 0
  differ : Nat := 0
  first : String := "-"
  written : Nat := 0

def flat (s : String) : String := charsText (s.toList.map fun ch => if ch == '\n' then ' ' else ch)

def tally (inLoop : Bool) (bs : List (List String)) : Tally :=
  bs.foldl (fun acc b =>
    let acc := { acc with programs := acc.programs + 1 }
    match judgeRecord .source (bytesOf (program inLoop b)) with
    | .derived t _ =>
      let fuel := (t.tokens.length + 1) * 128
      let lhs := (giveFailures t).isEmpty
      let acc := { acc with derived := acc.derived + 1 }
      let asWritten := reachableAfterLeaving t &&
        (lhs != ((initializers t).all (pathsDeliver fuel) && deliveriesPlaced fuel false t))
      let acc := if asWritten then { acc with written := acc.written + 1 } else acc
      if reachableC t then
        let rhs := (initializersC t).all (pathsDeliverC fuel) && deliveriesPlaced fuel false t
        let acc := { acc with reachable := acc.reachable + 1, accepted := acc.accepted + (if lhs then 1 else 0) }
        if lhs != rhs then
          { acc with differ := acc.differ + 1,
                     first := if acc.differ == 0 then flag lhs ++ flag rhs ++ " " ++ flat (String.join b) else acc.first }
        else acc
      else acc
    | _ => acc) {}

def showTally (name : String) (t : Tally) : String :=
  name ++ " programs " ++ toString t.programs ++ " derived " ++ toString t.derived ++ " reachable " ++
    toString t.reachable ++ " accepted " ++ toString t.accepted ++ " asWrittenDiffer " ++ toString t.written ++
    " differ " ++ toString t.differ ++ "\n" ++ cut 190 t.first

#eval report (showTally "D2 plain" (tally false branches))

#eval report (showTally "D3 inLoop" (tally true ((depthOne ++ nested).map ([·]))))

end L2Check2
