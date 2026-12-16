import Fixtures.SourceStates

/-! Source-derived join sites, invariant arrivals and saved arguments. -/

namespace SpawnJoins

open Kernel

def source (body : String) : String :=
  "fn keep(x: u8) -> out: u8 pure waits contract {\n  ensures out == x;\n} {\n  return x;\n}\n\n" ++
  "fn main() -> status: std::process::ExitStatus pure waits {\n  let seed = 7_u8;\n" ++
  body ++ "  return std::process::exit_status(code: seed);\n}\n"

def checkMain (body : String) (test : Fixture.FnInfo → SrcCode Fixture.sourceStateSetting → Bool) : Bool :=
  match judgeRecord .source (bytesOf (source body)) with
  | .derived t _ =>
    let src := readSource t
    let fis := Fixture.fnInfos t src
    (fis.find? (·.fn.name == "main")).any fun fi => test fi (Fixture.srcCode src fis)
  | _ => false

def pair := "  let a = spawn keep(x: seed);\n  let b = spawn keep(x: seed);\n"
def proofs := "  invariant one: a == 7_u8;\n  invariant two: b == 7_u8;\n"
def replaceSeed := "  set seed = 0_u8;\n"
def useBoth := "  let sum = a +wrap b;\n"

-- A proof alone cannot place a join, even for an otherwise legal operand.
#guard checkMain (pair ++ proofs ++ replaceSeed ++ useBoth) fun fi _ =>
  let ss := fi.fn.body
  joinSiteOf ss [] ss 1 "a" == .before 6 &&
    (Fixture.fnRelations fi).any fun w =>
      w.pos == [3] && match w.resolved with
      | some s => (statedFailure Fixture.fragmentSetting w.ctx w.place s).any fun e =>
          e.condition == 1 && e.stage == .semantic
      | none => false

-- Both joins precede the two attached invariants. The first arrival sees
-- neither result, the second sees only a, and phase 6 has both.
#guard checkMain (pair ++ replaceSeed ++ proofs ++ useBoth) fun fi c =>
  let ss := fi.fn.body
  let states := Fixture.srcStates c
  let atPhase := fun (i ph : Nat) => states.get? ({ fn := "main", pos := [i], phase := ph } : SPt)
  let held := fun (st : Fixture.SrcState) (x : String) => (st.names.lookup x).isSome
  followingWith ss [3] == some (([1], 5), []) &&
    joinsAt ss [] ss (some 6) == [1, 2] &&
    joinTarget ss [] ss (some 6) == some (([6], 0), [.invariant [4], .invariant [5]]) &&
    (Fixture.fnRelations fi).all (fun w => w.formation.toOption.isSome) &&
    (atPhase 1 5).any (fun st => !held st "a" && !held st "b") &&
    (atPhase 2 5).any (fun st => held st "a" && !held st "b") &&
    (atPhase 2 6).any fun st => held st "a" && held st "b"

-- The postcondition mentions the value passed at launch. Replacing seed
-- does not make the result equal to its new value.
#guard checkMain (pair ++ replaceSeed ++ proofs ++ useBoth) fun _ c =>
  let states := Fixture.srcStates c
  let state := fun (i ph : Nat) => states.get? ({ fn := "main", pos := [i], phase := ph } : SPt)
  match state 3 0, state 1 5, state 2 6 with
  | some launched, some waiting, some joined =>
    let arg := launched.canon "[1].0 argument x"
    let post := fun (st : Fixture.SrcState) => st.facts.any fun f =>
      f.stated.names.contains arg && f.stated.names.contains "[1].5 result"
    launched.rootVer (binderName "seed" [0]) != joined.rootVer (binderName "seed" [0]) &&
      !post waiting && post joined
  | _, _, _ => false

-- At block end a trailing proof reads the joined binding before it leaves.
#guard checkMain ("  if seed == 7_u8 {\n    let a = spawn keep(x: seed);\n" ++
    "    invariant ready: a == 7_u8;\n  }\n") fun fi c =>
  let b := [1, 0]
  let states := Fixture.srcStates c
  let r := binderName "a" [1, 0, 0]
  (blockAt fi.fn.body b).any (fun ss => joinSiteOf fi.fn.body b ss 0 "a" == .blockEnd &&
    joinTarget fi.fn.body b ss none == some (([2], 0), [.invariant [1, 0, 1]])) &&
    c.table.any (fun (_, i) => match i with
      | .invariant p acts _ _ => (states.get? p).any fun st => ((st.applyAll acts).rootVer r).isSome
      | _ => false) &&
    (states.get? { fn := "main", pos := [2] }).any fun st => (st.rootVer r).isNone

end SpawnJoins
