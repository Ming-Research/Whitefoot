import Lean
import Whitefoot

/-!
`lake exe theorems`, run from this directory, checks the theorem table of
the model of `spec/next/`, `Whitefoot/theorems.txt`, against the built
library `Whitefoot`. Each line is `STATEMENT PART proved THEOREM` or
`STATEMENT PART open`. The check fails when a line has another form or a part
outside L1 to L14; when a listed statement is not a definition of namespace
`Kernel` whose type is `Prop`; when a closed `Prop` definition of the library
is not listed; when a `proved` line's theorem is missing or its type is not
exactly its statement; and when a statement is listed twice. It reports every
problem it finds.
-/

open Lean

def words (line : String) : List String :=
  (line.splitOn " ").filter (· != "")

def validPart (part : String) : Bool :=
  (List.range 14).any fun k => part == s!"L{k + 1}"

/-- The name of a declaration of namespace `Kernel`. -/
def kernelName (s : String) : Name := (`Kernel).append s.toName

def main : IO UInt32 := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `Whitefoot }] {}
  let mut problems : Array String := #[]
  -- Every closed `Prop` definition of the library: a statement.
  let mut statements : Array Name := #[]
  for i in [0:env.header.moduleNames.size] do
    if (`Whitefoot).isPrefixOf env.header.moduleNames[i]! then
      for n in env.header.moduleData[i]!.constNames do
        if let some (.defnInfo d) := env.find? n then
          if d.type.isProp && !n.isInternal then
            statements := statements.push n
  let mut listed : Array Name := #[]
  let mut number := 0
  let mut proved := 0
  for line in (← IO.FS.readFile "Whitefoot/theorems.txt").splitOn "\n" do
    number := number + 1
    let place := s!"Whitefoot/theorems.txt:{number}"
    let ws := words line
    if ws.isEmpty || (ws.head?.getD "").startsWith "#" then continue
    let parsed : Option (String × String × Option String) :=
      match ws with
      | [s, p, "proved", t] => some (s, p, some t)
      | [s, p, "open"] => some (s, p, none)
      | _ => none
    match parsed with
    | none =>
      problems := problems.push
        s!"{place}: not `STATEMENT PART proved THEOREM` or `STATEMENT PART open`: {line}"
    | some (stmt, part, proof?) =>
      if !validPart part then
        problems := problems.push s!"{place}: {part} is not a part of the model, L1 to L14"
      let name := kernelName stmt
      if listed.contains name then
        problems := problems.push s!"{place}: {stmt} is listed twice"
      listed := listed.push name
      match env.find? name with
      | some (.defnInfo d) =>
        if !d.type.isProp then
          problems := problems.push s!"{place}: {name} is a definition whose type is not Prop"
        else if !statements.contains name then
          problems := problems.push s!"{place}: {name} is not a definition of the library Whitefoot"
      | some _ => problems := problems.push s!"{place}: {name} is not a definition"
      | none => problems := problems.push s!"{place}: the library has no statement {name}"
      if let some t := proof? then
        let tname := kernelName t
        match env.find? tname with
        | some (.thmInfo th) =>
          if th.type == mkConst name then
            proved := proved + 1
          else
            problems := problems.push
              s!"{place}: the theorem {tname} does not have exactly the type {name}"
        | some _ => problems := problems.push s!"{place}: {tname} is not a theorem"
        | none => problems := problems.push s!"{place}: the library has no theorem {tname}"
  for n in statements do
    if !listed.contains n then
      problems := problems.push s!"{n} is a closed Prop definition of the library that Whitefoot/theorems.txt does not list"
  if problems.isEmpty then
    IO.println s!"theorems: {listed.size} statements listed, {proved} proved, {listed.size - proved} open"
    return 0
  for p in problems do
    IO.eprintln p
  IO.eprintln s!"theorems: {problems.size} problems"
  return 1
