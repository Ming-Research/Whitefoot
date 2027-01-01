import Fixtures.WholeValues

namespace WholeValuesProbe

open Kernel Fixture DeclaredPlaces StateJudgmentsProbe WholeValues

def narrow : String := "struct Wide {\n  g0: u64;\n  g1: u64;\n}\n\n"
def rowsOf (decls ref at_ : String) (count : Nat) : String :=
  fnProgram s!"same(a: {ref}Array<Wide, 2>, b: {ref}Array<Wide, 2>) -> made: u64 pure"
    ((List.range count).map (fun i => s!"requires forall same{i}(k in 0_u64..2_u64): a{at_}[k].g{i} == b{at_}[k].g{i}") ++
      [s!"ensures forall whole(k in 0_u64..2_u64): a{at_}[k] == b{at_}[k]"]) ["return 0_u64;"] decls
def refs (pres posts body : List String) : String :=
  fnProgram "same(p: &Marked, r: &Marked) -> made: u64 reads(p), reads(r)" (pres ++ posts) (body ++ ["return 0_u64;"]) single

def say (what text : String) : IO Unit :=
  IO.println s!"PROBE {what}: {Judged.problems { what, text }} {unfinished what text (paramsFor [])}"

def owned (posts body : List String) (top : String := "2_u64") : String :=
  fnProgram "same(a: Array<Wide, 2>, b: Array<Wide, 2>) -> made: u64 pure"
    (((List.range 2).map fun i => s!"requires forall same{i}(k in 0_u64..2_u64): a[k].g{i} == b[k].g{i}") ++ posts)
    (body ++ ["return 0_u64;"]) narrow

def byLen (ref at_ : String) (post : String) : String :=
  fnProgram s!"same(a: {ref}Array<Wide, 2>, b: {ref}Array<Wide, 2>) -> made: u64 pure"
    (((List.range 2).map fun i => s!"requires forall same{i}(k in 0_u64..a{at_}.len): a{at_}[k].g{i} == b{at_}[k].g{i}") ++
      [s!"ensures forall whole(k in 0_u64..a{at_}.len): {post}"]) ["return 0_u64;"] narrow
def one (kind top : String) (more : List String) (goal : String) : String :=
  fnProgram s!"same(a: {kind}, b: {kind}) -> made: u64 pure"
    (more ++ [s!"requires forall low(k in 0_u64..{top}): a[k] <= 3_u64", s!"ensures forall still(k in 0_u64..{top}): {goal}"]) ["return 0_u64;"]
def wideOf (w : Nat) : String := "struct Wide {\n" ++ String.join ((List.range w).map (s!"  g{·}: u64;\n")) ++ "}\n\n"
def ownedRows (w : Nat) (posts body : List String) : String :=
  fnProgram "same(a: Array<Wide, 2>, b: Array<Wide, 2>) -> made: u64 pure"
    (((List.range w).map fun i => s!"requires forall same{i}(k in 0_u64..2_u64): a[k].g{i} == b[k].g{i}") ++ posts) (body ++ ["return 0_u64;"]) (wideOf w)
def besideRows (w : Nat) (_ body : List String) : String :=
  fnProgram "same(a: Array<Wide, 2>, b: Array<Wide, 2>) -> made: u64 pure"
    ["requires forall both(k in 0_u64..2_u64): a[k] == b[k], a[k].g0 <= 3_u64"] (body ++ ["return 0_u64;"]) (wideOf w)

def less (w : Nat) (posts : List String) : String :=
  ((ownedRows w posts []).replace s!"  requires forall same{w - 1}(k in 0_u64..2_u64): a[k].g{w - 1} == b[k].g{w - 1};\n" "")
def equalLengths (t : String) : String := t.replace "contract {" "contract {\n  requires a.len == b.len;"
def post : List String := ["ensures forall whole(k in 0_u64..a.len): a[k] == b[k]"]
def forced (f : Unit → Nat) : IO Nat := do
  let r := f ()
  if r == 12345678 then
    IO.println ""
  return r
/-- A pure value's time, or that it took more than `most` ms. -/
def within (most : Nat) (what : String) (f : Unit → Nat) : IO Bool := do
  let t0 ← IO.monoMsNow
  let t ← IO.asTask (prio := .dedicated) (forced f)
  let mut waited := 0
  while !(← IO.hasFinished t) && waited < most do
    IO.sleep 50
    waited := (← IO.monoMsNow) - t0
  if ← IO.hasFinished t then
    match t.get with
    | .ok r => IO.println s!"WIDTH {what}: {r}, {(← IO.monoMsNow) - t0} ms"
    | .error _ => IO.println s!"WIDTH {what}: failed"
    return true
  else
    IO.println s!"WIDTH {what}: more than {most} ms"
    return false

def problemFor {σ : StateSetting} (st : State σ) (g : Stated) (shown : Bool) : Option Der.Problem :=
  let us := g.readUses
  let (t, m) := st.valuesFor (us.map (·.root)) (ObligationProblem.entryVersion st) (some us)
  (g.checkedValues σ m []).bind fun g' =>
    ObligationProblem.problemOf t (ObligationProblem.mappedTyped st t m us) [] shown g' [] (ObligationProblem.mappedMade m us)

/-- The refusals at the exits where only some of the derivation is made. -/
def atExit (stage : Nat) (text : String) : Nat :=
  match treeOf text with
  | none => 1000
  | some tree =>
    let src := readSource tree
    let d := typeDeclsOf tree
    let prm := paramsFor []
    let sp := sourceParams src (fnInfos tree src d) d
    let c := Kernel.srcCode prm sp src
    let asked := fun (st : State (sourceStateSettingOf d)) (o : Obligation) =>
      match o with
      | .holds _ _ s _ | .routed _ _ s =>
        match stage with
        | 0 => st.WellFormed
        | 1 => (problemFor st s false).isSome
        | 2 => (problemFor st s false).any fun p => decide p.WellFormed
        | 3 => (problemFor st s false).any Der.provedBy
        | 4 => (problemFor st s true).isSome
        | 5 => (problemFor st s true).any Der.provedBy
        | _ => srcDerives st o
      | _ => srcDerives st o
    (exitRejections sp src c asked).length

def stages (what : String) (text : Nat → String) : IO Unit := do
  for w in [24, 28, 32, 33, 36, 40] do
    for stage in [0, 1, 2, 3, 4, 5, 6] do
      unless ← within 15000 s!"{what} {w} stage {stage}" (fun _ => atExit stage (text w)) do return

#eval stages "lengths" (fun w => equalLengths (ownedRows w post []))
#eval stages "literal" (ownedRows · ["ensures forall whole(k in 0_u64..2_u64): a[k] == b[k]"] [])
def invariantAt (text : String) : Nat := (Judged.problems { what := "", text }).length
#eval show IO Unit from do
  for w in [24, 32, 33, 40] do
    unless ← within 15000 s!"beside {w}" (fun _ => invariantAt (besideRows w [] ["invariant low: a[0_u64].g0 <= 3_u64;"])) do return

end WholeValuesProbe
