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
#eval say "LEN one array, literal" (one "Array<u64, 2>" "2_u64" [] "a[k] <= 3_u64")
#eval say "LEN one array, length" (one "Array<u64, 2>" "a.len" [] "a[k] <= 3_u64")
#eval say "LEN rows, lengths equal" ((byLen "" "" "a[k] == b[k]").replace "contract {" "contract {\n  requires a.len == b.len;")
#eval say "LEN rows, one field, lengths equal" ((byLen "" "" "a[k].g0 == b[k].g0").replace "contract {" "contract {\n  requires a.len == b.len;")

def wideOf (w : Nat) : String := "struct Wide {\n" ++ String.join ((List.range w).map (s!"  g{·}: u64;\n")) ++ "}\n\n"
def ownedRows (w : Nat) (posts body : List String) : String :=
  fnProgram "same(a: Array<Wide, 2>, b: Array<Wide, 2>) -> made: u64 pure"
    (((List.range w).map fun i => s!"requires forall same{i}(k in 0_u64..2_u64): a[k].g{i} == b[k].g{i}") ++ posts) (body ++ ["return 0_u64;"]) (wideOf w)
def besideRows (w : Nat) (_ body : List String) : String :=
  fnProgram "same(a: Array<Wide, 2>, b: Array<Wide, 2>) -> made: u64 pure"
    ["requires forall both(k in 0_u64..2_u64): a[k] == b[k], a[k].g0 <= 3_u64"] (body ++ ["return 0_u64;"]) (wideOf w)

def timed (what : String) (text : Nat → String) : IO Unit := do
  let mut last := 0
  for w in [2, 4, 6, 8, 12, 16, 24] do
    if last < 5000 then
      let t0 ← IO.monoMsNow
      let p := (Judged.problems { what, text := text w }).length
      IO.print s!"WIDTH {what} {w}: {p} "
      let t1 ← IO.monoMsNow
      let u := (unfinished what (text w) (paramsFor [])).length
      IO.print s!"{u} "
      let t2 ← IO.monoMsNow
      IO.println s!"judge {t1 - t0} ms, unfinished {t2 - t1} ms"
      last := t2 - t0
#eval timed "clauses at an exit" (ownedRows · ["ensures forall whole(k in 0_u64..2_u64): a[k] == b[k]"] [])
#eval timed "clauses, no goal" (ownedRows · [] [])
#eval timed "fact beside" (besideRows · [] ["invariant low: a[0_u64].g0 <= 3_u64;"])
#eval timed "fact, no goal" (besideRows · [] [])

end WholeValuesProbe
