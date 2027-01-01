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

#eval say "owned 2" (owned ["ensures forall whole(k in 0_u64..2_u64): a[k] == b[k]"] [])
#eval say "owned 2, one field" (owned ["ensures forall whole(k in 0_u64..2_u64): a[k].g0 == b[k].g0"] [])
#eval say "owned 2, one field, one element" (owned ["ensures a[0_u64].g0 == b[0_u64].g0"] [])
#eval say "owned 2, one element" (owned ["ensures a[0_u64] == b[0_u64]"] [])
#eval say "owned 2, an invariant at one element" (owned [] ["invariant whole: a[0_u64] == b[0_u64];"])
#eval say "owned struct at the exit" (two single "Marked" ["p.x == r.x", "p.x <= 3_u64"] [] |>.replace "  requires p.x <= 3_u64;" "  ensures p == r;")

end WholeValuesProbe
