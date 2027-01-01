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

#eval say "owned 2" (rowsOf narrow "" "" 2)
#eval say "owned 40" (rowsOf wide "" "" 40)
#eval say "ref 2" (rowsOf narrow "&" "^" 2)
#eval say "ref 1 of 2" (rowsOf narrow "&" "^" 1)
#eval say "ref invariant" (refs ["requires p^.x == r^.x"] [] ["invariant whole: p^ == r^;"])
#eval say "ref ensures" (refs ["requires p^.x == r^.x"] ["ensures p^ == r^"] [])
#eval say "ref copies" (refs ["requires p^.x == r^.x"] [] ["let a = p^;", "let b = r^;", "invariant whole: a == b;"])
#eval say "ref copy" (refs [] [] ["let a = p^;", "invariant whole: a == p^;"])
#eval show IO Unit from throw (IO.userError "probe ends")

end WholeValuesProbe
