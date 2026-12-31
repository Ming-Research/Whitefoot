module

public import Whitefoot.Grammar

/-!
# Facts of the grammar data that the analysis tables' proofs read

`SyntaxProof/Select.lean` proves the meaning of the `FIRST_2`, `FOLLOW_2` and
`SELECT_2` tables by general arguments; these are the facts of the grammar's
own data that such an argument cannot give, each evaluated by the kernel
(`decide +kernel`) over the 102 productions, never over the lowered grammar
or its tables: every production reference names a production and every
choice has an arm, so every nonterminal a lowered rule writes is defined;
the three start productions are productions; and `unit` is a fixed atom, so
that IDENT excludes it. This module imports only the grammar, so a change to
a shared statement does not check them again, and their time is this
module's in the build
(`research/investigations/spec-redesign/LEAN-L2.md`, "How a piece starts").
-/

@[expose] public section


namespace Kernel

mutual
/-- Whether every production reference of a right-hand side is one of
`names` and every choice of it has an arm. -/
def Ebnf.refsDefinedIn (names : List String) : Ebnf → Bool
  | .term _ => true
  | .ref m => names.contains m
  | .seq xs => Ebnf.refsDefinedInList names xs
  | .alt xs => !xs.isEmpty && Ebnf.refsDefinedInList names xs
  | .opt x => Ebnf.refsDefinedIn names x
  | .star x => Ebnf.refsDefinedIn names x
  | .plus x => Ebnf.refsDefinedIn names x

/-- `Ebnf.refsDefinedIn` of every right-hand side of a list. -/
def Ebnf.refsDefinedInList (names : List String) : List Ebnf → Bool
  | [] => true
  | x :: xs => Ebnf.refsDefinedIn names x && Ebnf.refsDefinedInList names xs
end

/-- The names of the grammar's productions, in order. -/
def grammarNames : List String := grammar.map (·.name)

/-- Every production reference of the grammar names a production, and every
choice has an arm. -/
theorem grammarRefsDefined : grammar.all (fun p => Ebnf.refsDefinedIn grammarNames p.rhs) = true := by
  decide +kernel

/-- The three start productions [GRAM-2] are productions of the grammar. -/
theorem startNamesDefined : ["program", "graph_file", "graph_segment"].all (grammarNames.contains ·) = true := by
  decide +kernel

/-- Some production writes the fixed atom `unit`. -/
theorem unitIsAtom : grammar.any (fun p => p.rhs.atoms.contains "unit") = true := by
  decide +kernel

end Kernel
