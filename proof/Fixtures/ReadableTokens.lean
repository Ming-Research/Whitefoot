import Whitefoot.ReadTreesProof

/-!
# Which tokens and trees a source the reader builds may hold

`Tree.Readable` admits the lexer's tokens and the names a reader gives. Each
refusal here is of a token or a tree that a proof about the states relies on
being absent: a held value's name, a referent's, a displaced value's, a given
name where a word of the other shape stands, a parameter with a given name, and
a token that stands in a tree twice.
-/

namespace Kernel.Fixtures.ReadableTokens

def word (shape : Shape) (text : String) : Tok := { shape, text, start := 0, stop := 0 }

theorem written : (word .lower "count").readable = true ∧ (word .upper "Pair").readable = true := by decide +kernel

theorem given : (word .lower "@+f+n.").readable = true ∧ (word .upper "@+P.").readable = true := by decide +kernel

theorem held_refused : (word .lower "#1").readable = false ∧ (word .lower "@+a#").readable = false := by decide +kernel

theorem referent_refused : (word .lower "@+a^").readable = false := by decide +kernel

theorem displaced_refused : (word .lower "@+a$").readable = false := by decide +kernel

theorem shape_refused : (word .punct "@+a").readable = false ∧ (word .lower "Pair").readable = false := by
  decide +kernel

/-- A given name of shape `lower` stands for no type, and one of shape `upper`
for no value. -/
theorem terminals : satisfies (word .lower "@+a") .typeid = false ∧ satisfies (word .lower "@+a") .ident = true ∧
    satisfies (word .upper "@+a") .ident = false ∧ satisfies (word .upper "@+a") .typeid = true := by
  decide +kernel

def param (name : String) : Tree := .node "param" [.leaf (word .lower name)]

theorem parameter : (param "x").paramsShaped = true ∧ (param "@+x").paramsShaped = false := by decide +kernel

/-- Two tokens with one offset are refused, and a token without a width. -/
theorem spans : ascending 0 [⟨.lower, "x", 0, 1⟩, ⟨.lower, "x", 1, 2⟩] = true ∧
    ascending 0 [⟨.lower, "x", 0, 1⟩, ⟨.lower, "x", 0, 1⟩] = false ∧ ascending 0 [⟨.lower, "x", 0, 0⟩] = false := by
  decide +kernel

end Kernel.Fixtures.ReadableTokens
