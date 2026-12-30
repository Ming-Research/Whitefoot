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

/-- EFF-1 requires exactly one identifier in an epbase. -/
def baseWord : Tok := ⟨.lower, "x", 0, 1⟩

def baseRule : Production := ⟨"epbase", "EFF-1", .term .ident⟩

theorem base_ok : (Tree.node "epbase" [.leaf baseWord]).Readable := by
  have ident : satisfies baseWord .ident = true := by decide +kernel
  refine ⟨.ref (p := baseRule) rfl (.term ident), ?_, rfl, ?_, ?_⟩
  · intro t h
    change t ∈ [baseWord] at h
    obtain rfl := List.mem_singleton.mp h
    decide +kernel
  · change [baseWord].Nodup
    simp
  · intro t h
    change t ∈ [baseWord] at h
    obtain rfl := List.mem_singleton.mp h
    decide

/-- Removing the epbase node leaves the very same token and offset. -/
def pathRule : Production := ⟨"effect_path", "EFF-1", .seq [.ref "epbase", .star (.ref "epsuffix")]⟩

theorem path_ok : (Tree.node "effect_path" [.node "epbase" [.leaf baseWord]]).Readable := by
  refine ⟨.ref (p := pathRule) rfl ?_, base_ok.tokens, rfl, base_ok.once, base_ok.wide⟩
  exact .seqCons (a := [.node "epbase" [.leaf baseWord]]) (b := []) base_ok.shapes
    (.seqCons (a := []) (b := []) .starNil .seqNil)

private theorem needsBase {ks : List Tree} (h : Shapes pathRule.rhs ks) :
    ∃ cs rest, ks = Tree.node "epbase" cs :: rest := by
  change Shapes (.seq [.ref "epbase", .star (.ref "epsuffix")]) ks at h
  cases h with
  | seqCons first _ =>
    cases first
    exact ⟨_, _, rfl⟩

theorem path_missing_refused : ¬ (Tree.node "effect_path" [.leaf baseWord]).Readable := by
  intro h
  obtain ⟨p, hp, kids⟩ := ReadTrees.shapes_kids h.shapes
  have rule : production? "effect_path" = some pathRule := rfl
  change production? "effect_path" = some p at hp
  rw [rule] at hp
  have eq := Option.some.inj hp
  subst p
  obtain ⟨_, _, bad⟩ := needsBase kids
  cases bad

end Kernel.Fixtures.ReadableTokens
