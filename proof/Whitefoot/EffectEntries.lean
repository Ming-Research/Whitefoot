module

public import Whitefoot.Rows

/-! # Source effect rows shared by parallel sites and atomic guards -/

@[expose] public section


namespace Kernel

/-- One entry of a declared effect row: whether it writes, the reference
parameter its path is rooted at, whether the path selects below that
parameter, and the steps it writes there [EFF-1]. -/
structure EffectEntry where
  writes : Bool
  param : String
  below : Bool
  steps : List Tree := []

/-- The declaration of a function of the source. -/
def Source.fnDecl? (src : Source) (name : String) : Option Tree :=
  src.decls.find? fun d => d.prod == "fn_decl" && (readFn d).name == name

/-- The entries of the effect row a function declaration writes [EFF-1]; an
entry of another shape counts as a write below a parameter no argument
names, and a declaration with no row as one such entry. -/
def rowEntries (d : Tree) : List EffectEntry :=
  let unknown : EffectEntry := { writes := true, param := "", below := true }
  match d.kids.find? (·.prod == "effects") with
  | none => [unknown]
  | some es =>
    (es.kids.filter (·.prod == "effect")).map fun e =>
      match e.kids.find? (·.prod == "effect_path") with
      | some ep =>
        match ep.kids with
        | .node "epbase" [.leaf x] :: rest =>
          { writes := hasLeaf e.kids "writes", param := x.text, below := !rest.isEmpty, steps := rest }
        | _ => unknown
      | none => unknown

end Kernel
