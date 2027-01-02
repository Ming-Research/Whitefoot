module

public import Whitefoot.ReadProgram.NamesProof
public import Whitefoot.ReadProgram.Source
public import Whitefoot.Typing

/-!
# The program's constants (CONST-1, CONST-2, FN-2)

The state chapter has one table of constants for the whole program, and looks
each up by the name the source holds. Each named constant of the bound unit
stands in it once, and each const parameter once for each instance of its
function. The names are `constantName`'s, so no two constants share one and
no binding has one.
-/

@[expose] public section


namespace Kernel.ReadProgram

open Modules (ModId DeclView)

/-- A constant, its type and its value. -/
structure ConstEntry where
  id : ConstId
  type : Ty
  value : Owned

/-- The integer a constant is, where it is one. -/
def ConstEntry.int? (c : ConstEntry) : Option Int :=
  match c.value with
  | .int _ _ n => some n
  | _ => none

/-- The named constants a module declares, by CONST-2's evaluation of them all
at once. One without a value stands in no table: chapter 6 refuses it. -/
def namedConstants (b : Parts) (m : ModId) : List ConstEntry :=
  let cp := constProgramWith b.given.modules b.given.types b.raw m (Modules.inventory b.raw m)
    (interfaceConstEnv b.given.modules b.given.types b.raw b.inv (interfaceDepth b.raw))
  (evalConsts b.inv cp.visible cp.items).filterMap fun (x, t, v) =>
    if cp.items.any (·.name == x) then some ⟨.named (.decl m x), t, v⟩ else none

/-- The const parameters of an instance, each with its actual. -/
def parameterConstants (b : Parts) (i : Modules.Inst) : List ConstEntry :=
  match Modules.definitionOf b.raw i.fn with
  | some (m, f, d) =>
    let scope := NameScope.of b.given.modules b.given.types b.raw m f d
    match instanceArgs b.inv (typeBinders d.header.generics).length i.tys with
    | some (_, ρ) => ((constBinders d.header.generics).zip ρ).filterMap fun
        | (x, .lit n) => (constParamTy scope x).bind fun
            | .int w s => some ⟨.parameter i x, .int w s, .int w s n⟩
            | _ => none
        | _ => none
    | none => []
  | none => []

/-- Every constant the source may name. -/
def constantsOf (b : Parts) : List ConstEntry :=
  (match Modules.boundUnit b.raw with
    | .ok u => u.modules.flatMap (namedConstants b)
    | _ => []) ++ b.instances.flatMap (parameterConstants b)

/-- A constant by its name in the source. -/
def constantNamed (cs : List ConstEntry) (x : String) : Option ConstEntry := cs.find? (constantName ·.id == x)

/-- The type and the integer of a name, as the state chapter's table gives
them. -/
def constantTable (cs : List ConstEntry) (x : String) : Option (MT × Option Int) :=
  (constantNamed cs x).map fun c => (.owned c.type, c.int?)

theorem constantNamed_id {cs : List ConstEntry} {x : String} {c : ConstEntry} (h : constantNamed cs x = some c) :
    c ∈ cs ∧ constantName c.id = x :=
  ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

/-- A name finds the entries of one constant alone, whichever module or
function declares another of its spelling. -/
theorem constantNamed_own {cs : List ConstEntry} {i : ConstId} {c : ConstEntry}
    (h : constantNamed cs (constantName i) = some c) : c.id = i :=
  constantName_injective (constantNamed_id h).2

/-- No name a program writes is in the table, so a binding, which keeps its
own, never meets a constant there. -/
theorem constantTable_written (cs : List ConstEntry) {x : String}
    (h : L3.SourceRecord.token [.ident, .typeid, .opname] x = true) : constantTable cs x = none := by
  cases found : constantNamed cs x with
  | none => simp [constantTable, found]
  | some c => exact absurd (constantNamed_id found).2 (constantName_written c.id h)

theorem constantTable_safe (cs : List ConstEntry) (x : String)
    (found : (constantTable cs x).isSome = true) (k : Char) (hk : k ∈ x.toList) :
    k ∉ [' ', '#', '?', '^', '&'] := by
  cases h : constantNamed cs x with
  | none => simp [constantTable,h] at found
  | some c =>
    rw [← (constantNamed_id h).2] at hk
    exact constantName_safe c.id k hk

end Kernel.ReadProgram
