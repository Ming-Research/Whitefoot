module

public import Whitefoot.Delivery
public import Whitefoot.Types
public import Whitefoot.Prelude.Text

/-! # PRE-1 declaration records

The record punctuation is GRAM-2's bodyless declaration. Use the token and
derivation judgments directly, before any source placement or layout checks.
Retain the contract subtree for the relation reader above L13. -/

@[expose] public section


namespace Kernel.Prelude

open Modules (Sig Generic Param TyW STok Clause)

structure Function where
  name : String
  header : Sig
  contract : Option Tree
  rangeNames : List String
  deriving Inhabited

def children (n : Tree) (p : String) := n.kids.filter (·.prod == p)

def text (n : Tree) := n.tokens.map (·.text)

/-- The type forms used in PRE-1, in the record view's prefix order. -/
def writtenType : Nat → Tree → Option TyW
  | 0, _ => none
  | fuel + 1, t => do
    match t with
    | .node "rtype" [u] | .node "targ" [u] => writtenType fuel u
    | .node "const" [.leaf x] => return [.const { left := .name x.text }]
    | .node "type" [.leaf x] =>
      return [if x.shape == .upper then .name ⟨.here, [x.text]⟩ 0 else .prim x.text]
    | .node "type" [.leaf x, .node "targs" ks] =>
      let args ← (ks.filter (·.prod == "targ")).mapM (writtenType fuel)
      return .name ⟨.here, [x.text]⟩ args.length :: args.flatten
    | _ => none

def generic (g : Tree) : Option Generic := do
  match g.kids with
  | [.leaf x] => return { name := x.text }
  | [.leaf x, _, b] =>
    let [bound] := text b | none
    return { name := x.text, bound := some bound }
  | [_, .leaf x, _, t] =>
    return { name := x.text, kind := "const", ty := ← writtenType (t.tokens.length + 2) t }
  | _ => none

def parameter (p : Tree) : Option Param := do
  let .leaf n :: _ :: tail := p.kids | none
  let fuel := p.tokens.length * 2 + 2
  match tail with
  | [t] => return { name := n.text, ty := ← writtenType fuel t }
  | [_, t] => return { name := n.text, kind := "&", ty := ← writtenType fuel t }
  | [_, _, t, _] => return { name := n.text, kind := "&", ty := .run :: (← writtenType fuel t) }
  | _ => none

/-- Each effect retains its direction, formal root and ordered suffixes.
Parentheses and separators belong to the production. -/
def effect (e : Tree) : Option (List STok) := do
  let [dir, _, path, _] := e.kids | none
  let [mode] := text dir | none
  let base :: rest := path.kids | none
  let [name] := text base | none
  return .lit mode :: .binder name :: rest.map fun k => .lit (String.join (text k))

def namesInRange (r : Tree) : Option (List String) := do
  let _ :: .leaf x :: _ := r.kids | none
  let bs ← (children r "range_binder").mapM fun b => (text b).head?
  return x.text :: bs

/-- A clause's tokens. The word after a `.` selects a field, so it is no
binder even where one has its name. -/
def clauseToks (binders : List String) (selects : Bool) : List String → List STok
  | [] => []
  | t :: ts => (if binders.contains t && !selects then .binder t else .lit t) :: clauseToks binders (t == ".") ts

def clause (binders : List String) (n : Tree) : Option Clause := do
  let toks := clauseToks binders false ((text n).drop 1).dropLast
  match n.prod with
  | "requires_clause" => return .requires toks
  | "ensures_clause" => return .ensures toks
  | "contract_define" =>
    let name ← (text n)[1]?
    return .define name (toks.drop 2)
  | _ => none

def readFunction (item : Tree) : Option Function := do
  let [fn] := item.kids | none
  guard (fn.prod == "fn_decl" && (text fn).getLast? == some ";")
  let name ← (text fn)[1]?
  let generics ← ((children fn "generics").flatMap (children · "gparam")).mapM generic
  let params ← ((children fn "param_list").flatMap (children · "param")).mapM parameter
  let results ← (children fn "result_binding").mapM parameter
  let [eff] := children fn "effects" | none
  let row ← if text eff == ["pure"] then some [STok.lit "pure"]
    else (List.flatten <$> (children eff "effect").mapM effect)
  guard (!row.isEmpty && !results.isEmpty)
  let contract := (children fn "contract_block").head?
  let cs := contract.toList.flatMap fun c => c.kids.filter (·.prod != "")
  let ranges ← (cs.flatMap (children · "range_clause")).mapM namesInRange
  let binders := Modules.genericBinders generics ++ (params ++ results).map (·.name)
  let clauses ← cs.mapM fun c => do
    let localNames ← (children c "range_clause").mapM namesInRange
    clause (binders ++ localNames.flatten) c
  let waits := fn.kids.any fun t => t.prod == "" && text t == ["waits"]
  let repeatable := fn.kids.any fun t => t.prod == "" && text t == ["repeatable"]
  return { name, header := { generics, params, results, row, waits, repeatable, clauses },
           contract, rangeNames := ranges.flatten }

def parseFence (lines : List String) : Option Tree := do
  let ts ← (formSegment 0 (bytesOf ("\n".intercalate lines))).toOption
  (derive "program" ts).toOption

-- spec PRE-1 ca8f153141957d29
-- spec PRE-1 79e0b60540882cfa
def readFunctions (lines : List String) : Option (List Function) := do
  let tree ← parseFence lines
  let fs ← tree.kids.mapM readFunction
  let names := fs.map (·.name)
  guard (!fs.isEmpty && names.eraseDups == names)
  return fs

/-- Parse once in this module. The literal elaborator in Records takes
small pieces of this value to stay within the compiler's recursion bound. -/
def derivedFunctions := readFunctions functionLines

def chunk (start : Nat) (size : Option Nat := none) : Option (List Function) := do
  let fs ← derivedFunctions
  let rest := fs.drop start
  return (size.map fun n => rest.take n).getD rest

end Kernel.Prelude
