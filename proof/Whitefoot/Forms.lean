module

public import Whitefoot.Rows

/-!
# The form judgments of chapter 4 that need a context

GRAM-6, GRAM-8, GRAM-12, GRAM-14 and GIVE-2 judge a derivation tree with
facts that later parts derive: the class of a condition's or scrutinee's
type, what a callee or a variant resolves to with its declared parameter or
field list, a named const's type and value, whether a type parameter has the
integer bound, and the exact mode and type of a delivery's operand. Each
enters as a field of `Context`, which names the rule and part that give it.
`Fixtures/Syntax.lean` judges sources of conformance cases under contexts
written by hand; the corpus comparison of `lake exe syntax` waits for the
contexts of parts L3 and L13.
-/

@[expose] public section


namespace Kernel

/-- The class of a condition's or scrutinee's type: `Bool`, an enum, an
integer type, named by its spelling, or any other type. -/
inductive ValueClass where
  | bool
  | enum
  | integer (ty : String)
  | other
  deriving DecidableEq, Repr

/-- What a written callee, or a variant or struct named in a header or
destructuring, resolves to: a function with its parameters in declared
order, a row of the operation table, or a struct or variant with its fields
in declared order. -/
inductive Declared where
  | function (params : List String)
  | operation
  | fields (names : List String)
  deriving DecidableEq, Repr

/-- What the later parts give the form judgments. -/
structure Context where
  /-- Part L3, TYPE-5 and OP-5: the class of the type of a condition or
  scrutinee expression. -/
  classOf : Tree → ValueClass
  /-- Part L13 with FN-1 and TYPE-5: what a written path resolves to, with its
  declared parameter or field list. -/
  declared : List String → Option Declared
  /-- Part L3, CONST-2: the exact type and value of a named const of integer
  type. -/
  constOf : String → Option (String × Int)
  /-- Part L3, FN-2: whether a type name is a live type parameter bounded by
  the integer bound. -/
  integerBound : String → Bool
  /-- Part L3, TYPE-5: the exact mode and type of a delivery's operand. -/
  delivery : Tree → String

-- spec GRAM-6 394562fa49107601
-- spec GRAM-6 3dc6b549ba07e2a3
-- spec GRAM-12 4db455b181ba2d9a
/-- The failures of GRAM-6's form obligations at a conditional or match:
a conditional's condition is a `Bool`, a match's scrutinee is not, since
conditional control is selected by the class of its condition or
scrutinee; and an `if_stmt`'s else block is not empty, and one that holds
exactly one conditional statement and nothing else is written as the chained
form [GRAM-6]. -/
def conditionalFailures (ctx : Context) (s : Tree) : List String :=
  match s.prod with
  | "if_stmt" | "value_if" =>
    let notBool : List String := match s.kids.find? (·.prod == "expr") with
      | some c => if ctx.classOf c != .bool then ["the condition is no Bool"] else []
      | none => []
    let elses : List String := if s.prod == "if_stmt" then
        match (bracedBlocks s.kids)[1]? with
        | some [] => ["an else block is empty"]
        | some [one] =>
          if one.stmt.prod == "if_stmt" then ["an else block holding one conditional statement is not chained"] else []
        | _ => []
      else []
    notBool ++ elses
  | "match_stmt" | "value_match" =>
    match s.kids.find? (·.prod == "expr") with
    | some c => if ctx.classOf c == .bool then ["a Bool scrutinee takes the conditional"] else []
    | none => []
  | _ => []

/-- Whether the first list is a subsequence of the second. -/
def isSubseq : List String → List String → Bool
  | [], _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys => if x == y then isSubseq xs ys else isSubseq (x :: xs) ys

-- spec GRAM-8 5e5e82ff829bd95e
/-- The failures of a binder list of an arm or a struct destructuring: it
writes declared fields, each at most once and in declared order, and a
final `..` covers every one it does not write [GRAM-8]. That a binder is
fresh is TYPE-6's. -/
def binderListFailures (fields written : List String) (rest : Bool) : List String :=
  if !isSubseq written fields then ["a binder list does not write declared fields once each in declared order"]
  else if !rest && written.length != fields.length then ["a binder list without `..` leaves a declared field"]
  else []

-- spec GRAM-8 b2134e610d44ac48
-- spec GRAM-8 d76ed636e648804b
-- spec GRAM-8 5e5e82ff829bd95e
-- spec GRAM-8 44b2e1f715815524
-- spec GRAM-8 8135b2943cc4c014
/-- The failures of GRAM-8 at a node: a call of a function writes its
parameters' names in declared order, a call of an operation table row writes
positional operands, a construction writes every declared field exactly once
in declared order, and an arm or struct destructuring writes its binder list
as `binderListFailures` judges. Names are checked, never chosen: declared
order is the one legal order [GRAM-8]. -/
def namesFailures (ctx : Context) (n : Tree) : List String :=
  match n with
  | .leaf _ => []
  | .node p kids =>
    if p == "call" then
      match kids.find? (·.prod == "callee") with
      | some c =>
        let written := (callArgs kids).map (·.1)
        match ctx.declared (calleePath (c.tokens.length * 4 + 8) c) with
        | some (.function ps) =>
          if written != ps.map some then ["a call does not name its callee's parameters in declared order"] else []
        | some .operation =>
          if written.any (·.isSome) then ["a call of an operation row names its operands"] else []
        | some (.fields fs) =>
          if written != fs.map some then ["a construction does not write each declared field once in declared order"]
          else []
        | none => []
      | none => []
    else if p == "arm" || (p == "let_stmt" && (formOf n).map (·.2) == some "destructure") then
      let head : Option (List String) := if p == "arm" then (firstLeaf? kids).map (fun t => [t.text]) else
        match kids with
        | _ :: .leaf t :: _ => some [t.text]
        | _ :: tp :: _ => some (calleePath (tp.tokens.length * 4 + 8) tp)
        | _ => none
      match head.bind ctx.declared with
      | some (.fields fs) =>
        let written : List String := match kids.find? (·.prod == "fieldbind_list") with
          | some fl => (fl.kids.filter (·.prod == "fieldbind")).filterMap fun fb => (firstLeaf? fb.kids).map (·.text)
          | none => []
        binderListFailures fs written (hasLeaf kids "..")
      | _ => []
    else []

/-- The value an integer arm header's literal decodes to, with the type it
has: an integer literal's, a character literal's scalar value, or `0_T` or
`1_T`. -/
def headerValue (t : Tok) : Option (String × Int) :=
  match literalShape? t with
  | some (.int neg digits suffix) =>
    let n : Nat := digits.foldl (fun n c => n * 10 + (c.toNat - '0'.toNat)) 0
    some (suffix, if neg then -(n : Int) else (n : Int))
  | some (.char item suffix) => some (suffix, (item.value : Int))
  | some (.generic one param) => some (param, if one then 1 else 0)
  | _ => none

-- spec GRAM-12 98d72f2103603138
-- spec GRAM-12 4db455b181ba2d9a
-- spec GRAM-12 6033ee136f948a89
/-- The failures of GRAM-12 at a match: under an enum scrutinee each header
is a variant TYPEID; under an integer scrutinee of type T each is a literal
of type T, a character literal of type T, `0_T` or `1_T` when T has the
integer bound, an IDENT naming a named const of type T, or `else`. A `Bool`
scrutinee is GRAM-6's and any other TYPE-5's [GRAM-12]. -/
def headerFailures (ctx : Context) (s : Tree) : List String :=
  if s.prod != "match_stmt" && s.prod != "value_match" then [] else
  match s.kids.find? (·.prod == "expr") with
  | none => []
  | some c =>
    let arms := s.kids.filter (·.prod == "arm")
    match ctx.classOf c with
    | .enum =>
      arms.filterMap fun a =>
        match firstLeaf? a.kids with
        | some t => if t.shape == .upper then none else some s!"an enum match arm headed {t.text}"
        | none => none
    | .integer ty =>
      arms.filterMap fun a =>
        match firstLeaf? a.kids with
        | some t =>
          if t.text == "else" then none
          else if t.shape == .lower then
            match ctx.constOf t.text with
            | some (cty, _) => if cty == ty then none else some s!"the const {t.text} is not of type {ty}"
            | none => some s!"{t.text} names no integer const"
          else
            match literalShape?  t, headerValue t with
            | some (.generic _ param), _ =>
              if param == ty && ctx.integerBound param then none else some s!"{t.text} is not of type {ty}"
            | _, some (lty, _) => if lty == ty then none else some s!"{t.text} is not of type {ty}"
            | _, none => some s!"an integer match arm headed {t.text}"
        | none => none
    | _ => []

-- spec GRAM-14 742ea3f085879ef4
/-- The failures of GRAM-14 at an integer match: at least one value arm,
pairwise distinct decoded values, and at most one else arm, which is then
the final arm [GRAM-14]. -/
def armSetFailures (ctx : Context) (s : Tree) : List String :=
  if s.prod != "match_stmt" && s.prod != "value_match" then [] else
  match s.kids.find? (·.prod == "expr") with
  | none => []
  | some c =>
    match ctx.classOf c with
    | .integer _ =>
      let heads := (s.kids.filter (·.prod == "arm")).filterMap fun a => firstLeaf? a.kids
      let elses := heads.filter (·.text == "else")
      let values := (heads.filter (·.text != "else")).map fun t =>
        if t.shape == .lower then (ctx.constOf t.text).map (·.2) else (headerValue t).map (·.2)
      let decoded := values.filterMap id
      (if values.isEmpty then ["an integer match has no value arm"] else []) ++
      (if decoded.eraseDups.length != decoded.length then ["two arms of an integer match decode to one value"] else []) ++
      (if elses.length > 1 then ["an integer match repeats its else arm"] else []) ++
      (if elses.length == 1 && (heads.getLast?.map (·.text)) != some "else" then ["an else arm that is not final"] else [])
    | _ => []

/-- The deliveries a subtree makes to its nearest enclosing value
initializer: those outside every value initializer it holds. -/
def givesOf : Nat → Tree → List Tree
  | 0, _ => []
  | _ + 1, .leaf _ => []
  | fuel + 1, .node p kids =>
    if p == "give_stmt" then [.node p kids]
    else if p == "value_match" || p == "value_if" then []
    else kids.flatMap (givesOf fuel)

-- spec GIVE-2 236ec082b79b26e0
-- spec GIVE-2 4353b822e4857a55
/-- The failures of GIVE-2 at a binding that holds a value initializer: every
delivery of the initializer, over its whole chain, has one exact mode and
type, by agreement over the closed delivery set and never a join [GIVE-2].
The path set of a reference binder is REF-1's. -/
def deliveryFailures (ctx : Context) (s : Tree) : List String :=
  match valueForm? s with
  | none => []
  | some v =>
    let fuel := (v.tokens.length + 1) * 128
    let gives := (initBranches fuel v).flatMap fun b => b.flatMap (givesOf fuel)
    let types := gives.map fun g => (g.kids.find? (·.prod == "expr")).map ctx.delivery
    if (types.eraseDups).length > 1 then ["two deliveries of one value initializer differ in mode or type"] else []

/-- Every failure of the form judgments of a derivation tree under a
context, each with its rule. -/
def formFailures (ctx : Context) (tree : Tree) : List (String × String) :=
  tree.subtrees.flatMap fun n =>
    (conditionalFailures ctx n).map (("GRAM-6", ·)) ++
    (namesFailures ctx n).map (("GRAM-8", ·)) ++
    (headerFailures ctx n).map (("GRAM-12", ·)) ++
    (armSetFailures ctx n).map (("GRAM-14", ·)) ++
    (deliveryFailures ctx n).map (("GIVE-2", ·))

/-- At a resolved function call, GRAM-8 compares the optional labels as
written, before any pairing with parameters can fill missing names. -/
theorem function_names_iff {ctx : Context} {kids : List Tree} {head : Tree} {names : List String}
    (child : kids.find? (·.prod == "callee") = some head)
    (decl : ctx.declared (calleePath (head.tokens.length * 4 + 8) head) = some (.function names)) :
    namesFailures ctx (.node "call" kids) = [] ↔ (callArgs kids).map Prod.fst = names.map some := by
  unfold namesFailures
  simp only [beq_self_eq_true, ↓reduceIte, child, decl]
  split <;> simp_all

theorem function_name_at {ctx : Context} {kids : List Tree} {head : Tree} {names : List String}
    (child : kids.find? (·.prod == "callee") = some head)
    (decl : ctx.declared (calleePath (head.tokens.length * 4 + 8) head) = some (.function names))
    (ok : namesFailures ctx (.node "call" kids) = []) {i : Nat} {label : Option String} {atom : Tree}
    (arg : (callArgs kids)[i]? = some (label, atom)) :
    ∃ name, names[i]? = some name ∧ label = some name := by
  have same := congrArg (fun xs => xs[i]?) ((function_names_iff child decl).mp ok)
  simp only [List.getElem?_map, arg, Option.map_some] at same
  obtain ⟨name, atName, eq⟩ := Option.map_eq_some_iff.mp same.symm
  exact ⟨name, atName, eq.symm⟩

theorem names_of_forms {ctx : Context} {tree n : Tree} (ok : formFailures ctx tree = [])
    (here : n ∈ tree.subtrees) : namesFailures ctx n = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro message bad
  have mem : ("GRAM-8", message) ∈ formFailures ctx tree := by
    apply List.mem_flatMap.mpr
    refine ⟨n, here, ?_⟩
    have hit : ("GRAM-8", message) ∈ (namesFailures ctx n).map (("GRAM-8", ·)) :=
      List.mem_map.mpr ⟨message, bad, rfl⟩
    simp only [List.mem_append, hit, or_true, true_or]
  rw [ok] at mem
  cases mem

end Kernel
