import Whitefoot
import Lean

/-! Temporary (#1917): lists the theorems of the library `Whitefoot` that state
the same thing: the same elaborated type once binder names, binder kinds and
universe levels are dropped, the premises and arguments are put in an order
that does not depend on how they were written, and each `match` is replaced by
the definition Lean generated for it. For each group it also names Lean's own
theorems of which the statement is an instance. -/

set_option maxHeartbeats 0

open Lean

namespace Duplicates

/-- The type with binder names, binder kinds and metadata erased. -/
partial def erase : Expr → Expr
  | .forallE _ t b _ => .forallE `x (erase t) (erase b) .default
  | .lam _ t b _ => .lam `x (erase t) (erase b) .default
  | .letE _ t v b nd => .letE `x (erase t) (erase v) (erase b) nd
  | .app f a => .app (erase f) (erase a)
  | .mdata _ e => erase e
  | .proj n i e => .proj n i (erase e)
  | .const n us => .const (privateToUserName n) us
  | e => e

/-- A type abbreviation, or another reducible definition, of the library that
is no instance and no projection. -/
def abbreviation (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | none => false
  | some i => (`Whitefoot).isPrefixOf env.header.moduleNames[i.toNat]! &&
      (Lean.getReducibilityStatusCore env n matches .reducible) &&
      !Lean.Meta.isInstanceCore env n && !env.isProjectionFn n &&
      !(privateToUserName n).isInternalDetail

/-- Every applied function reduced. -/
partial def beta (e : Expr) : Expr :=
  e.replace fun e => if e.isApp && e.getAppFn.isLambda then some (beta e.headBeta) else none

/-- Every `match` helper and every abbreviation replaced by its definition,
every theorem Lean split off a statement by the proposition it proves, and
every definition another one repeats by that other one. -/
partial def expand (env : Environment) (same : Std.HashMap Name Name) (e : Expr) : Expr :=
  e.replace fun
    | .const n₀ us =>
      let n := if env.contains n₀ then n₀ else (same[`back ++ n₀]?).getD n₀
      match env.find? n with
      | none => none
      | some c =>
        if Lean.Meta.isMatcherCore env n || abbreviation env n then
          (c.value? (allowOpaque := true)).map fun v =>
            expand env same (erase (v.instantiateLevelParams c.levelParams us))
        else if (c matches .thmInfo _) && (privateToUserName n).isInternalDetail then
          some (expand env same (erase (c.type.instantiateLevelParams c.levelParams us)))
        else (same[n]?).map fun m => .const m us
    | _ => none

def label (i : Nat) : FVarId := ⟨.num `v i⟩

/-- The free variables of a term in the order they first occur. -/
partial def visit (e : Expr) (s : Std.HashSet Expr × Array Nat) : Std.HashSet Expr × Array Nat :=
  if !e.hasFVar || s.1.contains e then s else
    let s := (s.1.insert e, s.2)
    match e with
    | .fvar ⟨.num _ i⟩ => (s.1, s.2.push i)
    | .app f a => visit a (visit f s)
    | .forallE _ t b _ | .lam _ t b _ => visit b (visit t s)
    | .letE _ t v b _ => visit b (visit v (visit t s))
    | .mdata _ a | .proj _ _ a => visit a s
    | _ => s

/-- The statement with its arguments and premises in an order read off the
conclusion: the variables it mentions, those their types mention, then each
remaining premise, least first. -/
def canon (env : Environment) (same : Std.HashMap Name Name) (type : Expr) : Expr := Id.run do
  let mut body := beta (expand env same (erase type))
  let mut types : Array Expr := #[]
  while true do
    match body with
    | .forallE _ t b _ =>
      body := b.instantiate1 (.fvar (label types.size))
      types := types.push t
    | _ => break
  let mut number : Std.HashMap Nat Nat := {}
  let mut order : Array Nat := #[]
  let mut done := 0
  let rename := fun (number : Std.HashMap Nat Nat) (e : Expr) => e.replace fun
    | .fvar ⟨.num _ i⟩ => some (match number[i]? with
      | some k => .const (.num `c k) []
      | none => .const `unnumbered [])
    | _ => none
  for i in (visit body ({}, #[])).2 do
    unless number.contains i do number := number.insert i order.size; order := order.push i
  for _ in [0:2 * types.size + 1] do
    while done < order.size do
      for i in (visit types[order[done]!]! ({}, #[])).2 do
        unless number.contains i do number := number.insert i order.size; order := order.push i
      done := done + 1
    if order.size == types.size then break
    let mut best : Option (UInt64 × Nat) := none
    for i in [0:types.size] do
      if number.contains i then continue
      let h := (rename number types[i]!).hash
      match best with
      | some (g, _) => if h < g then best := some (h, i)
      | none => best := some (h, i)
    if let some (_, i) := best then
      number := number.insert i order.size; order := order.push i
  let mut out := rename number body
  for i in order do out := .app out (rename number types[i]!)
  return out

def key (env : Environment) (same : Std.HashMap Name Name) (c : ConstantInfo) : Expr :=
  canon env same (c.type.instantiateLevelParams c.levelParams (c.levelParams.map fun _ => .zero))


def zeros (c : ConstantInfo) (e : Expr) : Expr :=
  e.instantiateLevelParams c.levelParams (c.levelParams.map fun _ => .zero)

def print64 (e : Expr) : String := s!"{hash e}.{hash (toString (hash e) ++ toString e.approxDepth)}"

/-- The statement's key and the place in it of each explicit argument. -/
def shape (env : Environment) (same : Std.HashMap Name Name) (type : Expr) : Expr × String := Id.run do
  let mut body := beta (expand env same (erase type))
  let k := canon env same type
  let mut infos : Array BinderInfo := #[]
  let mut raw := type.consumeMData
  while true do
    match raw with
    | .forallE _ _ b i => infos := infos.push i; raw := b.consumeMData
    | _ => break
  -- The explicit binders' own types, each closed over by hash, in order.
  let mut ts : Array Expr := #[]
  let mut i := 0
  while true do
    match body with
    | .forallE _ t b _ =>
      if (infos[i]?.getD .default) == .default then
        ts := ts.push (t.replace fun
          | .fvar _ => some (.const `v [])
          | _ => none)
      body := b.instantiate1 (.fvar (label i))
      i := i + 1
    | _ => break
  return (k, ",".intercalate (ts.toList.map fun t => toString (hash t % 100000)))

def own (m : Name) : Bool := (`Whitefoot).isPrefixOf m
def proofFile (m : Name) : Bool := (m.toString.splitOn "Proof").length > 1

/-- Private names back to the constants, and every definition of a proof file
by the hash of its type and value, so that a renamed one keeps its key. -/
def table : CoreM (Std.HashMap Name Name) := do
  let env ← getEnv
  let names := env.header.moduleNames
  let mut back : Std.HashMap Name Name := {}
  for h : i in [0:names.size] do
    unless own names[i] do continue
    for n in env.header.moduleData[i]!.constNames do
      if isPrivateName n then back := back.insert (`back ++ privateToUserName n) n
  let mut same := back
  for _ in [0:4] do
    let mut next := back
    for h : i in [0:names.size] do
      unless own names[i] && proofFile names[i] do continue
      for n in env.header.moduleData[i]!.constNames do
        let some (.defnInfo d) := env.find? n | continue
        let some _ ← findDeclarationRanges? n | continue
        if (privateToUserName n).isInternalDetail || abbreviation env n || Lean.Meta.isInstanceCore env n
            || Lean.Meta.isMatcherCore env n || env.isProjectionFn n then continue
        let c := ConstantInfo.defnInfo d
        let k := Expr.app (beta (expand env same (erase (zeros c d.type))))
          (beta (expand env same (erase (zeros c d.value))))
        next := next.insert n (.num `h (hash k).toNat)
    same := next
  return same

/-- A declaration Lean makes for an inductive type. -/
def generated (n : Name) : Bool :=
  ["rec", "casesOn", "recOn", "below", "brecOn", "noConfusion", "noConfusionType", "elim", "ctorElim",
    "ctorElimType", "ctorIdx", "toCtorIdx", "ofNat", "go", "eq", "sizeOf_spec", "injEq", "inj"].contains
      (n.components.getLast?.getD .anonymous).toString

def kind : ConstantInfo → String
  | .thmInfo _ => "theorem" | .defnInfo _ => "def" | .inductInfo _ => "inductive"
  | .ctorInfo _ => "ctor" | .recInfo _ => "rec" | _ => "other"

/-- One line for each public declaration. -/
def rows : CoreM (Array (Name × Name × String × String × String)) := do
  let env ← getEnv
  let same ← table
  let names := env.header.moduleNames
  let mut out := #[]
  for h : i in [0:names.size] do
    unless own names[i] do continue
    for n in env.header.moduleData[i]!.constNames do
      if isPrivateName n || n.isInternalDetail then continue
      let some _ ← findDeclarationRanges? n | continue
      let some c := env.find? n | continue
      unless c matches .thmInfo _ do
        unless proofFile names[i] && !(generated n) do continue
      let (k, sh) := shape env same (zeros c c.type)
      let k := match c with
        | .defnInfo d => Expr.app k (beta (expand env same (erase (zeros c d.value))))
        | _ => k
      out := out.push (n, names[i], kind c, print64 k, sh)
  return out

def dump : CoreM Unit := do
  for (n, m, d, k, sh) in ← rows do IO.println s!"ROW\t{n}\t{m}\t{d}\t{k}\t{sh}"

def compare (path : String) : CoreM Unit := do
  let env ← getEnv
  let names := env.header.moduleNames
  let mut idx : Std.HashMap Name Nat := {}
  for h : i in [0:names.size] do idx := idx.insert names[i] i
  let mut reach : Array Nat := #[]
  for h : i in [0:names.size] do
    let mut r := (1 : Nat) <<< i
    for imp in env.header.moduleData[i]!.imports do
      if let some j := idx[imp.module]? then r := r ||| reach[j]!
    reach := reach.push r
  let mut byKey : Std.HashMap String (Array (Name × Name × String)) := {}
  let mut byName : Std.HashMap String (Name × String × String) := {}
  for (n, m, _, k, sh) in ← rows do
    byKey := byKey.insert k ((byKey.getD k #[]).push (n, m, sh))
    byName := byName.insert n.toString (m, k, sh)
  let mut gone := 0
  for l in ← IO.FS.lines path do
    let [_, n, m, d, k, sh] := l.splitOn "\t" | continue
    match byName[n]? with
    | some (_, k', sh') =>
      if k' != k || sh' != sh then IO.println s!"CHG {n} {m} {d} {if k' == k then "arguments" else "statement"}"
    | none =>
      gone := gone + 1
      let from' := idx[m.toName]?
      let cs := (byKey.getD k #[]).toList.map fun (n', m', sh') =>
        let seen := match from', idx[m']? with
          | some i, some j => reach[i]!.testBit j
          | _, _ => false
        s!"{n'}@{m'}{if seen then "" else "!far"}{if sh' == sh then "" else "!args"}"
      IO.println s!"GONE {n} {m} {d} | {" ".intercalate cs}"
  IO.println s!"GONE-TOTAL {gone}"

end Duplicates
