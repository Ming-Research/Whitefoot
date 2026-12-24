import Whitefoot

/-! Temporary (#1917): lists the theorems of the library `Whitefoot` that have
the same elaborated type, binder names and binder kinds aside. -/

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
  | e => e

def key (c : ConstantInfo) : Expr :=
  let us := c.levelParams
  let vs := (List.range us.length).map fun i => Level.param (.num `u i)
  erase (c.type.instantiateLevelParams us vs)

def list : CoreM Unit := do
  let env ← getEnv
  let names := env.header.moduleNames
  let mut idx : Std.HashMap Name Nat := {}
  for h : i in [0:names.size] do idx := idx.insert names[i] i
  -- Every module lists its imports before itself, so one pass closes them.
  let mut reach : Array Nat := #[]
  for h : i in [0:names.size] do
    let mut r := (1 : Nat) <<< i
    for imp in env.header.moduleData[i]!.imports do
      if let some j := idx[imp.module]? then r := r ||| reach[j]!
    reach := reach.push r
  let mut groups : Std.HashMap Expr (Array (Nat × Nat × Name)) := {}
  let mut order : Array Expr := #[]
  let mut seen := 0
  for h : i in [0:names.size] do
    unless (`Whitefoot).isPrefixOf names[i] do continue
    for n in env.header.moduleData[i]!.constNames do
      let some (.thmInfo t) := env.find? n | continue
      let some r ← findDeclarationRanges? n | continue
      if (privateToUserName n).isInternalDetail then continue
      seen := seen + 1
      let k := key (.thmInfo t)
      unless groups.contains k do order := order.push k
      groups := groups.insert k ((groups.getD k #[]).push (i, r.range.pos.line, n))
  let mut count := 0
  let mut extra := 0
  let short := fun (n : Name) => ((toString n).drop 10).toString
  for k in order do
    let g := groups.getD k #[]
    if g.size < 2 then continue
    count := count + 1
    extra := extra + g.size - 1
    let ms := g.map (·.1)
    let common := ms.foldl (fun r m => r &&& reach[m]!) reach[ms[0]!]!
    let home := match ms.toList.find? (fun m => ms.all fun q => reach[q]!.testBit m) with
      | some m => "HOME " ++ short names[m]!
      | none =>
        let all := (List.range names.size).filter fun m =>
          common.testBit m && (`Whitefoot).isPrefixOf names[m]!
        let top := all.filter fun m => all.all fun q => q == m || !reach[q]!.testBit m
        "COMMON " ++ ",".intercalate (top.map fun m => short names[m]!)
    let shown := g.toList.map fun (m, l, n) =>
      s!"{short names[m]!}:{l} {privateToUserName n}{if isPrivateName n then "(p)" else ""}"
    IO.println s!"DUP {home} | {"; ".intercalate shown}"
  IO.println s!"DUP-TOTAL {seen} theorems, {count} groups, {extra} copies beyond the first"

def binders : Expr → List String
  | .forallE n _ b i =>
    (match i with
      | .default => s!"({n})"
      | .implicit => s!"\{{n}}"
      | .strictImplicit => s!"⦃{n}⦄"
      | .instImplicit => s!"[{n}]") :: binders b
  | .mdata _ e => binders e
  | _ => []

/-- For each member of a group: what a merge needs to know of it. -/
def details : CoreM Unit := do
  let env ← getEnv
  let names := env.header.moduleNames
  let zero := fun (c : ConstantInfo) =>
    erase (c.type.instantiateLevelParams c.levelParams (c.levelParams.map fun _ => .zero))
  let mut groups : Std.HashMap Expr (Array (Nat × Name)) := {}
  let mut order : Array Expr := #[]
  let mut user : Std.HashMap Name (Array Name) := {}
  for h : i in [0:names.size] do
    unless (`Whitefoot).isPrefixOf names[i] do continue
    for n in env.header.moduleData[i]!.constNames do
      if isPrivateName n then
        user := user.insert (privateToUserName n) ((user.getD (privateToUserName n) #[]).push n)
      let some (.thmInfo t) := env.find? n | continue
      let some _ ← findDeclarationRanges? n | continue
      if (privateToUserName n).isInternalDetail then continue
      let k := zero (.thmInfo t)
      unless groups.contains k do order := order.push k
      groups := groups.insert k ((groups.getD k #[]).push (i, n))
  let mut core : Std.HashMap Expr (Array Name) := {}
  for h : i in [0:names.size] do
    unless (`Init).isPrefixOf names[i] || (`Std).isPrefixOf names[i] do continue
    for n in env.header.moduleData[i]!.constNames do
      if isPrivateName n || n.isInternalDetail then continue
      let some (.thmInfo t) := env.find? n | continue
      if Lean.Linter.isDeprecated env n then continue
      let k := zero (.thmInfo t)
      if groups.contains k then core := core.insert k ((core.getD k #[]).push n)
  let mut g := 0
  for k in order do
    let ms := groups.getD k #[]
    let cs := core.getD k #[]
    if ms.size < 2 && cs.isEmpty then continue
    g := g + 1
    IO.println s!"GRP {g} {cs.toList}"
    for (i, n) in ms do
      let some r ← findDeclarationRanges? n | continue
      let some c := env.find? n | continue
      let used := (c.type.getUsedConstants ++ ((c.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[])
      let mut deps : Std.HashSet Nat := {}
      for u in used do
        if let some j := env.getModuleIdxFor? u then
          if (`Whitefoot).isPrefixOf names[j.toNat]! then deps := deps.insert j.toNat
      let un := privateToUserName n
      let clash := (user.getD un #[]).toList.filter (· != n)
      let isSimp := (← getSimpTheorems).isLemma (.decl n)
      IO.println s!"MEM {g} {names[i]!} {n} {r.range.pos.line} {r.range.endPos.line} {isPrivateName n} {env.contains un} simp={isSimp} | {" ".intercalate (binders c.type)} | {deps.toList.map fun j => names[j]!} | {clash}"

end Duplicates

#eval Duplicates.list
#eval Duplicates.details
