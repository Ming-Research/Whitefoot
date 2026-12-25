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

def oldNames : IO (Std.HashSet String) := do
  return (← IO.FS.lines "../.github/tmp-aliases.txt").foldl (·.insert ·) {}

/-- The type with binder names, binder kinds and metadata erased. -/
partial def erase : Expr → Expr
  | .forallE _ t b _ => .forallE `x (erase t) (erase b) .default
  | .lam _ t b _ => .lam `x (erase t) (erase b) .default
  | .letE _ t v b nd => .letE `x (erase t) (erase v) (erase b) nd
  | .app f a => .app (erase f) (erase a)
  | .mdata _ e => erase e
  | .proj n i e => .proj n i (erase e)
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
    | .const n us =>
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

/-- The definitions of the proof files whose type and value repeat an earlier
definition's, each with that one. -/
def repeated (print : Bool) : CoreM (Std.HashMap Name Name) := do
  let env ← getEnv
  let names := env.header.moduleNames
  let mut same : Std.HashMap Name Name := {}
  for round in [0:3] do
    let mut first : Std.HashMap Expr (Nat × Name) := {}
    let mut next : Std.HashMap Name Name := {}
    for h : i in [0:names.size] do
      unless (`Whitefoot).isPrefixOf names[i] do continue
      for n in env.header.moduleData[i]!.constNames do
        let some (.defnInfo d) := env.find? n | continue
        let some _ ← findDeclarationRanges? n | continue
        if (privateToUserName n).isInternalDetail || abbreviation env n || Lean.Meta.isInstanceCore env n
            || Lean.Meta.isMatcherCore env n || env.isProjectionFn n then continue
        let c := ConstantInfo.defnInfo d
        let k := Expr.app (beta (expand env same (erase (zeros c d.type))))
          (beta (expand env same (erase (zeros c d.value))))
        match first[k]? with
        | none => first := first.insert k (i, n)
        | some (j, m) =>
          if round == 2 && print then
            IO.println s!"DEF {names[j]!} {privateToUserName m}; {names[i]} {privateToUserName n}"
          -- The model may give two meanings one definition; only a proof file repeats.
          if (names[i].toString.splitOn "Proof").length > 1 then next := next.insert n m
    same := next
  return same

def list : CoreM Unit := do
  let old ← oldNames
  let env ← getEnv
  let same ← repeated true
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
      if (privateToUserName n).isInternalDetail || old.contains n.toString then continue
      seen := seen + 1
      let k := key env same (.thmInfo t)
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
  let same ← repeated false
  let names := env.header.moduleNames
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
      let k := key env same (.thmInfo t)
      unless groups.contains k do order := order.push k
      groups := groups.insert k ((groups.getD k #[]).push (i, n))
  let mut core : Std.HashMap Expr (Array Name) := {}
  for h : i in [0:names.size] do
    unless (`Init).isPrefixOf names[i] || (`Std).isPrefixOf names[i] do continue
    for n in env.header.moduleData[i]!.constNames do
      if isPrivateName n || n.isInternalDetail then continue
      let some (.thmInfo t) := env.find? n | continue
      if Lean.Linter.isDeprecated env n then continue
      let k := key env same (.thmInfo t)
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
      IO.println s!"MEM {g} {names[i]!} {n} {r.range.pos.line} {r.range.endPos.line} {isPrivateName n} {env.contains un} | {" ".intercalate (binders c.type)} | {deps.toList.map fun j => names[j]!} | {clash}"

/-- The constant a statement's conclusion is about, and the constant at the
head of its first proposition or value. -/
def heads (e : Expr) : Option (Name × Name) :=
  let rec concl : Expr → Expr
    | .forallE _ _ b _ => concl b
    | .mdata _ e => concl e
    | e => e
  let c := concl e
  match c.getAppFn with
  | .const n _ =>
    let a := if n == ``Eq then c.getAppArgs[1]? else c.getAppArgs[0]?
    let h := match (a.map (fun (x : Expr) => x.consumeMData.getAppFn) : Option Expr) with
      | some (.const m _) => m
      | _ => .anonymous
    some (n, h)
  | _ => none

open Meta in
/-- For one member of each group: the theorems of Lean's library that give the
statement, its premises discharged by the statement's own. -/
def instances : MetaM Unit := do
  let old ← oldNames
  let env ← getEnv
  let same ← repeated false
  let names := env.header.moduleNames
  let mut core : Std.HashMap Name (Array (Name × Name)) := {}
  let mut groups : Std.HashMap Expr (Array Name) := {}
  let mut order : Array Expr := #[]
  for h : i in [0:names.size] do
    let lib := (`Init).isPrefixOf names[i] || (`Std).isPrefixOf names[i]
    let own := (`Whitefoot).isPrefixOf names[i]
    unless lib || own do continue
    for n in env.header.moduleData[i]!.constNames do
      let some (.thmInfo t) := env.find? n | continue
      if (privateToUserName n).isInternalDetail || old.contains n.toString then continue
      if lib then
        if isPrivateName n || Lean.Linter.isDeprecated env n then continue
        if let some (a, b) := heads t.type then core := core.insert a ((core.getD a #[]).push (b, n))
      else
        let some _ ← findDeclarationRanges? n | continue
        let k := key env same (.thmInfo t)
        unless groups.contains k do order := order.push k
        groups := groups.insert k ((groups.getD k #[]).push n)
  for k in order do
    let g := groups.getD k #[]
    if g.size < 2 then continue
    let c ← getConstInfo g[0]!
    let found ← forallTelescope c.type fun xs target => do
      let some (a, b) := heads target | return #[]
      let mut out : Array Name := #[]
      for (b', n) in core.getD a #[] do
        unless b' == b || b' == .anonymous do continue
        let ok ← withoutModifyingState do
          try
            withReducible do
              let ci ← getConstInfo n
              let us ← mkFreshLevelMVars ci.levelParams.length
              let (ms, bis, concl) ← forallMetaTelescope (ci.type.instantiateLevelParams ci.levelParams us)
              unless ← isDefEq concl target do return false
              for m in ms, bi in bis do
                if ← m.mvarId!.isAssigned then continue
                unless bi.isInstImplicit || (← isProp (← inferType m)) do continue
                let ty ← instantiateMVars (← inferType m)
                if bi.isInstImplicit then
                  let some v ← synthInstance? ty | return false
                  unless ← isDefEq m v do return false
                else
                  let mut hit := false
                  for x in xs do
                    if ← isDefEq (← inferType x) ty then
                      if ← isDefEq m x then hit := true; break
                  unless hit do return false
              for m in ms do
                unless ← m.mvarId!.isAssigned do return false
              return true
          catch _ => return false
        if ok then out := out.push n
      return out
    IO.println s!"OWN {g.toList.map privateToUserName} | {found.toList}"

open Meta in
/-- The theorems that another theorem of the same directory gives at once: its
conclusion unified with theirs, its premises discharged by their own. -/
def special : MetaM Unit := do
  let old ← oldNames
  let env ← getEnv
  let same : Std.HashMap Name Name := {}
  let names := env.header.moduleNames
  let area := fun (m : Name) => m.components[1]?.getD .anonymous
  let mut trees : Std.HashMap Name (DiscrTree (Name × Nat)) := {}
  let mut all : Array (Nat × Name) := #[]
  for h : i in [0:names.size] do
    unless (`Whitefoot).isPrefixOf names[i] do continue
    for n in env.header.moduleData[i]!.constNames do
      let some (.thmInfo t) := env.find? n | continue
      let some _ ← findDeclarationRanges? n | continue
      if (privateToUserName n).isInternalDetail || old.contains n.toString then continue
      all := all.push (i, n)
      let a := area names[i]
      let tree := trees.getD a {}
      trees := trees.erase a
      let tree ← try
          withReducible do
            let (_, _, concl) ← forallMetaTelescope t.type
            if concl.getAppFn.isMVar then pure tree else tree.insert concl (n, i)
        catch _ => pure tree
      trees := trees.insert a tree
  let mut count := 0
  for (i, n) in all do
    let some (.thmInfo t) := env.find? n | continue
    let some tree := trees[area names[i]!]? | continue
    let some r ← findDeclarationRanges? n | continue
    let lines := r.range.endPos.line - r.range.pos.line
    let used := t.value.getUsedConstantsAsSet
    let mine := key env same (.thmInfo t)
    let found ← try
      withReducible <| forallTelescope t.type fun xs target => do
        let mut out : Array Name := #[]
        for (g, _) in ← tree.getMatch target do
          if g == n || used.contains g then continue
          let some (.thmInfo u) := env.find? g | continue
          if u.value.getUsedConstantsAsSet.contains n then continue
          let ok ← withoutModifyingState do
            try
              let us ← mkFreshLevelMVars u.levelParams.length
              let (ms, bis, concl) ← forallMetaTelescope (u.type.instantiateLevelParams u.levelParams us)
              unless ← isDefEq concl target do return false
              for m in ms, bi in bis do
                if ← m.mvarId!.isAssigned then continue
                unless bi.isInstImplicit || (← isProp (← inferType m)) do continue
                let ty ← instantiateMVars (← inferType m)
                let mut hit := false
                for x in xs do
                  if ← isDefEq (← inferType x) ty then
                    if ← isDefEq m x then hit := true; break
                if !hit && bi.isInstImplicit then
                  if let some v ← synthInstance? ty then hit := ← isDefEq m v
                unless hit do return false
              for m in ms do
                unless ← m.mvarId!.isAssigned do return false
              return true
            catch _ => return false
          if ok then out := out.push g
        return out
    catch _ => pure #[]
    let found := found.filter fun g => match env.find? g with
      | some c => key env same c != mine
      | none => false
    if found.isEmpty then continue
    count := count + 1
    let shown := found.toList.map fun g =>
      s!"{(env.getModuleIdxFor? g).map (fun j => names[j.toNat]!)} {privateToUserName g}"
    IO.println s!"SPEC {lines} {names[i]!}:{r.range.pos.line} {privateToUserName n} <- {"; ".intercalate shown}"
  IO.println s!"SPEC-TOTAL {count} of {all.size}"

end Duplicates

open Lean in
#eval show CoreM Unit from do
  let mut ok := 0
  for l in ← IO.FS.lines "../.github/tmp-gone.txt" do
    let n := l.toName
    let r ← resolveGlobalName n
    if r.any (·.2.isEmpty) then ok := ok + 1 else IO.println s!"UNRESOLVED {l}"
  IO.println s!"RESOLVED {ok}"
#eval Duplicates.list
#eval Duplicates.instances
#eval Duplicates.special
