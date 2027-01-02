module

public import Whitefoot.StateProof.CallReads
public import Whitefoot.CallProof.WriteAssignments
public import Whitefoot.Effects

/-! # Keep both indices of a call's contribution [EFF-5, PAR-1] -/

@[expose] public section


namespace Kernel.CallProof

def argumentEffects (args : List CallArg) (i : Nat) : List CallEffect :=
    match (args[i]? : Option CallArg) with
    | some (.byValue move place offsets _) =>
      (place.toList.map fun p =>
          ({ arg := i, declared := none, access := { write := move, path := p } } : CallEffect)) ++
        offsets.map fun p =>
          ({ arg := i, declared := none, access := { write := false, path := p } } : CallEffect)
    | _ => []

/-- A value move precedes the offset reads contributed by this argument.
The argument number is distinct from its index among the effects. -/
theorem byValueWrite_at {args : List CallArg} {i : Nat} {p : CodePath}
    {offsets : List CodePath} {value : String}
    (atArg : args[i]? = some (.byValue true (some p) offsets value)) :
    (byValueEffects args)[(((List.range args.length).take i).flatMap (argumentEffects args)).length]? =
      some { arg := i, declared := none, access := ⟨true, p⟩ } := by
  have inRange := List.getElem?_range (List.getElem?_eq_some_iff.mp atArg).1
  apply flattened_at (argumentEffects args) inRange (h := 0)
  simp [argumentEffects, atArg]

/-- A declaration and actual path index pick the substituted access,
including its declared suffix, before the node's own accesses are added. -/
theorem substitutedWrite_at {T K : Type} {b : Boundary T K} {args : List CallArg}
    {r i h : Nat} {e : Entry} {ps : List CodePath} {path : CodePath}
    (row : b.row[r]? = some e) (write : e.cat = .writes)
    (param : b.params.findIdx? (·.name == e.root) = some i)
    (argument : args[i]? = some (.ref ps)) (chosen : ps[h]? = some path) :
    (b.substRow args)[(({ b with row := b.row.take r } : Boundary T K).substRow args).length + h]? =
      some ⟨i, ⟨true, { path with steps := path.steps ++ e.steps.map (substStep b args) }⟩,
        some e.steps⟩ := by
  unfold Boundary.substRow
  apply flattened_at _ row
  simp [param, argument, List.getElem?_map, chosen, write]

def callTarget (c : MemberCtx) (p : SPos) (fn : String) (args : List (String × Tree))
    (e : EffectEntry) (t : Option ResolvedPlace) : FootAccess SitePlace :=
  let u : Use := if e.writes then .write else .read
  match t with
  | some q =>
    match c.cellOf q with
    | some i =>
      if e.writes && (args.lookup e.param).any (c.passes p) then
        { c.access p u q with use := .callWrite i fn e.param }
      else c.access p u q
    | none => c.access p u q
  | none => { use := u, place := none }

def entryAccesses (c : MemberCtx) (p : SPos) (entry : Bool) (fn : String)
    (args : List (String × Tree)) (e : EffectEntry) : List (FootAccess SitePlace) :=
  let places := if e.below then [none] else
    ((args.lookup e.param).map (c.referredPlaces p entry)).getD [none]
  places.map (callTarget c p fn args e)

variable {c : MemberCtx} {p : SPos} {entry : Bool} {fn : String} {args : List (String × Tree)}
  {d : Tree} {i : Nat} {e : EffectEntry}

private theorem entry_at_call {h : Nat} {a : FootAccess SitePlace}
    (decl : c.src.fnDecl? fn = some d) (selected : (rowEntries d)[i]? = some e)
    (hit : (entryAccesses c p entry fn args e)[h]? = some a) :
    (c.calleeRow p entry fn args)[((rowEntries d).take i |>.flatMap
      (entryAccesses c p entry fn args)).length + h]? = some a := by
  rw [MemberCtx.calleeRow, decl]
  exact flattened_at (entryAccesses c p entry fn args) selected hit

theorem belowWrite_at (decl : c.src.fnDecl? fn = some d) (selected : (rowEntries d)[i]? = some e)
    (writes : e.writes = true) (below : e.below = true) :
    (c.calleeRow p entry fn args)[((rowEntries d).take i |>.flatMap
      (entryAccesses c p entry fn args)).length]? = some { use := .write, place := none } := by
  apply entry_at_call (h := 0) decl selected
  simp [entryAccesses, below, callTarget, writes]

theorem parameterWrite_at {arg : Tree} {h : Nat} {q : Option ResolvedPlace}
    (decl : c.src.fnDecl? fn = some d) (selected : (rowEntries d)[i]? = some e)
    (writes : e.writes = true) (whole : e.below = false)
    (argument : args.lookup e.param = some arg)
    (target : (c.referredPlaces p entry arg)[h]? = some q) :
    let a := callTarget c p fn args e q
    (c.calleeRow p entry fn args)[((rowEntries d).take i |>.flatMap
      (entryAccesses c p entry fn args)).length + h]? = some a ∧
    OrdinaryContribution c p a ∧ a.use.writes = true := by
  refine ⟨entry_at_call decl selected ?_, ?_⟩
  · simp [entryAccesses, whole, argument, List.getElem?_map, target]
  · unfold callTarget
    rw [writes]
    cases q with
    | none => exact ⟨.plain .write, rfl⟩
    | some q =>
      have ordinary := (target_flags c p (some q)).2
      dsimp only [regionAccess] at ordinary
      cases cell : c.cellOf q with
      | none =>
        simp only [cell, ite_true]
        exact ⟨.access .write q, ordinary⟩
      | some idx =>
        simp only [cell, ite_true, Bool.true_and]
        split
        · exact ⟨.called .write q idx fn e.param, rfl⟩
        · exact ⟨.access .write q, ordinary⟩

/-- A name lookup is justified at the supplied parameter number only
when another occurrence of the name cannot shadow the actual. -/
theorem linkedArgument_at {n arg : Tree} {decl : LinkedDecl} {param : String}
    {mode : PassMode} {ty : Ty} {label : Option String}
    (names : ((linkedArgs decl n).map (·.1)).Nodup)
    (paramAt : decl.params[i]? = some (param, mode, ty))
    (argAt : (callArgs n.kids)[i]? = some (label, arg)) :
    (linkedArgs decl n).lookup param = some arg := by
  apply StateProof.CallReads.lookup_of_mem names
  apply List.mem_of_getElem? (i := i)
  have pair : (decl.params.zip (callArgs n.kids))[i]? = some ((param, mode, ty), (label, arg)) :=
    List.getElem?_zip_eq_some.mpr ⟨paramAt, argAt⟩
  rw [linkedArgs, List.getElem?_map, pair]
  rfl

theorem namedArgument_at {kids : List Tree} {g : SourceFn} {param : String}
    {arg : Tree} {label : Option String}
    (names : ((namedArgs g kids).map (·.1)).Nodup)
    (paramAt : g.params[i]? = some param)
    (argAt : (callArgs kids)[i]? = some (label, arg)) :
    (namedArgs g kids).lookup (label.getD param) = some arg := by
  apply StateProof.CallReads.lookup_of_mem names
  apply List.mem_of_getElem? (i := i)
  have pair : ((callArgs kids).zip g.params)[i]? = some ((label, arg), param) :=
    List.getElem?_zip_eq_some.mpr ⟨argAt, paramAt⟩
  rw [namedArgs, List.getElem?_map, pair]
  rfl

def ownCallEntries (kids : List Tree) :=
  kindsAt (ownKinds .function (.node "call" kids)) unplaced

private theorem after_own {α : Type} {a : α} {xs : List α}
    (prefixEntries suffixEntries : List α) (hit : xs[i]? = some a) :
    (prefixEntries ++ xs ++ suffixEntries)[prefixEntries.length + i]? = some a := by
  rw [List.append_assoc, List.getElem?_append_right (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hit).1]
  exact hit

private theorem left_at {α : Type} {xs : List α} {a : α} (ys : List α) (hit : xs[i]? = some a) :
    (xs ++ ys)[i]? = some a := by
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hit).1]
  exact hit

theorem callTree_at {kids : List Tree} {g : SourceFn} {fuel : Nat} {a : FootAccess SitePlace}
    (resolve : resolveCall c.prm c.src (.node "call" kids) = .function fn)
    (source : c.src.fn? fn = some g)
    (effect : (c.calleeRow p entry fn (namedArgs g kids))[i]? = some a) :
    (c.treeAccesses p (fuel+1) entry (.node "call" kids))[(ownCallEntries kids).length + i]? = some a := by
  unfold MemberCtx.treeAccesses
  simp only [show isProofNode "call" = false from rfl, show ("call" == "atom") = false from rfl,
    beq_self_eq_true, Bool.false_eq_true, ite_false, ite_true, resolve, calleeClass?, source]
  exact after_own _ _ (left_at _ (left_at _ effect))

theorem linkedTree_at {kids : List Tree} {fuel : Nat} {a : FootAccess SitePlace}
    (resolve : resolveCall c.prm c.src (.node "call" kids) = .external fn)
    (effect : (c.linkedRow p entry (.node "call" kids))[i]? = some a) :
    (c.treeAccesses p (fuel+1) entry (.node "call" kids))[(ownCallEntries kids).length + i]? = some a := by
  unfold MemberCtx.treeAccesses
  simp only [show isProofNode "call" = false from rfl, show ("call" == "atom") = false from rfl,
    beq_self_eq_true, Bool.false_eq_true, ite_false, ite_true, resolve, calleeClass?]
  exact after_own _ _ (left_at _ effect)

/-- The statement itself has no accesses. Its trailing token adds
none, so an index inside the call is unchanged at statement level. -/
private theorem callStatement_at {kids : List Tree} {semi : Tok} {a : FootAccess SitePlace}
    (hit : ∀ fuel, (c.treeAccesses p (fuel+1) true (.node "call" kids))[i]? = some a) :
    (c.plainAccesses p (.node "expr_stmt" [.node "call" kids, .leaf semi]))[i]? = some a := by
  let stmt := Tree.node "expr_stmt" [.node "call" kids, .leaf semi]
  let n := stmt.tokens.length * 128 + 126
  have fuel : (stmt.tokens.length + 1) * 128 = n + 1 + 1 := by unfold n; omega
  unfold MemberCtx.plainAccesses
  rw [fuel]
  change (c.treeAccesses p (n+1) true (.node "call" kids) ++ [])[i]? = some a
  rw [List.append_nil]
  exact hit n

def linkedIndex (ctx : MemberCtx) (pos : SPos) (before : List SPos) (kids : List Tree)
    (decl : LinkedDecl) (number operand : Nat) : Nat :=
  (before.flatMap ctx.statementAccesses).length + ((ownCallEntries kids).length +
    (((decl.effects.take number).flatMap
      (effectAccesses ctx pos true (linkedArgs decl (.node "call" kids)))).length + operand))

-- The declaration number and operand position determine the view ordinal.
theorem linkedView_at {kids : List Tree} {semi : Tok}
    {before after : List SPos} {d : LinkedDecl} {name : String} {r : RowRegion}
    {j h : Nat} {arg : Tree} {q : Option ResolvedPlace} {label : Option String}
    {mode : PassMode} {ty : Ty}
    (positions : c.member.positions c.f = before ++ p :: after)
    (stmt : c.stmt? p = some (.node "expr_stmt" [.node "call" kids, .leaf semi]))
    (resolve : resolveCall c.prm c.src (.node "call" kids) = .external fn)
    (inst : c.linkedAt? (.node "call" kids) = some d)
    (decl : d.effects[i]? = some (true, name, r))
    (names : ((linkedArgs d (.node "call" kids)).map (·.1)).Nodup)
    (param : d.params[j]? = some (name, mode, ty))
    (actual : (callArgs kids)[j]? = some (label, arg))
    (operand : (c.referredPlaces p true arg)[h]? = some q) :
    ∃ u, c.view.accesses[linkedIndex c p before kids d i h]? = some u ∧
      u.place = (regionAccess c p .write (q.bind (c.selectedRegion r))).place ∧
      u.own = (regionAccess c p .write (q.bind (c.selectedRegion r))).own ∧
      u.defines = false ∧ u.use.writes = true := by
  have argAt := linkedArgument_at names param actual
  have effect := linkedTarget_at inst decl argAt operand
  have raw := callStatement_at (semi := semi) (fun fuel => linkedTree_at (fuel := fuel) resolve effect)
  obtain ⟨u, at_, place, own, flag, mode⟩ := statement_entry_at positions stmt raw
  obtain ⟨ordinary, write⟩ := target_flags c p (q.bind (c.selectedRegion r))
  exact ⟨u, at_, place, own, flag.trans ordinary, mode.trans write⟩

def functionIndex (ctx : MemberCtx) (pos : SPos) (before : List SPos) (kids : List Tree)
    (name : String) (g : SourceFn) (decl : Tree) (number operand : Nat) : Nat :=
  (before.flatMap ctx.statementAccesses).length + ((ownCallEntries kids).length +
    ((((rowEntries decl).take number).flatMap
      (entryAccesses ctx pos true name (namedArgs g kids))).length + operand))

theorem functionView_at
    {kids : List Tree} {semi : Tok} {before after : List SPos} {g : SourceFn}
    {param : String} {arg : Tree} {label : Option String} {j h : Nat}
    {q : Option ResolvedPlace}
    (positions : c.member.positions c.f = before ++ p :: after)
    (stmt : c.stmt? p = some (.node "expr_stmt" [.node "call" kids, .leaf semi]))
    (resolve : resolveCall c.prm c.src (.node "call" kids) = .function fn)
    (source : c.src.fn? fn = some g) (decl : c.src.fnDecl? fn = some d)
    (selected : (rowEntries d)[i]? = some e) (writes : e.writes = true)
    (whole : e.below = false)
    (names : ((namedArgs g kids).map (·.1)).Nodup)
    (formal : g.params[j]? = some param) (actual : (callArgs kids)[j]? = some (label, arg))
    (name : label.getD param = e.param)
    (operand : (c.referredPlaces p true arg)[h]? = some q) :
    let a := callTarget c p fn (namedArgs g kids) e q
    ∃ u, c.view.accesses[functionIndex c p before kids fn g d i h]? = some u ∧
      u.place = a.place ∧ u.own = a.own ∧ u.defines = false ∧ u.use.writes = true := by
  have argAt := namedArgument_at names formal actual
  rw [name] at argAt
  obtain ⟨effect, ordinary, mode⟩ := parameterWrite_at decl selected writes whole argAt operand
  have raw := callStatement_at (semi := semi) (fun fuel => callTree_at (fuel := fuel) resolve source effect)
  obtain ⟨u, at_, place, own, flag, writesAt⟩ := statement_entry_at positions stmt raw
  exact ⟨u, at_, place, own, flag.trans ordinary.nondefining, writesAt.trans mode⟩

/-- Productions with no access of their own whose children the footprint
visits in the same position. A return visits its later children in
another position and is not a statement of a member. -/
def passesThrough (prod : String) : Bool :=
  !isProofNode prod && !(prod == "atom") && !(prod == "call") && !(prod == "set_stmt") &&
    !(prod == "ordinary_let_rhs") && !(prod == "value_match") && !(prod == "match_stmt") &&
    !(prod == "value_if") && !(prod == "if_stmt") && !(prod == "for_stmt") && !(prod == "return_stmt")

/-- The nodes which nest statements and whose own children, a condition,
a scrutinee or a range, the footprint visits in the same position. -/
def visitsHead (prod : String) : Bool :=
  prod == "value_match" || prod == "match_stmt" || prod == "value_if" || prod == "if_stmt" ||
    prod == "for_stmt"

/-- The children whose evaluation adds to the footprint of their parent.
The target of an assignment is a separate contribution. The statements a
node nests are among its children, and `isNested` leaves them out. -/
def evaluatedChildren (c : MemberCtx) (p : SPos) (prod : String) (kids : List Tree) : List Tree :=
  if passesThrough prod then kids
  else if prod == "ordinary_let_rhs" then kids
  else if prod == "set_stmt" then kids.drop 2
  else if prod == "call" then
    match resolveCall c.prm c.src (.node prod kids) with
    | .function _ => c.evaluatedKids p kids
    | _ => kids
  else if visitsHead prod then kids
  else []

/-- `leaf` is evaluated `depth` levels below the root. -/
inductive Evaluated (c : MemberCtx) (p : SPos) (leaf : Tree) : Nat → Tree → Prop
  | here : Evaluated c p leaf 0 leaf
  | child {depth : Nat} {prod : String} {kids : List Tree} {k : Tree}
      (listed : k ∈ evaluatedChildren c p prod kids) (same : isNested prod k = false)
      (below : Evaluated c p leaf depth k) : Evaluated c p leaf (depth + 1) (.node prod kids)

private theorem child_access {n : Nat} {prod : String} {kids : List Tree} {k : Tree}
    {a : FootAccess SitePlace} (child : k ∈ evaluatedChildren c p prod kids)
    (same : isNested prod k = false) (inner : a ∈ c.treeAccesses p n entry k) :
    a ∈ c.treeAccesses p (n + 1) entry (.node prod kids) := by
  have visited : ∀ ks : List Tree, k ∈ ks →
      a ∈ ks.flatMap fun k => if isNested prod k then [] else c.treeAccesses p n entry k :=
    fun ks mem => List.mem_flatMap.mpr
      ⟨k, mem, by simpa only [same, Bool.false_eq_true, ite_false] using inner⟩
  unfold evaluatedChildren at child
  split at child
  · rename_i plain
    simp only [passesThrough, Bool.and_eq_true, Bool.not_eq_true'] at plain
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨proof, atom⟩, call⟩, set⟩, bound⟩, chosen⟩, matched⟩, valueIf⟩, ifs⟩, loop⟩, ret⟩ := plain
    unfold MemberCtx.treeAccesses
    simp only [proof, atom, call, set, bound, chosen, matched, valueIf, ifs, loop, ret,
      Bool.or_false, Bool.false_eq_true, ite_false]
    split
    · exact visited _ child
    · exact List.mem_append_right _ (visited _ child)
  split at child
  · rename_i eq
    obtain rfl := eq_of_beq eq
    unfold MemberCtx.treeAccesses
    simp only [show isProofNode "ordinary_let_rhs" = false from rfl,
      show ("ordinary_let_rhs" == "atom") = false from rfl,
      show ("ordinary_let_rhs" == "call") = false from rfl,
      show ("ordinary_let_rhs" == "set_stmt") = false from rfl,
      beq_self_eq_true, Bool.false_eq_true, ite_false, ite_true]
    exact List.mem_append_right _ (visited _ child)
  split at child
  · rename_i eq
    obtain rfl := eq_of_beq eq
    match kids, child with
    | [], child => simp at child
    | [_], child => simp at child
    | s :: t :: rest, child =>
      unfold MemberCtx.treeAccesses
      simp only [show isProofNode "set_stmt" = false from rfl,
        show ("set_stmt" == "atom") = false from rfl, show ("set_stmt" == "call") = false from rfl,
        beq_self_eq_true, Bool.false_eq_true, ite_false, ite_true]
      exact List.mem_append_right _ (visited rest child)
  split at child
  · rename_i eq
    obtain rfl := eq_of_beq eq
    unfold MemberCtx.treeAccesses
    simp only [show isProofNode "call" = false from rfl, show ("call" == "atom") = false from rfl,
      beq_self_eq_true, Bool.false_eq_true, ite_false, ite_true]
    refine List.mem_append_right _ (visited _ ?_)
    cases resolved : resolveCall c.prm c.src (.node "call" kids) <;>
      simp only [resolved] at child ⊢ <;> exact child
  split at child
  · rename_i heads
    simp only [visitsHead, Bool.or_eq_true, beq_iff_eq] at heads
    have proof : isProofNode prod = false := by
      rcases heads with (((rfl | rfl) | rfl) | rfl) | rfl <;> rfl
    rcases heads with (((rfl | rfl) | rfl) | rfl) | rfl <;>
      (unfold MemberCtx.treeAccesses
       simp only [proof, String.reduceBEq, Bool.or_false, Bool.or_true, Bool.false_eq_true, ↓reduceIte]
       first
       | exact List.mem_append_right _ (visited _ child)
       | exact visited _ child)
  · exact absurd child List.not_mem_nil

theorem Evaluated.mem {depth n : Nat} {root leaf : Tree} {a : FootAccess SitePlace}
    (path : Evaluated c p leaf depth root) :
    a ∈ c.treeAccesses p n entry leaf → a ∈ c.treeAccesses p (n + depth) entry root := by
  induction path with
  | here => exact id
  | child listed same _ ih => exact fun hit => child_access listed same (ih hit)

/-- How the statement which has a write of the footprint makes it when it
runs: it writes its own target or bindings, consumes an operand, or passes
a reference for a declared parameter, or calls a function whose row names
the write by no parameter. -/
inductive WriteManner where
  | own
  | consumed
  | passed (param : String)
  | inside
  deriving DecidableEq, Repr

/-- The write of one expression node, before its enclosing statement. -/
inductive TreeWrite (ctx : MemberCtx) (pos : SPos) : Tree → WriteManner → Option ResolvedPlace → Prop
  | moved {m : Tok} {t : Tree} {h : Nat} {q : Option ResolvedPlace}
      (kind : ownKinds .function (.node "atom" [.leaf m, t]) = some [.write])
      (whole : t.kids.length = 1) (operand : (ctx.placesAt pos t true)[h]? = some q) :
      TreeWrite ctx pos (.node "atom" [.leaf m, t]) .consumed q
  | part {m : Tok} {t : Tree}
      (kind : ownKinds .function (.node "atom" [.leaf m, t]) = some [.write])
      (projected : t.kids.length ≠ 1) : TreeWrite ctx pos (.node "atom" [.leaf m, t]) .consumed none
  | linked {kids : List Tree} {fn : String} {decl : LinkedDecl} {name : String} {r : RowRegion}
      {number j h : Nat} {arg : Tree} {q : Option ResolvedPlace} {label : Option String}
      {mode : PassMode} {ty : Ty}
      (resolve : resolveCall ctx.prm ctx.src (.node "call" kids) = .external fn)
      (inst : ctx.linkedAt? (.node "call" kids) = some decl)
      (effect : decl.effects[number]? = some (true, name, r))
      (names : ((linkedArgs decl (.node "call" kids)).map (·.1)).Nodup)
      (param : decl.params[j]? = some (name, mode, ty))
      (actual : (callArgs kids)[j]? = some (label, arg))
      (operand : (ctx.referredPlaces pos true arg)[h]? = some q) :
      TreeWrite ctx pos (.node "call" kids) (.passed name) (q.bind (ctx.selectedRegion r))
  | ordinary {kids : List Tree} {fn : String} {g : SourceFn} {d : Tree} {e : EffectEntry}
      {number j h : Nat} {param : String} {label : Option String} {arg : Tree}
      {q : Option ResolvedPlace}
      (resolve : resolveCall ctx.prm ctx.src (.node "call" kids) = .function fn)
      (source : ctx.src.fn? fn = some g) (decl : ctx.src.fnDecl? fn = some d)
      (selected : (rowEntries d)[number]? = some e) (writes : e.writes = true)
      (whole : e.below = false) (names : ((namedArgs g kids).map (·.1)).Nodup)
      (formal : g.params[j]? = some param) (actual : (callArgs kids)[j]? = some (label, arg))
      (name : label.getD param = e.param)
      (operand : (ctx.referredPlaces pos true arg)[h]? = some q) :
      TreeWrite ctx pos (.node "call" kids) (.passed e.param) q
  | unresolved {kids : List Tree} {fn : String} {g : SourceFn} {d : Tree} {e : EffectEntry}
      {number : Nat}
      (resolve : resolveCall ctx.prm ctx.src (.node "call" kids) = .function fn)
      (source : ctx.src.fn? fn = some g) (decl : ctx.src.fnDecl? fn = some d)
      (selected : (rowEntries d)[number]? = some e) (writes : e.writes = true)
      (below : e.below = true) : TreeWrite ctx pos (.node "call" kids) .inside none
  /-- The footprint resolves neither operand of an exchange. -/
  | exchanged {kids : List Tree} {ks : List AccessKind}
      (resolve : resolveCall ctx.prm ctx.src (.node "call" kids) = .exchange)
      (kinds : ownKinds .exchange (.node "call" kids) = some ks) (writes : AccessKind.write ∈ ks) :
      TreeWrite ctx pos (.node "call" kids) .own none
  /-- The binders of a result list, of a destructuring and of a propagation
  have no place in the footprint. -/
  | unplaced {prod : String} {kids : List Tree} {form : String × String} {ks : List AccessKind}
      (plain : passesThrough prod = true) (formed : formOf (.node prod kids) = some form)
      (kinds : ownKinds .function (.node prod kids) = some ks) (writes : AccessKind.write ∈ ks) :
      TreeWrite ctx pos (.node prod kids) .own none

/-- Source data before footprint construction. A suffix which the
callee row cannot resolve has its own route and no guessed place. -/
inductive WriteSyntax (ctx : MemberCtx) (pos : SPos) : Tree → WriteManner → Option ResolvedPlace → Prop
  | assignment {s target : Tree} {rest : List Tree} {h : Nat} {q : Option ResolvedPlace}
      (kind : ownKinds .function (.node "set_stmt" (s :: target :: rest)) = some [.write])
      (operand : (ctx.placesAt pos target
        (!callsOut ctx.prm ctx.src (.node "set_stmt" (s :: target :: rest))))[h]? = some q) :
      WriteSyntax ctx pos (.node "set_stmt" (s :: target :: rest)) .own q
  | linked {kids : List Tree} {semi : Tok} {fn : String} {decl : LinkedDecl}
      {name : String} {r : RowRegion} {number j h : Nat} {arg : Tree} {q : Option ResolvedPlace}
      {label : Option String} {mode : PassMode} {ty : Ty}
      (resolve : resolveCall ctx.prm ctx.src (.node "call" kids) = .external fn)
      (inst : ctx.linkedAt? (.node "call" kids) = some decl)
      (effect : decl.effects[number]? = some (true, name, r))
      (names : ((linkedArgs decl (.node "call" kids)).map (·.1)).Nodup)
      (param : decl.params[j]? = some (name, mode, ty))
      (actual : (callArgs kids)[j]? = some (label, arg))
      (operand : (ctx.referredPlaces pos true arg)[h]? = some q) :
      WriteSyntax ctx pos (.node "expr_stmt" [.node "call" kids, .leaf semi]) (.passed name)
        (q.bind (ctx.selectedRegion r))
  | ordinary {kids : List Tree} {semi : Tok} {fn : String} {g : SourceFn}
      {d : Tree} {e : EffectEntry} {number j h : Nat} {param : String} {label : Option String}
      {arg : Tree} {q : Option ResolvedPlace}
      (resolve : resolveCall ctx.prm ctx.src (.node "call" kids) = .function fn)
      (source : ctx.src.fn? fn = some g) (decl : ctx.src.fnDecl? fn = some d)
      (selected : (rowEntries d)[number]? = some e) (writes : e.writes = true)
      (whole : e.below = false)
      (names : ((namedArgs g kids).map (·.1)).Nodup)
      (formal : g.params[j]? = some param) (actual : (callArgs kids)[j]? = some (label, arg))
      (name : label.getD param = e.param)
      (operand : (ctx.referredPlaces pos true arg)[h]? = some q) :
      WriteSyntax ctx pos (.node "expr_stmt" [.node "call" kids, .leaf semi]) (.passed e.param) q
  | unresolved {kids : List Tree} {semi : Tok} {fn : String} {g : SourceFn}
      {d : Tree} {e : EffectEntry} {number : Nat}
      (resolve : resolveCall ctx.prm ctx.src (.node "call" kids) = .function fn)
      (source : ctx.src.fn? fn = some g) (decl : ctx.src.fnDecl? fn = some d)
      (selected : (rowEntries d)[number]? = some e) (writes : e.writes = true)
      (below : e.below = true) :
      WriteSyntax ctx pos (.node "expr_stmt" [.node "call" kids, .leaf semi]) .inside none
  | nested {stmt leaf : Tree} {depth : Nat} {how : WriteManner} {q : Option ResolvedPlace}
      (path : Evaluated ctx pos leaf depth stmt) (bound : depth < (stmt.tokens.length + 1) * 128)
      (write : TreeWrite ctx pos leaf how q) : WriteSyntax ctx pos stmt how q

private theorem call_fields {q : Option ResolvedPlace} (writes : e.writes = true) :
    (callTarget c p fn args e q).place = (regionAccess c p .write q).place ∧
    (callTarget c p fn args e q).own = (regionAccess c p .write q).own := by
  unfold callTarget
  rw [writes]
  cases q with
  | none => exact ⟨rfl, rfl⟩
  | some r =>
    cases cell : c.cellOf r with
    | none =>
      simp only [cell, ite_true]
      exact ⟨rfl, rfl⟩
    | some idx =>
      simp only [cell, ite_true, Bool.true_and]
      split <;> exact ⟨rfl, rfl⟩

/-- The unresolved entries of a node whose row has a write. -/
private theorem unplaced_write {ks : List AccessKind} (writes : AccessKind.write ∈ ks) :
    ({ use := .write, place := none } : FootAccess SitePlace) ∈ kindsAt (some ks) unplaced := by
  show _ ∈ ks.flatMap unplaced
  exact List.mem_flatMap.mpr ⟨AccessKind.write, writes, List.mem_singleton.mpr rfl⟩

private theorem exchange_mem {kids : List Tree} {ks : List AccessKind} {fuel : Nat}
    (resolve : resolveCall c.prm c.src (.node "call" kids) = .exchange)
    (kinds : ownKinds .exchange (.node "call" kids) = some ks) (writes : AccessKind.write ∈ ks) :
    ({ use := .write, place := none } : FootAccess SitePlace) ∈ c.treeAccesses p (fuel + 1) entry (.node "call" kids) := by
  unfold MemberCtx.treeAccesses
  simp only [show isProofNode "call" = false from rfl, show ("call" == "atom") = false from rfl,
    beq_self_eq_true, Bool.false_eq_true, ite_false, ite_true, resolve, calleeClass?, kinds]
  exact List.mem_append_left _ (List.mem_append_left _ (unplaced_write writes))

private theorem unplaced_mem {prod : String} {kids : List Tree} {form : String × String}
    {ks : List AccessKind} {fuel : Nat} (plain : passesThrough prod = true)
    (formed : formOf (.node prod kids) = some form)
    (kinds : ownKinds .function (.node prod kids) = some ks) (writes : AccessKind.write ∈ ks) :
    ({ use := .write, place := none } : FootAccess SitePlace) ∈ c.treeAccesses p (fuel + 1) entry (.node prod kids) := by
  simp only [passesThrough, Bool.and_eq_true, Bool.not_eq_true'] at plain
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨proof, atom⟩, call⟩, set⟩, bound⟩, chosen⟩, matched⟩, valueIf⟩, ifs⟩, loop⟩, ret⟩ := plain
  unfold MemberCtx.treeAccesses
  simp only [proof, atom, call, set, bound, chosen, matched, valueIf, ifs, loop, ret, formed, kinds,
    Bool.or_false, Bool.false_eq_true, ite_false]
  exact List.mem_append_left _ (unplaced_write writes)

theorem TreeWrite.mem {leaf : Tree} {how : WriteManner} {q : Option ResolvedPlace}
    (write : TreeWrite c p leaf how q)
    (fuel : Nat) : ∃ a ∈ c.treeAccesses p (fuel + 1) true leaf,
      a.place = (regionAccess c p .write q).place ∧ a.own = (regionAccess c p .write q).own ∧
      a.defines = false ∧ a.use.writes = true := by
  cases write with
  | moved kind whole operand =>
    exact ⟨_, List.mem_of_getElem? (move_whole_at kind whole operand), rfl, rfl, target_flags c p _⟩
  | part kind projected =>
    exact ⟨_, List.mem_of_getElem? (move_part_at kind projected), rfl, rfl, rfl, rfl⟩
  | linked resolve inst effect names param actual operand =>
    have row := linkedTarget_at inst effect (linkedArgument_at names param actual) operand
    exact ⟨_, List.mem_of_getElem? (linkedTree_at resolve row), rfl, rfl, target_flags c p _⟩
  | ordinary resolve source decl selected writes whole names formal actual name operand =>
    have arg := namedArgument_at names formal actual
    rw [name] at arg
    obtain ⟨row, plain, mode⟩ := parameterWrite_at decl selected writes whole arg operand
    exact ⟨_, List.mem_of_getElem? (callTree_at resolve source row), (call_fields writes).1,
      (call_fields writes).2, plain.nondefining, mode⟩
  | unresolved resolve source decl selected writes below =>
    exact ⟨_, List.mem_of_getElem? (callTree_at resolve source (belowWrite_at decl selected writes below)),
      rfl, rfl, rfl, rfl⟩
  | exchanged resolve kinds writes => exact ⟨_, exchange_mem resolve kinds writes, rfl, rfl, rfl, rfl⟩
  | unplaced plain formed kinds writes => exact ⟨_, unplaced_mem plain formed kinds writes, rfl, rfl, rfl, rfl⟩

/-- The statement's footprint reaches every evaluated expression, so an
operand moved into the call of an initializer has its own entry. -/
theorem nestedWrite_at {stmt leaf : Tree} {depth : Nat} {how : WriteManner} {q : Option ResolvedPlace}
    (path : Evaluated c p leaf depth stmt) (bound : depth < (stmt.tokens.length + 1) * 128)
    (write : TreeWrite c p leaf how q) :
    ∃ (index : Nat) (a : FootAccess SitePlace), (c.plainAccesses p stmt)[index]? = some a ∧
      a.place = (regionAccess c p .write q).place ∧ a.own = (regionAccess c p .write q).own ∧
      a.defines = false ∧ a.use.writes = true := by
  obtain ⟨n, eq⟩ : ∃ n, (stmt.tokens.length + 1) * 128 = n + 1 + depth :=
    ⟨(stmt.tokens.length + 1) * 128 - depth - 1, by omega⟩
  obtain ⟨a, mem, facts⟩ := write.mem n
  have raw : a ∈ c.plainAccesses p stmt := by
    unfold MemberCtx.plainAccesses
    rw [eq]
    exact path.mem mem
  obtain ⟨index, hit⟩ := List.getElem?_of_mem raw
  exact ⟨index, a, hit, facts⟩

theorem WriteSyntax.in_view {before after : List SPos} {stmt : Tree} {how : WriteManner}
    {q : Option ResolvedPlace} (route : WriteSyntax c p stmt how q)
    (positions : c.member.positions c.f = before ++ p :: after)
    (lookup : c.stmt? p = some stmt) :
    ∃ index u, c.view.accesses[(before.flatMap c.statementAccesses).length + index]? = some u ∧
      u.place = (regionAccess c p .write q).place ∧ u.own = (regionAccess c p .write q).own ∧
      u.defines = false ∧ u.use.writes = true := by
  cases route with
  | assignment kind operand => exact ⟨_, set_view_at positions lookup kind operand⟩
  | linked resolve inst effect names param actual operand =>
    exact ⟨_, linkedView_at positions lookup resolve inst effect names param actual operand⟩
  | ordinary resolve source decl selected writes whole names formal actual name operand =>
    obtain ⟨u, at_, place, owner, flag, mode⟩ :=
      functionView_at positions lookup resolve source decl selected writes whole names formal actual name operand
    exact ⟨_, u, at_, place.trans (call_fields writes).1, owner.trans (call_fields writes).2, flag, mode⟩
  | @unresolved kids semi name g tree effect number resolve source decl selected writes below =>
    have row := belowWrite_at (p := p) (entry := true) (args := namedArgs g kids) decl selected writes below
    have raw := callStatement_at (semi := semi) (fun fuel => callTree_at (fuel := fuel) resolve source row)
    obtain ⟨u, at_, place, owner, flag, mode⟩ := statement_entry_at positions lookup raw
    exact ⟨_, u, at_, place, owner, flag, mode⟩
  | nested path bound write =>
    obtain ⟨index, a, raw, place, own, flag, mode⟩ := nestedWrite_at path bound write
    obtain ⟨u, at_, samePlace, sameOwn, sameFlag, sameMode⟩ := statement_entry_at positions lookup raw
    exact ⟨index, u, at_, samePlace.trans place, sameOwn.trans own, sameFlag.trans flag, sameMode.trans mode⟩

#print axioms WriteSyntax.in_view
#print axioms nestedWrite_at

#print axioms functionView_at
#print axioms linkedView_at

#print axioms linkedArgument_at
#print axioms namedArgument_at
#print axioms callTree_at
#print axioms linkedTree_at
#print axioms byValueWrite_at
#print axioms substitutedWrite_at
#print axioms belowWrite_at
#print axioms parameterWrite_at

end Kernel.CallProof
