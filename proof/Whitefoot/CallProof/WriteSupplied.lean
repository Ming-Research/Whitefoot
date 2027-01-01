module

public import Whitefoot.CallProof.AccessCauses
public import Whitefoot.CallProof.WriteCalls
public import Whitefoot.DescribeProof.EntryArguments

/-! # Keep the supplied row entry alongside the indexed operation [PAR-1] -/

@[expose] public section


namespace Kernel.CallProof

open StateProof DescribeProof.EntryArguments

/-- The writing branch of the supplied comparison. In particular a
descriptor dependency cannot stand for a declared length write. -/
def writingPart (part : ComparedPart) (q : Place) : Bool :=
  part.declared.isSome && !part.support && !part.contractRead && !part.descriptor &&
    part.writes && part.place.covers q

variable {T P K : Type} [PointReading P] [DecidableEq T] [TypeSys T] [ContractReads K]
  {r : Realization T P} {m : Machine P} {fr : Frame P} {fn : String} {i : Nat}
  {o : OverlapAt T} {v : Valuation} {actual : Boundary T K} {site : CallSite}
  {ch : String → CodePath} {targets : String → Option Sel}

/-- Preserve the particular declaration used by the non-contract arm
of located_effect. No choice from projected node contributions is needed. -/
theorem supplied_write_source
    (paths : DirectPaths r m fr fn i site actual o v ch targets)
    {part : ComparedPart} (origin : EntryApart.ArgumentOrigin actual o v m.store targets part)
    {a : Access} (permitted : writingPart part a.place = true) :
    ∃ region en j ps h rowIndex,
      part.declared = some region ∧ actual.row[rowIndex]? = some en ∧
      en.root = part.argument ∧ writtenAs region en.steps = true ∧ en.cat = .writes ∧
      actual.params.findIdx? (·.name == en.root) = some j ∧ site.args[j]? = some (.ref ps) ∧
      ps[h]? = some (ch en.root) ∧ part.place.covers a.place = true ∧
      let effect : CallEffect := ⟨j, ⟨true, { ch en.root with
        steps := (ch en.root).steps ++ en.steps.map (substStep actual site.args) }⟩, some en.steps⟩
      (actual.substRow site.args)[(({ actual with row := actual.row.take rowIndex } : Boundary T K).substRow
        site.args).length + h]? = some effect ∧ Located r m fr fn i o v ch targets part effect := by
  simp only [writingPart, Bool.and_eq_true, Bool.not_eq_true'] at permitted
  obtain ⟨⟨⟨⟨⟨_, _⟩, clause⟩, ordinary⟩, written⟩, covers⟩ := permitted
  obtain ⟨x, ss, _, _, hx, nd, _, res, wr, lies, row⟩ := origin
  obtain ⟨ps, loc, y, arg, hl, held, pre⟩ := paths.operand part.argument x hx
  obtain ⟨d, en, declared, listed, name, spelling, writes, rfl⟩ := row clause
  have sub := ComparedAs.row (callee := actual) (args := site.args) (ch := ch) en listed
  obtain ⟨us, shapes, vals, resolved, cuts⟩ := paths.suffix _ _ _ part.argument ss loc sub
    (congrArg SRoot.refParam name) (by rw [name]; exact res) hl
  have passed := paths.chosenArg _ _ arg
  unfold Boundary.argument at arg
  obtain ⟨j, found, given⟩ := Option.bind_eq_some_iff.mp arg
  rw [← name] at passed found
  obtain ⟨h, chosen⟩ := List.getElem?_of_mem passed
  obtain ⟨rowIndex, index⟩ := List.getElem?_of_mem listed
  have cat := beq_iff_eq.mp (writes written)
  refine ⟨d, en, j, ps, h, rowIndex, declared, index, name, spelling, cat, found, given, chosen,
    covers, substitutedWrite_at index cat found given chosen, loc, x, y, ss, us, hx, hl, held, pre,
    nd, shapes, vals, resolved, cuts, fun w => ⟨(wr w).2, rfl⟩, ?_⟩
  exact lies.resolve_left (by simp [ordinary])

#print axioms supplied_write_source

open Prelude

/-- Comparison parts and declaration entries use separate ordinals.
A descriptor observation cannot discharge the length write. -/
def declaredPartAt (row : EffRow) (parts : List ComparedPart) (index number : Nat)
    (a : Access) : Bool :=
  match parts[index]? with
  | none => false
  | some part =>
    match part.declared with
    | none => false
    | some region =>
      a.writes && writingPart part a.place && projectedWrite row number part.argument region

/-- Use the operation's actual row lookup to retain the actor and
ordinal, then check its selected part against the instance row. The step
lists the access with the holders a boundary of the row defers. -/
theorem operation_part_at {C Q : Type} [Code C Q] {code : C} {env : Env}
    {ms : Nat → Machine Q} {turn ordinal index number : Nat} {who : StrandId}
    {st : Strand Q} {f : Frame Q} {callers : List (Frame Q)}
    {store : Store} {events : List RowEvent} {ctl : Control Q} {a : Access}
    {σ : StateSetting} {sig : EntrySig σ} {initial : Store} {params : List (RootEntry σ.toRelSetting)}
    {parts : List ComparedPart} {row : EffRow}
    (reach : Reaches code env (Machine.start code) (ms turn))
    (step : stepBy code env (ms turn) who = some (ms (turn+1)))
    (lookup : (ms turn).strand? who = some st)
    (ran : StepUses.Ran code (ms turn) st f callers store events ctl)
    (event : (RowEvent.accesses events)[ordinal]? = some a)
    (comparison : comparisonParts σ sig initial params = some parts)
    (checked : declaredPartAt row parts index number a = true) :
    MadeAt ms turn ordinal who f.act ((rowStamp code (ms turn) store st f callers ctl).access a) ∧ a.writes = true ∧
    ∃ part region, (comparisonParts σ sig initial params).bind (fun ps => ps[index]?) = some part ∧
      part.declared = some region ∧ writingPart part a.place = true ∧
      projectedWrite row number part.argument region = true := by
  have made : MadeAt ms turn ordinal who f.act ((rowStamp code (ms turn) store st f callers ctl).access a) :=
    ⟨row_listed reach step lookup ran event, st, lookup,
      by rw [Strand.actor, ran.owes, ran.frames]; rfl⟩
  unfold declaredPartAt at checked
  split at checked
  · contradiction
  · rename_i part found
    split at checked
    · contradiction
    · rename_i region declared
      obtain ⟨both, projection⟩ := Bool.and_eq_true_iff.mp checked
      obtain ⟨write, allowed⟩ := Bool.and_eq_true_iff.mp both
      exact ⟨made, write, part, region, by rw [comparison]; exact found, declared, allowed, projection⟩

#print axioms operation_part_at


/-- The external spelling can be shared by several specializations.
Use the target selected at the caller's token, then the declaration
made from that instance, for both the parameter and the effect. -/
theorem supplied_syntax
    {ctx : MemberCtx} {pos : SPos} {kids : List Tree} {semi : Tok}
    {externalName : String} {target : CallTarget} {callee : Fn Ty RelClause} {contract : Contract} {operation : String} {consts : List String}
    {decl : LinkedDecl} {name : String} {region : RowRegion} {number j h : Nat}
    {arg : Tree} {label : Option String} {q : Option ResolvedPlace}
    (resolve : resolveCall ctx.prm ctx.src (.node "call" kids) = .external externalName)
    (dispatch : instanceAt ctx.prm ctx.f.name (.node "call" kids) = some target)
    (instanceName : target.name = callee.name)
    (lookup : ctx.src.linked.lookup callee.name = some decl)
    (valid : (ctx.linkedAt? (.node "call" kids)).isSome = true)
    (link : linkedDecl callee contract (some operation) consts = some decl)
    (part : projectedWrite callee.boundary.row number name region = true)
    (names : ((linkedArgs decl (.node "call" kids)).map (·.1)).Nodup)
    (formal : (callee.boundary.params[j]?).map (·.name) = some name)
    (actual : (callArgs kids)[j]? = some (label, arg))
    (operand : (ctx.referredPlaces pos true arg)[h]? = some q) :
    WriteSyntax ctx pos (.node "expr_stmt" [.node "call" kids, .leaf semi]) (.passed name)
      (q.bind (ctx.selectedRegion region)) := by
  have inst : ctx.linkedAt? (.node "call" kids) = some decl := by
    cases found : ctx.linkedAt? (.node "call" kids) with
    | none => simp [found] at valid
    | some d =>
      unfold MemberCtx.linkedAt? at found
      obtain ⟨t, atCall, next⟩ := Option.bind_eq_some_iff.mp found
      cases Option.some.inj (dispatch.symm.trans atCall)
      obtain ⟨entry, chosen, checks⟩ := Option.bind_eq_some_iff.mp next
      rw [instanceName] at chosen
      cases Option.some.inj (lookup.symm.trans chosen)
      obtain ⟨_, _, arity⟩ := Option.bind_eq_some_iff.mp checks
      obtain ⟨_, _, kind⟩ := Option.bind_eq_some_iff.mp arity
      dsimp only at kind
      split at kind
      · obtain ⟨_, _, result⟩ := Option.bind_eq_some_iff.mp kind
        exact result.symm
      · obtain ⟨_, _, result⟩ := Option.bind_eq_some_iff.mp kind
        exact result.symm
  have effect := linkedWrite_at link part
  obtain ⟨parameter, atParam, paramName⟩ := Option.map_eq_some_iff.mp formal
  have arg : decl.params[j]? = some (name, parameter.mode, parameter.type) := by
    rw [(linked_fields link).2, List.getElem?_map, atParam, ← paramName]
    rfl
  exact .linked resolve inst effect names arg actual operand

#print axioms supplied_syntax

end Kernel.CallProof
