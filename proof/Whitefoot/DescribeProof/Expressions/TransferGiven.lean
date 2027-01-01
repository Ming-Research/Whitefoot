module

public import Whitefoot.DescribeProof.Expressions.InstanceGiven
public import Whitefoot.OwnProofs.TailPassed

/-!
# Arguments of a self-tail transfer

The machine walks the operands once and checks their modes in declaration
order. Pairing the operands with those names lets the symbolic call use
the same walk, including the evidence for direct borrows.
-/

@[expose] public section


namespace Kernel.DescribeProof.CallTaken

open Arguments CallEdges StateProof

def Transferred (fn : SourceFn) (args : List (String × Held)) (c : Control SourcePt) : Prop :=
  passArgs fn.modes (args.map (·.2)) = .ok args ∧
    ∃ rel, c = .tail (entryOf fn) (boundArgs (referencesOf fn.modes) args) rel

def finishTransfer (fn : SourceFn) (rel : List (Place × (Owned → List ObjId)))
    (args : List (String × Held)) : Row SourcePt :=
  if args.map (·.1) = fn.modes.map (·.1) then
    withPassed fn.modes (args.map (·.2)) fun bound => .finish (.tail (entryOf fn) bound rel)
  else .outside whyNormalExit

theorem finish_transfer {R : Reader} {src : SourceProgram} {r : StrandReach}
    (fn : SourceFn) (rel : List (Place × (Owned → List ObjId))) (args : List (String × Held))
    (u : Store) (acc : List RowEvent) :
    FormsProof.Does r (fun v events c => v = u ∧ events = acc ∧ Transferred fn args c)
      (R.SiteReached src) (finishTransfer fn rel args) u acc := by
  unfold finishTransfer
  split
  · rename_i names
    unfold withPassed
    have pairs := passed_pairs fn.modes (args.map (·.2))
    cases passed : passArgs fn.modes (args.map (·.2)) with
    | error why =>
      rw [passed] at pairs
      exact FormsProof.does_outside fun owner => absurd owner pairs
    | ok bindings =>
      rw [passed] at pairs
      change bindings = (fn.modes.map (·.1)).zip (args.map (·.2)) at pairs
      rw [← names, zip_parts] at pairs
      subst bindings
      exact FormsProof.does_finish ⟨rfl, rfl, passed, rel, rfl⟩
  · exact FormsProof.does_outside fun owner => absurd owner FormsProof.normalExit_apart

theorem transfer_walk {prm : RowParams} {source : Source} {act : ActId} {names : List (String × String)}
    {fuel : Nat} {fn : SourceFn} {as : List (String × Tree)} {pt : SourcePt}
    (order : as.map (·.1) = fn.modes.map (·.1)) :
    tailRow (fun q _ => q) prm source posInfo pt act names fuel fn (as.map (·.2)) =
      withArgs prm source act names fuel as
        (finishTransfer fn (prm.release pt act (pointScopeBy posInfo fn pt.pos pt.phase))) := by
  unfold tailRow withArgs
  apply atoms_continue
  intro hs len
  have size : (as.map (·.1)).length = hs.length := by rw [len, List.length_map, List.length_map]
  unfold finishTransfer
  rw [List.map_fst_zip (Nat.le_of_eq size), List.map_snd_zip (Nat.le_of_eq size.symm), ite_eq_left order]
  rfl

private theorem transfer_modes {σ : StateSetting} {prm : RowParams} {source : Source} {sp : SourceStateParams σ}
    {bound : List (String × Owned)} {fn : SourceFn} (reads : StateReading source prm sp bound) (hf : fn ∈ source.fns)
    {args : List (String × Held)} (passed : passArgs fn.modes (args.map (·.2)) = .ok args) :
    ∀ b ∈ args, b.2.targets.isSome = fn.refParams.contains b.1 := by
  have range : ∀ x ∈ fn.rangeParams, x ∈ fn.refParams := by
    obtain ⟨d, rfl, _⟩ := RootTypes.decl_derived reads hf
    intro x hx
    obtain ⟨p, hp, eq⟩ := List.mem_filterMap.1 hx
    refine List.mem_filterMap.2 ⟨p, hp, ?_⟩
    split at eq
    · rename_i written
      rw [ite_eq_left (Bool.and_eq_true_iff.mp written).1]
      exact eq
    · cases eq
  intro b hb
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hb
  obtain ⟨names, modes, _⟩ := passed_modes passed
  have atName := congrArg (fun xs : List String => xs[i]?) names
  have atMode := congrArg (fun xs : List Bool => xs[i]?) modes
  simp only [List.getElem?_map, hi, Option.map_some] at atName atMode
  cases get : fn.modes[i]? with
  | none => rw [get] at atName; cases atName
  | some pair =>
    obtain ⟨y, mode⟩ := pair
    rw [get, Option.map_some] at atName atMode
    have mem := List.mem_of_getElem? get
    have kind : b.2.targets.isSome = (mode != .owned) := Option.some.inj atMode
    have key : b.1 = y := Option.some.inj atName
    subst y
    obtain ⟨x, _, is⟩ := List.mem_map.1 mem
    have eq : (if fn.rangeParams.contains x then PassMode.rangeRef else
        if fn.refParams.contains x then .ref else .owned) = mode := (Prod.mk.inj is).2
    have name : x = b.1 := (Prod.mk.inj is).1
    rw [kind, ← eq, name]
    cases h : fn.rangeParams.contains b.1 with
    | true =>
      rw [List.contains_iff_mem.mpr (range _ (List.contains_iff_mem.mp h))]
      rfl
    | false => cases fn.refParams.contains b.1 <;> rfl

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {w : Witness R} {permits : HostPermits} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {strand : Strand SourcePt} {fn : SourceFn} {tree : Tree}
  {rd : ActReads (R.setting src)} {fuel : Nat} {written : Tree → Tree} {st : State (R.setting src)}
  {inputs : SValuation → Prop} {before : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
  {store : Store} {events : List RowEvent} {c : Control SourcePt} {dc : DeclaredCall (R.setting src)}

theorem transfer_present (H : Known w permits src env start received m prior) (ready : Ready m s f)
    (found : m.strand? s = some strand)
    (ran : execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .ok store events c)
    {as : List (String × Tree)} : Present H ready found rd as (Transferred fn) := by
  refine present_of_end H ready found ran ?_
  rintro args ⟨_, rel, rfl⟩ x p keys mem
  obtain ⟨live, st', found', _, owes, mode, callers, frames⟩ := ready
  have eq := Option.some.inj (found'.symm.trans found)
  subst st'
  obtain ⟨reach, history⟩ := H.runs.owned
  have run : (w.realized src env start received).run.Running m s strand f :=
    Realized.run_running.mpr ⟨H.reach, live, found, owes, mode, callers, frames⟩
  have res : (w.realized src env start received).run.result m strand f =
      .ok store events (.tail (entryOf fn) (boundArgs (referencesOf fn.modes) args) rel) := ran
  obtain ⟨_, _, _, _, _, _, here⟩ := SharesKept.at_of reach run res
  let d := SharesKept.contextOf reach history run frames res here
  have ctl : d.ctl = .tail (entryOf fn) (boundArgs (referencesOf fn.modes) args) rel := rfl
  obtain ⟨_, _, _, _, _, _, _, ⟨_, bind⟩, _⟩ := d.checkedTail ctl
  exact bound_targets bind (d.tailValues rowBoundarySelected ctl).1 x p keys (List.mem_append_left _ mem)

/-- The initial statement row (possibly after a part move) takes the
arguments only when no join is due. At the join successor the machine
uses the rewritten scope and computes releases at phase 16. -/
theorem transfer_row (H : Known w permits src env start received m prior) (ready : Ready m s f)
    (found : m.strand? s = some strand) (fn_ : (R.source src).fn? f.point.fn = some fn)
    (phase : (CallPoints.At R src f.point fn tree rd fuel written ∧ startsWhole fn.body = false) ∨
      (f.point.phase = 16 ∧ ∃ pi fuel', posInfo fn f.point.pos = some pi ∧
        listStage? (R.params src) (R.source src) f.point.fn pi.stmt f.point.phase = none ∧
        statementRead (R.params src) (R.source src) fn f.point = some (tree, rd.names, fuel')))
    {e : Tree} {args : List Tree} (kind : tree.prod = "return_stmt")
    (sole : tree.kids.filter (·.prod == "expr") = [e])
    (resolved : tailArgs (R.params src) (R.source src) fn e = some args)
    (outside : atomicAround fn.body f.point.pos = none)
    (site : (R.code src).siteAt f.point = none) :
    ∃ pt fuel', statementRead (R.params src) (R.source src) fn f.point = some (tree, rd.names, fuel') ∧
      Code.rowAt (R.code src) f.point f.act =
      tailRow (fun q _ => q) (R.params src) (R.source src) posInfo pt f.readAct rd.names fuel' fn args := by
  rcases phase with ⟨at_, quiet⟩ | ⟨joined, pi, fuel', pos, stage, reading⟩
  · obtain ⟨pi, stmt, scope, stmtRead, row⟩ := row_stmt H ready found at_ site
    refine ⟨⟨fn.name, f.point.pos, 0, none⟩, pi.fuel, stmtRead, ?_⟩
    rw [row, ← scope]
    exact stmtRow_tail (pi := pi) (by rw [stmt]; exact kind) (by rw [stmt]; exact sole) resolved outside rfl quiet
  refine ⟨f.point, fuel', reading, ?_⟩
  have caller := Others.ready_plain H.runs ready
  rw [H.own ready found]
  refine Eq.trans ?_ (CallPoints.tail_after_join caller fn_ pos joined stage reading kind sole resolved outside f.act)
  show (R.code src).rowAt f.point f.act = sourceRowOf (R.code src).base.params (R.code src).base.source posInfo f.point f.act
  simp only [SiteCode.rowAt, site, caller]
  unfold SiteCode.plainRow
  split
  · rfl
  · simp [joined, loopLaunchPhase, runLeavePhase]

/-- The actual row may be the first row or the row after a join. Its
release list is computed at the machine point used by that row. -/
theorem transfer_given (H : Known w permits src env start received m prior) (ready : Ready m s f)
    (ordinary : (R.code src).preparationNames f.point = none)
    (found : m.strand? s = some strand) (hf : fn ∈ (R.source src).fns)
    (fn_ : (R.source src).fn? f.point.fn = some fn)
    (reading : (tree, rd, fuel, f.point.pos, written) ∈
      rowReads (R.params src) (R.stateParams src) (R.source src) fn f.point)
    (state : R.stateAt src (SPt.of f.point) = some st)
    (stands : R.StandingWalk src m prior s f.readAct (SPt.of f.point) (R.reading src m prior s f) inputs)
    (listed : (SPt.of f.point, before, info) ∈ (R.symbolic src).continuations ++ (R.symbolic src).starts)
    (declared : (R.stateParams src).declared dc.callee = some dc.decl) (callee : dc.callee = fn.name)
    (order : dc.args.map (·.1) = fn.modes.map (·.1))
    (typed : ∀ n ∈ dc.args.map (·.2), n.prod = "atom" ∧ (f.point.pos, written (atomExpr n)) ∈ typedExprs fn)
    (origins : ∀ n ∈ dc.args.map (·.2), RowOrigin R src f fn rd f.point.pos written n)
    {nm : String → String} {result site : String} (read : callInfoOf rd fuel dc nm result site = some (before, info))
    {pt : SourcePt} {fuel' : Nat}
    (row : Code.rowAt (R.code src) f.point f.act =
      tailRow (fun q _ => q) (R.params src) (R.source src) posInfo pt f.readAct rd.names fuel' fn (dc.args.map (·.2)))
    (ran : execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .ok store events c) :
    ArgumentsTaken R src m s f st before info (R.reading src m prior s f) inputs store events c := by
  rw [transfer_walk order] at row
  have present := transfer_present (rd := rd) (fn := fn) (as := dc.args) H ready found ran
  have ends := (arguments_read H ready ordinary found fn_ reading state stands listed typed origins read row
    (finish_transfer fn _) (present _ _ row (finish_transfer fn _))).ok ran
  have made := given_of (rowReads_measure reading) declared read
  refine arguments_given H state listed hf ⟨_, _, _, _, dc, made⟩ (made.callee.trans callee) ends ?_
  rintro args ⟨passed, rel, rfl⟩
  have kinds := transfer_modes H.base.reads hf passed
  exact ⟨.inr (.inr ⟨_, _, _, rfl⟩), fun _ =>
    ⟨fun b hb ref => (kinds b hb).symm.trans ref, fun b hb none_ _ => (kinds b hb).symm.trans none_⟩⟩

/-- The declaration's zipped names leave the written call operands
in their original order. Retain the call node for the row's typing
and source-origin proofs. -/
theorem transfer_operands {prm : RowParams} {src : Source} {fn : SourceFn}
    {e : Tree} {args : List Tree} (actual : tailArgs prm src fn e = some args) :
    ∃ ck, e.kids = [.node "call" ck] ∧ args = (callArgs ck).map (·.2) := by
  unfold tailArgs at actual
  split at actual
  · rename_i ck kids
    refine ⟨ck, kids, ?_⟩
    repeat' split at actual
    all_goals cases actual
    rfl
  · cases actual

/-- The reading types the call of a transfer's row. -/
theorem transfer_inside (reads : R.Reads src) (fn_ : (R.source src).fn? f.point.fn = some fn)
    (phase : (CallPoints.At R src f.point fn tree rd fuel written ∧ startsWhole fn.body = false) ∨
      (f.point.phase = 16 ∧ ∃ pi fuel', posInfo fn f.point.pos = some pi ∧
        listStage? (R.params src) (R.source src) f.point.fn pi.stmt f.point.phase = none ∧
        statementRead (R.params src) (R.source src) fn f.point = some (tree, rd.names, fuel')))
    {e : Tree} (kind : tree.prod = "return_stmt") (sole : tree.kids.filter (·.prod == "expr") = [e])
    (hf : fn ∈ (R.source src).fns)
    (joinedRow : f.point.phase = 16 → ∃ s0, stmtAt fn.body f.point.pos = some s0 ∧
      NamedAt fn f.point s0 rd written) {ck : List Tree} (kids : e.kids = [.node "call" ck]) :
    (f.point.pos, written e) ∈ typedExprs fn := by
  rcases phase with ⟨at_, _⟩ | ⟨joined, pi, fuel', pos, stage, stmtRead⟩
  · exact at_.inside e ck (.returned kind sole) kids
  · obtain ⟨_, stmt, named⟩ := joinedRow joined
    obtain ⟨unstaged, rewritten⟩ := CallPoints.read_rewritten stmt pos stage stmtRead
    have name : fn.name = f.point.fn := by
      unfold Source.fn? at fn_
      have matchesName := List.find?_some fn_
      exact eq_of_beq matchesName
    rw [← name] at unstaged
    exact CallPoints.rewritten_inside reads hf stmt unstaged rewritten named (.returned kind sole) kids

/-- Use the resolved declaration at the row that actually evaluates the
arguments, including the successor of a whole-statement join. -/
theorem transfer_taken (H : Known w permits src env start received m prior) (ready : Ready m s f)
    (found : m.strand? s = some strand) (fn_ : (R.source src).fn? f.point.fn = some fn)
    (phase : (CallPoints.At R src f.point fn tree rd fuel written ∧ startsWhole fn.body = false) ∨
      (f.point.phase = 16 ∧ ∃ pi fuel', posInfo fn f.point.pos = some pi ∧
        listStage? (R.params src) (R.source src) f.point.fn pi.stmt f.point.phase = none ∧
        statementRead (R.params src) (R.source src) fn f.point = some (tree, rd.names, fuel')))
    {e : Tree} (kind : tree.prod = "return_stmt")
    (sole : tree.kids.filter (·.prod == "expr") = [e])
    (resolved : declaredTail? (R.params src) (R.stateParams src) (R.source src) fn e = some dc)
    (outside : atomicAround fn.body f.point.pos = none)
    (hf : fn ∈ (R.source src).fns)
    (reading : (tree, rd, fuel, f.point.pos, written) ∈
      rowReads (R.params src) (R.stateParams src) (R.source src) fn f.point)
    (state : R.stateAt src (SPt.of f.point) = some st)
    (stands : R.StandingWalk src m prior s f.readAct (SPt.of f.point) (R.reading src m prior s f) inputs)
    (listed : (SPt.of f.point, before, info) ∈ (R.symbolic src).continuations ++ (R.symbolic src).starts)
    (joinedRow : f.point.phase = 16 → ∃ s0, stmtAt fn.body f.point.pos = some s0 ∧
      NamedAt fn f.point s0 rd written)
    (origin : ∀ ck, e.kids = [.node "call" ck] →
      HeldOrigin.FromRow (R.params src) (R.source src) fn f.point tree written e)
    {nm : String → String} {result site : String} (read : callInfoOf rd fuel dc nm result site = some (before, info))
    (ran : execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .ok store events c)
    (evaluates : c.evaluatesArguments = true) :
    ArgumentsTaken R src m s f st before info (R.reading src m prior s f) inputs store events c := by
  obtain ⟨decl, callee, order, actual⟩ := declared_tail resolved
  obtain ⟨ck, kids, operands⟩ := transfer_operands actual
  have inside := transfer_inside H.base.reads fn_ phase kind sole hf joinedRow kids
  have typed := call_typed H.base.reads hf reading kids inside
  have origins := call_origins ((origin ck kids).origin reading) kids
  rw [← operands] at typed origins
  obtain ⟨pt, fuel', _, row⟩ :=
    transfer_row H ready found fn_ phase kind sole actual outside (siteless ran evaluates)
  exact transfer_given H ready (by simp [SiteCode.preparationNames, siteless ran evaluates]) found hf fn_ reading state stands listed decl callee order typed origins read row ran

end Kernel.DescribeProof.CallTaken
