module

public import Whitefoot.RowActsStatements.HostReferences
public import Whitefoot.DescribeProof.PassedHost
public import Whitefoot.DescribeProof.Expressions.HostPresence
public import Whitefoot.DescribeProof.Expressions.UpdateArguments
public import Whitefoot.DescribeProof.Expressions.UpdateTrees

/-!
# The arguments given to a library or host function (part L8, #2154)

The declaration a caller reads gives each parameter a type, and the instance
gives it a mode. `DeclarationAgrees` equates the two, so the names of the call
stand for the values that `passArgs` accepted. A host receives the owned ones
in order and the places its written references select.
-/

@[expose] public section


namespace Kernel.DescribeProof.CallTaken

open Arguments CallPoints FormsProof

/-! ## Modes and names -/

/-- Passing keeps each name, and a value is a reference exactly where its
parameter's mode is one. -/
theorem passed_modes : ∀ {ps : List (String × PassMode)} {hs : List Held} {args : List (String × Held)},
    passArgs ps hs = .ok args → args.map (·.1) = ps.map (·.1) ∧
      hs.map (·.targets.isSome) = ps.map (·.2 != .owned) ∧
      ∀ b ∈ args, ∃ mode, (b.1, mode) ∈ ps ∧ b.2.targets.isSome = (mode != .owned)
  | [], [], args, h => by
    cases h
    exact ⟨rfl, rfl, fun _ mem => by cases mem⟩
  | [], _ :: _, args, h => by cases h
  | _ :: _, [], args, h => by cases h
  | (x, mode) :: ps, h :: hs, args, passed => by
    rw [passArgs] at passed
    cases rest : passArgs ps hs with
    | error why => rw [rest] at passed; cases passed
    | ok tail =>
      rw [rest] at passed
      obtain ⟨names, modes, each⟩ := passed_modes rest
      have both : args = (x, h) :: tail ∧ h.targets.isSome = (mode != .owned) := by
        cases mode <;> cases h <;> first
          | (cases passed; done)
          | (cases passed; exact ⟨rfl, rfl⟩)
      obtain ⟨rfl, kind⟩ := both
      refine ⟨congrArg (x :: ·) names, by rw [List.map_cons, List.map_cons, kind, modes], fun b mem => ?_⟩
      rcases List.mem_cons.1 mem with rfl | mem
      · exact ⟨mode, List.mem_cons_self, kind⟩
      · obtain ⟨m, there, is⟩ := each b mem
        exact ⟨m, List.mem_cons_of_mem _ there, is⟩

/-- FN-4 compares modes position by position. The caller's names are
needed only for looking up the types in its own declaration. -/
theorem passed_at {σ : StateSetting} {ps : List (Part σ)} {as : List (String × Tree)}
    {value : String → Tree → Option (List (Act σ) × String)} {nm : String → String}
    {ctx : List (String × σ.Ty)} {target : List (String × PassMode)} {args actual : List (String × Held)}
    (made : Made value nm ctx as ps) (once : (ps.map (·.1)).Nodup)
    (order : as.map (·.1) = ctx.map (·.1))
    (modes : ctx.map (fun p => (σ.referent p.2).isSome) = target.map (·.2 != .owned))
    (given : passArgs target (args.map (·.2)) = .ok actual) :
    ∀ hs : List Held, hs.length = ps.length → args = (ps.map (·.1)).zip hs →
      ∀ p (h : Held), (p, h) ∈ ps.zip hs → h.targets.isSome = p.2.2.2 := by
  have keys := made.names.trans order
  rw [keys] at once
  let flag := fun x => ((ctx.lookup x).bind σ.referent).isSome
  have flags : ps.map (·.2.2.2) = target.map (·.2 != .owned) := by
    calc
      _ = (ps.map (·.1)).map flag := by
        rw [List.map_map]
        refine List.map_congr_left fun p hp => ?_
        obtain ⟨ty, mem, is⟩ := made.kind p hp
        change p.2.2.2 = ((ctx.lookup p.1).bind σ.referent).isSome
        rw [StateProof.CallReads.lookup_of_mem once mem]
        exact is
      _ = ctx.map (fun p => (σ.referent p.2).isSome) := by
        rw [keys, List.map_map]
        refine List.map_congr_left fun ⟨x, ty⟩ mem => ?_
        change ((ctx.lookup x).bind σ.referent).isSome = (σ.referent ty).isSome
        rw [StateProof.CallReads.lookup_of_mem once mem, Option.bind_some]
      _ = _ := modes
  intro hs size paired p h mem
  have same := (passed_modes given).2.1.trans flags.symm
  have enough : hs.length ≤ (ps.map (·.1)).length := by rw [List.length_map]; exact Nat.le_of_eq size
  rw [paired, List.map_snd_zip enough] at same
  obtain ⟨i, pair⟩ := List.mem_iff_getElem?.1 mem
  obtain ⟨hp, hh⟩ := List.getElem?_zip_eq_some.1 pair
  have eq := congrArg (fun xs : List Bool => xs[i]?) same
  simpa only [List.getElem?_map, hp, hh, Option.map_some, Option.some.injEq] using eq

/-! ## The operands of an instance -/

section Trees

variable {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {caller : String}
  {e s : Tree} {dc : DeclaredCall σ} {t : CallTarget} {ts : List Tree}

theorem instance_reading (direct : sp.formalOf caller e = none) (inst : instanceOf? prm src caller none e = some (t, ts))
    (read : declaredCall? prm sp src caller e = some dc) :
    dc.args = (t.params.map (·.1)).zip ts ∧ dc.callee = t.name := by
  rcases declared_direct direct read with ⟨_, _, _, called, _⟩ | ⟨_, _, _, _, inst', _, rfl⟩ | ⟨_, _, _, _, _, none_, _⟩
  · rw [callOf_instance (caller := caller) called] at inst
    cases inst
  · rw [inst] at inst'
    cases inst'
    exact ⟨rfl, rfl⟩
  · rw [inst] at none_
    cases none_

/-- The operands of an update by an instance: the target's value for the first
parameter, and the others in the parameters' order. -/
theorem updated_operands {u : TargetUpdate} {a : Tree} {param : String}
    (direct : sp.formalOf caller e = none) (inst : instanceOf? prm src caller none e = some (u.target, a :: u.rest))
    (declared : declaredCall? prm sp src caller e = some dc) (count : (a :: u.rest).length = u.target.params.length)
    (first : u.target.params.head?.map (·.1) = some param) :
    ∃ others, dc.args = (param, a) :: others ∧ others.map (·.2) = u.rest ∧
      param :: others.map (·.1) = u.target.params.map (·.1) := by
  obtain ⟨argsEq, _⟩ := instance_reading direct inst declared
  cases ps : u.target.params with
  | nil => rw [ps] at first; cases first
  | cons p ps' =>
    rw [ps] at first count argsEq
    have eq : p.1 = param := Option.some.inj first
    have size : u.rest.length = (ps'.map (·.1)).length := by
      rw [List.length_map]
      exact Nat.succ.inj count
    refine ⟨(ps'.map (·.1)).zip u.rest, ?_, List.map_snd_zip (Nat.le_of_eq size), ?_⟩
    · rw [argsEq, ← eq, List.map_cons, List.zip_cons_cons]
    · rw [List.map_fst_zip (Nat.le_of_eq size.symm), ← eq, List.map_cons]

theorem instance_target (inst : instanceOf? prm src caller none e = some (t, ts)) :
    ∃ offset, prm.target caller offset = some t := by
  obtain ⟨_, _, _, _, _, at_⟩ := instance_shape inst
  unfold instanceAt at at_
  obtain ⟨tok, _, target⟩ := Option.bind_eq_some_iff.1 at_
  exact ⟨tok.start, target⟩

theorem target_update {u : TargetUpdate} (h : targetUpdateOf? prm src caller s = some u) :
    ∃ e a, s.kids.find? (·.prod == "expr") = some e ∧
      instanceOf? prm src caller none e = some (u.target, a :: u.rest) ∧
      updatedPlace? a = some (u.place, u.moves) ∧ isInPlaceUpdate s.kids = true := by
  unfold targetUpdateOf? at h
  split at h
  · rename_i t a rest found
    obtain ⟨e, expr, called⟩ := Option.bind_eq_some_iff.1 found
    split at h
    · rename_i test
      obtain ⟨⟨p, moves⟩, place, eq⟩ := Option.map_eq_some_iff.1 h
      cases eq
      exact ⟨e, a, expr, called, place, test⟩
    · cases h
  · cases h

/-- The walk after the target pairs the other operands with the parameters
after the first, and passes all of them together. -/
theorem targetUpdateRow_walk {act : ActId} {names : List (String × String)} {fuel : Nat} {u : TargetUpdate}
    {resume : Option SourcePt} {param : String} {others : List (String × Tree)}
    (values : others.map (·.2) = u.rest)
    (params : param :: others.map (·.1) = u.target.params.map (·.1)) :
    targetUpdateRow (fun q _ => q) prm src act names fuel u resume =
      takeUpdated prm src act names fuel u.place u.moves fun q y =>
        withArgs prm src act names fuel others fun args => finishTarget u.target q resume ((param, y) :: args) := by
  unfold targetUpdateRow
  refine congrArg (takeUpdated prm src act names fuel u.place u.moves) (funext fun q => funext fun y => ?_)
  unfold withArgs
  rw [values]
  apply atoms_continue
  intro hs len
  have size : (others.map (·.1)).length = hs.length := by
    rw [len, ← values, List.length_map, List.length_map]
  have fst : (((param, y) :: (others.map (·.1)).zip hs).map (·.1)) = u.target.params.map (·.1) := by
    rw [List.map_cons, List.map_fst_zip (Nat.le_of_eq size)]
    exact params
  have snd : (((param, y) :: (others.map (·.1)).zip hs).map (·.2)) = y :: hs := by
    rw [List.map_cons, List.map_snd_zip (Nat.le_of_eq size.symm)]
  unfold finishTarget
  dsimp only
  rw [ite_eq_left fst, snd]

end Trees

/-- Off a taken destination the store an instance is called in is the one the
acts leave, whichever control passes the values. -/
theorem finish_agrees {r : StrandReach} {t : CallTarget} {dest : Place} {resume : Option SourcePt}
    {args : List (String × Held)} {u v store : Store} {acc events : List RowEvent} {c : Control SourcePt}
    (ran : execRow r (finishTarget t dest resume args) u acc = .ok v events c) (off : SameOff dest v store)
    (took : DescribeProof.Took dest events) : ArgumentStoresAgree v store events c := by
  unfold finishTarget enterTarget withPassed at ran
  repeat' first
    | split at ran
    | dsimp only at ran
  all_goals first
    | (cases ran; done)
    | (cases ran; exact single_destination off)
    | (cases ran
       obtain ⟨a, mem, kind, _, place⟩ := took
       exact fun z away => off.holds z (by
         rw [← place]
         exact away a mem (by simp [Access.writes, kind])))

/-! ## The arguments passed -/

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed} {w : Witness R}
  {permits : HostPermits} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {strand : Strand SourcePt} {fn : SourceFn} {tree : Tree}
  {rd : ActReads (R.setting src)} {fuel : Nat} {written : Tree → Tree} {st : State (R.setting src)}
  {inputs : SValuation → Prop} {before : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
  {store : Store} {events : List RowEvent} {c : Control SourcePt} {dc : DeclaredCall (R.setting src)}

/-- What a supplied entry, a returning host call or one that ends the
execution is given is what the names of the call stand for. -/
theorem instance_arguments (matchHost : HostReferencesMatch) (H : Known w permits src env start received m prior)
    (described : R.Described src env start (m :: prior)) (ready : Ready m s f)
    (found : m.strand? s = some strand)
    (ran : execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .ok store events c)
    (stands : R.Standing src m prior s f.readAct (SPt.of f.point) (R.reading src m prior s f) inputs)
    (state : R.stateAt src (SPt.of f.point) = some st)
    (listed : (SPt.of f.point, before, info) ∈ (R.symbolic src).continuations ++ (R.symbolic src).starts)
    {t : CallTarget} {caller : String} {offset : Nat} (target : (R.params src).target caller offset = some t)
    {scope : List (String × String)} {at_ : String → Option ReferentPlace}
    (given : CallEdges.GivenBy (R.params src) (R.source src) scope at_ (R.stateParams src) dc before info)
    (callee : dc.callee = t.name)
    {as : List (String × Tree)}
    (ends : Ends R src m prior s f st inputs rd before info as (TargetPassed t) store events c)
    (order : as.map (·.1) = t.params.map (·.1)) :
    ArgumentsTaken R src m s f st before info (R.reading src m prior s f) inputs store events c := by
  obtain ⟨value, nm, ps, b, out, args, made, rfl, values, refs, done, agrees, passed, ending⟩ := ends
  obtain ⟨sig, ty, writes, d, _, decl, agree⟩ := H.base.declarations _ _ _ target
  have named : info.callee = t.name := given.callee.trans callee
  obtain ⟨d', decl', _, ctx, _⟩ := CallEdges.Given.contract ⟨_, _, _, _, dc, given⟩
  rw [named, decl] at decl'
  obtain rfl := Option.some.inj decl'
  have formed := EntryRows.listed_formed H.base.accepts listed state
  have keys : as.map (·.1) = info.ctx.params.map (·.1) := by
    rw [order, ctx, agree.types, ← agree.params.1, List.map_map]
    rfl
  have modes : info.ctx.params.map (fun p => ((R.setting src).referent p.2).isSome) =
      t.params.map (·.2 != .owned) := by
    rw [ctx, agree.types, List.map_map, ← agree.modes]
    exact List.map_congr_left fun p hp => agree.referents p hp
  have names := (passed_modes passed).1
  have pass := done.passes_at H.base.laws made values refs formed
    (passed_at made (names_once formed values refs) keys modes passed)
  have delivered : ∀ {v params}, ReturnArgs (R.setting src) (st.applyAll (ps.flatMap (·.2.1))) info v params →
      (∀ e ∈ params, (e.name, e.held) ∈ args) →
      HostValuesAgree params (hostValues args) ∧
        hostPlaces t args (((R.setting src).rowWrites t.name).map (·.1)) =
          ((R.setting src).rowWrites t.name).flatMap fun w => selectedBy params w.1 := by
    intro v params ret all
    refine host_delivery ?_ (List.nodup_cons.1 ret.2.1).2 all names _ agree.rows
    have here : params.map (·.name) = info.ctx.params.map (·.1) := by
      rw [← ret.1, List.map_map]
      rfl
    rw [here, ctx, agree.types, names, ← agree.params.1, List.map_map]
    rfl
  refine ⟨b, out, done.along.taken, done.entry, done.place, done.took, agrees, ?_⟩
  cases ending with
  | supplied =>
    intro v holds covers
    obtain ⟨params, ret, all⟩ := pass v holds covers
    exact ⟨params, ret, fun e he => List.mem_append_left _ (all e he)⟩
  | @host fn writes dest next kind =>
    intro v holds covers
    obtain ⟨params, ret, all⟩ := pass v holds covers
    obtain ⟨host, _, places, _⟩ := agree.host _ _ _ kind
    obtain ⟨owned, selected⟩ := delivered ret all
    have written : hostPlaces t args writes =
        ((R.setting src).rowWrites info.callee).flatMap (fun a => selectedBy params a.1) := by
      rw [named, places]
      exact selected
    refine ⟨params, ret, host.trans named.symm, owned, written, ?_⟩
    obtain ⟨reach, agreed⟩ := H.runs.owned
    obtain ⟨live, other, there, _, pending, mode, callers, stack⟩ := ready
    obtain rfl : other = strand := Option.some.inj (there.symm.trans found)
    have running : (w.realized src env start received).run.Running m s other f :=
      ⟨⟨reach.2.2.1, rfl, Realized.run_calm⟩, live, found, pending, mode, callers, stack⟩
    have result : (w.realized src env start received).result m other f =
        .ok store events (.host fn (hostValues args) t.waits dest (hostPlaces t args writes) next) := ran
    obtain ⟨_, _, _, _, _, _, atRow⟩ := SharesKept.at_of_outside reach running result
    let row : RowDone (_root_.Kernel.Started SiteCode) SourcePt R.BodyTy :=
      SharesKept.contextOf reach agreed running stack result atRow
    obtain ⟨call⟩ := HostPlaces.host_call row (name := fn) (args := hostValues args)
      (waits := t.waits) (dest := dest) (writes := hostPlaces t args writes) (n := next) rfl
    have matches_ := matchHost R w permits src env start received H.base H.free m prior H.so described
      row rfl rfl fn (hostValues args) t.waits dest (hostPlaces t args writes) next rfl call.e call.hs
      call.last (call.passed fn (hostValues args) t.waits next rfl)
      st inputs _ info b out state stands listed done.along.taken agrees v holds covers params ret
      (host.trans named.symm) owned written
    intro e he y empty
    cases eq : e.held with
    | owned => rfl
    | ref | range =>
      rw [← eq]
      exact host_spares row call (matches_ e he (by rw [eq]; rfl)) empty
  | ends kind =>
    intro v holds covers
    obtain ⟨params, ret, all⟩ := pass v holds covers
    exact ⟨params, ret, (agree.host _ _ _ kind).1.trans named.symm, (delivered ret all).1⟩

/-- A row that is the walk of an instance's operands gives it the arguments
the edge records, at a statement or at a stage of a result list. -/
theorem instance_read (borrows : HostArgumentBorrowsPresent) (matchHost : HostReferencesMatch) (H : Known w permits src env start received m prior)
    (described : R.Described src env start (m :: prior)) (ready : Ready m s f)
    (found : m.strand? s = some strand) (mem : fn ∈ (R.source src).fns)
    (fn_ : (R.source src).fn? f.point.fn = some fn)
    (reading : (tree, rd, fuel, f.point.pos, written) ∈
      rowReads (R.params src) (R.stateParams src) (R.source src) fn f.point)
    (state : R.stateAt src (SPt.of f.point) = some st)
    (stands : R.StandingWalk src m prior s f.readAct (SPt.of f.point) (R.reading src m prior s f) inputs)
    (listed : (SPt.of f.point, before, info) ∈ (R.symbolic src).continuations ++ (R.symbolic src).starts)
    {e : Tree} (inside : (f.point.pos, written e) ∈ typedExprs fn)
    (origin : RowOrigin R src f fn rd f.point.pos written e)
    (declared : declaredCall? (R.params src) (R.stateParams src) (R.source src) fn.name e = some dc)
    {t : CallTarget} {ts : List Tree}
    (inst : instanceOf? (R.params src) (R.source src) fn.name none e = some (t, ts))
    (count : ts.length = t.params.length)
    {nm : String → String} {result site : String} (read : callInfoOf rd fuel dc nm result site = some (before, info))
    {stmt : Tree} {fuel' : Nat}
    (stmtRead : statementRead (R.params src) (R.source src) fn f.point = some (stmt, rd.names, fuel'))
    (phase : ArgumentPhase R src fn f.point stmt m.store ts m.store []) {dest : Place} {resume : Option SourcePt}
    (row : Code.rowAt (R.code src) f.point f.act =
      targetRow (fun q _ => q) (R.params src) (R.source src) f.readAct rd.names fuel' t ts dest resume)
    (ran : execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .ok store events c)
    (evaluates : c.evaluatesArguments = true) :
    ArgumentsTaken R src m s f st before info (R.reading src m prior s f) inputs store events c := by
  obtain ⟨argsEq, callee⟩ := instance_reading (H.base.reads.direct _ _) inst declared
  obtain ⟨values, order⟩ := instance_operands (H.base.reads.direct _ _) inst declared count
  obtain ⟨ck, _, kids, _⟩ := instance_shape inst
  obtain ⟨offset, target⟩ := instance_target inst
  have typed := call_typed H.base.reads mem reading kids inside
  have origins := call_origins origin kids
  rw [← instance_values kids inst, ← values] at typed origins
  have full : Code.rowAt (R.code src) f.point f.act =
      withArgs (R.params src) (R.source src) f.readAct rd.names fuel' dc.args (finishTarget t dest resume) := by
    rw [row, target_walk count, argsEq]
  have ended := ran
  rw [full] at ended
  have rest : ∀ args u acc, Does strand.reach (fun v events c => v = u ∧ events = acc ∧ TargetPassed t args c)
      (R.SiteReached src) (finishTarget t dest resume args) u acc := fun args u acc =>
    finish_target t dest resume args u acc
  have present := instance_present borrows H described ready found (initial := m.store)
    ⟨fn, stmt, fn_, stmtRead, by rw [values]; exact phase⟩ (by rw [full]; exact .entry) ran (.inl rfl) ended
    (fun _ h => h)
    (fun xs t' records ended => by
      obtain ⟨eq, _, given⟩ := (rest xs t' records).ok ended
      exact ⟨eq.symm, target_rest given⟩) True
  have ends := (arguments_read H ready (by simp [SiteCode.preparationNames, siteless ran evaluates]) found fn_ reading state stands listed typed origins read full rest present).ok ran
  exact instance_arguments matchHost H described ready found ran stands.standing state listed target
    (CallEdges.given_of (CallEdges.rowReads_measure reading) (CallEdges.declared_of declared) read) callee ends order

/-- The first row of an ordinary call of an instance gives it the arguments
the edge records. -/
theorem instance_given (borrows : HostArgumentBorrowsPresent) (matchHost : HostReferencesMatch) (H : Known w permits src env start received m prior)
    (described : R.Described src env start (m :: prior)) (ready : Ready m s f)
    (found : m.strand? s = some strand) (at_ : At R src f.point fn tree rd fuel written)
    (state : R.stateAt src (SPt.of f.point) = some st)
    (stands : R.StandingWalk src m prior s f.readAct (SPt.of f.point) (R.reading src m prior s f) inputs)
    (listed : (SPt.of f.point, before, info) ∈ (R.symbolic src).continuations ++ (R.symbolic src).starts)
    {e : Tree} (call : RowCall tree e)
    (declared : declaredCall? (R.params src) (R.stateParams src) (R.source src) fn.name e = some dc)
    {t : CallTarget} {ts : List Tree}
    (inst : instanceOf? (R.params src) (R.source src) fn.name none e = some (t, ts))
    (plain : tree.prod = "set_stmt" → targetUpdateOf? (R.params src) (R.source src) fn.name tree = none)
    {nm : String → String} {result site : String} (read : callInfoOf rd fuel dc nm result site = some (before, info))
    (ran : execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .ok store events c)
    (evaluates : c.evaluatesArguments = true) :
    ArgumentsTaken R src m s f st before info (R.reading src m prior s f) inputs store events c := by
  have count := at_.arity (.inl ⟨rfl, call⟩) inst
  obtain ⟨ck, _, kids, _⟩ := instance_shape inst
  obtain ⟨pi, stEq, sc, source, row⟩ := row_stmt H ready found at_ (siteless ran evaluates)
  obtain ⟨pi0, pos0, stage0⟩ := at_.unlisted
  subst tree
  rcases CallShape.stmtRow_calls_target (mk := fun q _ => q) (info := posInfo) (pos := f.point.pos)
    (caller := none) (act := f.readAct) (f := fn) at_.one call inst plain with ⟨dest, resume, eq⟩ | ⟨why, stop, _⟩
  · refine instance_read borrows matchHost H described ready found at_.mem at_.found at_.listed state stands listed
      (at_.inside e ck call kids) ((at_.origin e ck call kids).origin at_.listed) declared inst count read source ⟨pi0, pos0, ?_⟩
      (row.trans (eq.trans (by rw [sc]))) ran evaluates
    rw [stage0]
    refine ⟨at_.phase.imp_right .inl, .call call ?_⟩
    rw [at_.name]
    exact .target (CallShape.instance_call inst) inst
  · rw [row, stop] at ran
    cases ran

/-- An update by an instance takes the old value first and passes it with
the other operands. The destination alone may differ from the acts' store. -/
theorem instance_updated (borrows : HostArgumentBorrowsPresent) (matchHost : HostReferencesMatch) (H : Known w permits src env start received m prior)
    (described : R.Described src env start (m :: prior)) (ready : Ready m s f)
    (found : m.strand? s = some strand) (at_ : At R src f.point fn tree rd fuel written)
    (state : R.stateAt src (SPt.of f.point) = some st)
    (stands : R.StandingWalk src m prior s f.readAct (SPt.of f.point) (R.reading src m prior s f) inputs)
    (listed : (SPt.of f.point, before, info) ∈ (R.symbolic src).continuations ++ (R.symbolic src).starts)
    {e : Tree} (call : RowCall tree e)
    (declared : declaredCall? (R.params src) (R.stateParams src) (R.source src) fn.name e = some dc)
    (kind : tree.prod = "set_stmt") {u : TargetUpdate}
    (none_ : updateOf (R.params src) (R.source src) tree = none)
    (update : targetUpdateOf? (R.params src) (R.source src) fn.name tree = some u) {param : String}
    (first : u.target.params.head?.map (·.1) = some param)
    {nm : String → String} {result site ver : String} {put : Act (R.setting src)}
    (read : updateActs rd fuel dc (dc.firstParam param) u.place nm result site ver = some (before, info, put))
    (names : ∀ x y : String, nm s!"argument {x}" = nm s!"argument {y}" → x = y)
    (ran : execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .ok store events c)
    (evaluates : c.evaluatesArguments = true) :
    ArgumentsTaken R src m s f st before info (R.reading src m prior s f) inputs store events c := by
  obtain ⟨e', a, expr, inst, updated, test⟩ := target_update update
  obtain rfl := EntryCalls.rowCall_same at_.one call (.assigned kind expr)
  have count := at_.arity (.inl ⟨rfl, call⟩) inst
  obtain ⟨_, callee⟩ := instance_reading (H.base.reads.direct _ _) inst declared
  obtain ⟨_, order⟩ := instance_operands (H.base.reads.direct _ _) inst declared count
  obtain ⟨others, args, values, params⟩ := updated_operands (H.base.reads.direct _ _) inst declared count first
  obtain ⟨ck, _, kids, _⟩ := instance_shape inst
  obtain ⟨offset, target⟩ := instance_target inst
  have trees := instance_values kids inst
  have typed := call_typed H.base.reads at_.mem at_.listed kids (at_.inside e ck call kids)
  have origins := call_origins ((at_.origin e ck call kids).origin (f := f) at_.listed) kids
  rw [← trees] at typed origins
  rw [show dc.firstParam param = param by unfold DeclaredCall.firstParam; rw [args]; rfl] at read
  obtain ⟨_, _, _, placed, _⟩ := update_read read
  obtain ⟨isPlace, node⟩ := first_typed H.base.reads at_ kind test expr kids (fun label b more head => by
    rw [head, List.map_cons] at trees
    exact (List.cons.inj trees).1) updated (typed a List.mem_cons_self) placed
  obtain ⟨pi, stEq, sc, source, row⟩ := row_stmt H ready found at_ (siteless ran evaluates)
  obtain ⟨pi0, pos0, stage0⟩ := at_.unlisted
  subst tree
  obtain ⟨resume, eq⟩ := CallShape.stmtRow_updates_target (mk := fun q _ => q) (info := posInfo)
    (name := fn.name) (pos := f.point.pos) (caller := none) (act := f.readAct) (f := fn) kind none_ update
  rw [eq, sc, targetUpdateRow_walk values params] at row
  have done : ∀ {q : Place} {args : List (String × Held)} {t v : Store} {acc : List RowEvent},
      execRow strand.reach (finishTarget u.target q resume args) t acc = .ok v events c →
        t = v ∧ TargetPassed u.target args c := by
    intro q args t v acc ended
    obtain ⟨eq, _, passed⟩ := (finish_target (R := R) (src := src) u.target q resume args t acc).ok ended
    exact ⟨eq.symm, passed⟩
  have ends := update_evaluated (Q := TargetPassed u.target) H ready (by simp [SiteCode.preparationNames, siteless ran evaluates]) found at_ state stands listed args read names
    isPlace node ((origins a List.mem_cons_self).kid (updated_kid updated))
    (fun n hn => typed n (List.mem_cons_of_mem _ (by rw [← values]; exact hn)))
    (fun n hn => origins n (List.mem_cons_of_mem _ (by rw [← values]; exact hn))) row ran
    (fun q y args t acc v ended => done ended)
    (fun q y args t acc v ended off took => finish_agrees ended off took)
    (fun q y initial t acc path off v replay same => by
      have phase : ArgumentPhase R src fn f.point pi.stmt m.store (others.map (·.2)) t acc := by
        refine ⟨pi0, pos0, ?_⟩
        rw [stage0]
        refine ⟨at_.phase.imp_right .inl, ?_⟩
        rw [values]
        exact .targetUpdate kind (by rw [at_.name]; exact update)
      refine instance_present borrows H described ready found (initial := initial)
        ⟨fn, pi.stmt, at_.found, source, phase⟩ path ran (off.imp id fun h => ⟨q, h⟩) replay ?_ ?_ False
      · intro p there
        rcases same with rfl | apart
        · exact there
        · exact apart.borrowed p there
      · intro xs t' records ended
        obtain ⟨eq, given⟩ := done ended
        refine ⟨eq, (target_rest given).imp id ?_⟩
        rintro ⟨entry, bindings, dests, next, is, all⟩
        exact ⟨entry, bindings, dests, next, is, fun x hx => all x (List.mem_cons_of_mem _ hx)⟩)
  exact instance_arguments matchHost H described ready found ran stands.standing state listed target
    (CallEdges.given_update (CallEdges.rowReads_measure at_.listed) (CallEdges.declared_of declared)
      ⟨(param, a), by rw [args]; exact List.mem_cons_self, _, updated⟩ read) callee ends order

end Kernel.DescribeProof.CallTaken
