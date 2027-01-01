module

public import Whitefoot.DescribeProof.Expressions.CallTaken

/-!
# Starts of source and supplied functions (#2154)

The symbolic call has no reference parameters and the row checks that
the values are owned. Both kinds of start therefore use the same proof
of what the arguments give, including starts with no bound handle.
-/

@[expose] public section


namespace Kernel.DescribeProof.CallTaken

open Arguments CallPoints

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed} {w : Witness R}
  {permits : HostPermits} {m : Machine SourcePt} {prior : List (Machine SourcePt)}

variable {s : StrandId} {f : Frame SourcePt} {strand : Strand SourcePt} {fn : SourceFn} {tree : Tree}
  {rd : ActReads (R.setting src)} {fuel : Nat} {written : Tree → Tree} {st : State (R.setting src)}
  {inputs : SValuation → Prop} {before : List (Act (R.setting src))} {info : CallInfo (R.setting src)}

theorem instance_values {prm : RowParams} {source : Source} {caller : String} {marked : Option String}
    {e : Tree} {ck : List Tree} {t : CallTarget} {ts : List Tree}
    (kids : e.kids = [.node "call" ck]) (inst : instanceOf? prm source caller marked e = some (t, ts)) :
    ts = (callArgs ck).map (·.2) := by
  simp only [instanceOf?, kids] at inst
  split at inst
  · cases inst
  split at inst
  · obtain ⟨_, _, eq⟩ := Option.map_eq_some_iff.1 inst
    cases eq
    rfl
  · cases inst

/-- Passing checks modes without changing a value or its parameter name. -/
theorem passed_pairs (ps : List (String × PassMode)) (hs : List Held) :
    match passArgs ps hs with
    | .ok args => args = (ps.map (·.1)).zip hs
    | .error why => stuckOwner why ≠ some .operations := by
  have arity : stuckOwner "a call whose arguments are not one for each parameter" ≠ some .operations := by
    decide +kernel
  have modeError : stuckOwner "an argument whose value is not of its parameter's mode" ≠ some .operations := by
    decide +kernel
  induction ps generalizing hs with
  | nil => cases hs <;> first | rfl | exact arity
  | cons p ps ih =>
    obtain ⟨x, mode⟩ := p
    cases hs with
    | nil => exact arity
    | cons h hs =>
      have rest := ih hs
      rw [passArgs]
      cases eq : passArgs ps hs with
      | error why => rw [eq] at rest; exact rest
      | ok args =>
        rw [eq] at rest
        change args = _ at rest
        subst args
        cases mode <;> cases h <;> first | rfl | exact modeError

/-- Use the written pairs for the operand walk. The continuation still
checks every mode and binds the entry copies of reference parameters. -/
theorem instance_walk {Q : Type} {prm : RowParams} {source : Source} {act : ActId}
    {scope : List (String × String)} {fuel : Nat} {ts : List Tree} {ps : List (String × PassMode)}
    (count : ts.length = ps.length) (k : List (String × Held) → Row Q) :
    withAtoms prm source act scope fuel ts (fun hs => withPassed ps hs k) =
      withArgs prm source act scope fuel ((ps.map (·.1)).zip ts) (fun args =>
        match passArgs ps (args.map (·.2)) with
        | .error why => .outside why
        | .ok _ => k (boundArgs (referencesOf ps) args)) := by
  unfold withArgs
  rw [List.map_snd_zip (by simp [count]), List.map_fst_zip (by simp [count])]
  apply atoms_continue
  intro hs len
  have size : hs.length ≤ (ps.map (·.1)).length := by simp [len, count]
  simp only [List.map_snd_zip size, withPassed]
  have passed := passed_pairs ps hs
  cases eq : passArgs ps hs with
  | error => rfl
  | ok args =>
    rw [eq] at passed
    change args = _ at passed
    subst args
    rfl

private theorem target_start_evaluates {r : StrandReach} {act : ActId} {fuel' : Nat}
    {t : CallTarget} {ts : List Tree} {dest : Option Place} {resume : Option SourcePt}
    (count : ts.length = t.params.length) :
    Evaluates R src r rd act ((t.params.map (·.1)).zip ts) Started
      (startTargetRow (fun q _ => q) (R.params src) (R.source src) act rd.names fuel' t ts dest resume) := by
  unfold startTargetRow
  rw [instance_walk count]
  refine ⟨fuel', _, rfl, fun args u acc => ?_⟩
  dsimp only
  split
  · rename_i why failure
    have fine := passed_pairs t.params (args.map (·.2))
    rw [failure] at fine
    exact FormsProof.does_outside fun owner => absurd owner fine
  · split
    · exact FormsProof.does_outside fun owner => absurd owner (by decide +kernel)
    · rename_i vs owned
      have plain : (ownedAll (args.map (·.2))).isSome = true := by
        simp only [boundArgs, List.map_append] at owned
        have prefixOwned : ∀ (xs ys : List Held), (ownedAll (xs ++ ys)).isSome = true →
            (ownedAll xs).isSome = true := by
          intro xs ys
          induction xs with
          | nil => exact fun _ => rfl
          | cons h xs ih =>
            cases h <;> simp [ownedAll] <;> exact ih
        exact prefixOwned _ _ (congrArg Option.isSome owned)
      split
      · exact FormsProof.does_finish ⟨rfl, rfl, plain, _, _, _, _, _, rfl⟩
      · exact FormsProof.does_outside fun owner => absurd owner (by decide +kernel)
      · exact FormsProof.does_outside fun owner => absurd owner FormsProof.normalExit_apart

/-- What the row of a start takes of the arguments. -/
theorem started_given (H : Known w permits src env start received m prior) (ready : Ready m s f)
    (found : m.strand? s = some strand) (at_ : At R src f.point fn tree rd fuel written)
    (state : R.stateAt src (SPt.of f.point) = some st)
    (stands : R.StandingWalk src m prior s f.readAct (SPt.of f.point) (R.reading src m prior s f) inputs)
    (listed : (SPt.of f.point, before, info) ∈ (R.symbolic src).starts)
    {e : Tree} (call : RowStart tree e) (plain : tree.prod = "let_stmt" → (formOf tree).any (·.2 == "tuple") = false)
    {launch : String → String} {result site : String}
    (read : startCall (R.params src) (R.stateParams src) (R.source src) fn.name rd fuel e launch result site = some (before, info))
    {store : Store} {events : List RowEvent} {c : Control SourcePt}
    (ran : execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .ok store events c)
    (evaluates : c.evaluatesArguments = true) :
    ArgumentsTaken R src m s f st before info (R.reading src m prior s f) inputs store events c := by
  obtain ⟨name, as, decl, is, _, none_, read⟩ := start_read read
  have row : (∃ ck, e.kids = [.node "call" ck] ∧ ∀ n ∈ as.map (·.2), n ∈ (callArgs ck).map (·.2)) ∧
      CallShape.Leads (Evaluates R src strand.reach rd f.readAct as Started)
        (Code.rowAt (R.code src) f.point f.act) := by
    unfold startedCall? at is
    split at is
    · rename_i g args spawn
      cases is
      exact ⟨(spawnOf_args spawn).2, start_leads H ready found at_ (siteless ran evaluates) call spawn plain⟩
    · rename_i spawn
      obtain ⟨⟨t, ts⟩, inst, eq⟩ := Option.map_eq_some_iff.1 is
      cases eq
      have count := at_.arity (.inr ⟨rfl, call⟩) inst
      have full : (((t.params.map (·.1)).zip ts).map (·.2)) = ts := List.map_snd_zip (by simp [count])
      obtain ⟨ck, marked⟩ := SourceStarts.instance_call inst
      have kids := (SourceStarts.spawnCall_shape marked).1
      refine ⟨⟨ck, kids, ?_⟩, ?_⟩
      · rw [full, instance_values kids inst]
        exact fun _ h => h
      obtain ⟨pi, stEq, sc, _, row⟩ := row_stmt H ready found at_ (siteless ran evaluates) (at_.unguarded (by
        cases call with
        | bound kind | alone kind => rw [kind]; decide))
      subst tree
      rw [row]
      rcases CallShape.stmtRow_starts_target (mk := fun q _ => q) (info := posInfo) (name := fn.name)
        (pos := f.point.pos) (caller := none) (act := f.readAct) (f := fn) at_.one call spawn inst plain with
        ⟨dest, resume, eq⟩ | stops
      · rw [eq, sc]
        exact .inl (target_start_evaluates count)
      · exact .inr stops
  obtain ⟨⟨ck, kids, sub⟩, leads⟩ := row
  have listed := List.mem_append_right (R.symbolic src).continuations listed
  have present : Present H ready found rd as Started := by
    refine present_of_end H ready found ran ?_
    intro args started x p keys mem
    have no := ownedAll_plain started.1 (.ref p keys) (List.mem_map.2 ⟨_, mem, rfl⟩)
    cases no
  have ends := (arguments_row H ready (by simp [SiteCode.preparationNames, siteless ran evaluates]) found at_ state stands listed call.call kids sub read leads present).ok ran
  obtain ⟨value, nm, ps, b, out, args, made, rfl, values, refs, done, agrees, owned, entry, dest, next, walk,
    extra, rfl⟩ := ends
  refine ⟨b, out, done.along.taken, done.entry, done.place, done.took, agrees, ?_⟩
  have flags : ∀ p ∈ ps, p.2.2.2 = false := by
    intro p hp
    cases flag : p.2.2.2 with
    | false => rfl
    | true =>
      have mem : (p.1, p.2.2.1) ∈ info.refs := by
        rw [refs]
        exact List.mem_filterMap.2 ⟨p, hp, by rw [flag]; rfl⟩
      rw [none_] at mem
      cases mem
  intro v holds covers
  obtain ⟨params, ret, all⟩ := done.passes H.base.laws made values refs
    (EntryRows.listed_formed H.base.accepts listed state) (borrowed := []) flags
    (fun x hx => ownedAll_plain owned x.2 (List.mem_map.2 ⟨x, hx, rfl⟩)) v holds covers
  exact ⟨params, ret, fun e he => List.mem_append_left _ (all e he)⟩

/-- A row that starts a call takes the acts of its arguments, and opens no atomic
state. -/
theorem starts_take (H : Known w permits src env start received m prior) (ready : Ready m s f)
    (found : m.strand? s = some strand) (listed : (SPt.of f.point, before, info) ∈ (R.symbolic src).starts)
    (state : R.stateAt src (SPt.of f.point) = some st)
    (traced : R.Walked src s f.readAct (m :: prior) (SPt.of f.point) (R.reading src m prior s f) inputs)
    {store : Store} {events : List RowEvent} {c : Control SourcePt}
    (ran : execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] = .ok store events c)
    (evaluates : c.evaluatesArguments = true) :
    (R.symbolic src).opens (PointReading.statement f.point) = [] ∧
      ArgumentsTaken R src m s f st before info (R.reading src m prior s f) inputs store events c := by
  obtain ⟨fn, tree, rd, fuel, written, at_, plain, e, launch, result, site, call, read⟩ :=
    start_at H.base.reads (Others.ready_plain H.runs ready) listed
  refine ⟨?_, started_given H ready found at_ state ⟨_, traced, .inl rfl⟩ listed call plain read ran evaluates⟩
  rw [statement_plain H ready]
  exact at_.opens fun _ _ _ zero => CallCloses.start_shut at_.one call zero

end Kernel.DescribeProof.CallTaken
