module

public import Whitefoot.DescribeProof.EdgeBegins
public import Whitefoot.DescribeProof.Returns.MovedTarget
public import Whitefoot.DescribeProof.Returns.WrittenArguments
public import Whitefoot.DescribeProof.WaysKept.HostTargets

/-!
# A call that took the value of its destination writes beside it

The calling row leaves the destination of an in-place update empty where it took the
value, and no reference it passes selects a place that meets it [OP-12, EFF-5]. The row
types what it passes in its own store. That store has the shapes of the store the
arguments were evaluated in, but at the destination and below it, so the places have
their types there too (`address_shapes`). This holds of a call that enters a body
(`body_beside`) and of one to the host (`host_beside`), which writes beside the destination as well where the
row copied its value and left it there.
-/

@[expose] public section


namespace Kernel.DescribeProof.Returns

open StateProof StateProof.CallWrites _root_.Kernel.WaysKept

/-! ## Types of addresses by the shapes above them -/

section Shapes

variable {T : Type} {tc : TypeCells T} {s t : Store}

private theorem part_shape {v v' : Owned} (h : (Held.owned v).shape = (Held.owned v').shape) (ty : T) (i : Nat) :
    partTy tc ty v i = partTy tc ty v' i := by
  have by_shape : ∀ v, partTy tc ty v i = match (Held.owned v).shape with
      | .agg _ tag _ =>
        (match tc.variants ty with
          | [] => tc.fields ty
          | vs => (vs[tag]?).getD [])[i]?
      | _ => none := by
    intro v
    cases v <;> rfl
  rw [by_shape v, by_shape v', h]

private theorem look_shape {x y : Option Held} (h : x.map Held.shape = y.map Held.shape) :
    x = y ∨ ∃ v v', x = some (.owned v) ∧ y = some (.owned v') ∧ (Held.owned v).shape = (Held.owned v').shape := by
  cases x with
  | none =>
    cases y with
    | none => exact .inl rfl
    | some => cases h
  | some x =>
    cases y with
    | none => cases h
    | some y =>
      have eq : x.shape = y.shape := Option.some.inj h
      cases x with
      | owned v =>
        cases y with
        | owned v' => exact .inr ⟨v, v', rfl, rfl, eq⟩
        | ref => cases v <;> simp [Held.shape] at eq
        | range => cases v <;> simp [Held.shape] at eq
      | ref =>
        cases y with
        | owned v' => cases v' <;> simp [Held.shape] at eq
        | ref => exact .inl (congrArg some (HeldShape.whole.inj eq))
        | range => simp [Held.shape] at eq
      | range =>
        cases y with
        | owned v' => cases v' <;> simp [Held.shape] at eq
        | ref => simp [Held.shape] at eq
        | range => exact .inl (congrArg some (HeldShape.whole.inj eq))

private theorem below_cons (q : Place) (u v : Path) : (q.below u).below v = q.below (u ++ v) := by
  unfold Place.below
  rw [List.append_assoc]

theorem route_shapes : ∀ (l : Path) (q : Place) (ty : T),
    (∀ a b, l = a ++ b → b ≠ [] → (s.get? (q.below a)).map Held.shape = (t.get? (q.below a)).map Held.shape) →
      RowEdit.route tc s q ty l = RowEdit.route tc t q ty l
  | [], _, _, _ => rfl
  | i :: rest, q, ty, same => by
    have top := same [] (i :: rest) rfl (List.cons_ne_nil _ _)
    have here : q.below [] = q := by
      unfold Place.below
      rw [List.append_nil]
    rw [here] at top
    have one : ∀ a, RowEdit.route tc s (q.below [i]) a rest = RowEdit.route tc t (q.below [i]) a rest :=
      fun a => route_shapes rest (q.below [i]) a fun x y eq ne => by
        rw [below_cons]
        exact same ([i] ++ x) y (by rw [eq]; rfl) ne
    rw [RowEdit.route, RowEdit.route]
    cases rest with
    | nil =>
      rcases look_shape top with eq | ⟨v, v', left, right, shape⟩
      · simp only [eq, one]
      · simp only [left, right, one, part_shape shape]
    | cons j tail =>
      have two : ∀ e, RowEdit.route tc s (q.below [i, j]) e tail = RowEdit.route tc t (q.below [i, j]) e tail :=
        fun e => route_shapes tail (q.below [i, j]) e fun x y eq ne => by
          rw [below_cons]
          exact same ([i, j] ++ x) y (by rw [eq]; rfl) ne
      rcases look_shape top with eq | ⟨v, v', left, right, shape⟩
      · simp only [eq, one, two]
      · simp only [left, right, one, two, part_shape shape]
termination_by l => l.length

/-- The type of an address is read from the shapes of the values strictly above it. -/
theorem address_shapes {rt : Root → Option T} {q : Place}
    (same : ∀ z : Place, z.covers q = true → q.covers z = false →
      (s.get? z).map Held.shape = (t.get? z).map Held.shape) :
    RowEdit.addressTy tc s rt q = RowEdit.addressTy tc t rt q := by
  unfold RowEdit.addressTy
  congr 1
  funext ty
  refine route_shapes q.path ⟨q.root, []⟩ ty fun a b eq ne => same _ (ov_covers_iff.2 ⟨rfl, ⟨b, eq.symm⟩⟩) ?_
  refine Bool.eq_false_iff.2 fun c => ne ?_
  have le : q.path.length ≤ a.length := (ov_covers_iff.1 c).2.length_le
  rw [eq, List.length_append] at le
  exact List.eq_nil_of_length_eq_zero (by omega)

/-- A place apart from the one destination a row left empty has the type it has where the
arguments were evaluated. -/
theorem address_agrees {rt : Root → Option T} {dests : List Place} (agree : BodyStoresAgree s t dests) {q : Place}
    (apart : ∀ d ∈ dests, t.get? d = none → d.overlaps q = false) :
    RowEdit.addressTy tc s rt q = RowEdit.addressTy tc t rt q :=
  address_shapes fun z above _ => agree.2.2 z fun d hd gone over => by
    have off := (Bool.or_eq_false_iff.1 (apart d hd gone)).1
    rw [ov_covers_trans over above] at off
    cases off

end Shapes

variable {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram} {env : Env} {start : EntryStart}
  {received : start.Formed}

/-- **A call that enters a body** writes beside a destination its row left empty. -/
theorem body_beside (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    (ex : Execution (R.started src start received) env (m :: prior)) {s : StrandId} {act : ActId}
    {made : Machine SourcePt} {earlier : List (Machine SourcePt)} {g : Frame SourcePt} {strand : Strand SourcePt}
    {store : Store} {events : List RowEvent} {entry resume : SourcePt} {passed : List (String × Held)}
    {dests : List Place}
    (row : CallRow R src prior s act made earlier g strand store events (.call entry passed dests resume))
    {k : Frame SourcePt} {rs : List Owned} {atEnd : Machine SourcePt}
    (ends : CalleeEnds R src prior s g.act earlier k rs atEnd)
    {q : SPt} {a1 : ArrivalAt (R.setting src)} {args : SValuation → Prop}
    (actual : R.BodyArguments src (SPt.of g.point) q a1 args store passed dests)
    {before after : List (Act (R.setting src))} {info : CallInfo (R.setting src)} {st : State (R.setting src)}
    (into : SymCode.into (R.symbolic src) q = .continuation (SPt.of g.point) before info after)
    (state : R.stateAt src (SPt.of g.point) = some st)
    {v : SValuation} (admits : args v) (covers : CoversUnder (R.setting src) (st.applyAll before) a1 v)
    {dest : Place} (listed : dest ∈ dests) (gone : store.get? dest = none) :
    WrittenBeside (R.cells src) a1.store ((w.realized src env start received).run.rootTy strand.frames store)
      (Listed (callPlaces (R.setting src) (st.applyAll before) info v a1.store)) dest := by
  have code : CodeFormed (R.setting src) (R.symbolic src) (R.derives src) := acceptedCodeFormed R src h.accepts h.reads
  obtain ⟨_, _, well, _⟩ := call_continues_of_reads h.accepts h.reads h.laws into state
  obtain ⟨sent, sentArgs, passedAt⟩ := actual.2 _ _ _ _ into state v admits covers
  refine call_beside (Extend.wellFormed_iff.mp well) (ClauseReads.continuation_formed code into state) sentArgs
    fun e he writes y hy => ?_
  obtain ⟨region, writes⟩ := writes
  have param : (e.name, e.ty) ∈ info.ctx.params := by
    rw [← sentArgs.1]
    exact List.mem_map.mpr ⟨e, he, rfl⟩
  obtain ⟨rty, referent⟩ : ∃ rty, (R.setting src).referent e.ty = some rty := by
    rcases (sentArgs.2.2 e he).2 with ⟨_, _, _, eq, _⟩ | ⟨_, rty, _, _, _, refers, _⟩
    · rw [eq] at hy
      cases hy
    · exact ⟨rty, refers⟩
  obtain ⟨_, _, us, _, targets, fits, _, _, typed⟩ :=
    written_passed h code free ex row into state ends writes param referent (passedAt e he)
  have targets' : e.held.targets = some (heldPlaces e.held) := held_targets (List.mem_append_left _ hy)
  obtain rfl : heldPlaces e.held = us := Option.some.inj (targets'.symm.trans targets)
  have apart : ∀ d ∈ dests, store.get? d = none → d.overlaps y = false := fun d hd none => fits.taken d hd none y hy
  refine ⟨?_, apart dest listed gone⟩
  rw [address_agrees actual.1 apart]
  exact typed y hy

/-- The places the host writes do not meet the destination of an in-place update, whether
the row took its value or left it there [OP-12]. Only a whole binding of the caller, which
takes the result of an ordinary assignment, can be written at too. -/
theorem host_off_target (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env) {prior earlier : List (Machine SourcePt)}
    {s : StrandId} {act : ActId} {made : Machine SourcePt} {g : Frame SourcePt} {strand : Strand SourcePt} {store : Store}
    {events : List RowEvent} {fn : HostFn} {inputs : List Owned} {waits : Bool} {dest : Place} {writes : List Place}
    {next : SourcePt}
    (reach : Reaches (R.started src start received) env (Machine.start (R.started src start received)) made)
    (row : CallRow R src prior s act made earlier g strand store events (.host fn inputs waits dest writes next))
    (other : ∀ y, dest ≠ Place.binding g.act y) {p : Place} (listed : p ∈ writes) : dest.overlaps p = false := by
  obtain ⟨owned, run⟩ := (h.runsAt free reach).owned
  obtain ⟨going, x, found, _, idle, mode, rest, stack⟩ := id row.ready
  obtain rfl : x = strand := Option.some.inj (found.symm.trans row.running)
  refine HostPlaces.with_call (dest := dest) (writes := writes) (name := fn) (args := inputs)
    (waits := waits) (n := next) (evs := events) (store := store)
    (Q := fun _ _ g' _ _ => (∀ y, dest ≠ Place.binding g'.act y) → dest.overlaps p = false)
    ?_ owned run ⟨⟨owned.2.2.1, rfl, Realized.run_calm⟩, going, found, idle, mode, rest, stack⟩ stack row.row other
  intro d _ call other
  rw [call.written] at listed
  obtain ⟨y, mem, eq⟩ := List.mem_map.mp listed
  rw [← eq]
  rcases call.kind with ⟨_, x, _, whole⟩ | ⟨p, eargs, v', ev, sel, matched, _⟩
  · exact absurd whole (other x)
  · have last := call.last
    have check := call.check
    rw [ev] at last check
    obtain ⟨r, i, q, v, T, inRow, cat, actual, place, _⟩ := call.entry mem
    rw [ev] at actual
    exact d.updateApart last call.body check inRow cat actual place (HostSites.pending call) sel matched

/-- **A call to the host** writes beside the destination of an in-place update. -/
theorem host_beside (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env) {prior earlier : List (Machine SourcePt)}
    {s : StrandId} {act : ActId} {made : Machine SourcePt} {g : Frame SourcePt} {strand : Strand SourcePt} {store : Store}
    {events : List RowEvent} {fn : HostFn} {inputs : List Owned} {waits : Bool} {dest : Place} {writes : List Place}
    {next : SourcePt}
    (reach : Reaches (R.started src start received) env (Machine.start (R.started src start received)) made)
    (row : CallRow R src prior s act made earlier g strand store events (.host fn inputs waits dest writes next))
    {q : SPt} {before after : List (Act (R.setting src))} {info : CallInfo (R.setting src)} {st : State (R.setting src)}
    (into : SymCode.into (R.symbolic src) q = .continuation (SPt.of g.point) before info after)
    (state : R.stateAt src (SPt.of g.point) = some st) {a1 : ArrivalAt (R.setting src)} {v : SValuation}
    {sent : List (RootEntry (R.setting src).toRelSetting)} {value : Held} {values : List Held}
    (given : HostGives R src made g strand store fn inputs writes sent value values)
    (arguments : ReturnArgs (R.setting src) (st.applyAll before) info v sent) (name : fn = info.callee)
    (agree : BodyStoresAgree a1.store store [dest]) (other : ∀ y, dest ≠ Place.binding g.act y) :
    WrittenBeside (R.cells src) a1.store ((w.realized src env start received).run.rootTy strand.frames store)
      (Listed (callPlaces (R.setting src) (st.applyAll before) info v a1.store)) dest := by
  have code : CodeFormed (R.setting src) (R.symbolic src) (R.derives src) := acceptedCodeFormed R src h.accepts h.reads
  obtain ⟨_, _, well, _⟩ := call_continues_of_reads h.accepts h.reads h.laws into state
  obtain ⟨sig, _, _, targets, declared, passed, _, _⟩ := given
  obtain ⟨sigName, _⟩ := host_signature h free reach row state declared
  have distinct := (List.nodup_cons.mp arguments.2.1).2
  refine call_beside (Extend.wellFormed_iff.mp well) (ClauseReads.continuation_formed code into state) arguments
    fun e he wrote y hy => ?_
  obtain ⟨region, wrote⟩ := wrote
  have listed : y ∈ writes := host_listed passed distinct he (by
    rw [sigName, name]
    exact List.mem_map.mpr ⟨_, wrote, rfl⟩) hy
  have apart := host_off_target h free reach row other listed
  refine ⟨?_, apart⟩
  rw [address_agrees agree fun d hd _ => by rw [List.mem_singleton.1 hd]; exact apart]
  obtain ⟨owned, run⟩ := (h.runsAt free reach).owned
  obtain ⟨going, x, found, _, idle, mode, rest, stack⟩ := id row.ready
  obtain rfl : x = strand := Option.some.inj (found.symm.trans row.running)
  refine HostPlaces.with_call (dest := dest) (writes := writes) (name := fn) (args := inputs)
    (waits := waits) (n := next) (evs := events) (store := store)
    (Q := fun R' _ _ st' u => (RowEdit.addressTy R'.tc u (R'.rootTy st'.frames u) y).isSome = true)
    ?_ owned run ⟨⟨owned.2.2.1, rfl, Realized.run_calm⟩, going, found, idle, mode, rest, stack⟩ stack row.row
  intro d _ call
  rw [call.written] at listed
  obtain ⟨z, mem, eq⟩ := List.mem_map.mp listed
  obtain ⟨_, _, _, _, _, address⟩ := call.address mem
  rw [← eq, address]
  rfl

end Kernel.DescribeProof.Returns
