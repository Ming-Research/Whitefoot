module

public import Whitefoot.OwnProofs.StartAgrees
public import Whitefoot.OwnProofs.CaptureEdges

/-! # Captured paths at activation entry and across calls -/

@[expose] public section


namespace Kernel.CaptureArrival

open SharesKept TargetIdentities

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : SeqRun C P Ty}

/-- Record both bindings of the same argument. The entry node may
summarize the parameter, but its known part still names this formal. -/
def FromArgument (b : Body Ty) (s : Store) (act : ActId) (h : Holder Ty) (l : Loc Ty) : Prop :=
  ∃ t held, (h.name, t, BindMode.ref) ∈ b.params ∧
    s.root? (.binding act h.name) = some held ∧
    s.root? (.binding act (entryName h.name)) = some held ∧
    l.known.root = .refParam h.name ∧ l.known.steps = []

/-- No saved reference argument of an activation selects places in a frozen
value. The captures are kept for references to ordinary storage only. -/
def PlainArguments (s : Store) : Prop :=
  ∀ (act : ActId) (x : String) (held : Held),
    s.root? (.binding act (entryName x)) = some held → held.intoFrozen = false

private theorem plain_selection {held : Held} {z : Sel} (plain : held.intoFrozen = false)
    (sel : held.sel? = some z) : z.storage.root.isFrozen = false := by
  cases held with
  | owned => cases sel
  | ref => obtain rfl := Option.some.inj sel; exact plain
  | range => obtain rfl := Option.some.inj sel; exact plain

private theorem zero_away {tc : TypeCells Ty} {val : Valuation} {s : Store}
    {rt : Root → Option Ty} {held : Held} {l : Loc Ty} {name : String} {rb : List String}
    (own : OwnAt 0 rb name l) :
    ReadsAway 0 tc val s rt (fun _ => none) held l := by
  cases l with
  | path => trivial
  | cover => exact fun ne => (ne (Nat.eq_zero_of_le_zero own.1)).elim

/-- Select the actual reference parameter through the transfer from
entryState. This also covers a first node with incoming backedges. -/
theorem entry_paths {fn : Nat} {b : Body Ty} {u : Store} {rt : Root → Option Ty} {act : ActId}
    (checks : R.BodyChecks) (body : R.prog[fn]? = some b) (start : 0 < b.nodes.length)
    (wf : rangesWellFormed u = true) (v : Valuation)
    (refs : ∀ x t, (x, t, BindMode.ref) ∈ b.params → ∃ held z, u.root? (.binding act x) = some held ∧
      u.root? (.binding act (entryName x)) = some held ∧ held.sel? = some z ∧
      argPlaced R.tc u rt b x t z = true)
    (plain : ∀ x t, (x, t, BindMode.ref) ∈ b.params → ∀ held,
      u.root? (.binding act (entryName x)) = some held → held.intoFrozen = false) :
    ∃ a, R.stateAt fn 0 = some a ∧ Paths (FromArgument b u act) R.tc v u rt act
      (TargetIdentities.renew 0 u act (fun _ => none)) b a := by
  obtain ⟨_, pass⟩ := Joins.final_pass checks.accepted checks.formed body
  obtain ⟨a, state⟩ : ∃ a, R.stateAt fn 0 = some a :=
    ⟨_, Realized.stateAt_of (R := R) body (pass.atNode start).before⟩
  have ins := Realized.ins_of_stateAt body state
  have tr := Joins.entry_transfer start ins
  have input := (TargetIdentities.analysis_input ins).2
  rw [(pass.atNode start).before] at ins
  have good : Joins.Good (fun _ => True) a :=
    Option.some.inj (Option.some.inj ins) ▸ (pass.goodAt start).1
  refine ⟨a, state, good, ?_⟩
  intro x hx valid
  obtain ⟨_, hy', name, _, keeps⟩ := tr.refs x hx valid
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hy'
  rw [Holder.atHeader_name] at name
  obtain ⟨t, param, targets⟩ := NodeEntry.entry_holder b y hy
  have param : (x.name, t, BindMode.ref) ∈ b.params := name ▸ param
  obtain ⟨held, z, root, entry, sel, typed⟩ := refs x.name t param
  have typed : argSelection R.tc u rt b x.name t z = true :=
    (Bool.or_eq_true_iff.mp typed).resolve_left
      (Bool.eq_false_iff.mp (plain_selection (plain x.name t param held entry) sel))
  obtain ⟨ts, ht⟩ := SharesKept.sel_targets sel
  have mem : (Loc.path ⟨.refParam x.name, []⟩ : Loc Ty) ∈
      (Holder.atHeader 0 (reboundAt b 0) y).targets := by
    rw [← name]
    unfold Holder.atHeader
    split
    · exact List.mem_eraseDups.mpr (by simp [targets, Loc.atHeader, RPlace.atHeader, headerSteps])
    · simp [targets]
  have holds : locHolds R.tc v u act (.path ⟨.refParam x.name, []⟩) ts held.base = true := by
    cases held <;> simp [Held.targets] at ht
    all_goals
      subst ts
      simp [locHolds, locSelects, Sel.matchesCapture, concretize, rootSel, entry, Held.base,
        Loc.boundedAt, Loc.known, boundedIn, shapedAlong]
  let Q := fun l : Loc Ty => l.known.root = .refParam x.name ∧ l.known.steps = [] ∧
    Joins.Resolved l ∧ (locHolds R.tc v u act l ts held.base && l.knownTyped R.tc v u rt act) = true
  have stable : Joins.StableAt (0, x.name) Q := by
    intro l p crossed old same pre measure
    have kept := stable_known R.tc v u rt act ts held.base (t := (0, x.name)) old.2.2 same pre measure
    obtain ⟨tail, eq⟩ := pre
    rw [old.2.1] at eq
    exact ⟨same.trans old.1, (List.append_eq_nil_iff.mp eq).1, kept⟩
  have bare : (Loc.path ⟨.refParam x.name, []⟩ : Loc Ty).knownTyped R.tc v u rt act = true := by
    simp [Loc.knownTyped, Loc.known, basesTyped]
  obtain ⟨l, member, known, empty, _, hit⟩ := keeps.1 stable
    ⟨_, mem, rfl, rfl, fun _ hs => by simp [Loc.known] at hs, Bool.and_eq_true_iff.mpr ⟨holds, bare⟩⟩
  have own := input x hx l member
  obtain ⟨selects, layout⟩ := Bool.and_eq_true_iff.mp hit
  refine ⟨⟨held, ts, l⟩, ⟨⟨root, ht, member, selects, ?_, layout⟩,
    reads_renewed root ht wf own (zero_away own)⟩, t, held, param, root, entry, known, empty⟩
  · have decl := StructuralRow.param_decl (boundNames_nodup checks.names (List.mem_of_getElem? body)) param
    refine qualified_iff.mpr ⟨t, z, decl, sel, (Bool.or_eq_true_iff.mp typed).imp id fun word => ?_⟩
    obtain ⟨unwritten, placed⟩ := Bool.and_eq_true_iff.mp word
    exact ⟨List.any_eq_true.mpr ⟨l, member, by simp [Loc.mayWord, known, unwritten]⟩, placed⟩

open StartState in
/-- The first machine supplies the bindings before any edge has run. -/
theorem initial_paths (real : R.EntryChecks)
    (plain : PlainArguments (Machine.start R.code : Machine P).store) (v : Valuation) :
    let store := (Machine.start R.code : Machine P).store
    let f : Frame P := frame R.code
    ∃ b a, R.prog[0]? = some b ∧ R.stateAt 0 0 = some a ∧
      Paths (FromArgument b store f.act) R.tc v store (R.rootTy [f] store) f.act
        (TargetIdentities.renew 0 store f.act (fun _ => none)) b a := by
  have point := real.point
  have agrees := real.agrees.2 rfl [] { id := [], frames := [frame R.code] } rfl
  obtain ⟨fn, j, b, a, here, body, state, held⟩ := agrees.1
  have same : (0, 0) = (fn, j) := Option.some.inj (point.symm.trans here)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
  obtain ⟨_, hb, node⟩ := real.first
  rw [body] at hb
  cases hb
  have args := real.arguments.args b body
  have bound := bindings real body
  have ranges : rangesWellFormed (Machine.start R.code : Machine P).store = true := by
    simp only [frameAgrees, heldWellFormed, Bool.and_eq_true] at held
    exact held.1.2.2.2
  obtain ⟨a', state', paths⟩ := entry_paths
    (rt := R.rootTy [frame R.code] (Machine.start R.code : Machine P).store)
    (act := (frame R.code : Frame P).act) real.toBodyChecks body node ranges v (by
      intro x t param
      obtain ⟨v, one, two, _⟩ := entry_pair bound.names bound.copies param
      obtain ⟨z, sel, typed⟩ := args.selections x t param v one
      refine ⟨v, z, ?_, ?_, sel, ?_⟩
      · rw [store_eq R.code]
        exact bound.lookup one
      · rw [store_eq R.code]
        exact bound.lookup two
      · obtain ⟨ts, targets⟩ := SharesKept.sel_targets sel
        have free : ∀ x, RowShares.selRoot z ≠ .binding (Code.entryStart (P := P) R.code).act x := by
          intro y
          cases v with
          | owned => cases sel
          | ref q =>
            obtain rfl := Option.some.inj sel
            exact outside R.code one (.inl (List.mem_singleton_self _)) y
          | range base es =>
            obtain rfl := Option.some.inj sel
            exact outside R.code one (.inr (List.mem_append_left _ (by simp [Held.support, Held.base]))) y
        exact (SharesKept.arg_moved (types (R := R) (f := frame R.code) rfl free) rfl).trans typed)
    (fun _ _ _ held h => plain _ _ held h)
  exact ⟨b, a', body, state', paths⟩


/-- Pushing a frame can add a state binder. At a root that the old
stack already types, all such binders have the same declared type.
This uses only the binder invariant advanced along the actual step. -/
private theorem pushed_types {m n : Machine P} {src : StepSource} {st : Strand P}
    {top : Frame P} {tail : List (Frame P)}
    (reach : R.Reached m) (step : R.Goes m src n)
    (mem : st ∈ n.strands) (stack : st.frames = top :: tail)
    (r : Root) (free : ∀ x, r ≠ .binding top.act x)
    (typed : ∃ T, R.rootTy tail n.store r = some T) :
    R.rootTy st.frames n.store r = R.rootTy tail n.store r := by
  obtain ⟨T, typed⟩ := typed
  cases r with
  | binding a x =>
    have ne : top.act ≠ a := fun eq => free x (by rw [eq])
    simp [SeqRun.rootTy, stackRootTy, stack, ne]
  | state o =>
    have bound := WaitingKept.named_binder (gs := tail) mem
      (fun k hk => by rw [stack]; exact List.mem_cons_of_mem _ hk) typed
    rw [typed]
    cases full : R.rootTy st.frames n.store (.state o) with
    | none =>
      simp only [SeqRun.rootTy, stackRootTy] at full typed
      have append : st.frames = [top] ++ tail := stack
      rw [append, List.findSome?_append, typed] at full
      simp at full
    | some v =>
      have binders := StatementBindings.typed_step reach (StatementBindings.bindersTyped_reached reach) step
      have other := WaitingKept.named_binder (gs := st.frames) mem (fun _ hk => hk) full
      cases binders.agree _ _ _ other bound
      rfl
  | constant => rfl
  | frozen => rfl
  | word => rfl

private theorem call_types (d : RowDone C P Ty) {resume : P} {args : List (String × Held)}
    {callers : List (Frame P)} {n : Machine P} {callee : Frame P} {k : Nat}
    (before : d.st.frames = d.f :: callers)
    (act : callee.act = (d.f.origin, (d.m.counts d.f.origin).acts))
    (stored : n.store = bindArgs d.store callee.act args)
    (next : d.R.nodeOf resume = some (d.fn, k)) :
    d.R.rootTy ({ d.f with point := resume } :: callers) n.store = d.R.rootTy d.st.frames d.store := by
  have types : d.R.rootTy d.st.frames n.store = d.R.rootTy d.st.frames d.store := by
    refine rootTy_same fun g hg x => ?_
    rw [stored]
    refine bindArgs_other _ _ _ _ ?_
    intro y eq
    have lt := StackOrder.below_next d.reached (List.mem_of_find?_eq_some d.running.2.2.1) before hg
    rw [← act, (Root.binding.inj eq).1] at lt
    exact Nat.lt_irrefl _ lt
  rw [← types, before]
  exact congrFun (stackRootTy_point (prog := d.R.prog) (f := d.f) (callers := callers)
    d.point next) n.store

/-- All older frames keep their particular selections when arguments
are bound, including the caller newly moved to its continuation. -/
theorem Paths.pushed (d : RowDone C P Ty) {resume : P} {args : List (String × Held)}
    {callers : List (Frame P)} {n : Machine P} {st : Strand P} {callee g : Frame P}
    {k : Nat} {tracks : Holder Ty → Loc Ty → Prop} {val : Valuation} {G : TargetMap}
    {b : Body Ty} {a : AState Ty}
    (before : d.st.frames = d.f :: callers)
    (step : d.R.Goes d.m (.strand d.strand) n) (mem : st ∈ n.strands)
    (stack : st.frames = callee :: { d.f with point := resume } :: callers)
    (act : callee.act = (d.f.origin, (d.m.counts d.f.origin).acts))
    (stored : n.store = bindArgs d.store callee.act args)
    (next : d.R.nodeOf resume = some (d.fn, k)) (hg : g ∈ d.st.frames)
    (paths : Paths tracks d.R.tc val d.store (d.R.rootTy d.st.frames d.store) g.act G b a) :
    Paths tracks d.R.tc val n.store (d.R.rootTy st.frames n.store) g.act G b a := by
  have low := call_types d before act stored next
  have lt := StackOrder.below_next d.reached (List.mem_of_find?_eq_some d.running.2.2.1) before hg
  rw [← act] at lt
  have away (r : Root) (acc : ExitFacts.accessible d.R.order g.act r) :
      ∀ x, r ≠ .binding callee.act x := by
    intro x eq
    subst r
    exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt acc.le lt)
  have free {r : Root} {x : String} (hit : ExitHistory.RootPoints d.store g.act x r) :
      ∀ y, r ≠ .binding callee.act y := by
    obtain ⟨held, ts, root, targets, sel⟩ := hit
    exact away r (of_points (StackOrder.targetsAfterRow d.reached d.running d.ran root targets) sel)
  refine paths.kept (fun _ => rfl) (ranges_after d) (.of_same ?_) ?_ ?_
  · intro x
    rw [stored]
    exact bindArgs_other _ _ _ _ (away _ ExitFacts.accessible.self)
  · intro _ _ _ r _ hit
    rw [stored]
    exact bindArgs_other _ _ _ _ (free hit)
  · intro _ _ _ r hit typed
    rw [← low] at typed ⊢
    exact pushed_types d.reached step mem stack r (free hit) typed

open RowShares in
/-- Use the actual arguments and copies of the successful call. The
caller and callee use the same store after argument installation. -/
theorem call_paths (d : RowDone C P Ty) {entry resume : P} {args : List (String × Held)}
    {dests : List Place} {callers : List (Frame P)} {n : Machine P} {st : Strand P}
    {callee : Frame P}
    (ctl : d.ctl = .call entry args dests resume)
    (before : d.st.frames = d.f :: callers)
    (step : d.R.Goes d.m (.strand d.strand) n)
    (mem : st ∈ n.strands)
    (stack : st.frames = callee :: { d.f with point := resume } :: callers)
    (act : callee.act = (d.f.origin, (d.m.counts d.f.origin).acts))
    (stored : n.store = bindArgs d.store callee.act args)
    (starts : ∀ fn b, d.R.nodeOf entry = some (fn, 0) → d.R.prog[fn]? = some b → 0 < b.nodes.length)
    (plain : PlainArguments n.store) (v : Valuation) :
    ∃ fn b a, d.R.nodeOf entry = some (fn, 0) ∧ d.R.prog[fn]? = some b ∧
      d.R.stateAt fn 0 = some a ∧ Paths (FromArgument b n.store callee.act) d.R.tc v n.store
        (d.R.rootTy st.frames n.store) callee.act
        (TargetIdentities.renew 0 n.store callee.act (fun _ => none)) b a := by
  obtain ⟨k, fa, cb, next, _, enter, body, _, nodup, whole, refs⟩ := rowCallArguments d ctl
  have outside : StackOrder.ArgumentsOutside callee.act args := by
    have passed := StackOrder.arguments d.toRowWhole
    rw [ctl] at passed
    rw [act]
    exact passed
  have unread : ∀ r, (∀ x, r ≠ .binding callee.act x) → n.store.root? r = d.store.root? r := by
    intro r away
    rw [stored]
    exact bindArgs_other _ _ _ _ away
  have low := call_types d before act stored next
  have wf : rangesWellFormed n.store = true := by
    rw [stored]
    refine List.all_eq_true.mpr fun z hz => ?_
    rcases bindArgs_roots d.store _ args z hz with old | ⟨x, held, hx, rfl⟩
    · exact List.all_eq_true.mp (ranges_after d) z old
    · exact whole _ hx _
  obtain ⟨a, state, paths⟩ := entry_paths (rt := d.R.rootTy st.frames n.store) (act := callee.act)
    (SeqRun.bodyChecks_of_realizes d.reached.1) body (starts fa cb enter body) wf v (by
      intro x t param
      obtain ⟨value, z, one, two, sel, typed⟩ := refs x t param
      refine ⟨value, z, ?_, ?_, sel, ?_⟩
      · rw [stored]
        exact bindArgs_root nodup one
      · rw [stored]
        exact bindArgs_root nodup two
      · obtain ⟨ts, targets⟩ := SharesKept.sel_targets sel
        have far := outside _ one ts targets
        have away : ∀ q : Place, outsideAct callee.act q = true → ∀ x, q.root ≠ .binding callee.act x := by
          intro q out x eq
          simp [outsideAct, eq] at out
        have outsideFrozen := plain_selection (plain callee.act x value
          (by rw [stored]; exact bindArgs_root nodup two)) sel
        have selects := sel_selects targets sel
        have free : ∀ x, selRoot z ≠ .binding callee.act x :=
          of_points (Z := fun r => ∀ x, r ≠ .binding callee.act x)
            ⟨fun q hq => away q (List.all_eq_true.mp far.1 q hq),
              fun q hq => away q (List.all_eq_true.mp far.2 q hq)⟩ (.inl selects)
        have declared := selects_typed targets sel (arg_placed outsideFrozen typed) selects
        have tall := pushed_types d.reached step mem stack _ free (by rw [low]; exact declared)
        rw [low] at tall
        exact (arg_moved tall (unread _ free)).trans typed)
    (fun _ _ _ held h => plain _ _ held h)
  exact ⟨fa, cb, a, enter, body, state, paths⟩

/-- Find the actual suspended frame along the stack, carrying the
allowed writes of each intervening call down to it. -/
private theorem waiting_site (d : RowDone C P Ty) {callers : List (Frame P)}
    (stack : d.st.frames = d.f :: callers) :
    ∀ (rest : List (Frame P)) (holes : List Place) (above : Frame P), (above :: rest) <:+ d.st.frames →
      (∀ p, RowEdits.Entry d p → WaitingWrites.Apart d.R d.m id above rest p) →
      (∀ p, RowEdits.Structural d p → WaitingWrites.Apart d.R d.m (WaitingWrites.parts d.R) above rest p) →
      (∀ p, RowEdits.Entry d p → ∀ c, p.root ≠ .constant c) →
      d.R.SuspendedAgree d.m d.st.frames holes above rest → ∀ g ∈ rest,
        ∃ upper tail fn j b a, WaitingKept.Here d callers upper g tail fn j b a
  | [], _, _, _, _, _, _, _ => fun g mem => by cases mem
  | g :: rest, holes, above, suffix, apart, structural, writes, old => by
    simp only [SeqRun.SuspendedAgree] at old
    obtain ⟨_, waiting, _, older⟩ := old
    obtain ⟨fn, r, b, a, waits⟩ := WaitingWrites.waits_of d.reached waiting
    have here : WaitingKept.Here d callers above g rest fn r b a := ⟨stack, suffix, waits, apart, structural, writes⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨above, rest, fn, r, b, a, here⟩
    · exact waiting_site d stack rest (holes ++ above.dests) g ((List.suffix_cons above _).trans suffix)
        (fun p entry => (apart p entry).down waits (fun w hw => (waits.allows w hw).1) here.order)
        (fun p entry => (structural p entry).down waits (fun w hw => (waits.structural w hw).1) here.order)
        writes older x hx

/-- Locate the checked waiting site of any caller before this row. -/
theorem waiting_at (d : RowDone C P Ty) {callers : List (Frame P)} {g : Frame P}
    (stack : d.st.frames = d.f :: callers) (mem : g ∈ callers) :
    ∃ upper tail fn j b a, WaitingKept.Here d callers upper g tail fn j b a := by
  have old := (agrees_top d.history.agree d.running stack d.point d.body d.state).2
  exact waiting_site d stack callers [] d.f ⟨[], stack.symm⟩
    (fun _ entry => .inl (WaitingWrites.entry_writes (view := id) entry))
    (fun _ entry => .inl (WaitingWrites.entry_writes (view := WaitingWrites.parts d.R) entry))
    (WaitingWrites.entry_not_constant d stack old) old g mem

open RowShares in
/-- Keep the original selection, its suffix and its formation history
through the row above a suspended caller. -/
theorem Paths.through_row (d : RowDone C P Ty) {callers : List (Frame P)}
    {g : Frame P} {fn j : Nat} {b : Body Ty} {a : AState Ty}
    {tracks : Holder Ty → Loc Ty → Prop} {G : TargetMap}
    (stack : d.st.frames = d.f :: callers) (mem : g ∈ callers)
    (point : d.R.nodeOf g.point = some (fn, j)) (body : d.R.prog[fn]? = some b)
    (state : d.R.stateAt fn j = some a)
    (paths : Paths tracks d.R.tc (d.R.val d.m g) d.m.store (d.R.rootTy d.st.frames d.m.store) g.act G b a) :
    Paths tracks d.R.tc (d.R.val d.m g) d.store (d.R.rootTy d.st.frames d.store) g.act G b a := by
  obtain ⟨upper, tail, i, k, c, input, h⟩ := waiting_at d stack mem
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (point.symm.trans h.waits.point))
  obtain rfl := Option.some.inj (body.symm.trans h.waits.body)
  obtain rfl := Option.some.inj (state.symm.trans h.waits.state)
  refine ⟨paths.good, ?_⟩
  intro z hz valid
  obtain ⟨w, hw, origin⟩ := paths.selected z hz valid
  obtain ⟨resolved, suffix⟩ := h.paths hz hw.1.2.2.1
  obtain ⟨keptTargets, keptBase⟩ := h.holder_kept hz valid hw.1
  have moved := (WaitingKept.chain d).witness (RowEdits.lawful d.toRowWhole) (fun bad => resolved _ bad rfl) suffix
    (h.still_read hz hw.1) keptTargets keptBase hw
  refine ⟨w, witness_root moved (RowEdit.known_outside moved.1 fun _ => rfl) resolved suffix (fun _ start => start_rooted (ranges_after d) start) ?_, origin⟩
  intro q hq
  by_cases stateful : ∃ o, q.root = .state o
  · obtain ⟨o, root⟩ := stateful
    have quiet := h.holder_no_begin hz valid hw.1.1 (by rw [hw.1.2.1]; exact hq) root
    exact congrFun (boundary_types d.toRowContext.toInput quiet d.finalBoundary) _
  · exact rootTy_off_state d.R d.st.frames d.m.store d.store fun o eq => stateful ⟨o, eq⟩

/-- From a caller's paths before the returning row, obtain its paths
after all results have been delivered. This works for the resumed
frame and every still waiting frame under it. -/
theorem Paths.return_step {m m1 : Machine P} {s : StrandId} {st : Strand P}
    {f g h : Frame P} {rest : List (Frame P)} {store : Store} {evs : List RowEvent}
    {r : List Owned} {e : List Effect} {i k : Nat} {b : Body Ty} {a : AState Ty}
    {tracks : Holder Ty → Loc Ty → Prop} {G : TargetMap}
    (reach : R.Reached m) (history : R.AgreedRun m)
    (run : R.Running m s st f) (stack : st.frames = f :: g :: rest)
    (res : R.result m st f = .ok store evs (.ret r))
    (step : applyControl R.env (m.afterRow s store evs)
      { st with steps := st.steps + 1, frames := f :: g :: rest } f (g :: rest) (.ret r)
      (RowEvent.accesses evs) (((RowEvent.accesses evs).filter Access.shared).map fun _ => Effect.shared) =
        .next m1 e)
    (hh : h ∈ g :: rest) (point : R.nodeOf h.point = some (i, k))
    (body : R.prog[i]? = some b) (state : R.stateAt i k = some a)
    (paths : Paths tracks R.tc (R.val m h) m.store (R.rootTy st.frames m.store) h.act G b a) :
    Paths tracks R.tc (R.val m h) (commit m1 e).store
      (R.rootTy (g :: rest) (commit m1 e).store) h.act G b a := by
  obtain ⟨_, _, _, _, _, _, site⟩ := at_of reach run res
  let d := contextOf reach history run stack res site
  exact Paths.returned reach history history.agree history.share run stack res step hh point body state
    (Paths.through_row d stack hh point body state paths)

end Kernel.CaptureArrival
