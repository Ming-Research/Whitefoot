module

public import Whitefoot.OwnProofs.CallReturn
public import Whitefoot.OwnProofs.RowControl
public import Whitefoot.OwnProofs.WaitingCreate

/-!
# Part L4: the step that starts a strand (#1799)

`StartStepAgrees`, for every program, from `RowEventsAgreeShared` and
`OtherStrandsAgree`. After its row a start binds its arguments, all of them
owned values, in the first activation of a new strand, and records the start
alone: an owned value binds no reference.

* The new strand's one frame agrees with the state on entry to its function,
  as a callee's does (`EntryBindings.agree`), also where the function's first
  node is a loop head (`SeqRun.ReachedOver.atEntry`).
* The starting strand reads no binding of the new strand's activation: each
  reference one of its frames holds selects bindings of its own strand,
  constants or states (`StackOrder.targetsAfterRow`), and no frame of it is the
  new activation (`OwnStep.fresh_child`). So its frames agree as they did after
  the row (`Reads`), and the running one goes on at the node after the start.
-/

@[expose] public section


namespace Kernel
namespace RowControl

open StrandLocal

/-! ## Two stores that agree at the roots some frames read -/

section Reads
variable {P : Type} {Z : Root → Prop} {store store' : Store} {frames callers : List (Frame P)}

/-- `store'` holds what `store` does at the roots `Z` names, among which is
every root the frames `frames` read. -/
structure Reads (Z : Root → Prop) (store store' : Store) (frames : List (Frame P)) : Prop where
  same : SameOn Z store store'
  distinct : (store.roots.map (·.1)).Nodup
  distinct' : (store'.roots.map (·.1)).Nodup
  walk : WalkFacts Z store
  own : ∀ g ∈ frames, ∀ n, Z (.binding g.act n)
  named : ∀ g ∈ frames, ∀ n, NamedIn Z store g.act n
  ranges : rangesWellFormed store' = rangesWellFormed store
  kept : ∀ g ∈ frames, FrozenBindings.FrozenKept store store' g.act

variable {C Ty : Type} [DecidableEq Ty] {R : SeqRun C P Ty} {x y : Machine P}

theorem Reads.agrees {lent : ObjId → Bool} (h : Reads Z store store' frames) {g : Frame P} (mem : g ∈ frames)
    {tc : TypeCells Ty}
    {val : Valuation} {trace : History} {rt : Root → Option Ty} {b : Body Ty} {holes releasing : List Place}
    {a : AState Ty} {waiting : List (String × Place)}
    (lands : ∀ z ∈ a.holders, z.invalid = none → ∀ held, store.root? (.binding g.act z.name) = some held →
      held.intoFrozen = true →
      ∃ l ∈ z.targets, locHolds tc val store' g.act l (held.targets.getD []) held.base = true)
    (old : frameAgrees lent tc val store trace rt b g.act holes releasing a waiting = true) :
    frameAgrees lent tc val store' trace rt b g.act holes releasing a waiting = true :=
  frameAgrees_local h.same (h.kept g mem).1 h.distinct h.distinct' (h.own g mem) (fun _ _ _ _ => h.named g mem _)
    (fun z _ _ => h.named g mem z.name) h.ranges
    (fun z hz valid held ts root targets hit => by
      cases into : held.intoFrozen with
      | false =>
        obtain ⟨l, hl, here⟩ := List.any_eq_true.mp hit
        exact List.any_eq_true.mpr
          ⟨l, hl, hloc_of_same h.walk h.same (h.own g mem) root targets (h.named g mem z.name held root) into l here⟩
      | true =>
        obtain ⟨l, hl, here⟩ := lands z hz valid held root into
        rw [targets] at here
        exact List.any_eq_true.mpr ⟨l, hl, here⟩)
    (fun _ _ _ _ _ _ _ valid => valid) old

omit [DecidableEq Ty] in
theorem Reads.types (h : Reads Z store store' frames) : R.rootTy frames store' = R.rootTy frames store :=
  stackRootTy_congr (prog := R.prog) (nodeOf := R.nodeOf) h.same frames
    fun g mem => .of_all (h.own g mem)

theorem Reads.suspended [Code C P] (h : Reads Z x.store y.store frames) (trace : y.trace = x.trace)
    (val : ∀ g, R.val y g = R.val x g) (sub : ∀ g ∈ callers, g ∈ frames)
    (dests : ∀ g ∈ frames, ∀ p ∈ g.dests, Z p.root)
    (lands : ∀ g ∈ callers, SharesKept.FrozenLands R (R.val x g) x.store y.store g)
    {f : Frame P} (mem : f ∈ frames) {holes : List Place}
    (old : R.SuspendedAgree x frames holes f callers) : R.SuspendedAgree y frames holes f callers := by
  refine suspendedAgree_local (R := R) (older := callers) sub ?_ ?_ ?_ callers holes f mem (fun _ hg => hg) old
  · rintro g hg hs rel ⟨fn, j, b, a, hn, hb, ha, agree⟩
    refine ⟨fn, j, b, a, hn, hb, ha, ?_⟩
    rw [val g, trace, h.types (R := R)]
    exact h.agrees (sub g hg) (lands g hg fn j b a hn hb ha) agree
  · intro g hg above ha
    exact waitsHeldAt_local (R := R) h.same (h.own g (sub g hg)) (h.own above ha)
  · rintro g hg above ha rest hs more ⟨⟨fn, j, b, a, hn, hb, hst, free⟩, ready, distinct⟩
    refine ⟨⟨fn, j, b, a, hn, hb, hst, fun z hz valid v hv => free z hz valid v ?_⟩, fun i p hp => ?_, distinct⟩
    · rw [← h.same.root _ (h.own g (sub g hg) z.name)]
      exact hv
    · obtain ⟨fa, b', t, h1, h2, h3, position⟩ := ready i p hp
      refine ⟨fa, b', t, h1, h2, h3, ?_⟩
      have mine : ∀ w ∈ g :: rest, w ∈ frames := by
        intro w hw
        rcases List.mem_cons.mp hw with same | hw
        · rw [same]
          exact sub g hg
        · exact sub w (more w hw)
      have types : R.rootTy (g :: rest) y.store = R.rootTy (g :: rest) x.store :=
        stackRootTy_congr (prog := R.prog) (nodeOf := R.nodeOf) h.same (g :: rest)
          (fun w hw => .of_all (h.own w (mine w hw)))
      rw [types, ExitOthers.pendingPosition_same h.same (dests above ha p (List.mem_of_getElem? hp))]
      exact position

end Reads

/-- A root that is no binding strand `i` runs. -/
def Elsewhere (ord : ActOrder) (i : StrandId) : Root → Prop
  | .binding a _ => ord.home a.1 ≠ i
  | _ => True

theorem elsewhere_of_accessible {ord : ActOrder} {i : StrandId} {a : ActId} (ne : ord.home a.1 ≠ i) :
    ∀ r, ExitFacts.accessible ord a r → Elsewhere ord i r := by
  intro r hr
  cases r with
  | binding b x => exact fun e => ne (hr.1.symm.trans e)
  | _ => exact trivial

variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

/-! ## What a start passes -/

/-- Each argument of a start is an owned value of its parameter's type. -/
theorem args_owned {c : Ctx Ty} {val : Valuation} {store : Store} {act : ActId} {sa : AState Ty} :
    ∀ (ts : List Ty) (ls : List (Leaf Ty)) (hs : List Held),
      argsMatch c val store act sa ts (ls.map Arg.own) hs = true →
      ∀ (k : Nat) (h : Held), hs[k]? = some h →
        ∃ t v, ts[k]? = some t ∧ h = .owned v ∧ fitsTy c.tc t v = true := by
  intro ts
  induction ts with
  | nil =>
    intro ls hs ok k h here
    cases ls with
    | nil =>
      cases hs with
      | nil => simp at here
      | cons _ _ => simp [argsMatch] at ok
    | cons _ _ => simp [argsMatch] at ok
  | cons t ts ih =>
    intro ls hs ok k h here
    cases ls with
    | nil => simp [argsMatch] at ok
    | cons l ls =>
      cases hs with
      | nil => simp [argsMatch] at ok
      | cons w ws =>
        simp only [List.map_cons, argsMatch, Bool.and_eq_true] at ok
        cases w with
        | owned v =>
          cases k with
          | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at here
            exact ⟨t, v, rfl, here.symm, ok.1⟩
          | succ k =>
            rw [List.getElem?_cons_succ] at here
            obtain ⟨t', v', h1, h2, h3⟩ := ih ls ws ok.2 k h here
            exact ⟨t', v', by rw [List.getElem?_cons_succ]; exact h1, h2, h3⟩
        | ref _ _ => simp at ok
        | range _ _ _ => simp at ok

variable (d : RowDone C P Ty) {callers : List (Frame P)} {m' : Machine P} {entry n : P}
  {args : List (String × Held)} {dest : Option Place} {walk : Option (Owned → List ObjId)}

/-- What the arguments of a start are: owned values, one for each parameter of
the started function, which has no reference parameter. -/
structure StartArgs (entry : P) (args : List (String × Held)) (fa : Nat) (cb : Body Ty) : Prop where
  point : d.R.nodeOf entry = some (fa, 0)
  body : d.R.prog[fa]? = some cb
  own : ∀ p ∈ cb.params, p.2.2 = .own
  bound : cb.boundNames = cb.params.map (·.1)
  host : cb.host = none
  names : args.map Prod.fst = cb.params.map (·.1)
  values : ∀ (k : Nat) (h : Held), (args.map Prod.snd)[k]? = some h →
    ∃ x t v, cb.params[k]? = some (x, t, BindMode.own) ∧ h = .owned v ∧ fitsTy d.R.tc t v = true

theorem start_args (ctl : d.ctl = .start entry args dest n walk) :
    ∃ fa cb, StartArgs d entry args fa cb := by
  have checks := d.toRowWhole.stepChecks
  have acts := checks.1
  simp only [stepActs, Bool.and_eq_true] at acts
  have matched := acts.2
  have passed := (stepLeaves_parts checks.2).callArgsMatch
  rw [ctl] at matched passed
  obtain ⟨fa, eargs, target, last, point, _⟩ := Strands.controlMatches_start matched
  have typed := typed_last_event d.reached.1.2.2.2.1 d.body d.atNode last
  simp only [evTyped] at typed
  cases found : d.R.prog[fa]? with
  | none => simp [found] at typed
  | some cb =>
    simp only [found, Bool.and_eq_true] at typed
    have own : ∀ p ∈ cb.params, p.2.2 = .own :=
      fun p hp => beq_iff_eq.mp (List.all_eq_true.mp typed.1.2 p hp)
    have refs : cb.params.filter (·.2.2 == .ref) = [] :=
      List.filter_eq_nil_iff.mpr fun p hp => by simp [own p hp]
    have bound : cb.boundNames = cb.params.map (·.1) := by
      unfold Body.boundNames
      rw [refs, List.map_nil, List.append_nil]
    have names : args.map Prod.fst = ((d.R.prog[fa]?).map Body.boundNames).getD [] := by
      unfold controlMatches at matched
      generalize nodeReleases d.context d.input d.node.evs = r at matched
      obtain ⟨rels, ends⟩ := r
      simp only [last, Bool.and_eq_true, beq_iff_eq] at matched
      exact matched.2.1.1.2.1
    have host : cb.host = none := by
      have formed : hostsFormed d.R.prog = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
        (Bool.and_eq_true_iff.mp d.reached.1.2.1).2).2).2
      have body := List.all_eq_true.mp formed d.b (List.mem_of_getElem? d.body)
      have event := List.all_eq_true.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp body).2 d.node
        (List.mem_of_getElem? d.atNode)) _ (Ev.mem_of_getLast? last)
      simpa [found] using event
    refine ⟨fa, cb, point, found, own, bound, host, ?_, ?_⟩
    · rw [names, found]
      exact bound
    · intro k h here
      simp only [callArgsMatch, last] at passed
      obtain ⟨t, v, ht, eq, fit⟩ := args_owned _ _ _ passed k h here
      simp only [paramTys, found, Option.map_some, Option.getD_some, List.getElem?_map] at ht
      obtain ⟨⟨x, u, mode⟩, hp, same⟩ := Option.map_eq_some_iff.mp ht
      have same' : u = t := same
      subst same'
      have mine : mode = .own := own _ (List.mem_of_getElem? hp)
      subst mine
      exact ⟨x, u, v, hp, eq, fit⟩

namespace StartArgs
variable {d} {fa : Nat} {cb : Body Ty} {act : ActId}

theorem length (h : StartArgs d entry args fa cb) : args.length = cb.params.length := by
  simpa using congrArg List.length h.names

theorem owned (h : StartArgs d entry args fa cb) : ∀ z ∈ args, ∃ v, z.2 = .owned v := by
  intro z hz
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hz
  obtain ⟨_, _, v, _, eq, _⟩ := h.values k z.2 (by rw [List.getElem?_map, hk]; rfl)
  exact ⟨v, eq⟩

/-- An owned value binds no reference. -/
theorem quiet (h : StartArgs d entry args fa cb) : bindEvents act args = [] := by
  unfold bindEvents
  apply List.filterMap_eq_nil_iff.mpr
  rintro ⟨x, w⟩ hz
  obtain ⟨v, eq⟩ := h.owned _ hz
  have eq' : w = .owned v := eq
  subst eq'
  rfl

theorem passes (h : StartArgs d entry args fa cb) {x : String} {t : Ty} (mem : (x, t, BindMode.own) ∈ cb.params) :
    ∃ v, (x, Held.owned v) ∈ args ∧ fitsTy d.R.tc t v = true := by
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp mem
  have lt := (List.getElem?_eq_some_iff.mp hk).1
  rw [← h.length] at lt
  obtain ⟨z, hz⟩ : ∃ z, args[k]? = some z := ⟨_, List.getElem?_eq_getElem lt⟩
  obtain ⟨y, u, v, hp, eq, fit⟩ := h.values k z.2 (by rw [List.getElem?_map, hz]; rfl)
  rw [hk] at hp
  cases hp
  have name : z.1 = x := by
    have both := congrArg (fun l : List String => l[k]?) h.names
    simp only [List.getElem?_map, hz, hk, Option.map_some, Option.some.injEq] at both
    exact both
  obtain ⟨y, w⟩ := z
  have name' : y = x := name
  have eq' : w = .owned v := eq
  subst name' eq'
  exact ⟨v, List.mem_of_getElem? hz, fit⟩

theorem no_ref (h : StartArgs d entry args fa cb) {x : String} {t : Ty} {Q : Prop}
    (mem : (x, t, BindMode.ref) ∈ cb.params) : Q := by
  have e : BindMode.ref = .own := h.own _ mem
  cases e

/-- A function a start enters has no effect row: each entry names a reference
parameter [EFF-1]. -/
theorem no_row (h : StartArgs d entry args fa cb) : cb.row = [] := by
  have rows : rowsOnRefParams d.R.prog = true :=
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp d.reached.1.2.1).2).1
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro e he
  obtain ⟨⟨x, t, m⟩, hm, both⟩ := List.any_eq_true.mp
    (List.all_eq_true.mp (List.all_eq_true.mp rows cb (List.mem_of_getElem? h.body)) e he)
  have mode : m = .own := h.own _ hm
  subst mode
  simp at both

theorem bindings (h : StartArgs d entry args fa cb)
    (fresh : ∀ x v, (Root.binding act x, v) ∉ d.store.roots) : EntryBindings cb d.store act args := by
  obtain ⟨_, _, _, _, _, _, _, _, formed, _⟩ := d.reached.1
  have mem := List.mem_of_getElem? h.body
  refine ⟨fresh, boundNames_nodup formed mem, h.names.trans h.bound.symm, ?_⟩
  have rest : args.drop cb.params.length = [] := List.drop_eq_nil_of_le (Nat.le_of_eq h.length)
  have want : ∀ as : List (String × Held), (cb.params.zip as).filterMap
      (fun (p, (_, w)) => if p.2.2 == BindMode.ref then some w else none) = ([] : List Held) := by
    intro as
    apply List.filterMap_eq_nil_iff.mpr
    rintro ⟨⟨x, t, m⟩, ⟨y, w⟩⟩ hz
    have mode : m = .own := h.own _ (List.of_mem_zip hz).1
    subst mode
    rfl
  show ((((args.drop cb.params.length).map (·.2)).length ==
      ((cb.params.zip (args.take cb.params.length)).filterMap
        (fun (p, (_, w)) => if p.2.2 == BindMode.ref then some w else none)).length &&
    (((args.drop cb.params.length).map (·.2)).zip
      ((cb.params.zip (args.take cb.params.length)).filterMap
        (fun (p, (_, w)) => if p.2.2 == BindMode.ref then some w else none))).all
      fun (a, b) => a.sameRef b)) = true
  rw [rest, want]
  rfl

end StartArgs

/-! ## The machine a start leaves -/

/-- The strand a start starts. -/
def child : StrandId := d.f.origin ++ [(d.m.counts d.f.origin).started]

/-- The one frame of the started strand. -/
abbrev started (entry : P) : Frame P := { point := entry, act := (child d, 0), origin := child d }

theorem start_machine (h : d.R.StepFrom d.m d.strand d.st m') (frames : d.st.frames = d.f :: callers)
    (ctl : d.ctl = .start entry args dest n walk) :
    ∃ (S X : Strand P) (mc : Machine P) (e : List Effect), m' = commit (mc.setStrand X) e ∧
      mc.strands = d.m.strands ++ [S] ∧
      (S.id = child d ∧ S.pending = [] ∧ S.mode = .run ∧ S.frames = [started d entry]) ∧
      (X.id = d.st.id ∧ X.mode = d.st.mode ∧ X.pending = d.st.pending ∧
        X.frames = { d.f with point := n, children := d.f.children ++ [child d] } :: callers) ∧
      mc.store = bindArgs d.store (child d, 0) args ∧
      ∃ new : List Event, mc.trace = (rowMachine d).trace ++ new.toArray ∧
        ∀ x ∈ new, x.kind ∈ EvKind.start (child d) :: bindEvents (child d, 0) args := by
  have res := d.ran
  rw [ctl] at res
  obtain ⟨m2, e, control, eq⟩ := rowStep_of_stepFrom h d.running.2.2.2.1 d.running.2.2.2.2.1 frames res
  simp only [applyControl, Machine.afterRow_counts] at control
  cases control
  refine ⟨{ id := child d, frames := [started d entry], resultTo := dest, resultRelease := walk }, _, _, _, eq, ?_,
    ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, ?_, ?_⟩
  · rw [Machine.emit_strands]
    show (d.m.afterRow d.strand d.store d.events).strands ++ _ = _
    rw [Machine.afterRow_strands]
    rfl
  · rw [Machine.emit_store]
    show bindArgs (d.m.afterRow d.strand d.store d.events).store _ args = _
    rw [Machine.afterRow_store]
    rfl
  · exact ExitSeparate.emit_new _ _ _ ((Machine.afterRow_record d.m d.strand d.store d.events).trans h.2.1.1)

/-! ## The step -/

theorem start_agrees (row : RowEventsAgreeShared) (others : OtherStrandsAgree)
    (h : d.R.StepFrom d.m d.strand d.st m') (frames : d.st.frames = d.f :: callers)
    (waits : d.R.SuspendedAgree d.m d.st.frames [] d.f callers)
    (ctl : d.ctl = .start entry args dest n walk) : d.R.AllAgree m' ∧ d.R.LeftWith m' d.f := by
  have pend := d.running.2.2.2.1
  have live := d.running.2.1
  have next := h.next_reached
  obtain ⟨fa, cb, given⟩ := start_args d ctl
  obtain ⟨S, X, mc, e, eq, strands, ⟨sid, spend, smode, sframes⟩, ⟨xid, xmode, xpend, xframes⟩, stored, new, grows,
    kinds⟩ := start_machine d h frames ctl
  have mem : d.st ∈ d.m.strands := List.mem_of_find?_eq_some d.running.2.2.1
  have own : d.st.id = d.strand := ExitOthers.strand_id d.running.2.2.1
  have ids : ∀ g ∈ d.st.frames, d.R.order.home g.act.1 = d.strand :=
    fun g hg => (ExitHistory.frame_ids d.reached live mem g hg).trans own
  have unused : ∀ y ∈ d.m.strands, y.id ≠ child d :=
    OwnStep.fresh_child d.reached.2.2.1.inv d.f.origin
  have apart : d.strand ≠ child d := by
    rw [← own]
    exact unused d.st mem
  -- the new strand runs its own activations
  have homeS : d.R.order.home S.id = S.id := by
    have all : ∀ x ∈ Strands.setL mc.strands X, d.R.order.home x.id = x.id := by
      intro x hx
      apply next.2.2.1.home
      rw [eq]
      exact hx
    refine Strands.home_of_set all ?_
    rw [strands]
    exact List.mem_append_right _ List.mem_cons_self
  have homeChild : d.R.order.home (child d) = child d := by
    rw [sid] at homeS
    exact homeS
  -- the strands the step leaves: its own, moved on, and the new one
  have found : m'.strand? d.strand = some X := by
    have old : d.m.strands.find? (·.id == d.strand) = some d.st := d.running.2.2.1
    have there : mc.strand? d.strand = some d.st := by
      show mc.strands.find? (·.id == d.strand) = some d.st
      rw [strands, List.find?_append, old]
      rfl
    rw [eq, ExitOthers.commit_strand?]
    exact FrameStep.strand?_setStrand_self mc (xid.trans own) there
  have only : ∀ t x, d.m.strand? t = none → m'.strand? t = some x → x = S := by
    intro t x old now
    have ne : t ≠ d.strand := by
      intro same
      rw [same, d.running.2.2.1] at old
      cases old
    rw [eq, ExitOthers.commit_strand?, ExitOthers.strand?_set_of_id (xid.trans own) ne] at now
    have now' : mc.strands.find? (·.id == t) = some x := now
    have old' : d.m.strands.find? (·.id == t) = none := old
    rw [strands, List.find?_append, old', Option.none_or] at now'
    exact List.mem_singleton.mp (List.mem_of_find?_eq_some now')
  have there : m'.strand? (child d) = some S := by
    have absent : d.m.strands.find? (·.id == child d) = none :=
      List.find?_eq_none.mpr fun y hy => by simpa using unused y hy
    rw [eq, ExitOthers.commit_strand?, ExitOthers.strand?_set_of_id (xid.trans own) apart.symm]
    show mc.strands.find? (·.id == child d) = some S
    rw [strands, List.find?_append, absent, Option.none_or]
    simp [sid]
  -- its store and its trace
  have store : m'.store = bindArgs d.store (child d, 0) args := by
    rw [eq]
    exact stored
  have quiet := given.quiet (act := (child d, 0))
  have events : ∃ evs : List Event, m'.trace = (rowMachine d).trace ++ evs.toArray ∧
      ∀ x ∈ evs, ConsumeKeeps.InertKind x.kind := by
    refine ⟨new, by rw [eq]; exact grows, fun x hx => ?_⟩
    have kind := kinds x hx
    rw [quiet] at kind
    rw [List.mem_singleton.mp kind]
    exact trivial
  have after := after_row d row
  have below := waits_after_row d frames waits
  have goes := control_edge d
  have ranges : rangesWellFormed d.store = true := ExitOthers.rangesWellFormed_of_frameAgrees after
  rw [ctl] at after below goes
  -- the new activation is in neither the machine's store nor the row's
  have exec := d.ran
  unfold Realized.result at exec
  have valid := d.reached.2.2.1.placed
  have unborn : (child d, 0) ∉ d.store.acts := by
    rw [(PlaceFrame.rowFrame exec).1]
    exact PlaceFrame.fresh_child valid (PlaceFrame.Grows.refl _) d.f.origin
  have fresh : ∀ x v, (Root.binding (child d, 0) x, v) ∉ d.store.roots := by
    intro x v hv
    have ex := (valid.2.1.row exec) _ _ hv
    exact unborn (by simpa [Store.rootExists] using ex)
  have clean : Reachability.Clean d.store := by
    have wf := d.reached.2.2.1.wellFormed
    exact Reachability.Clean.row _ ⟨wf.2.1, d.reached.2.2.1.activationIds_nodup⟩ exec
  have ranged : rangesWellFormed m'.store = true := by
    rw [store]
    apply List.all_eq_true.mpr
    intro z hz
    rcases bindArgs_roots _ _ _ z hz with hz | ⟨x, v, hv, rfl⟩
    · exact List.all_eq_true.mp ranges z hz
    · obtain ⟨w, hw⟩ := given.owned _ hv
      have hw' : v = .owned w := hw
      subst hw'
      rfl
  -- what the starting strand reads is as the row left it
  have apart_frames : ∀ g ∈ d.st.frames, d.R.order.home g.act.1 ≠ child d := by
    intro g hg
    rw [ids g hg]
    exact apart
  have reads : Reads (Elsewhere d.R.order (child d)) d.store m'.store d.st.frames := by
    refine ⟨?_, clean.1, ?_, ?_, fun g hg _ => apart_frames g hg, ?_, ranged.trans ranges.symm,
      fun g hg => FrozenFrames.control_kept h d.running frames d.ran hg⟩
    · rw [store]
      constructor
      · intro r hr
        apply bindArgs_other
        intro x same
        subst same
        exact hr homeChild
      · intro a x hz
        rw [PlaceFrame.bind_acts]
        constructor
        · intro ha
          rcases List.mem_cons.mp ha with same | ha
          · subst same
            exact absurd homeChild hz
          · exact ha
        · exact List.mem_cons_of_mem _
    · rw [store]
      exact (clean.bind unborn args).1
    · refine walkFacts_of_closed (ord := d.R.order) ?_ ?_ ranges
      · intro r v ts hr ht
        exact StackOrder.refsAfterRow d.reached d.running d.ran (ov_root?_mem hr) ht
      · intro a x q hz hq
        exact .inl (elsewhere_of_accessible hz q hq)
    · intro g hg x held hr
      exact heldIn_of_rootsOf fun ts ht =>
        rootsOf_mono (StackOrder.targetsAfterRow d.reached d.running d.ran hr ht)
          (elsewhere_of_accessible (apart_frames g hg))
  have dests : ∀ g ∈ d.st.frames, ∀ p ∈ g.dests, Elsewhere d.R.order (child d) p.root :=
    fun g hg p hp => elsewhere_of_accessible (apart_frames g hg) _ (StackOrder.destsBelow d.reached mem g hg p hp).1
  have top : d.f ∈ d.st.frames := by
    rw [frames]
    exact List.mem_cons_self
  -- its references into frozen values lead where they did
  obtain ⟨fn', j', b', node', a', out', at'⟩ := SharesKept.at_of d.reached d.running d.ran
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (at'.point.symm.trans d.point))
  obtain rfl := Option.some.inj (at'.body.symm.trans d.body)
  obtain rfl := Option.some.inj (at'.left.symm.trans d.out)
  have ends : ∀ o hd n, d.ctl ≠ .atomicBegin o hd n := fun _ _ _ eq => by rw [ctl] at eq; cases eq
  have done := SharesKept.after_row d.reached d.history d.running frames d.ran at' (at'.unbegun ends)
  have refs : ∀ g ∈ d.st.frames, SharesKept.RefsKept d.store m'.store g.act := fun g hg =>
    .of_same fun n => reads.same.root _ (reads.own g hg n)
  have outside : ∀ g ∈ d.st.frames, ∀ x r, ExitHistory.RootPoints d.store g.act x r →
      m'.store.root? r = d.store.root? r := by
    rintro g hg x r ⟨held, ts, root, targets, sel⟩
    exact reads.same.root _ (SharesKept.of_points (rootsOf_of_heldIn (reads.named g hg _ held root) targets) sel)
  have lands : ∀ g ∈ callers, SharesKept.FrozenLands d.R (d.R.val d.m g) d.store m'.store g := by
    intro g hg
    have mem : g ∈ d.st.frames := by
      rw [frames]
      exact List.mem_cons_of_mem _ hg
    refine SharesKept.Keeps.lands (frames := d.st.frames) (frames' := d.st.frames) d.reached done.ranges (refs g mem)
      (reads.kept g mem) (fun r _ named => ?_) (fun r _ _ => congrFun (reads.types (R := d.R)) r) (done.keeps g hg)
    obtain ⟨x, held, ts, root, targets, sel, _⟩ := named
    exact outside g mem x r ⟨held, ts, root, targets, sel⟩
  have left : frameAgrees d.R.lent d.R.tc (d.R.val d.m d.f) m'.store m'.trace (d.R.rootTy d.st.frames m'.store) d.b d.f.act
      [] [] d.output = true := by
    rw [reads.types (R := d.R)]
    refine reads.agrees top ?_ (ConsumeKeeps.frameAgrees_inert (fun _ hq => hq) events after)
    intro z hz valid held root inside
    obtain ⟨G, shared⟩ := done.frame (at'.no_begin ends)
    have paths := SharesKept.output_paths
      (SharesKept.contextOf d.reached d.history d.running frames d.ran at') at'.output
    have moved := (SharesKept.holder_of_frame shared hz valid).kept (rt' := d.R.rootTy d.st.frames d.store)
      (fun _ => rfl) (paths z hz) done.ranges (refs _ top) (reads.kept _ top) (fun r _ points => outside _ top _ r points)
      fun _ _ _ => rfl
    exact moved.lands (fun _ => rfl) ((reads.same.root _ (reads.own _ top z.name)).trans root) inside
  refine ⟨allAgree_of_others others h found (fun _ => ?_) (fun live' t x old now => ?_), left_with d left⟩
  · -- the starting strand
    rw [Strand.awaited_run (xmode.trans d.running.2.2.2.2.1), xpend, pend]
    refine advance d h frames goes.2.2 found xframes left ?_
    · have between : (d.R.valuedAt d.m).SuspendedAgree
          ({ rowMachine d with trace := m'.trace } : Machine P) d.st.frames [] d.f callers :=
        waits_inert d (n := rowMachine d) rfl events below
      have reads' : Reads (Elsewhere d.R.order (child d)) (rowMachine d).store m'.store d.st.frames := by
        rw [Machine.afterRow_store]
        exact reads
      refine Reads.suspended (R := d.R.valuedAt d.m)
        (x := ({ rowMachine d with trace := m'.trace } : Machine P)) (y := m') reads' rfl (fun _ => rfl) ?_ dests ?_ top
        between
      · intro g hg
        rw [frames]
        exact List.mem_cons_of_mem _ hg
      · intro g hg
        show SharesKept.FrozenLands d.R (d.R.val d.m g) (rowMachine d).store m'.store g
        rw [Machine.afterRow_store]
        exact lands g hg
  · -- the new strand
    rw [only t x old now, Strand.awaited_run smode, spend, sframes]
    refine ⟨?_, by simp [SeqRun.SuspendedAgree]⟩
    have node := h.entryNodes live' there spend smode sframes given.point given.body
    have record : m'.record = true := ExitHistory.recording next
    have made := (given.bindings fresh).agree (lent := d.R.lent) (rt := d.R.rootTy [started d entry] m'.store)
      (rt' := d.R.rootTy [started d entry] m'.store) (tc := d.R.tc) unborn
      ⟨fun _ _ hp => given.passes hp, fun _ _ hp => given.no_ref hp, fun _ _ hp => given.no_ref hp,
        fun _ _ hp => given.no_ref hp⟩
      (fun _ _ hp => given.no_ref hp) ranges (fun _ _ => rfl)
      (by unfold rowsApartHeld; rw [given.no_row]; rfl) m' d.strand record (d.R.val m' (started d entry))
    have still : (m'.emit d.strand []).trace = m'.trace := by
      unfold Machine.emit
      split <;> simp
    rw [quiet, still, ← store] at made
    exact next.atEntry (f := started d entry) given.point given.body node made

end RowControl

open RowControl

/-- `StartStepAgrees`, from what #1514 proves. -/
theorem startStepAgrees_of_obligations (row : RowEventsAgreeShared) (others : OtherStrandsAgree) :
    StartStepAgrees := by
  intro C P Ty _ _ R m m' s st f callers store evs entry args dest n walk h hp hm hfr hres
  exact ofRow (Q := fun R _ => R.AllAgree m') h hp hm hfr hres fun d h frames waits ctl =>
    (start_agrees d row others h frames waits ctl).1

end Kernel
