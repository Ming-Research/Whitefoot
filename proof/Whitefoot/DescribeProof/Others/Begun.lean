import Whitefoot.DescribeProof.Forms.Began
import Whitefoot.DescribeProof.Forms.Held
import Whitefoot.DescribeProof.Forms.Points
import Whitefoot.DescribeProof.Forms.Waiting
import Whitefoot.DescribeProof.Others.Edges
import Whitefoot.DescribeProof.Others.Holds
import Whitefoot.DescribeProof.RootTypes.Kept
import Whitefoot.DescribeProof.Transfers
import Whitefoot.OwnProofs.RowSelection
import Whitefoot.OwnProofs.StepSharesWaits

/-!
# From the row of an atomic statement to the end of its wait (part L8, #2021)

The row that begins an atomic statement writes the statement's binding, and
nothing else (`begin_keeps`); while the strand waits, its own steps read the guard
and write nothing, and no other source writes what the strand reads
(`waiting_since`). So from the machine of the row to a later one at which the strand
still waits, what the strand can read changes at that binding alone, and no
reference is put into another binding of its activations (`begun`).

The binding comes to exist by the edge the row leaves by, so it is no root of the
state at the statement's first point (`binding_fresh`).

Nothing here formalizes a sentence of the specification: it is proof machinery
over the symbolic code and the machine's steps.
-/

namespace Kernel

open ReadyArrivalsProof

namespace DescribeProof.AtomicWaits

/-! ## The statement's binding at its first point -/

section Fresh

open StateProof.Extend (WF fresh_name perform_quiet)
open RootTypes (rootTyOf_quiet rootTyOf_write rootTyOf_through rootTyOf_atomic rootTyOf_some perform_wf)
open FormsProof (actsFormed_append)
open _root_.Kernel.DescribeProof.Formed (rooting)

variable {σ : StateSetting}

/-- An act that places no root but an atomic statement's, and lets none leave, keeps
each root there is. -/
theorem perform_keeps (hl : StateLaws σ) {st : State σ} (w : WF st) {act : Act σ} (hf : act.formedIn st = true)
    (only : rooting act = false ∨ ∃ root ver ty site, act = .atomic root ver ty site) {r : String}
    (has : (st.rootTyOf r).isSome = true) : ((st.perform act).rootTyOf r).isSome = true := by
  cases hq : act.quiet with
  | true =>
    rw [rootTyOf_quiet w (perform_quiet hl w act hf hq).1 r]
    exact has
  | false =>
    cases act with
    | write root place wk ver =>
      simp only [Act.formedIn, Bool.and_eq_true] at hf
      refine (congrArg Option.isSome (?_ : _ = st.rootTyOf r)).trans has
      exact rootTyOf_write w (fresh_name hf.1.1.1.1.1).new r
    | through ref place wk ver =>
      refine (congrArg Option.isSome (?_ : _ = st.rootTyOf r)).trans has
      exact rootTyOf_through w (StateProof.Writes.through_formed w hf) r
    | atomic root ver t site =>
      simp only [Act.formedIn, Bool.and_eq_true] at hf
      refine (congrArg Option.isSome (?_ : _ = if r = root then some t else st.rootTyOf r)).trans ?_
      · exact rootTyOf_atomic hl w (site := site) (root := root) (ty := t) (fresh_name hf.1.1.1.1)
          (Option.isNone_iff_eq_none.1 hf.1.2) r
      · split
        · rfl
        · exact has
    | declare x root v ver => rcases only with no | ⟨_, _, _, _, no⟩ <;> cases no
    | leave root => rcases only with no | ⟨_, _, _, _, no⟩ <;> cases no
    | constant name k => rcases only with no | ⟨_, _, _, _, no⟩ <;> cases no
    | _ => simp [Act.quiet] at hq

theorem acts_keep (hl : StateLaws σ) {r : String} : ∀ {acts : List (Act σ)} {st : State σ}, WF st →
    st.actsFormed acts = true → (∀ act ∈ acts, rooting act = false ∨ ∃ root ver ty site, act = .atomic root ver ty site) →
      (st.rootTyOf r).isSome = true → ((st.applyAll acts).rootTyOf r).isSome = true
  | [], _, _, _, _, has => has
  | act :: acts, st, w, hf, only, has => by
    have hf' : (act.formedIn st && (st.perform act).actsFormed acts) = true := hf
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 hf'
    exact acts_keep hl (acts := acts) (perform_wf hl w h1) h2 (fun a mem => only a (List.mem_cons_of_mem _ mem))
      (perform_keeps hl w h1 (only act List.mem_cons_self) has)

/-- At the first point of an atomic statement its binding is no root of the state. -/
theorem binding_fresh {R : Reader} {src : SourceProgram} (accepts : R.Accepts src) (reads : R.Reads src)
    (laws : StateLaws (R.setting src)) {p : SourcePt} (caller : p.caller = none) (phase : p.phase = 0)
    {st : State (R.setting src)} (state : R.stateAt src (SPt.of p) = some st) {fn : SourceFn}
    (hf : fn ∈ (R.source src).fns) (named : p.fn = fn.name) {s0 : Tree} (stands : stmtAt fn.body p.pos = some s0)
    (kind : s0.stmt.prod = "atomic_stmt") {x : String} {target : Tree}
    (targets : atomicTargets s0.stmt = [(x, target)]) : st.rootVer (binderName x (p.pos ++ [0])) = none := by
  obtain ⟨g, hg, gnamed, _, _, e, he, esrc⟩ := Formed.point_edge accepts reads caller state
  obtain rfl : g = fn := Formed.same_of_nodup_map reads.functionKeys g hg fn hf (gnamed.symm.trans named)
  have member : e ∈ (Formed.fnPoints g).flatMap (symEdgesOf (R.params src) (R.stateParams src) (R.source src) g) := by
    rcases he with he | he
    · have he := (List.mem_filter.1 he).1
      rw [Formed.fnEdges_eq] at he
      exact (List.mem_filter.1 he).1
    · have he := (List.mem_filter.1 he).1
      rw [Formed.fnEdges_eq] at he
      exact (List.mem_filter.1 he).1
  have at_ := (Formed.edge_at _ _ _ _ member).1
  rw [esrc] at at_
  obtain ⟨pre, v, ver, more, acts, roots⟩ :=
    (AtomicPoints.symEdges_first stands phase kind e at_).2.2.2 x target targets
  obtain ⟨acts', begins, _, mem⟩ := Formed.edge_coded accepts reads hf he
  rw [esrc, state] at mem
  obtain ⟨after, eq⟩ := begins.1 (pre ++ [.declare x (binderName x (p.pos ++ [0])) v ver]) more (by rw [acts]; simp)
    (Formed.plain_append (fun a mem => by
      rcases roots a mem with h | ⟨_, _, _, _, rfl⟩
      · cases a <;> first | rfl | cases h
      · rfl) (Formed.plain_cons rfl Formed.plain_nil))
  have formed := transfers_formed R src accepts reads _ _ _ mem
  rw [eq, actsFormed_append, Bool.and_eq_true] at formed
  have formed := formed.1
  rw [actsFormed_append, Bool.and_eq_true] at formed
  obtain ⟨front, last⟩ := formed
  have last : ((Act.declare x (binderName x (p.pos ++ [0])) v ver).formedIn (st.applyAll pre) && _) = true := last
  have last := (Bool.and_eq_true_iff.1 last).1
  simp only [Act.formedIn, Bool.and_eq_true] at last
  have gone := (StateProof.placementFresh_parts last.1.2).1
  have w : WF st := StateProof.Extend.wellFormed_iff.1 (Formed.accepted_wellFormed R src accepts reads laws _ _ state)
  cases old : st.rootVer (binderName x (p.pos ++ [0])) with
  | none => rfl
  | some old' =>
    exfalso
    obtain ⟨ty, typed⟩ := StateProof.Writes.version_typed w old
    have kept := acts_keep laws w front roots (by rw [rootTyOf_some old typed]; rfl)
    simp [State.rootTyOf, gone] at kept

end Fresh

open CallProof Others StrandLocal Began
open AtomicPoints (AtomicAt ending_strands)

/-! ## The row of the statement -/

section Row

/-- Such a row makes the write it ends by. -/
theorem binds_writes {P : Type} {Q : Place → Held → Control P → Prop} {r : StrandReach} (plain : r.redirect = [])
    {row : Row P} (h : Binds Q row) : ∀ {s : Store} {acc : List RowEvent} {s' : Store} {evs : List RowEvent}
      {ctl : Control P}, execRow r row s acc = .ok s' evs ctl →
      (∀ o hd n, ctl = .atomicBegin o hd n → hd.beside = []) →
      ∃ p v, Q p v ctl ∧ ∃ a ∈ RowEvent.accesses evs, a.kind ≠ .read ∧ a.place = p := by
  induction h with
  | read p k _ ih =>
    intro s acc s' evs ctl ran
    simp only [execRow] at ran
    split at ran
    · exact ih _ ran
    · cases ran
  | consume p k _ ih =>
    intro s acc s' evs ctl ran
    simp only [execRow] at ran
    split at ran
    · exact ih _ ran
    · cases ran
  | several writes o hd n many =>
    intro s acc s' evs ctl ran alone
    have ends : RowFinishes (fun c => c = .atomicBegin o hd n) (writeAll writes (.finish (.atomicBegin o hd n))) :=
      .of_writeAll (.finish _ rfl)
    exact absurd (alone o hd n (own_execRow_finishes r ends ran)) many
  | write p v c q =>
    intro s acc s' evs ctl ran _
    simp only [execRow] at ran
    split at ran
    · cases ran
      refine ⟨p, v, q, { kind := .write, place := p.redirectBy r.redirect }, ?_, (fun no => by cases no), ?_⟩
      · rw [RowEvent.accesses_append]
        refine List.mem_append_right _ ?_
        unfold RowEvent.ofWrite
        split <;> simp [RowEvent.accesses]
      · show p.redirectBy r.redirect = p
        rw [plain]
        rfl
    · cases ran
  | outside why =>
    intro s acc s' evs ctl ran
    cases ran

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : Realized C P Ty} {m m' : Machine P} {s : StrandId}
  {st : Strand P} {f : Frame P} {callers : List (Frame P)} {store : Store} {evs : List RowEvent} {o : ObjId}
  {hd : Atomic} {n : P}

/-- Each access of the row that begins an atomic statement reads, but for the write
of the binding its node names. -/
theorem begin_writes (hfrom : R.StepFrom m s st m') (hp : st.pending = []) (hm : st.mode = .run)
    (hfr : st.frames = f :: callers) (hres : R.result m st f = .ok store evs (.atomicBegin o hd n)) :
    ∃ x, Pr.BeginAt R f x ∧
      ∀ a ∈ RowEvent.accesses evs, a.kind ≠ .read → a.place = Place.binding f.act x := by
  have reach := hfrom.1
  have run := SharesKept.running_of hfrom hp hm hfr
  obtain ⟨fn, j, b, node, a, out, at'⟩ := SharesKept.at_of reach run hres
  obtain ⟨x, p, guard, last⟩ : ∃ x p guard, node.evs.getLast? = some (.atomicBegin x p guard) := by
    have control := at'.control
    unfold controlMatches at control
    generalize nodeReleases (ctxAt R.tc (R.pr fn) b j) a node.evs = pair at control
    obtain ⟨_, _⟩ := pair
    have control := (Bool.and_eq_true_iff.mp control).2
    split at control
    · exact ⟨_, _, _, by assumption⟩
    · cases control
  have only := StepShares.single_of at'.formed last rfl
  let d : RowDone C P Ty := SharesKept.contextOf reach hfrom.2.2.2.2.2.1 run hfr hres at'
  have only : d.node.evs = [.atomicBegin x p guard] := only
  refine ⟨x, ⟨fn, j, b, node, at'.point, at'.body, at'.atNode, p, guard, last⟩, fun a mem nonread => ?_⟩
  obtain ⟨y, rfl⟩ := SelectionKept.access_of d.toRowRun (show a ∈ RowEvent.accesses d.toRowRun.events from mem)
  exact (RowShares.begin_write d.toRowContext only y nonread).1

/-- The row that begins an atomic statement keeps the store at every root but the
binding it writes, and binds a reference at no other. -/
theorem begin_keeps (hfrom : R.StepFrom m s st m') (hp : st.pending = []) (hm : st.mode = .run)
    (hfr : st.frames = f :: callers) (hres : R.result m st f = .ok store evs (.atomicBegin o hd n)) {y : String}
    (written : ∃ a ∈ RowEvent.accesses evs, a.kind ≠ .read ∧ a.place = Place.binding f.act y) :
    SameOn (fun r => r ≠ .binding f.act y) m.store store ∧
      ∀ q ts b, RowEvent.refBind q ts b ∈ evs → q = .binding f.act y := by
  obtain ⟨x, _, only⟩ := begin_writes hfrom hp hm hfr hres
  obtain ⟨a, mem, nonread, place⟩ := written
  have same : x = y := by
    have eq := congrArg Place.root ((only a mem nonread).symm.trans place)
    exact (Root.binding.inj eq).2
  subst same
  have res : execRow st.reach (Code.rowAt R.code f.point f.act) m.store [] = .ok store evs (.atomicBegin o hd n) := hres
  obtain ⟨kept, apart⟩ := ExitSeparate.row_apart (Z := fun r => r ≠ .binding f.act x) res fun a mem nonread no =>
    no (by rw [only a mem nonread]; rfl)
  exact ⟨kept, fun q ts b mem => Classical.not_not.1 (apart _ mem)⟩

omit [DecidableEq Ty] in
/-- The step of such a row records the row's events, and what it adds to them binds
no reference. Its strand holds nothing, before or after it. -/
theorem begins_added {c : C} {env : Env} {k k1 : Machine P} (recording : k.record = true) (ready : Ready k s f)
    (running : k.strand? s = some st)
    (row : execRow st.reach (Code.rowAt c f.point f.act) k.store [] = .ok store evs (.atomicBegin o hd n))
    (step : stepBy c env k s = some k1) :
    st.holding = [] ∧ (∃ st1, k1.strand? s = some st1 ∧ st1.holding = []) ∧
      ∃ new : List Event, k1.trace = k.trace ++ new.toArray ∧
        (∀ e ∈ new, ∀ q ts b, e.kind = .refBind q ts b → RowEvent.refBind q ts b ∈ evs) ∧
          ∀ ev ∈ evs, ∃ e ∈ new, e.kind = ev.toEvKind := by
  obtain ⟨_, _, _, _, eff, N, es, raw, rfl⟩ := row_step ready running row step
  obtain ⟨holds, strands⟩ := Strands.ctlAtomicBegin_strands raw
  have holds : st.holding = [] := holds
  rw [Machine.afterRow_strands] at strands
  have there : (commit N es).strand? s =
      some { ({ st with steps := st.steps + 1 } : Strand P) with mode := .atomic o hd [] n } := by
    rw [ExitOthers.commit_strand?]
    show Strands.strandAt N.strands s = _
    rw [strands]
    exact Strands.strandAt_setL_self running rfl
  have quiet : OtherStrands.Quiet (fun _ => True) (k.afterRow s store evs) N := by
    simp only [applyControl] at raw
    split at raw
    · cases raw
    · split at raw
      · cases raw
        exact ((OtherStrands.Quiet.refl (by rw [Machine.afterRow_record]; exact recording)).allBegun
          (by assumption)).installed _
      · cases raw
  obtain ⟨more, trace', apart⟩ := quiet.events
  obtain ⟨new, trace, kinds, logs⟩ : ∃ new : List Event, (k.afterRow s store evs).trace = k.trace ++ new.toArray ∧
      (∀ e ∈ new, ∃ ev ∈ evs, e.kind = ev.toEvKind) ∧ ∀ ev ∈ evs, ∃ e ∈ new, e.kind = ev.toEvKind := by
    refine ⟨_, RowKept.trace_after k recording s store evs, fun e mem => ?_, fun ev mem =>
      ⟨_, List.mem_map.2 ⟨_, List.mem_map.2 ⟨ev, mem, rfl⟩, rfl⟩, rfl⟩⟩
    obtain ⟨_, inside, rfl⟩ := List.mem_map.1 mem
    obtain ⟨ev, mem, rfl⟩ := List.mem_map.1 inside
    exact ⟨ev, mem, rfl⟩
  refine ⟨holds, ⟨_, there, holds⟩, new ++ more, ?_, fun e mem q ts b kind => ?_, fun ev mem => ?_⟩
  rotate_left 2
  · obtain ⟨e, inside, same⟩ := logs ev mem
    exact ⟨e, List.mem_append_left _ inside, same⟩
  · show N.trace = _
    rw [trace', trace, Array.append_assoc]
    simp
  · rcases List.mem_append.1 mem with mem | mem
    · obtain ⟨ev, hev, same⟩ := kinds e mem
      rw [kind] at same
      cases ev with
      | access a v => cases same
      | refBind q' ts' b' =>
        cases same
        exact hev
    · exact absurd True.intro ((apart e mem).1.1 q ts b kind)

end Row

/-! ## The wait -/

section Wait

variable {C Ty : Type} [Code C SourcePt] [DecidableEq Ty] {R : Realized C SourcePt Ty} {s : StrandId} {st : Strand SourcePt}

/-- From the machine `x`, at which a strand waits at an atomic statement, to a later
one before which it came to no row: what it can read is the same, and no reference
was put into a binding of an activation of its. -/
theorem waiting_since (good : ∀ n, Reaches R.code R.env (Machine.start R.code) n → R.Reached n ∧ R.AgreedRun n)
    {x : Machine SourcePt} {later : List (Machine SourcePt)} (found0 : x.strand? s = some st) (going0 : st.completed = false)
    (pend : st.pending = []) {o : ObjId} {hd : Atomic} {seen : List (Held × Nat)} {next : SourcePt}
    (mode : st.mode = .atomic o hd seen next) {g : Frame SourcePt} {callers : List (Frame SourcePt)}
    (frames : st.frames = g :: callers) :
    ∀ (before : List (Machine SourcePt)) (y : Machine SourcePt), Execution R.code R.env (y :: before) →
      (x :: later) <:+ (y :: before) →
      (∀ n rest, (n :: rest) <:+ before → later.length ≤ rest.length → ∀ k, ¬ Ready n s k) →
      (∃ st', y.strand? s = some st' ∧ st'.completed = false ∧ st'.pending = [] ∧
        ((st'.holding = st.holding ∧ st'.frames = g :: callers ∧ ∃ seen', st'.mode = .atomic o hd seen' next) ∨
          st'.mode = .run ∧ st'.frames = { g with point := next } :: callers)) ∧
        SameOn (Readable s st.holding) x.store y.store ∧
        ∃ new : List Event, y.trace = x.trace ++ new.toArray ∧ ∀ e ∈ new, ∀ a : ActId, a.1 = s → Elsewhere a e := by
  have here : (∃ st', x.strand? s = some st' ∧ st'.completed = false ∧ st'.pending = [] ∧
      ((st'.holding = st.holding ∧ st'.frames = g :: callers ∧ ∃ seen', st'.mode = .atomic o hd seen' next) ∨
        st'.mode = .run ∧ st'.frames = { g with point := next } :: callers)) ∧
      SameOn (Readable s st.holding) x.store x.store ∧
      ∃ new : List Event, x.trace = x.trace ++ new.toArray ∧ ∀ e ∈ new, ∀ a : ActId, a.1 = s → Elsewhere a e :=
    ⟨⟨st, found0, going0, pend, .inl ⟨rfl, frames, seen, mode⟩⟩, .refl _, [], by simp, fun _ h => by cases h⟩
  intro before
  induction before with
  | nil =>
    intro y _ sub _
    rcases List.suffix_cons_iff.mp sub with eq | shorter
    · injection eq with same _
      rw [← same]
      exact here
    · exact absurd (List.suffix_nil.mp shorter) (List.cons_ne_nil _ _)
  | cons y0 before ih =>
    intro y ex sub none_
    rcases List.suffix_cons_iff.mp sub with eq | shorter
    · injection eq with same _
      rw [← same]
      exact here
    obtain ⟨⟨from_, step⟩, earlier⟩ := execution_tail ex
    have live0 := running_of_stepAt step
    obtain ⟨⟨st1, found, going, pend1, which⟩, same, new, trace, quiet⟩ :=
      ih y0 earlier shorter fun n rest sub' => none_ n rest (sub'.trans (List.suffix_cons _ _))
    have far : later.length ≤ before.length := by
      have := shorter.length_le
      simp only [List.length_cons] at this
      omega
    rcases which with ⟨holds, frames1, seen1, mode1⟩ | ⟨run, stack⟩
    rotate_left
    · exact absurd ⟨live0, st1, found, going, pend1, run, _, stack⟩
        (none_ y0 before (List.suffix_refl _) far { g with point := next })
    obtain ⟨owned, run⟩ := good y0 (newest_reached earlier)
    have after := (good y (newest_reached ex)).1
    have added : ∀ more : List Event, y.trace = y0.trace ++ more.toArray →
        (∀ e ∈ more, ∀ a : ActId, a.1 = s → Elsewhere a e) →
          ∃ new : List Event, y.trace = x.trace ++ new.toArray ∧ ∀ e ∈ new, ∀ a : ActId, a.1 = s → Elsewhere a e := by
      intro more trace' quiet'
      refine ⟨new ++ more, ?_, fun e he => ?_⟩
      · rw [trace', trace, Array.append_assoc]
        simp
      · exact (List.mem_append.mp he).elim (quiet e) (quiet' e)
    by_cases mine : from_ = .strand s
    · subst mine
      obtain ⟨N, es, raw, rfl⟩ := ConsumeKeeps.stepBy_commit step
      obtain ⟨_, _, room⟩ := stepStrand_next_shape raw
      have alone := (reached_strands owned.1 owned.2.2.1).held_alone found mode1
      obtain ⟨X, strands, id_, _, _, _, open_, _, which⟩ :=
        Strands.atomic_strands live0 found going room pend1 mode1 frames1 alone raw
      obtain ⟨X', strands', id', pend', _⟩ := Hold.atomic_out live0 found going room pend1 mode1 frames1 alone raw
      have there : (commit N es).strand? s = some X := by
        show Strands.strandAt N.strands s = some X
        rw [strands]
        exact Strands.strandAt_setL_self found id_.symm
      have there' : (commit N es).strand? s = some X' := by
        show Strands.strandAt N.strands s = some X'
        rw [strands']
        exact Strands.strandAt_setL_self found id'.symm
      obtain rfl := Option.some.inj (there.symm.trans there')
      have unchanged : N.store = y0.store := StackOrder.atomic_store live0 found going room pend1 mode1 raw
      have kept : (commit N es).store = y0.store := unchanged
      have events : OtherStrands.Quiet (fun _ => True) y0 N := by
        simp only [stepStrand, live0, found, going, room, pend1, mode1, Bool.false_eq_true, ↓reduceIte] at raw
        exact (OtherStrands.Quiet.refl (ExitHistory.recording owned)).guarded raw
      obtain ⟨more, trace', apart⟩ := events.events
      refine ⟨⟨X, there, open_, pend'.trans pend1, ?_⟩, by rw [kept]; exact same,
        added more trace' fun e he a _ q ts b kind => absurd True.intro ((apart e he).1.1 q ts b kind)⟩
      rcases which with ⟨holds', frames', seen', mode'⟩ | ⟨_, mode', frames'⟩
      · exact .inl ⟨holds'.trans holds, frames'.trans frames1, seen', mode'⟩
      · exact .inr ⟨mode', frames'⟩
    · have away : ¬ st1.atHost := fun ⟨_, _, _, _, _, at'⟩ => by cases mode1.symm.trans at'
      have busy : st1.frames ≠ [] := by
        rw [frames1]
        exact List.cons_ne_nil _ _
      have supplied := not_supplied (R := R) found away step
      have kept := source_keeps owned run after step mine supplied found busy
      rw [holds] at kept
      obtain ⟨more, trace', quiet'⟩ := source_elsewhere owned run after step mine found busy
      refine ⟨⟨st1, ?_, going, pend1, .inl ⟨holds, frames1, seen1, mode1⟩⟩, same.trans kept, added more trace' quiet'⟩
      by_cases live : y.ended = none
      · exact (record_kept owned found mine supplied step live).trans found
      · unfold Machine.strand? at found ⊢
        rw [ending_strands step live0 live]
        exact found

end Wait

/-! ## From the row to a machine at which the strand waits -/

section Begun

variable {R : Reader} {src : SourceProgram} {env : Env} {entryStart : EntryStart} {received : entryStart.Formed}

/-- From the machine at which a strand executed the row of an atomic statement next to
one at which it waits there since: what the strand can read without the object is the
same but for the statement's binding, and no reference was put into another binding of
an activation of its. -/
theorem begun {w : Witness R} {permits : HostPermits} (h : DescribePremises w permits src env entryStart received)
    (free : RaceFreeRuns (R.started src entryStart received) env) {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    (ex : Execution (R.started src entryStart received) env (m :: prior)) {made : Machine SourcePt}
    {earlier : List (Machine SourcePt)} (sub : (made :: earlier) <:+ prior) {s : StrandId} {f : Frame SourcePt}
    (ready : Ready made s f) {st : Strand SourcePt} {callers : List (Frame SourcePt)} (look : m.strand? s = some st)
    {o : ObjId} {hd : Atomic} {seen : List (Held × Nat)} {next : SourcePt} (mode : st.mode = .atomic o hd seen next)
    (frames : st.frames = f :: callers)
    (idle : ∀ n later, (n :: later) <:+ (m :: prior) → earlier.length < later.length → ∀ g, ¬ Ready n s g)
    {fn : SourceFn} (found : (R.source src).fn? f.point.fn = some fn) (caller : f.point.caller = none) {t : Tree}
    (stands : stmtAt fn.body f.point.pos = some t)
    (source : ∀ r store evs o hd next, execRow r (Code.rowAt (R.code src) f.point f.act) made.store [] =
      .ok store evs (.atomicBegin o hd next) →
      Code.rowAt (R.code src) f.point f.act = sourceRowOf (R.params src) (R.source src) posInfo f.point f.act)
    (first : ∀ x store evs ctl, execRow x (Code.rowAt (R.code src) f.point f.act) made.store [] = .ok store evs ctl →
      ∀ o hd n, ctl = .atomicBegin o hd n → f.point.phase = 0 ∧ AtomicAt fn.body f.point.pos) :
    ∃ x z target, made.strand? s = some x ∧ x.holding = [] ∧ x.frames = f :: callers ∧ x.mode = .run ∧ x.pending = [] ∧
      f.point.phase = 0 ∧ t.stmt.prod = "atomic_stmt" ∧ atomicTargets t.stmt = [(z, target)] ∧
      SameOn (fun r => Readable s [] r ∧ r ≠ .binding f.act (binderName z (f.point.pos ++ [0]))) made.store m.store ∧
      ∃ new : List Event, m.trace = made.trace ++ new.toArray ∧ ∀ e ∈ new, ∀ q ts b, e.kind = .refBind q ts b →
        ∀ a : ActId, a.1 = s → ∀ y, q = .binding a y → q = .binding f.act (binderName z (f.point.pos ++ [0])) := by
  have good : ∀ n, Reaches (R.started src entryStart received) env (Machine.start (R.started src entryStart received)) n →
      (w.realized src env entryStart received).Reached n ∧ (w.realized src env entryStart received).AgreedRun n :=
    fun n reach => owned_reached h free reach
  -- The row that began the wait is the one the strand executed at `made`.
  obtain ⟨made', earlier', x, f', callers', store, evs, sub', ready', running, ran, eq, _, idle'⟩ :=
    FormsProof.waited prior m ex st seen look mode
  rw [frames] at eq
  obtain ⟨rfl, rfl⟩ := List.cons.inj eq
  have size : earlier'.length = earlier.length := by
    rcases Nat.lt_trichotomy earlier.length earlier'.length with lt | eq | lt
    · exact absurd ready' (idle made' earlier' (sub'.trans (List.suffix_cons _ _)) lt f)
    · exact eq.symm
    · exact absurd ready (idle' made earlier (sub.trans (List.suffix_cons _ _)) lt f)
  obtain ⟨rfl, rfl⟩ := List.cons.inj ((List.suffix_of_suffix_length_le sub' sub (by simp [size])).eq_of_length
    (by simp [size]))
  -- The next step is the strand's.
  obtain ⟨n1, sub1, from_, step⟩ := next_machine (m :: prior) made' earlier' ex (sub.trans (List.suffix_cons _ _)) (by
    have := sub.length_le
    simp only [List.length_cons] at this ⊢
    omega)
  have reach := newest_reached (execution_suffix (m :: prior) made' earlier' ex (sub.trans (List.suffix_cons _ _)))
  have reach1 := newest_reached (execution_suffix (m :: prior) n1 (made' :: earlier') ex sub1)
  obtain ⟨owned, run⟩ := good made' reach
  obtain rfl : from_ = .strand s := by
    apply Classical.byContradiction
    intro other
    have away := not_supplied (R := w.realized src env entryStart received) running (not_at_host ran.mode) step
    by_cases live : n1.ended = none
    · have same := record_kept (R := w.realized src env entryStart received) owned running other away step live
      exact idle n1 (made' :: earlier') sub1 (Nat.lt_succ_self _) f (ready_of_same live ready same.symm)
    · have strands := ending_strands step ready.1 live
      rcases List.suffix_cons_iff.1 sub1 with eq | shorter
      · obtain ⟨rfl, _⟩ := List.cons.inj eq
        have same : n1.strand? s = made'.strand? s := by
          unfold Machine.strand?
          rw [strands]
        obtain rfl := Option.some.inj ((look.symm.trans same).trans running)
        rw [ran.mode] at mode
        cases mode
      · obtain ⟨_, _, _, step'⟩ := next_machine (m :: prior) n1 (made' :: earlier') ex sub1 (by
          have := shorter.length_le
          simp only [List.length_cons] at this ⊢
          omega)
        exact live (running_of_stepAt step')
  have row := ran.row
  obtain ⟨phase, atomic⟩ := first _ _ _ _ row _ _ _ rfl
  have kind : t.stmt.prod = "atomic_stmt" := by
    unfold AtomicAt Formed.prodAt at atomic
    rw [stands] at atomic
    exact Option.some.inj atomic
  -- It writes the statement's binding, and nothing else.
  have plain : x.reach.redirect = [] := by
    have none_ : x.redirect = [] := ((reached_strands owned.1 owned.2.2.1).2.2 x (List.mem_of_find?_eq_some running)).redirect
    unfold Strand.reach
    split <;> exact none_
  obtain ⟨z, target, targets, written⟩ : ∃ z target, atomicTargets t.stmt = [(z, target)] ∧
      ∃ a ∈ RowEvent.accesses evs, a.kind ≠ .read ∧ a.place = Place.binding f.act (binderName z (f.point.pos ++ [0])) := by
    have row' : execRow x.reach (Code.rowAt (R.code src) f.point f.act) made'.store [] =
      .ok store evs (.atomicBegin o hd next) := row
    have alone := ran_alone (R := w.realized src env entryStart received) ready running row' step (good n1 reach1).1
    rw [source _ _ _ _ _ _ row'] at row'
    obtain ⟨_, _, ⟨z, target, targets, rfl, _⟩, written⟩ :=
      binds_writes plain (atomicRow_binds found caller stands kind phase) row' alone
    exact ⟨z, target, targets, written⟩
  have hfrom : (w.realized src env entryStart received).StepFrom made' s x n1 :=
    ⟨owned, run.agree, running, step, run.share, run, (good n1 reach1).1.2.2.2.2⟩
  obtain ⟨kept, binds⟩ := begin_keeps hfrom ran.owes ran.mode ran.frames row written
  obtain ⟨holds, ⟨st1, found1, holds1⟩, new, trace, refs, _⟩ :=
    begins_added (ExitHistory.recording owned) ready running row step
  obtain ⟨stored, st1', callers1, found1', going1, pend1, mode1, frames1⟩ := begins_after ready running row step
  obtain rfl := Option.some.inj (found1.symm.trans found1')
  obtain ⟨_, since, more, trace', quiet⟩ := waiting_since (R := w.realized src env entryStart received) good found1 going1
    pend1 mode1 frames1 prior m ex sub1 fun n rest sub' longer k =>
      idle n rest (sub'.trans (List.suffix_cons _ _)) (by simp only [List.length_cons] at longer; omega) k
  rw [holds1] at since
  refine ⟨x, z, target, running, holds, ran.frames, ran.mode, ran.owes, phase, kind, targets,
    ⟨fun r hr => (since.root r hr.1).trans (by rw [stored]; exact kept.root r hr.2),
      fun a n hr => (since.act a n hr.1).trans (by rw [stored]; exact kept.act a n hr.2)⟩,
    new ++ more, ?_, fun e mem q ts b bind a own y at_ => ?_⟩
  · rw [trace', trace, Array.append_assoc]
    simp
  · rcases List.mem_append.1 mem with mem | mem
    · exact binds q ts b (refs e mem q ts b bind)
    · exact absurd at_ (quiet e mem a own q ts b bind y)

end Begun

end DescribeProof.AtomicWaits

end Kernel
