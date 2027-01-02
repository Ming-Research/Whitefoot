module

public import Whitefoot.ConcurrencyProof.FrameRows
public import Whitefoot.DescribeProof.Forms.Scopes
public import Whitefoot.DescribeProof.HeldReferences.Arguments
public import Whitefoot.DescribeProof.HeldReferences.ConsumedRows
public import Whitefoot.DescribeProof.HeldReferences.InPlaceTakes

/-!
# A reference valid after a call was valid before it

The row that makes a call logs a consumption of each binding the acts of the
call's edge move out (`edge_takes`, `read_take`), and the machine the caller
goes on from has these records. A binding of the caller got no reference
since. So where its reference is valid there, none of the moves ended it, and
it was valid at the end of the evaluation (`returning_validity`). At the join
of a started call there are no such acts.
-/

@[expose] public section


namespace Kernel.DescribeProof.HeldReferences

open StateProof StateProof.Extend StateProof.Growing
open _root_.Kernel.DescribeProof.Formed _root_.Kernel.DescribeProof.RootTypes

/-! ## The acts -/

section Acts

variable {σ : StateSetting}

/-- A root that holds a reference after a place was emptied is not the
place's. -/
theorem emptied_apart {a b : Store} {p q : Place} {g : Held} (put : a.put p none = some b)
    (holds : b.get? q = some g) (refers : g.targets.isSome = true) : p.root ≠ q.root := by
  obtain ⟨ts, targets⟩ := Option.isSome_iff_exists.1 refers
  have whole := WaysKept.refers_whole holds targets
  obtain ⟨r, path⟩ := p
  obtain ⟨r', path'⟩ := q
  intro same
  obtain rfl : r = r' := same
  obtain rfl : path' = [] := whole
  cases path with
  | nil =>
    rw [get?_put_self put] at holds
    cases holds
  | cons i rest =>
    simp only [Store.put] at put
    split at put <;> first
      | (cases put; done)
      | (obtain ⟨v, _, rfl⟩ := Option.map_eq_some_iff.1 put
         have there := get?_put_self (Store.put_root a r (some (.owned v)))
         cases there.symm.trans holds
         cases targets)

/-- What a root holds after an evaluation, a reference, it held before, and the
evaluation moved nothing out of that root. -/
theorem operands_back {q : Place} {g : Held} (refers : g.targets.isSome = true) :
    ∀ {acts : List (Act σ)} {st : State σ} {a c : ArrivalAt σ} {prior out : SValuation → Prop}, ArgumentActs acts →
      st.actsFormed acts = true → ActsTaken σ st acts a c prior out → (∃ v, out v) → c.store.get? q = some g →
        a.store.get? q = some g ∧
          ∀ root ver p, Act.write root [] .consumed ver ∈ acts → a.place root = some p → p.root ≠ q.root
  | [], _, _, _, _, _, _, _, taken, _, holds => by
    cases taken
    exact ⟨holds, fun _ _ _ mem => by cases mem⟩
  | act :: acts, st, a, c, prior, out, evals, formed, taken, some_, holds => by
    obtain ⟨one, rest⟩ := formed_cons formed
    obtain ⟨a', _, first, later⟩ := FormsProof.taken_split [act] (ys := acts) taken
    obtain ⟨v, _, _, covers, _, took⟩ := PassedLive.one_covered first (PassedLive.taken_from later some_)
    have same : v.place = a.place := covers.2.1
    have places := PassedLive.operand_act_place (evals act List.mem_cons_self) one took same
    obtain ⟨there, off⟩ := operands_back refers (fun x mem => evals x (List.mem_cons_of_mem _ mem)) rest later
      some_ holds
    have off : ∀ root ver p, Act.write root [] .consumed ver ∈ acts → a.place root = some p → p.root ≠ q.root :=
      fun root ver p mem at_ => off root ver p mem (by rw [places]; exact at_)
    rcases PassedLive.argument_act_cases (evals act List.mem_cons_self) with ⟨moved, ver', rfl⟩ | ⟨quiet, keeps⟩
    · obtain ⟨p', at_', put, _, _⟩ := PassedLive.move_taken one took same
      have ne := emptied_apart put there refers
      refine ⟨(get?_put_apart put (ov_overlaps_of_root ne)).symm.trans there, fun root ver p mem at_ => ?_⟩
      rcases List.mem_cons.1 mem with eq | mem
      · cases eq
        cases at_'.symm.trans at_
        exact ne
      · exact off _ _ _ mem at_
    · obtain rfl := (keeps st _ a a').2 took
      refine ⟨there, fun root ver p mem at_ => ?_⟩
      rcases List.mem_cons.1 mem with eq | mem
      · subst eq
        exact absurd quiet (by simp [Act.quiet])
      · exact off _ _ _ mem at_

/-- A reference a root holds after an evaluation is valid there where it was
valid before, and the moves spare it. -/
theorem valid_after (laws : StateLaws σ) {st : State σ} (w : WF st) {acts : List (Act σ)} {a c : ArrivalAt σ}
    {prior out : SValuation → Prop} (evals : ArgumentActs acts) (formed : st.actsFormed acts = true)
    (taken : ActsTaken σ st acts a c prior out) {v : SValuation} (admits : out v)
    (covers : CoversUnder σ (st.applyAll acts) c v) {r ver : String} {q : Place} {g : Held}
    (mem : (r, ver) ∈ (st.applyAll acts).roots) (at_ : c.place r = some q) (holds : c.store.get? q = some g)
    (refers : g.targets.isSome = true) (valid : σ.refValid a.history q.root = true)
    (spare : PassedLive.Spared g a acts) : σ.refValid c.history q.root = true := by
  obtain ⟨ver', found⟩ : ∃ ver', (st.applyAll acts).rootVer r = some ver' := by
    cases found : (st.applyAll acts).rootVer r with
    | some ver' => exact ⟨ver', rfl⟩
    | none =>
      have none_ : (st.applyAll acts).roots.lookup r = none := found
      have other := List.lookup_eq_none_iff.1 none_ _ mem
      simp at other
  obtain ⟨places, kept⟩ := WaysKept.operands_kept laws taken w formed evals ⟨v, admits, covers⟩
  obtain ⟨⟨old, before⟩, _⟩ := kept r ver' found
  obtain ⟨there, off⟩ := operands_back refers evals formed taken ⟨v, admits⟩ holds
  exact (PassedLive.holder_kept laws w formed evals taken ⟨v, admits⟩ (by rw [before]; rfl)
    ((places r).symm.trans at_) there refers valid spare off).2.2.1

end Acts

/-! ## The records -/

section Records

variable {P : Type} {m last : Machine P} {s : StrandId} {t : Store} {evs : List RowEvent}

theorem afterRow_grows (record : m.record = true) : m.trace.toList <+: (m.afterRow s t evs).trace.toList := by
  obtain ⟨new, eq, _⟩ := ExitSeparate.afterRow_new m s t evs record
  exact ⟨new, by rw [eq]; simp⟩

/-- What a row recorded is among the events up to a later machine. -/
theorem row_logged (record : m.record = true)
    (logs : (m.afterRow s t evs).trace.toList <+: last.trace.toList) {k : RowEvent} (mem : k ∈ evs) :
    ∃ e ∈ stepEvents m last, e.kind = k.toEvKind := by
  have there := FrameRows.kind_emit (y := s) (List.prefix_refl m.trace.toList) record
    (List.mem_map_of_mem (f := RowEvent.toEvKind) mem)
  obtain ⟨e, he, kind⟩ := List.mem_map.1 there
  obtain ⟨more, eq⟩ := logs
  have grown := (FrameSample.emit_grows record s (evs.map RowEvent.toEvKind)).length_le
  refine ⟨e, ?_, kind⟩
  unfold stepEvents at he ⊢
  rw [← eq, FormsProof.afterRow_events, List.drop_append_of_le_length (by simpa using grown)]
  exact List.mem_append_left _ he

/-- A consumption since a binding got its reference, which is valid still, did
not end the reference. -/
theorem consumed_spares {r : Root} {i : Nat} {g : Held} (valid : refValid last.trace r = true)
    (bound : lastBind last.trace r = some (i, heldPlaces g, g.support)) (old : i < m.trace.size)
    (targets : g.targets = some (heldPlaces g)) {p : Place} {e : Event} (he : e ∈ stepEvents m last)
    (kind : e.kind = .access { kind := .consume, place := p }) : g.endedBy (.consume p) = false := by
  have is : invEvOf (fun _ => none) e (some (r, heldPlaces g, g.support)) = some (.consume p) := by
    unfold invEvOf
    rw [kind]
    rfl
  unfold Held.endedBy
  rw [targets, Option.getD_some, Bool.or_eq_false_iff]
  refine ⟨List.any_eq_false.2 fun z mem => ?_, Bool.eq_false_iff.2 fun hit => ?_⟩
  · rw [StepHeads.spared_since valid bound old mem e he _ is]
    exact Bool.false_ne_true
  · obtain ⟨z, mem, over⟩ := List.any_eq_true.1 hit
    exact StepHeads.spared_support valid bound old mem he kind rfl over

/-- A row that ends with a call leaves the machine its records. -/
theorem control_grows {env : Env} {n : Machine SourcePt} {m : Machine SourcePt} {st : Strand SourcePt}
    {f : Frame SourcePt} {callers : List (Frame SourcePt)} {c : Control SourcePt} {accs : List Access}
    {eff e : List Effect} (record : m.record = true) (suspended : WaysKept.Suspends c)
    (step : applyControl env m st f callers c accs eff = .next n e) : m.trace.toList <+: n.trace.toList := by
  cases c <;> try (solve | cases suspended)
  case call entry args dests resume =>
    simp only [applyControl] at step
    cases step
    exact FrameSample.emit_grows (m := { m with store := bindArgs m.store (f.origin, (m.counts f.origin).acts) args })
      record _ _
  case host fn args waits dest writes next =>
    cases waits with
    | false => cases suspended
    | true =>
      simp only [applyControl, ↓reduceIte] at step
      split at step
      · cases step
      · cases step
        exact FrameSample.emit_grows
          (m := m.setCounts f.origin { m.counts f.origin with hostCalls := (m.counts f.origin).hostCalls + 1 })
          record _ _

end Records

/-! ## The machines -/

section Machines

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {w : Witness R} {permits : HostPermits}

/-- Each later machine that runs, before which the caller came to no row again,
has the records of the row that made the call. -/
theorem called_logs (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    {ms prior : List (Machine SourcePt)} (ex : Execution (R.started src start received) env ms)
    (sub : prior <:+ ms) {s : StrandId} {act : ActId} {made : Machine SourcePt} {earlier : List (Machine SourcePt)}
    {g : Frame SourcePt} {strand : Strand SourcePt} {store : Store} {events : List RowEvent} {c : Control SourcePt}
    (row : CallRow R src prior s act made earlier g strand store events c) (suspended : WaysKept.Suspends c)
    {n : Machine SourcePt} {later : List (Machine SourcePt)} (before : (n :: later) <:+ prior)
    (after : earlier.length < later.length) (live : n.ended = none) :
    (made.afterRow s store events).trace.toList <+: n.trace.toList := by
  have exn := execution_suffix ms n later ex (before.trans sub)
  have inside : (made :: earlier) <:+ (n :: later) := by
    refine List.suffix_of_suffix_length_le row.before before ?_
    simp only [List.length_cons]
    omega
  have reach := newest_reached (execution_suffix ms made earlier ex (row.before.trans sub))
  obtain ⟨reached, _⟩ := (h.runsAt free reach).owned
  obtain ⟨going, st, found, done, pending, mode, callers, frames⟩ := id row.ready
  obtain rfl := Option.some.inj (row.running.symm.trans found)
  obtain ⟨n1, sub1, from_, step⟩ := next_machine (n :: later) made earlier exn inside
    (by simp only [List.length_cons]; omega)
  have running : n1.ended = none := RootsLive.runs_before exn live sub1
  by_cases mine : from_ = .strand s
  · subst mine
    have from_ := RootsLive.step_from (R := w.realized src env start received)
      (h.runsAt free (newest_reached (execution_suffix (n :: later) n1 (made :: earlier) exn sub1))).landed reach
      found step
    obtain ⟨n', e, control, eq⟩ := rowStep_of_stepFrom from_ pending mode frames row.row
    have record := ExitHistory.recording reached
    have first : (made.afterRow s store events).trace.toList <+: n1.trace.toList := by
      have grown := control_grows ((Machine.afterRow_record _ _ _ _).trans record) suspended control
      rw [eq]
      exact grown
    have inv := FrameStep.inv_reaches (newest_reached (execution_suffix (n :: later) n1 (made :: earlier) exn sub1))
      (FrameStep.inv_start (R.started src start received))
    exact first.trans
      (StepHeads.reaches_path (WaysKept.suffix_reaches (earlier := made :: earlier) later n exn sub1) inv).trace
  · by_cases stays : n1.strand? s = some strand
    · exact absurd ⟨running, strand, stays, done, pending, mode, callers, frames⟩
        (row.last n1 (made :: earlier) (sub1.trans before) (Nat.lt_succ_self _) g row.own)
    · have away : ¬ strand.atHost := ready_away row.ready found
      exact absurd ((record_kept reached found mine
        (not_supplied (R := (w.realized src env start received).run) found away step) step
        running).trans found) stays

/-- The edge whose acts evaluate the arguments of a call made at the point of a
frame. -/
theorem call_site (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env) {made : Machine SourcePt}
    (reach : Reaches (R.started src start received) env (Machine.start (R.started src start received)) made)
    {s : StrandId} {g : Frame SourcePt} (ready : Ready made s g) {q : SPt} {before after : List (Act (R.setting src))}
    {info : CallInfo (R.setting src)}
    (into : SymCode.into (R.symbolic src) q = .continuation (SPt.of g.point) before info after) :
    ∃ f s0 e cl, f ∈ (R.source src).fns ∧ g.point.fn = f.name ∧ stmtAt f.body g.point.pos = some s0 ∧
      e ∈ symEdgesOf (R.params src) (R.stateParams src) (R.source src) f g.point ∧ e.call = some cl ∧
        before = e.acts := by
  obtain ⟨f, hf, e, he, same, acts, cl, called, _⟩ := InPlaceCalls.continuation_edge h.reads into
  obtain ⟨here, named, caller⟩ := edge_from he
  obtain ⟨s0, stands⟩ := InPlaceCalls.edge_stands here
  have at_ : g.point = e.src := of_inj (Others.ready_plain (h.runsAt free reach) ready) caller (congrArg SPt.fn same) same
  rw [← at_] at here named stands
  exact ⟨f, s0, e, cl, hf, named, stands, here, called, acts⟩

/-- The names a statement of a function is read with are bindings', so that
only of a binding is anything asked. -/
theorem root_at {f : SourceFn} (own : FormsProof.NamesOwn f.params) {pos : SPos} {act : ActId} {r : String}
    {p : Place} (at_ : referentBinding r = none → p = Place.binding act r) :
    RootAt (scopeAt f pos) pos act r p := by
  intro names is x found
  have scope : FormsProof.ScopeOwn names := by
    rcases is with rfl | ⟨m, rfl⟩ | ⟨item, m, rfl⟩
    · exact FormsProof.scopeAt_own own pos
    · refine FormsProof.scope_append (fun e mem => ?_) (FormsProof.scopeAt_own own pos)
      unfold PartMove.names at mem
      obtain ⟨⟨y, _⟩, _, rfl⟩ := List.mem_map.1 mem
      exact FormsProof.own_binder y pos
    · refine FormsProof.scope_append (fun e mem => ?_) (FormsProof.scopeAt_own own pos)
      obtain ⟨⟨y, _⟩, _, rfl⟩ := List.mem_map.1 mem
      exact FormsProof.own_binder (listedKey item.index y) pos
  exact at_ (scope _ (mem_of_lookup _ found)).1

/-- A row that ends with a call consumed the place of each root the acts of the
call's edge move. -/
theorem moved_called (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env) {made : Machine SourcePt}
    (reach : Reaches (R.started src start received) env (Machine.start (R.started src start received)) made)
    {s : StrandId} {g : Frame SourcePt} (ready : Ready made s g) {strand : Strand SourcePt}
    (running : made.strand? s = some strand) {store : Store} {events : List RowEvent} {c : Control SourcePt}
    (row : execRow strand.reach (Code.rowAt (R.code src) g.point g.act) made.store [] = .ok store events c)
    (calls : Entering c) {q : SPt} {before after : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
    (into : SymCode.into (R.symbolic src) q = .continuation (SPt.of g.point) before info after) {r ver : String}
    {p : Place} (mem : Act.write r [] .consumed ver ∈ before)
    (at_ : referentBinding r = none → p = Place.binding g.act r) :
    ∃ held, RowEvent.access { kind := .consume, place := p } held ∈ events := by
  obtain ⟨f, s0, e, cl, hf, named, stands, here, called, rfl⟩ := call_site h free reach ready into
  have plain := Others.ready_plain (h.runsAt free reach) ready
  have takes := edge_takes (act := g.act) (ends := Entering) stands here called ⟨ver, mem⟩
    (root_at (FormsProof.params_own h.reads hf) at_)
    fun s rowed => EntryCalls.rowed_side (stmt_derived h.reads hf stands) rowed
  have begins : ¬ BeginsNone 0 c := by
    cases c <;> first
      | exact id
      | exact (calls : False).elim
  have ran := EntryRows.source_begins (ph := 0) plain begins row
  have took := (sourceRow_take plain (by rw [named]; exact found_fn h.reads hf) named stands
    (CallEdges.symEdges_later stands (List.ne_nil_of_mem here)) takes.1 takes.2).taken ran calls
  have straight : strand.reach.redirect = [] := by
    have none_ : strand.redirect = [] := ((reached_strands (h.runsAt free reach).owned.1.1 (h.runsAt free reach).owned.1.2.2.1).2.2 strand
      (List.mem_of_find?_eq_some running)).redirect
    unfold Strand.reach
    split <;> exact none_
  unfold Consumed at took
  rw [straight] at took
  exact took

/-- So did the operation a row applies. -/
theorem moved_in_place (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env) {made : Machine SourcePt}
    (reach : Reaches (R.started src start received) env (Machine.start (R.started src start received)) made)
    {s : StrandId} {g : Frame SourcePt} (ready : Ready made s g) {callee : String} {targs : List String}
    {done : Store} {own : List RowEvent} {result : Owned}
    (row : CalledInPlace R src made s g callee targs done own result)
    {q : SPt} {before after : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
    (into : SymCode.into (R.symbolic src) q = .continuation (SPt.of g.point) before info after) {r ver : String}
    {p : Place} (mem : Act.write r [] .consumed ver ∈ before)
    (at_ : referentBinding r = none → p = Place.binding g.readAct r) :
    ∃ held, RowEvent.access { kind := .consume, place := p } held ∈ own := by
  obtain ⟨strand, fn, stmt, scope, fuel, x, k, running, fn_, read, first, ⟨dc, declared, stays, _, ck, kids, _⟩, _,
    walk⟩ := row
  obtain ⟨f, s0, e, cl, hf, named, stands, here, called, rfl⟩ := call_site h free reach ready into
  obtain rfl : fn = f := by
    rw [named, found_fn h.reads hf] at fn_
    exact (Option.some.inj fn_).symm
  rw [named] at declared
  have takes := read_take (act := g.readAct) (ends := fun _ => True) stands named here called ⟨ver, mem⟩
    (root_at (FormsProof.params_own h.reads hf) at_)
    (fun s rowed => EntryCalls.rowed_side (stmt_derived h.reads hf stands) rowed) read first declared stays kids fuel
    (fun _ => .finish (.goto g.point))
  have took := Takes.walk (W := withExpr (Q := SourcePt) (R.params src) (R.source src) g.readAct scope fuel x) takes
    walk
  have straight : strand.reach.redirect = [] := by
    have none_ : strand.redirect = [] := ((reached_strands (h.runsAt free reach).owned.1.1 (h.runsAt free reach).owned.1.2.2.1).2.2 strand
      (List.mem_of_find?_eq_some running)).redirect
    unfold Strand.reach
    split <;> exact none_
  unfold Consumed at took
  rw [straight] at took
  exact took

/-- An operation's walk writes nothing before it goes on. -/
theorem operation_unwritten {P : Type} {prm : RowParams} {source : Source} {act : ActId}
    {scope : List (String × String)} {e : Tree} {ck : List Tree} {row : String} (kids : e.kids = [.node "call" ck])
    (resolved : resolveCall prm source (.node "call" ck) = .operation row) (n : Nat) {k : Held → Row P}
    (goes : ∀ x, CallsUnwritten (k x)) : CallsUnwritten (withExpr prm source act scope n e k) := by
  unfold withExpr
  dsimp only
  split
  · next is =>
    rw [kids] at is
    simp at is
  · next is =>
    rw [kids] at is
    simp at is
  · next is =>
    rw [kids] at is
    simp at is
  · next ck' is =>
    obtain rfl : ck = ck' := by
      rw [kids] at is
      simpa using is
    rw [resolved]
    refine CallsUnwritten.of_withAtoms fun hs => ?_
    split
    · unfold fromResult
      split
      · exact goes _
      · exact .outside _
    · exact .outside _
  · next no => exact absurd kids (no ck)

/-- The operation a row applies records only reads and consumptions. -/
theorem in_place_takes {made : Machine SourcePt} {s : StrandId} {g : Frame SourcePt} {callee : String}
    {targs : List String} {done : Store} {own : List RowEvent} {result : Owned}
    (row : CalledInPlace R src made s g callee targs done own result) : ∀ e ∈ own, e.Takes := by
  obtain ⟨strand, _, _, scope, fuel, x, _, _, _, _, _, ⟨dc, declared, stays, _, ck, kids, _⟩, _, walk⟩ := row
  obtain ⟨_, _, resolved⟩ := in_place_form declared stays
  obtain ⟨name, resolved⟩ := resolved ck kids
  have ends : execRow strand.reach (.finish (.call g.point [] [] g.point) : Row SourcePt) done ([] ++ own) =
      .ok done own (.call g.point [] [] g.point) := by
    simp only [execRow, List.nil_append]
  have records := (operation_unwritten (act := g.readAct) (scope := scope) kids resolved fuel
    (k := fun _ => (.finish (.call g.point [] [] g.point) : Row SourcePt)) fun _ => .finish _).records
    (ctl := .call g.point [] [] g.point) trivial (fun _ no => by cases no)
    ((walk (fun _ => .finish (.call g.point [] [] g.point)) []).trans ends)
  exact records

/-- The operation a row applies puts no reference into a binding. -/
theorem in_place_unbound {made : Machine SourcePt} {s : StrandId} {g : Frame SourcePt} {callee : String}
    {targs : List String} {done : Store} {own : List RowEvent} {result : Owned}
    (row : CalledInPlace R src made s g callee targs done own result) : ∀ r ts b, RowEvent.refBind r ts b ∉ own := by
  exact fun r ts b mem => in_place_takes row _ mem

/-- The records of the row that made a call, as the machine the caller goes on
from has them. -/
structure Recorded (pre : List (Act (R.setting src))) (act : ActId) (a : ArrivalAt (R.setting src))
    (made last : Machine SourcePt) : Prop where
  logs : made.trace.toList <+: last.trace.toList
  quiet : FrameSteps.Quiet act made.trace last.trace
  moves : ∀ r ver p, Act.write r [] .consumed ver ∈ pre → a.place r = some p →
    ∃ e ∈ stepEvents made last, e.kind = EvKind.access { kind := .consume, place := p }

/-- A delayed production is in the execution. For immediate production,
the intermediate machine is recovered from the writes in the same step. -/
theorem host_logs (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    {ms prior : List (Machine SourcePt)} (ex : Execution (R.started src start received) env ms)
    {now made atEnd : Machine SourcePt} (within : (now :: prior) <:+ ms)
    {s : StrandId} {act : ActId} {earlier : List (Machine SourcePt)} {g : Frame SourcePt}
    {strand : Strand SourcePt} {store : Store} {events : List RowEvent}
    {fn : HostFn} {inputs : List Owned} {waits : Bool} {dest : Place} {writes : List Place}
    {next : SourcePt} {result : Held} {values : List Held}
    (row : CallRow R src prior s act made earlier g strand store events (.host fn inputs waits dest writes next))
    (record : made.record = true)
    (wrote : HostWrote (now :: prior) s made earlier g strand store events fn inputs waits dest writes next
      result values atEnd) : (made.afterRow s store events).trace.toList <+: atEnd.trace.toList := by
  have sub := (List.suffix_cons now prior).trans within
  cases waits with
  | true =>
    simp only [HostWrote, ↓reduceIte, List.tail_cons] at wrote
    obtain ⟨before, later, _, _, sub', lt, _⟩ := wrote
    obtain ⟨_, _, _, step⟩ := next_machine ms atEnd (before :: later) ex (sub'.trans sub)
      (Nat.lt_of_le_of_lt sub'.length_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) within.length_le))
    exact called_logs h free ex sub row trivial sub' (Nat.lt_succ_of_lt lt)
      (ReadyArrivalsProof.running_of_stepAt step)
  | false =>
    simp only [HostWrote, Bool.false_eq_true, ↓reduceIte] at wrote
    obtain ⟨_, _, run⟩ := wrote
    obtain ⟨es, trace, _⟩ :=
      (WaysKept.immediate_writes ((Machine.afterRow_record _ _ _ _).trans record) run).logs
    exact ⟨es, trace.symm⟩

theorem call_recorded (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    {ms : List (Machine SourcePt)} (ex : Execution (R.started src start received) env ms)
    {s : StrandId} {act : ActId} {p q : SPt} {a a1 a2 : ArrivalAt (R.setting src)} {args : SValuation → Prop}
    (ended : R.CallEnded src s act ms p q a a1 args a2) {pre post : List (Act (R.setting src))}
    {info : CallInfo (R.setting src)} (into : SymCode.into (R.symbolic src) q = .continuation p pre info post) :
    ∃ made last : Machine SourcePt, (w.realized src env start received).run.Reached made ∧ a.store = made.store ∧
      a.history = R.history src made.trace ∧ a2.history = R.history src last.trace ∧
        Recorded pre act a made last := by
  obtain ⟨now, prior, made, earlier, g, strand, store, events, c, atEnd, params, within, row, rfl, rfl, ends, _,
    leaves, _⟩ := ended
  have sub := (List.suffix_cons now prior).trans within
  have reach := newest_reached (execution_suffix ms made earlier ex (row.before.trans sub))
  have reached := (h.runsAt free reach).owned.1
  have record := ExitHistory.recording reached
  have read : g.readAct = g.act := Others.read_ready (h.runsAt free reach).toLandsAt row.ready
  have own : g.act = act := read.symm.trans row.own
  have placed : ∀ {r : String} {p : Place}, (R.reading src made earlier s g).place r = some p →
      referentBinding r = none → p = Place.binding g.readAct r := fun at_ own =>
    Option.some.inj (at_.symm.trans (FormsProof.reading_place own))
  refine ⟨made, c.goesOnFrom made atEnd, reached, rfl, rfl, leaves.1, ?_⟩
  have entered : Entering c → ∀ {last : Machine SourcePt},
      (made.afterRow s store events).trace.toList <+: last.trace.toList →
        FrameSteps.Quiet act made.trace last.trace → Recorded pre act (R.reading src made earlier s g) made last := by
    intro calls last logs quiet
    refine ⟨(afterRow_grows record).trans logs, quiet, fun r ver p mem at_ => ?_⟩
    obtain ⟨held, there⟩ := moved_called h free reach row.ready row.running row.row calls into mem
      fun own => read ▸ placed at_ own
    exact row_logged record logs there
  cases ends with
  | body entry passed dests resume top rs ends _ =>
    change CalleeEnds R src prior s g.act earlier top rs atEnd at ends
    rw [own] at ends
    have quiet := (WaysKept.quiet_through_return h free ex sub row ends).1
    obtain ⟨under, n, later, _, _, returned, after, _⟩ := ends.returns
    obtain ⟨last, events', _, rfl⟩ := returned.row
    have reachEnd := newest_reached (execution_suffix ms n later ex (returned.before.trans sub))
    exact entered trivial ((called_logs h free ex sub row trivial returned.before after returned.ready.1).trans
      (afterRow_grows (ExitHistory.recording (h.runsAt free reachEnd).owned.1))) quiet
  | host fn inputs waits dest writes next running result values found host wrote =>
    obtain rfl := Option.some.inj (row.running.symm.trans found)
    have quiet := WaysKept.host_quiet h free ex sub row host wrote
    exact entered trivial (host_logs h free ex within row record wrote) quiet
  | joined =>
    refine ⟨List.prefix_refl _, fun _ => rfl, fun r ver p mem _ => ?_⟩
    have phase : g.point.phase = 5 :=
      own_execRow_finishes _ (ClauseReads.joinOne_phase (R.code src) g.point g.act) row.row
    obtain ⟨_, _, e, _, _, _, stands, here, _, rfl⟩ := call_site h free reach row.ready into
    rw [(EntryCalls.symEdges_joined stands phase e here).2] at mem
    cases mem
  | inPlace _ callee targs done own r noCall noJoin here _ is _ =>
    rw [InPlaceCalls.goes_on noJoin]
    subst is
    refine ⟨afterRow_grows record, FrameSteps.row_unbound (R := (w.realized src env start received).run) (u := done) reached s
      (in_place_unbound here) act, fun r ver p mem at_ => ?_⟩
    obtain ⟨held, there⟩ := moved_in_place h free reach row.ready here into mem (placed at_)
    exact row_logged record (List.prefix_refl _) there

/-- Each reference of the caller that is valid where the caller goes on was
valid when the call's arguments were evaluated. -/
theorem returning_validity (h : DescribePremises w permits src env start received)
    (covered : RunsCovered) (formed : AcceptedCodeFormed)
    (free : RaceFreeRuns (R.started src start received) env)
    {ms : List (Machine SourcePt)} (ex : Execution (R.started src start received) env ms) :
    ReturningValidity R src ms := by
  intro s act p q a a1 args a2 ended pre info post S into state inputs _ taken v hv cover
  intro r ver x g mem own at_ holds refers valid
  have binding := call_binding h.reads ended into taken ⟨v, hv, cover⟩ own
  obtain rfl := Option.some.inj (at_.symm.trans binding)
  have know := FormalsApart.runsKnown covered formed h.static
  obtain ⟨_, acts, _⟩ := call_continues know h.accepts into state
  have evals := WaysKept.call_operands h.reads into
  obtain ⟨made, last, reached, store, history, history', recorded⟩ := call_recorded h free ex ended into
  obtain ⟨there, _⟩ := operands_back refers evals acts taken ⟨v, hv⟩ holds
  rw [store] at there
  have root : made.store.root? (.binding act r) = some g := there
  have targets : g.targets = some (heldPlaces g) := by
    cases g <;> first
      | rfl
      | cases refers
  obtain ⟨i, _, bound, _⟩ := ExitHistory.recordedAt reached _ _ _ root targets
  have still : refValid last.trace (.binding act r) = true := by
    rw [← (h.validity last.trace _).1, ← history']
    exact valid
  refine valid_after h.laws (wellFormed_iff.1 (know.states _ _ state)) evals acts taken hv cover mem at_ holds refers
    ?_ fun moved ver' p' moves place => ?_
  · show (R.setting src).refValid a.history (.binding act r) = true
    rw [history, (h.validity made.trace _).1]
    exact WaysKept.valid_prefix recorded.logs (recorded.quiet r) still
  · obtain ⟨e, he, kind⟩ := recorded.moves moved ver' p' moves place
    exact consumed_spares still ((recorded.quiet r).trans bound) (OtherSteps.last_below bound) targets he kind

end Machines

end Kernel.DescribeProof.HeldReferences
