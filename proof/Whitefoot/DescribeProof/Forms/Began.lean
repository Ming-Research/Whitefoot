import Whitefoot.ConcurrencyProof.AtomicInside
import Whitefoot.DescribeProof.Continued
import Whitefoot.DescribeProof.Entries
import Whitefoot.DescribeProof.Forms.Opening
import Whitefoot.OwnProofs.ExitHoldWait

/-!
# How an activation comes into the block of an atomic statement (part L8, #2123)

The row of an atomic statement binds the reference to the state of the object it
begins on (`atomicRow_binds`), and the strand then waits (`begins_after`). Until it
comes to the block, what it can read stays the same (`begin_since`): a step of the
wait writes nothing, and the other sources write elsewhere.

A strand goes on at a point inside a block only in an activation that executed a
row before (`came`): a function's first point is inside none, and a row's step
begins an activation at such a point only.

Nothing here formalizes a sentence of the specification: it is proof machinery
over the machine's steps.
-/

namespace Kernel

open ReadyArrivalsProof

namespace DescribeProof.Began

open AtomicInside CallProof Others StrandLocal

/-! ## The row of the statement -/

section Rows

/-- A row that ends by a write and a control `Q` relates. -/
inductive Binds {P : Type} (Q : Place → Held → Control P → Prop) : Row P → Prop
  | read (p : Place) (k : Held → Row P) : (∀ h, Binds Q (k h)) → Binds Q (.read p k)
  | consume (p : Place) {mark : Bool} (k : Held → Row P) : (∀ h, Binds Q (k h)) → Binds Q (.consume p k mark)
  | write (p : Place) (v : Held) (c : Control P) : Q p v c → Binds Q (.write p v (.finish c))
  | outside (why : String) : Binds Q (.outside why)

theorem binds_ran {P : Type} {Q : Place → Held → Control P → Prop} {r : StrandReach} (plain : r.redirect = [])
    {row : Row P} (h : Binds Q row) : ∀ {s : Store} {acc : List RowEvent} {s' : Store} {evs : List RowEvent}
      {ctl : Control P}, execRow r row s acc = .ok s' evs ctl →
      ∃ p v, Q p v ctl ∧ ∃ s1 : Store, s1.put p (some v) = some s' := by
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
  | write p v c q =>
    intro s acc s' evs ctl ran
    simp only [execRow] at ran
    split at ran
    · rename_i put
      cases ran
      have same : p.redirectBy r.redirect = p := by
        rw [plain]
        rfl
      rw [same] at put
      exact ⟨p, v, q, _, put⟩
    · cases ran
  | outside why =>
    intro s acc s' evs ctl ran
    cases ran

theorem bindsRow {P : Type} (Q : Place → Held → Control P → Prop) :
    OperandRelation (fun r (_ : Row P) => Binds Q r) where
  outside := fun why => .outside why
  read := by
    intro p k l h
    exact .read p k h
  consume := by
    intro p k l mark h
    exact .consume p k h

variable {prm : RowParams} {src : Source} {act : ActId} {p : SourcePt} {f : SourceFn} {t : Tree}

/-- The row of an atomic statement binds the reference to the state of the object it
begins on. -/
theorem atomicRow_binds (fn : src.fn? p.fn = some f) (plain : p.caller = none) (at' : stmtAt f.body p.pos = some t)
    (kind : t.stmt.prod = "atomic_stmt") (phase : p.phase = 0) :
    Binds (fun q v ctl => ∃ x target, atomicTargets t.stmt = [(x, target)] ∧
        q = Place.binding act (binderName x (p.pos ++ [0])) ∧
        ∃ o hd n, ctl = .atomicBegin o hd n ∧ v = .ref ⟨.state o, []⟩) (sourceRowOf prm src posInfo p act) := by
  obtain ⟨pi, hi, stmt⟩ : ∃ pi, posInfo f p.pos = some pi ∧ pi.stmt = t.stmt := by
    simp only [posInfo, at', Option.map_some]
    exact ⟨_, rfl, rfl⟩
  have kind' : pi.stmt.prod = "atomic_stmt" := by rw [stmt]; exact kind
  have stage : listStage? prm src p.fn pi.stmt p.phase = none := by simp [listStage?, kind']
  have moves : partMove? pi.scope pi.stmt = none := Opening.whole_atomic kind'
  have early0 : (leavePhase 0 ≤ 0) = False := eq_false (by decide)
  simp only [sourceRowOf, sourceRowWith, plain, fn, hi, stage, moves]
  simp only [stmtRow, early0, phase, kind', ↓reduceIte]
  split
  · rename_i x target readOnly entry targets _ _
    refine ((bindsRow _).operands prm src act pi.scope pi.fuel).2.1 _ _ (fun _ => .outside "") fun q =>
      .read _ _ fun h => ?_
    split
    · exact .write _ _ _ ⟨x, target, by rw [← stmt]; exact targets, rfl, _, _, _, rfl, rfl⟩
    · exact .outside _
  all_goals exact .outside _

/-- An atomic statement has no edge at the phase after a part move, since it moves
none. -/
theorem no_second {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {f : SourceFn}
    {pt : SourcePt} {s0 : Tree} (stands : stmtAt f.body pt.pos = some s0) (kind : s0.stmt.prod = "atomic_stmt")
    (phase : pt.phase = 11) : symEdgesOf prm sp src f pt = [] := by
  obtain ⟨name, pos, ph, caller⟩ := pt
  dsimp only at stands phase
  subst phase
  have listed : listStage? prm src f.name s0.stmt 11 = none := by simp [listStage?, kind]
  have test : testKind? s0.stmt = none := by simp [testKind?, valueForm?, kind]
  have early11 : (leavePhase 0 ≤ 11) = False := eq_false (by decide)
  simp only [symEdgesOf, stands, listed, Opening.whole_atomic kind, stmtEdges, early11, test, kind,
    Option.getD_none, ↓reduceIte]

end Rows

/-! ## The wait -/

section Waits

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : Realized C P Ty} {s : StrandId} {st : Strand P}

omit [DecidableEq Ty] in
/-- The step of a row that begins a statement: its strand waits at the row's point,
and the store is the row's. -/
theorem begins_after {c : C} {env : Env} {n n1 : Machine P} {g : Frame P} {store : Store} {events : List RowEvent}
    {o : ObjId} {hd : Atomic} {next : P} (ready : Ready n s g) (running : n.strand? s = some st)
    (row : execRow st.reach (Code.rowAt c g.point g.act) n.store [] = .ok store events (.atomicBegin o hd next))
    (step : stepBy c env n s = some n1) :
    n1.store = store ∧ ∃ st1 callers, n1.strand? s = some st1 ∧ st1.completed = false ∧ st1.pending = [] ∧
      st1.mode = .atomic o hd [] next ∧ st1.frames = g :: callers := by
  obtain ⟨sid, _, pending, _, eff, N, es, raw, rfl⟩ := row_step ready running row step
  obtain ⟨_, z, hz, going, _, _, callers, frames⟩ := ready
  obtain rfl := Option.some.inj (running.symm.trans hz)
  have stored : N.store = (n.afterRow s store events).store := ControlSame.atomicBegin_store raw
  obtain ⟨_, strands⟩ := Strands.ctlAtomicBegin_strands raw
  rw [Machine.afterRow_strands] at strands
  refine ⟨stored.trans (Machine.afterRow_store n s store events), ?_⟩
  have there : (commit N es).strand? s =
      some { ({ st with steps := st.steps + 1 } : Strand P) with mode := .atomic o hd [] next } := by
    rw [ExitOthers.commit_strand?]
    show Strands.strandAt N.strands s = _
    rw [strands]
    exact Strands.strandAt_setL_self running rfl
  exact ⟨_, callers, there, going, pending, rfl, frames⟩

/-- From the machine `x`, at which a strand waits at an atomic statement, to a later
one before which its activation came to no row: it waits still, or runs in the
statement's block. What it can read is the same. -/
theorem begin_since (good : ∀ n, Reaches R.code R.env (Machine.start R.code) n → R.Reached n ∧ R.AgreedRun n)
    {x : Machine P} {later : List (Machine P)} (found0 : x.strand? s = some st) (going0 : st.completed = false)
    (pend : st.pending = []) {o : ObjId} {hd : Atomic} {seen : List (Held × Nat)} {next : P}
    (mode : st.mode = .atomic o hd seen next) {g : Frame P} {callers : List (Frame P)}
    (frames : st.frames = g :: callers) :
    ∀ (before : List (Machine P)) (y : Machine P), Execution R.code R.env (y :: before) →
      (x :: later) <:+ (y :: before) → y.ended = none →
      (∀ n rest, (n :: rest) <:+ before → later.length ≤ rest.length → ∀ k, k.act = g.act → ¬ Ready n s k) →
      (∃ st', y.strand? s = some st' ∧ st'.completed = false ∧ st'.pending = [] ∧
        ((st'.holding = st.holding ∧ st'.frames = g :: callers ∧ ∃ seen', st'.mode = .atomic o hd seen' next) ∨
          st'.mode = .run ∧ st'.frames = { g with point := next } :: callers)) ∧
        SameOn (Readable s st.holding) x.store y.store := by
  have here : (∃ st', x.strand? s = some st' ∧ st'.completed = false ∧ st'.pending = [] ∧
      ((st'.holding = st.holding ∧ st'.frames = g :: callers ∧ ∃ seen', st'.mode = .atomic o hd seen' next) ∨
        st'.mode = .run ∧ st'.frames = { g with point := next } :: callers)) ∧
      SameOn (Readable s st.holding) x.store x.store :=
    ⟨⟨st, found0, going0, pend, .inl ⟨rfl, frames, seen, mode⟩⟩, .refl _⟩
  intro before
  induction before with
  | nil =>
    intro y _ sub _ _
    rcases List.suffix_cons_iff.mp sub with eq | shorter
    · injection eq with same _
      rw [← same]
      exact here
    · exact absurd (List.suffix_nil.mp shorter) (List.cons_ne_nil _ _)
  | cons y0 before ih =>
    intro y ex sub live none_
    rcases List.suffix_cons_iff.mp sub with eq | shorter
    · injection eq with same _
      rw [← same]
      exact here
    obtain ⟨⟨from_, step⟩, earlier⟩ := execution_tail ex
    have live0 := running_of_stepAt step
    obtain ⟨⟨st1, found, going, pend1, which⟩, same⟩ :=
      ih y0 earlier shorter live0 fun n rest sub' => none_ n rest (sub'.trans (List.suffix_cons _ _))
    have far : later.length ≤ before.length := by
      have := shorter.length_le
      simp only [List.length_cons] at this
      omega
    rcases which with ⟨holds, frames1, seen1, mode1⟩ | ⟨run, stack⟩
    rotate_left
    · exact absurd ⟨live0, st1, found, going, pend1, run, _, stack⟩ (none_ y0 before (List.suffix_refl _) far _ rfl)
    obtain ⟨owned, run⟩ := good y0 (newest_reached earlier)
    have after := (good y (newest_reached ex)).1
    by_cases mine : from_ = .strand s
    · subst mine
      obtain ⟨N, es, raw, rfl⟩ := ConsumeKeeps.stepBy_commit step
      obtain ⟨_, _, room⟩ := stepStrand_next_shape raw
      obtain ⟨X, strands, id_, _, _, _, open_, _, which⟩ :=
        Strands.atomic_strands live0 found going room pend1 mode1 frames1 raw
      obtain ⟨X', strands', id', pend', _⟩ := Hold.atomic_out live0 found going room pend1 mode1 frames1 raw
      have there : (commit N es).strand? s = some X := by
        show Strands.strandAt N.strands s = some X
        rw [strands]
        exact Strands.strandAt_setL_self found id_.symm
      have there' : (commit N es).strand? s = some X' := by
        show Strands.strandAt N.strands s = some X'
        rw [strands']
        exact Strands.strandAt_setL_self found id'.symm
      obtain rfl := Option.some.inj (there.symm.trans there')
      have kept : (commit N es).store = y0.store := StackOrder.atomic_store live0 found going room pend1 mode1 raw
      refine ⟨⟨X, there, open_, pend'.trans pend1, ?_⟩, by rw [kept]; exact same⟩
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
      exact ⟨⟨st1, (record_kept owned found mine supplied step live).trans found, going, pend1,
        .inl ⟨holds, frames1, seen1, mode1⟩⟩, same.trans kept⟩

end Waits

/-! ## The points a strand's activations are at -/

section Targets

variable {P : Type}

theorem targets_same {md md' : Mode P} (goes : next? md' = next? md) (fs : List (Frame P)) :
    targets md' fs = targets md fs := by
  cases fs with
  | nil => rfl
  | cons f fs =>
    unfold targets
    rw [goes]

theorem run_targets {fs : List (Frame P)} {x : ActId × P} (h : x ∈ targets .run fs) :
    ∃ f ∈ fs, x = (f.act, f.point) := by
  cases fs with
  | nil => cases h
  | cons f fs =>
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨f, List.mem_cons_self, rfl⟩
    · obtain ⟨k, there, rfl⟩ := List.mem_map.1 h
      exact ⟨k, List.mem_cons_of_mem _ there, rfl⟩

theorem mem_targets {fs : List (Frame P)} {f : Frame P} (h : f ∈ fs) : (f.act, f.point) ∈ targets .run fs := by
  cases fs with
  | nil => cases h
  | cons k fs =>
    rcases List.mem_cons.1 h with rfl | h
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_map_of_mem h)

theorem targets_frame {md : Mode P} {fs : List (Frame P)} {x : ActId × P} (h : x ∈ targets md fs) :
    ∃ f ∈ fs, f.act = x.1 := by
  cases fs with
  | nil => cases h
  | cons f fs =>
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨f, List.mem_cons_self, rfl⟩
    · obtain ⟨k, there, rfl⟩ := List.mem_map.1 h
      exact ⟨k, List.mem_cons_of_mem _ there, rfl⟩

variable {C : Type} [Code C P] {c : C} {new : ActId → Prop} {fs gs : List (Frame P)} {md md' : Mode P}

/-- A strand that does not run goes on where it did. -/
theorem wait_targets (move : Move c new fs md gs md') (waits : md ≠ .run) :
    ∀ x ∈ targets md' gs, x ∈ targets md fs := by
  cases move with
  | still goes _ _ =>
    intro x mem
    rwa [targets_same goes] at mem
  | leave goes =>
    intro x mem
    unfold targets
    rw [goes]
    exact mem
  | leaveNone => exact fun x mem => nomatch mem
  | _ => exact absurd rfl waits

/-- Each activation of a strand after a move was there before, or is new. -/
theorem move_acts (move : Move c new fs md gs md') : ∀ k ∈ gs, (∃ f ∈ fs, f.act = k.act) ∨ new k.act := by
  have old : ∀ {fs : List (Frame P)} {k : Frame P}, k ∈ fs → (∃ f ∈ fs, f.act = k.act) ∨ new k.act :=
    fun mem => .inl ⟨_, mem, rfl⟩
  have head : ∀ {f k : Frame P} {fs : List (Frame P)}, f.act = k.act → (∃ f' ∈ f :: fs, f'.act = k.act) ∨ new k.act :=
    fun same => .inl ⟨_, List.mem_cons_self, same⟩
  have below : ∀ {f k : Frame P} {fs : List (Frame P)}, k ∈ fs → (∃ f' ∈ f :: fs, f'.act = k.act) ∨ new k.act :=
    fun mem => .inl ⟨_, List.mem_cons_of_mem _ mem, rfl⟩
  cases move with
  | still _ _ _ => exact fun k mem => old mem
  | leaveNone => exact fun k mem => nomatch mem
  | leave _ | next _ _ | enter _ _ _ _ _ _ =>
    intro k mem
    rcases List.mem_cons.1 mem with rfl | mem
    · exact head rfl
    · exact below mem
  | call _ fresh =>
    intro k mem
    rcases List.mem_cons.1 mem with rfl | mem
    · exact .inr fresh
    · rcases List.mem_cons.1 mem with rfl | mem
      · exact head rfl
      · exact below mem
  | inOrder _ all =>
    intro k mem
    rcases List.mem_append.1 mem with mem | mem
    · exact .inr (all k mem).2.2
    · rcases List.mem_cons.1 mem with rfl | mem
      · exact head rfl
      · exact below mem
  | ret _ => exact fun k mem => below mem
  | tail _ fresh =>
    intro k mem
    rcases List.mem_cons.1 mem with rfl | mem
    · exact .inr fresh
    · exact below mem

end Targets

section Came

variable {src : Source} {ms : List (Machine SourcePt)}

/-- The point fits its statement, and is inside no atomic statement unless the
activation executed a row in one of the machines. -/
def Came (src : Source) (ms : List (Machine SourcePt)) (x : ActId × SourcePt) : Prop :=
  (∀ f, src.fn? x.2.fn = some f → Fit f.body (x.2.pos, x.2.phase)) ∧
    (Aside src x.2 ∨ ∃ n rest g, (n :: rest) <:+ ms ∧ Ready n x.1.1 g ∧ g.act = x.1)

theorem aside_came {a : ActId} {e : SourcePt} (h : Aside src e) : Came src ms (a, e) :=
  ⟨fun f fn => (h f fn).2, .inl h⟩

theorem came_later {x : ActId × SourcePt} {m : Machine SourcePt} (h : Came src ms x) : Came src (m :: ms) x :=
  ⟨h.1, h.2.imp_right fun ⟨n, rest, g, sub, there⟩ => ⟨n, rest, g, sub.trans (List.suffix_cons _ _), there⟩⟩

/-- Where the controls of a frame's row lead: to points that fit their statements,
and to entries inside no atomic statement. -/
def Leads {C : Type} [Code C SourcePt] (c : C) (src : Source) (g : Frame SourcePt) : Prop :=
  ∀ ctl, Ends c g ctl → (∀ n ∈ ctl.continuations, ∀ f, src.fn? n.fn = some f → Fit f.body (n.pos, n.phase)) ∧
    ∀ e ∈ entries ctl, Aside src e

variable {C : Type} [Code C SourcePt] {c : C} {new : ActId → Prop} {g : Frame SourcePt} {fs gs : List (Frame SourcePt)}
  {md : Mode SourcePt}

theorem move_came (move : Move c new (g :: fs) .run gs md) (leads : Leads c src g)
    (here : ∃ n rest k, (n :: rest) <:+ ms ∧ Ready n g.act.1 k ∧ k.act = g.act)
    (old : ∀ x ∈ targets .run (g :: fs), Came src ms x) : ∀ x ∈ targets md gs, Came src ms x := by
  have below : ∀ k ∈ fs, Came src ms (k.act, k.point) := fun k mem => old _ (mem_targets (List.mem_cons_of_mem _ mem))
  have goes : ∀ {ctl n}, Ends c g ctl → n ∈ ctl.continuations → Came src ms (g.act, n) := fun ends mem =>
    ⟨(leads _ ends).1 _ mem, .inr here⟩
  cases move with
  | still same _ _ =>
    intro x mem
    rw [targets_same same] at mem
    exact old x mem
  | leave same => simp [next?] at same
  | next ends mem =>
    intro x there
    obtain ⟨k, there, rfl⟩ := run_targets there
    rcases List.mem_cons.1 there with rfl | there
    · exact goes ends mem
    · exact below k there
  | enter ends mem same _ _ _ =>
    intro x there
    rcases List.mem_cons.1 there with rfl | there
    · rw [same]
      exact goes ends mem
    · obtain ⟨k, there, rfl⟩ := List.mem_map.1 there
      exact below k there
  | call ends _ =>
    intro x there
    obtain ⟨k, there, rfl⟩ := run_targets there
    rcases List.mem_cons.1 there with rfl | there
    · exact aside_came ((leads _ ends).2 _ List.mem_cons_self)
    · rcases List.mem_cons.1 there with rfl | there
      · exact goes ends List.mem_cons_self
      · exact below k there
  | inOrder ends all =>
    intro x there
    obtain ⟨k, there, rfl⟩ := run_targets there
    rcases List.mem_append.1 there with there | there
    · exact aside_came ((leads _ ends).2 _ (all k there).1)
    · rcases List.mem_cons.1 there with rfl | there
      · exact goes ends List.mem_cons_self
      · exact below k there
  | ret _ =>
    intro x there
    obtain ⟨k, there, rfl⟩ := run_targets there
    exact below k there
  | tail ends _ =>
    intro x there
    obtain ⟨k, there, rfl⟩ := run_targets there
    rcases List.mem_cons.1 there with rfl | there
    · exact aside_came ((leads _ ends).2 _ List.mem_cons_self)
    · exact below k there

theorem born_came {y : Strand SourcePt} (born : Born c new (g :: fs) y) (leads : Leads c src g) :
    ∀ x ∈ targets y.mode y.frames, Came src ms x := by
  obtain ⟨mode, f, rest, k, eq, frames, _, _, how⟩ := born
  obtain ⟨rfl, _⟩ := List.cons.inj eq
  rw [mode, frames]
  intro x there
  obtain ⟨k', there, rfl⟩ := run_targets there
  obtain rfl := List.mem_singleton.1 there
  rcases how with ⟨entry, args, dest, next, walk, ends, at_, _⟩ | ⟨members, cells, next, ends, at_, _⟩
  · rw [at_]
    exact aside_came ((leads _ ends).2 _ List.mem_cons_self)
  · exact aside_came ((leads _ ends).2 _ at_)

/-- A source's first point is inside no atomic statement. -/
theorem first_aside : Aside src src.entryPt := by
  unfold Source.entryPt
  cases main : src.fn? "main" with
  | none =>
    intro f found
    rw [show src.fn? "main" = some f from found] at main
    cases main
  | some f =>
    have name : f.name = "main" := beq_iff_eq.1 (List.find?_some (p := fun g : SourceFn => g.name == "main") main)
    exact entry_aside (ps := (entryWith f).2) (by rw [name]; exact main) rfl

end Came

section Execution

variable {R : Reader} {src : SourceProgram} {env : Env}

/-- The controls of the row a strand executes next lead where `Leads` says. -/
theorem ready_leads {w : Witness R} {permits : HostPermits} (h : DescribePremises w permits src env)
    (covered : StepStaysCovered) (free : RaceFreeRuns (R.code src) env) {m : Machine SourcePt}
    {prior : List (Machine SourcePt)} (so : DescribedSoFar (R := R) src env m prior)
    (described : R.Described src env (m :: prior)) {s : StrandId} {g : Frame SourcePt} (ready : Ready m s g)
    (fit : ∀ f, (R.source src).fn? g.point.fn = some f → Fit f.body (g.point.pos, g.point.phase)) :
    Leads (R.code src) (R.source src) g ∧ ∃ fn, (R.source src).fn? g.point.fn = some fn ∧ g.point.caller = none ∧
      ∀ ctl, Ends (R.code src) g ctl → Follows (R.source src) fn g.point ctl := by
  obtain ⟨strand, fn, s0, st0, inputs, H⟩ := FormsProof.here_of h covered free so described ready
  have follows : ∀ ctl, Ends (R.code src) g ctl → Follows (R.source src) fn g.point ctl := by
    rintro ctl ⟨reach, before, after, evs, ran⟩
    rcases H.row with row | row
    · rw [row] at ran
      exact own_execRow_finishes reach (sourceRow_follows h.rows.texts H.fn_ H.caller (fit fn H.fn_)) ran
    · rw [row] at ran
      cases ran
  refine ⟨fun ctl ends => ⟨fun n mem f found => ?_, (follows ctl ends).2⟩, fn, H.fn_, H.caller, follows⟩
  obtain ⟨same, _, goes⟩ := (follows ctl ends).1 n mem
  rw [same, H.fn_] at found
  cases found
  exact goes.fit

/-- Each point a strand's activations go on at fits its statement, and is inside no
atomic statement unless the activation executed a row before. -/
theorem came {w : Witness R} {permits : HostPermits} (h : DescribePremises w permits src env)
    (covered : StepStaysCovered) (free : RaceFreeRuns (R.code src) env) : ∀ (prior : List (Machine SourcePt))
    (m : Machine SourcePt), DescribedSoFar (R := R) src env m prior → m.ended = none → ∀ y ∈ m.strands,
      ∀ x ∈ targets y.mode y.frames, Came (R.source src) prior x := by
  intro prior
  induction prior with
  | nil =>
    intro m so _ y mem x there
    have start : m = Machine.start (R.code src) := so.execution
    rw [start] at mem
    obtain rfl := List.mem_singleton.1 mem
    obtain ⟨k, there, rfl⟩ := run_targets there
    obtain rfl := List.mem_singleton.1 there
    exact aside_came first_aside
  | cons m0 before ih =>
    intro m so live y mem x there
    have so0 := soFar_before so (List.suffix_refl _)
    have described0 : R.Described src env (m0 :: before) := so.before _ (List.suffix_refl _)
    obtain ⟨⟨from_, step⟩, earlier⟩ := execution_tail so.execution
    have live0 := running_of_stepAt step
    have old := ih m0 so0 live0
    have reach0 := (owned_reached h free (newest_reached earlier)).1
    have reach := (owned_reached h free (newest_reached so.execution)).1
    cases from_ with
    | terminate =>
      rw [HeldLive.terminateStrands step] at mem
      exact came_later (old y mem x there)
    | host t =>
      obtain ⟨z, k, dest, writes, next, _, _, mem0, _, _, mode, strands⟩ := HostCalls.produced_strands step
      rw [strands] at mem
      rcases HostCalls.mem_setL mem with rfl | ⟨mem, _⟩
      · refine came_later (old z mem0 x ?_)
        rw [mode, ← targets_same (md := .host k dest writes next none)
          (md' := .host k dest writes next (some (env.inputs.hostOutcome z.origin k))) rfl z.frames]
        exact there
      · exact came_later (old y mem x there)
    | strand t =>
      obtain ⟨u, es, raw⟩ := stepBy_next step
      have eq : m = commit u es := ReplaySteps.commitOf step raw
      obtain ⟨_, ⟨z, hz, going⟩, _⟩ := stepStrand_next_shape raw
      have zmem := List.mem_of_find?_eq_some hz
      have zid : z.id = t := ExitOthers.strand_id hz
      have hy : y ∈ u.strands := by
        rw [eq] at mem
        exact mem
      rcases strand_moves (c := R.code src) (new := fun _ => m0.ended = none ∧ z.pending = [] ∧ z.mode = .run) hz
          (fun _ _ l p r => ⟨l, p, r⟩) raw y hy with same | moved
      · exact came_later (old y same x there)
      by_cases hr : ∃ g rest, z.frames = g :: rest ∧ Ready m0 t g
      · obtain ⟨g, rest, frames, ready⟩ := hr
        have mode : z.mode = .run := by
          obtain ⟨_, z', hz', _, _, run, _⟩ := id ready
          obtain rfl := Option.some.inj (hz.symm.trans hz')
          exact run
        have old0 : ∀ x ∈ targets .run (g :: rest), Came (R.source src) (m0 :: before) x := by
          intro x mem
          rw [← frames, ← mode] at mem
          exact came_later (old z zmem x mem)
        have own : g ∈ z.frames := by
          rw [frames]
          exact List.mem_cons_self
        have leads := (ready_leads h covered free so0 described0 ready
          (old0 _ (mem_targets List.mem_cons_self)).1).1
        rcases moved with ⟨move, _⟩ | born
        · rw [frames, mode] at move
          refine move_came move leads ⟨m0, before, g, List.suffix_refl _, ?_, rfl⟩ old0 x there
          rw [ExitHistory.frame_ids reach0 live0 zmem g own, zid]
          exact ready
        · rw [frames] at born
          exact born_came born leads x there
      · have none_ : ∀ {g rest}, z.frames = g :: rest → ¬ (m0.ended = none ∧ z.pending = [] ∧ z.mode = .run) :=
          fun frames ⟨l, p, r⟩ => hr ⟨_, _, frames, l, z, hz, going, p, r, _, frames⟩
        rcases moved with ⟨move, _⟩ | ⟨_, _, _, _, frames, _, _, fresh, _⟩
        rotate_left
        · exact (none_ frames fresh).elim
        by_cases run : z.mode = .run
        rotate_left
        · exact came_later (old z zmem x (wait_targets move run x there))
        cases frames : z.frames with
        | nil =>
          rw [frames, run] at move
          have empty : y.frames = [] := by
            generalize y.frames = gs at move
            generalize y.mode = md at move
            cases move <;> rfl
          rw [empty] at there
          cases there
        | cons g rest =>
          obtain ⟨X, here, mode', frames', _⟩ :=
            own_step (R := w.realized src env) reach0 hz run frames (fun r => hr ⟨g, rest, frames, r⟩) step
          obtain ⟨k, kmem, kact⟩ := targets_frame there
          have yid : y.id = t := by
            rw [← ExitHistory.frame_ids reach live mem k kmem]
            rcases move_acts move k kmem with ⟨f, fmem, same⟩ | fresh
            · rw [← same, ExitHistory.frame_ids reach0 live0 zmem f fmem, zid]
            · exact (none_ frames fresh).elim
          obtain rfl := Option.some.inj ((strand_listed (R := w.realized src env) reach.2.2.1 mem yid).symm.trans here)
          refine came_later (old z zmem x ?_)
          rw [run, frames]
          rw [mode', frames'] at there
          exact there

end Execution

end DescribeProof.Began

end Kernel
