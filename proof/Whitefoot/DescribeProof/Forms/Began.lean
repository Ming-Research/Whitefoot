import Whitefoot.DescribeProof.Continued
import Whitefoot.DescribeProof.Entries
import Whitefoot.DescribeProof.Forms.AtomicPhases
import Whitefoot.DescribeProof.Forms.Start
import Whitefoot.OwnProofs.ExitHoldWait

/-!
# How an activation comes into the block of an atomic statement (part L8, #2123)

The row of an atomic statement binds the reference to the state of the object it
begins on (`atomicRow_binds`), and the strand then waits (`begins_after`). Until it
comes to the block, what it can read stays the same (`begin_since`): a step of the
wait writes nothing, and the other sources write elsewhere.

Nothing here formalizes a sentence of the specification: it is proof machinery
over the machine's steps.
-/

namespace Kernel

open ReadyArrivalsProof

namespace DescribeProof.Began

open CallProof Others StrandLocal

/-! ## The row of the statement -/

section Rows

/-- Chapter 7 still checks this restriction on a realized begin (#2125). -/
def Alone {P : Type} : Control P → Prop
  | .atomicBegin _ hd _ => hd.beside = []
  | _ => True

theorem writes_finish {P : Type} {r : StrandReach} {c ctl : Control P} {s' : Store} {evs : List RowEvent}
    (ws : List (Place × Held)) {s : Store} {acc : List RowEvent}
    (ran : execRow r (writeAll ws (.finish c)) s acc = .ok s' evs ctl) : ctl = c := by
  induction ws generalizing s acc with
  | nil =>
    rw [writeAll, execRow] at ran
    cases ran
    rfl
  | cons w ws ih =>
    obtain ⟨p, v⟩ := w
    rw [writeAll, execRow] at ran
    split at ran
    · exact ih ran
    · cases ran

/-- A row that ends by a write and a control `Q` relates whenever its begin is realized. -/
inductive Binds {P : Type} (Q : Place → Held → Control P → Prop) : Row P → Prop
  | read (p : Place) (k : Held → Row P) : (∀ h, Binds Q (k h)) → Binds Q (.read p k)
  | consume (p : Place) {mark : Bool} (k : Held → Row P) : (∀ h, Binds Q (k h)) → Binds Q (.consume p k mark)
  | write (p : Place) (v : Held) (c : Control P) : Q p v c → Binds Q (.write p v (.finish c))
  | beside (ws : List (Place × Held)) (o : ObjId) (hd : Atomic) (next : P) :
      hd.beside ≠ [] → Binds Q (writeAll ws (.finish (.atomicBegin o hd next)))
  | outside (why : String) : Binds Q (.outside why)

theorem binds_ran {P : Type} {Q : Place → Held → Control P → Prop} {r : StrandReach} (plain : r.redirect = [])
    {row : Row P} (h : Binds Q row) : ∀ {s : Store} {acc : List RowEvent} {s' : Store} {evs : List RowEvent}
      {ctl : Control P}, execRow r row s acc = .ok s' evs ctl → Alone ctl →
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
  | beside ws o hd next many =>
    intro s acc s' evs ctl ran alone
    obtain rfl := writes_finish ws ran
    exact absurd alone many
  | write p v c q =>
    intro s acc s' evs ctl ran _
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

theorem binds_handles {P : Type} {Q : Place → Held → Control P → Prop} {scope : List (String × String)}
    {fuel : Nat} {ps : List Tree} {k : List ObjId → Row P}
    (hk : ∀ os, os.length = ps.length → Binds Q (k os)) :
    Binds Q (withHandles prm src act scope fuel ps k) := by
  induction ps generalizing k with
  | nil =>
    rw [withHandles]
    exact hk [] rfl
  | cons e ps ih =>
    rw [withHandles]
    refine ((bindsRow _).operands prm src act scope fuel).2.1 _ _ (fun _ => .outside "") fun q =>
      .read _ _ fun h => ?_
    split
    · exact ih fun os len => hk (_ :: os) (by simp [len])
    · exact .outside _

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
  · exact .outside _
  · exact .outside _
  · rename_i k readOnly entry _ _
    refine binds_handles fun os len => ?_
    split
    · rename_i o atK
      by_cases empty : os.eraseIdx k = []
      · cases os with
        | nil => simp at atK
        | cons a rest =>
          cases k with
          | succ k => simp at empty
          | zero =>
            have nil : rest = [] := empty
            subst rest
            cases targets : atomicTargets pi.stmt with
            | nil => simp [targets] at len
            | cons y ys =>
              obtain ⟨x, target⟩ := y
              have nil : ys = [] := by simpa [targets] using len.symm
              subst ys
              obtain rfl : a = o := Option.some.inj atK
              refine .write _ _ _ ⟨x, target, ?_, rfl, _, _, _, rfl, rfl⟩
              rw [← stmt]
              exact targets
      · exact .beside _ _ _ _ empty
    · exact .outside _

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

/-- A realized step that begins an atomic statement waits with just its target. -/
theorem ran_alone {n n1 : Machine P} {g : Frame P} {store : Store} {events : List RowEvent}
    {ctl : Control P} (ready : Ready n s g) (running : n.strand? s = some st)
    (row : execRow st.reach (Code.rowAt R.code g.point g.act) n.store [] = .ok store events ctl)
    (step : stepBy R.code R.env n s = some n1) (after : R.Reached n1) : Alone ctl := by
  cases ctl <;> try exact True.intro
  case atomicBegin o hd next =>
    obtain ⟨_, z, _, found, _, _, mode, _⟩ := begins_after ready running row step
    exact ((reached_strands after.1 after.2.2.1).2.2 z (List.mem_of_find?_eq_some found)).alone _ _ _ _ mode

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
    · exact absurd ⟨live0, st1, found, going, pend1, run, _, stack⟩
        (none_ y0 before (List.suffix_refl _) far { g with point := next } rfl)
    obtain ⟨owned, run⟩ := good y0 (newest_reached earlier)
    have after := (good y (newest_reached ex)).1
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

end DescribeProof.Began

end Kernel
