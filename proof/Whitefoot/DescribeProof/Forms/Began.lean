module

public import Whitefoot.DescribeProof.Continued
public import Whitefoot.DescribeProof.Entries
public import Whitefoot.DescribeProof.Forms.AtomicPhases
public import Whitefoot.DescribeProof.Forms.Start
public import Whitefoot.OwnProofs.ExitHoldWait

/-!
# How an activation comes into the block of an atomic statement (part L8, #2123)

The row of an atomic statement binds each name to the state of its
object (`atomicRow_binds`,
`binds_ran`), and the strand then waits (`begins_after`). Until it
comes to the block, what it can read stays the same (`begin_since`): a step of the
wait writes nothing, and the other sources write elsewhere.

Nothing here formalizes a sentence of the specification: it is proof machinery
over the machine's steps.
-/

@[expose] public section


namespace Kernel

open ReadyArrivalsProof

namespace DescribeProof.Began

open CallProof Others StrandLocal

/-! ## The row of the statement -/

section Rows

/-- Handle evaluation followed by a batch of whole-root writes. -/
inductive Binds {P : Type} (Q : List (Place × Held) → Control P → Prop) : Row P → Prop
  | read (p : Place) (k : Held → Row P) : (∀ h, Binds Q (k h)) → Binds Q (.read p k)
  | consume (p : Place) {mark : Bool} (k : Held → Row P) : (∀ h, Binds Q (k h)) → Binds Q (.consume p k mark)
  | batch (ws : List (Place × Held)) (c : Control P) : Q ws c → (∀ w ∈ ws, w.1.path = []) →
      Binds Q (writeAll ws (.finish c))
  | outside (why : String) : Binds Q (.outside why)

private theorem batch_ran {P : Type} {r : StrandReach} (plain : r.redirect = []) {c : Control P}
    (ws : List (Place × Held)) (whole : ∀ w ∈ ws, w.1.path = []) {s t : Store} {acc es : List RowEvent}
    {ctl : Control P} (ran : execRow r (writeAll ws (.finish c)) s acc = .ok t es ctl) :
    ctl = c ∧ (∀ w ∈ ws, ∃ a ∈ RowEvent.accesses es, a.kind = .write ∧ a.place = w.1) ∧
    (∀ a ∈ RowEvent.accesses es, a.kind = .write → a ∈ RowEvent.accesses acc ∨ ∃ v, (a.place, v) ∈ ws) ∧
    ∀ p : Place, p.path = [] → (t.get? p = s.get? p ∧ ∀ v, (p, v) ∉ ws) ∨ ∃ v, (p, v) ∈ ws ∧ t.get? p = some v := by
  induction ws generalizing s acc with
  | nil =>
    simp only [writeAll, execRow] at ran
    cases ran
    exact ⟨rfl, by simp, fun _ ha _ => .inl ha, fun _ _ => .inl ⟨rfl, fun _ => List.not_mem_nil⟩⟩
  | cons w ws ih =>
    obtain ⟨⟨root, path⟩, v⟩ := w
    obtain rfl : path = [] := whole _ List.mem_cons_self
    simp only [writeAll, execRow, plain] at ran
    split at ran
    · rename_i put
      obtain ⟨eq, written, accesses, values⟩ := ih (fun w mem => whole w (List.mem_cons_of_mem _ mem)) ran
      refine ⟨eq, fun u hu => ?_, fun a ha hw => ?_, fun p hp => ?_⟩
      · rcases List.mem_cons.mp hu with rfl | mem
        · obtain ⟨more, all⟩ := own_execRow_extends _ _ _ _ _ _ _ ran
          rw [all, RowEvent.accesses_append, RowEvent.accesses_append]
          refine ⟨{ kind := .write, place := ⟨root, []⟩ }, List.mem_append_left _ (List.mem_append_right _ ?_), rfl, rfl⟩
          unfold RowEvent.ofWrite
          split <;> exact List.mem_cons_self
        · exact written u mem
      · rcases accesses a ha hw with old | ⟨u, mem⟩
        · rw [RowEvent.accesses_append] at old
          rcases List.mem_append.mp old with old | new
          · exact .inl old
          · unfold RowEvent.ofWrite at new
            split at new <;> simp [RowEvent.accesses] at new <;> subst a <;>
              exact .inr ⟨v, List.mem_cons_self⟩
        · exact .inr ⟨u, List.mem_cons_of_mem _ mem⟩
      · rcases values p hp with ⟨same, absent⟩ | ⟨u, mem, get⟩
        · obtain ⟨q, path⟩ := p
          change path = [] at hp
          subst path
          by_cases eq : q = root
          · subst q
            exact .inr ⟨v, List.mem_cons_self, same.trans (StateProof.get?_put_self put)⟩
          · refine .inl ⟨same.trans ?_, fun u mem => ?_⟩
            · change _ = s.get? ⟨q, []⟩
              change s.put ⟨root, []⟩ (some v) = some _ at put
              rw [Store.put_root] at put
              cases put
              exact Store.root?_setRoot_other _ _ eq
            · rcases List.mem_cons.mp mem with e | e
              · cases e
                exact eq rfl
              · exact absent u e
        · exact .inr ⟨u, List.mem_cons_of_mem _ mem, get⟩
    · cases ran

theorem binds_written {P : Type} {Q : List (Place × Held) → Control P → Prop} {r : StrandReach} (plain : r.redirect = [])
    {row : Row P} (h : Binds Q row) : ∀ {s : Store} {acc : List RowEvent} {s' : Store} {evs : List RowEvent}
      {ctl : Control P}, execRow r row s acc = .ok s' evs ctl →
      ∃ ws, Q ws ctl ∧ (∀ w ∈ ws, ∃ a ∈ RowEvent.accesses evs, a.kind = .write ∧ a.place = w.1) ∧
       (∀ a ∈ RowEvent.accesses evs, a.kind = .write →
        a ∈ RowEvent.accesses acc ∨ ∃ v, (a.place, v) ∈ ws) ∧
        ∀ w ∈ ws, ∃ v, (w.1, v) ∈ ws ∧ s'.get? w.1 = some v := by
  induction h with
  | read p k _ ih | consume p k _ ih =>
    intro s acc s' evs ctl ran
    simp only [execRow] at ran
    split at ran
    · obtain ⟨ws, q, written, writes, values⟩ := ih _ ran
      refine ⟨ws, q, written, fun a ha hw => ?_, values⟩
      rcases writes a ha hw with mem | mem
      · rw [RowEvent.accesses_append] at mem
        rcases List.mem_append.mp mem with mem | mem
        · exact .inl mem
        · obtain rfl := List.mem_singleton.mp mem
          cases hw
      · exact .inr mem
    · cases ran
  | batch ws c q whole =>
    intro s acc s' evs ctl ran
    obtain ⟨rfl, written, writes, values⟩ := batch_ran plain ws whole ran
    refine ⟨ws, q, written, writes, fun w mem => ?_⟩
    exact (values w.1 (whole w mem)).resolve_left fun no => no.2 w.2 mem
  | outside why =>
    intro s acc s' evs ctl ran
    cases ran

theorem binds_ran {P : Type} {Q : List (Place × Held) → Control P → Prop} {r : StrandReach} (plain : r.redirect = [])
    {row : Row P} (h : Binds Q row) : ∀ {s : Store} {acc : List RowEvent} {s' : Store} {evs : List RowEvent}
      {ctl : Control P}, execRow r row s acc = .ok s' evs ctl →
      ∃ ws, Q ws ctl ∧ (∀ a ∈ RowEvent.accesses evs, a.kind = .write →
        a ∈ RowEvent.accesses acc ∨ ∃ v, (a.place, v) ∈ ws) ∧
        ∀ w ∈ ws, ∃ v, (w.1, v) ∈ ws ∧ s'.get? w.1 = some v := by
  intro s acc s' evs ctl ran
  obtain ⟨ws, q, _, rest⟩ := binds_written plain h ran
  exact ⟨ws, q, rest⟩

theorem bindsRow {P : Type} (Q : List (Place × Held) → Control P → Prop) :
    OperandRelation (fun r (_ : Row P) => Binds Q r) where
  outside := fun why => .outside why
  read := by
    intro p k l h
    exact .read p k h
  consume := by
    intro p k l mark h
    exact .consume p k h

variable {prm : RowParams} {src : Source} {act : ActId} {p : SourcePt} {f : SourceFn} {t : Tree}

/-- Each handle read contributes exactly one object, including another
handle for an object already named. -/
private theorem binds_handles {P : Type} {Q : List (Place × Held) → Control P → Prop}
    {scope : List (String × String)} {fuel : Nat} {ps : List Tree} {k : List ObjId → Row P}
    (hk : ∀ os : List ObjId, os.length = ps.length → Binds Q (k os)) :
    Binds Q (withHandles prm src act scope fuel ps k) := by
  induction ps generalizing k with
  | nil => exact hk [] rfl
  | cons p ps ih =>
    rw [withHandles]
    refine ((bindsRow _).operands prm src act scope fuel).2.1 _ _ (fun _ => .outside "") fun q =>
      .read _ _ fun h => ?_
    split
    · exact ih fun os len => hk (_ :: os) (congrArg Nat.succ len)
    · exact .outside _

private theorem selected_or_beside {os : List ObjId} {k : Nat} {o i : ObjId}
    (found : os[k]? = some o) (mem : i ∈ os) : i = o ∨ i ∈ os.eraseIdx k := by
  induction os generalizing k with
  | nil => cases mem
  | cons a os ih =>
    cases k with
    | zero =>
      obtain rfl : a = o := Option.some.inj found
      exact List.mem_cons.mp mem
    | succ k =>
      rcases List.mem_cons.mp mem with rfl | mem
      · exact .inr List.mem_cons_self
      exact (ih (k := k) found mem).imp_right (List.mem_cons_of_mem _)

/-- Each binding receives a reference to a held state, even if names share an object. -/
theorem atomicRow_binds (fn : src.fn? p.fn = some f) (plain : p.caller = none) (at' : stmtAt f.body p.pos = some t)
    (kind : t.stmt.prod = "atomic_stmt") (phase : p.phase = 0) :
    Binds (fun ws ctl => ∃ o hd n, ctl = .atomicBegin o hd n ∧
      (∀ z ∈ atomicTargets t.stmt, ∃ v, (Place.binding act (binderName z.1 (p.pos ++ [0])), v) ∈ ws) ∧
      ∀ w ∈ ws, (∃ z ∈ atomicTargets t.stmt, w.1 = Place.binding act (binderName z.1 (p.pos ++ [0]))) ∧
        ∃ i ∈ hd.held o, w.2 = .ref ⟨.state i, []⟩) (sourceRowOf prm src posInfo p act) := by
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
  · rename_i k ro entry _ _
    refine binds_handles fun os len => ?_
    rw [List.length_map] at len
    split
    · rename_i o found
      split
      all_goals
        refine .batch _ _ ⟨o, _, _, rfl, ?_, ?_⟩ ?_
        · rw [← stmt]
          intro z hz
          obtain ⟨i, _, pair⟩ := zip_of_left len.symm hz
          exact ⟨_, List.mem_map.mpr ⟨(z, i), pair, rfl⟩⟩
        · rw [← stmt]
          intro w hw
          obtain ⟨⟨z, i⟩, pair, rfl⟩ := List.mem_map.mp hw
          exact ⟨⟨z, (List.of_mem_zip pair).1, rfl⟩,
            i, Atomic.mem_held.mpr (selected_or_beside found (List.of_mem_zip pair).2), rfl⟩
        · intro w hw
          obtain ⟨_, _, rfl⟩ := List.mem_map.mp hw
          rfl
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

/-- From the machine `x`, at which a strand waits at an atomic statement, to a later
one before which its activation came to no row: it waits still, or runs in the
statement's block. What it can read is the same. -/
theorem begin_since {x : Machine P} {later : List (Machine P)} (found0 : x.strand? s = some st) (going0 : st.completed = false)
    (pend : st.pending = []) {o : ObjId} {hd : Atomic} {seen : List (Held × Nat)} {next : P}
    (mode : st.mode = .atomic o hd seen next) {g : Frame P} {callers : List (Frame P)}
    (frames : st.frames = g :: callers) :
    ∀ (before : List (Machine P)) (y : Machine P), Execution R.code R.env (y :: before) → R.Landed y →
      (x :: later) <:+ (y :: before) → y.ended = none →
      (∀ n rest, (n :: rest) <:+ before → later.length ≤ rest.length → ∀ k, k.act = g.act → ¬ Ready n s k) →
      (∃ st', y.strand? s = some st' ∧ st'.completed = false ∧ st'.pending = [] ∧
        ((st'.holding = st.holding ∧ st'.frames = g :: callers ∧ ∃ seen', st'.mode = .atomic o hd seen' next) ∨
          st'.mode = .run ∧ st'.frames = { g with point := next } :: callers)) ∧
        SameOn (Readable ActOrder.machine.home s st.holding) x.store y.store := by
  have here : (∃ st', x.strand? s = some st' ∧ st'.completed = false ∧ st'.pending = [] ∧
      ((st'.holding = st.holding ∧ st'.frames = g :: callers ∧ ∃ seen', st'.mode = .atomic o hd seen' next) ∨
        st'.mode = .run ∧ st'.frames = { g with point := next } :: callers)) ∧
      SameOn (Readable ActOrder.machine.home s st.holding) x.store x.store :=
    ⟨⟨st, found0, going0, pend, .inl ⟨rfl, frames, seen, mode⟩⟩, .refl _⟩
  intro before
  induction before with
  | nil =>
    intro y _ _ sub _ _
    rcases List.suffix_cons_iff.mp sub with eq | shorter
    · injection eq with same _
      rw [← same]
      exact here
    · exact absurd (List.suffix_nil.mp shorter) (List.cons_ne_nil _ _)
  | cons y0 before ih =>
    intro y ex lands sub live none_
    rcases List.suffix_cons_iff.mp sub with eq | shorter
    · injection eq with same _
      rw [← same]
      exact here
    obtain ⟨⟨from_, step⟩, earlier⟩ := execution_tail ex
    obtain ⟨lands0, owned, agreed, after⟩ := lands.back (newest_reached earlier) step
    have live0 := running_of_stepAt step
    obtain ⟨⟨st1, found, going, pend1, which⟩, same⟩ :=
      ih y0 earlier lands0 shorter live0 fun n rest sub' => none_ n rest (sub'.trans (List.suffix_cons _ _))
    have far : later.length ≤ before.length := by
      have := shorter.length_le
      simp only [List.length_cons] at this
      omega
    rcases which with ⟨holds, frames1, seen1, mode1⟩ | ⟨run, stack⟩
    rotate_left
    · exact absurd ⟨live0, st1, found, going, pend1, run, _, stack⟩
        (none_ y0 before (List.suffix_refl _) far { g with point := next } rfl)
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
      have supplied := not_supplied (R := R.run) found away step
      have kept := source_keeps owned agreed after step mine supplied found busy
      rw [holds] at kept
      exact ⟨⟨st1, (record_kept owned found mine supplied step live).trans found, going, pend1,
        .inl ⟨holds, frames1, seen1, mode1⟩⟩, same.trans kept⟩

end Waits

end DescribeProof.Began

end Kernel
