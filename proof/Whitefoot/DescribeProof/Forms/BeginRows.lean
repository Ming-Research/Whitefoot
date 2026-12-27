import Whitefoot.CallProof.FrameMoves
import Whitefoot.DescribeProof.Forms.Began
import Whitefoot.DescribeProof.Formed.Edges
import Whitefoot.OwnProofs.AtomicBegins
import Whitefoot.OwnProofs.AtomicEnds

/-!
# The row a strand waits at an atomic statement after (#2011)

A strand that waits at the guard of an atomic statement executed the statement's
row before, in the frame it waits in (`waited_from`): no step but that row's
makes a strand wait there, and the steps of the wait keep the frame and the
object. Such a row stands at the first row of an atomic statement
(`begun_first`), and its one write is of the reference to the object's state
(`begins_writes`) [SHARE-2, SHARE-3].

Nothing here formalizes a sentence of the specification: it is proof machinery
over the machine's steps.
-/

namespace Kernel

open ReadyArrivalsProof

namespace DescribeProof.BeginRows

open CallProof Began AtomicBegins

/-! ## Which rows begin a statement -/

section Rows

variable {P : Type}

/-- The control begins no atomic statement. -/
def Quiet : Control P → Prop
  | .atomicBegin .. => False
  | _ => True

set_option maxHeartbeats 4000000 in
/-- The row of a statement that is no atomic one begins none. -/
theorem stmtRow_quiet (mk : SourcePt → List Passed → P) (prm : RowParams) (src : Source) (info : PosLookup)
    (pt : SourcePt) (act : ActId) (f : SourceFn) (pi : PosInfo) (other : pi.stmt.prod ≠ "atomic_stmt") :
    RowFinishes Quiet (stmtRow mk prm src info pt act f pi) := by
  simp only [stmtRow, callRow, updateRow, takeUpdated, ObjectOp.apply]
  refine RowFinishes.of_ite (fun _ => ?_) (fun _ => ?_)
  all_goals repeat' first
    | exact .outside _
    | exact .finish _ True.intro
    | exact absurd (by assumption) other
    | exact RowFinishes.of_tailRow fun _ _ => True.intro
    | exact RowFinishes.of_edge (fun _ => True.intro) fun _ _ _ _ => True.intro
    | exact RowFinishes.of_targetRow (fun _ _ _ _ => True.intro) (fun _ _ _ _ _ _ => True.intro)
        (fun _ _ _ _ => True.intro)
    | exact RowFinishes.of_targetUpdateRow (fun _ _ _ _ => True.intro) (fun _ _ _ _ _ _ => True.intro)
        (fun _ _ _ _ => True.intro)
    | exact RowFinishes.of_startTargetRow fun _ _ _ _ _ => True.intro
    | (apply RowFinishes.of_propagateCont <;> intro)
    | (apply RowFinishes.of_takeHeld; intro)
    | (apply RowFinishes.of_takeOne; intro)
    | apply RowFinishes.of_writeAll
    | apply RowFinishes.write
    | (apply RowFinishes.consume; intro)
    | (apply RowFinishes.read; intro)
    | (apply RowFinishes.of_withArgs; intro)
    | (apply RowFinishes.of_withPlace; intro)
    | (apply RowFinishes.of_withAtom; intro)
    | (apply RowFinishes.of_withExpr; intro)
    | (apply RowFinishes.of_withExprs; intro)
    | dsimp only
    | split

/-- At the end of an atomic statement's block, and after it, no row begins one. -/
theorem stmtRow_past (mk : SourcePt → List Passed → P) (prm : RowParams) (src : Source) (info : PosLookup)
    (pt : SourcePt) (act : ActId) (f : SourceFn) (pi : PosInfo) (past : pt.phase = 7 ∨ pt.phase = 8) :
    RowFinishes Quiet (stmtRow mk prm src info pt act f pi) := by
  rcases past with at_ | at_
  · obtain ⟨n, row⟩ := AtomicEnds.stmtRow_ends mk prm src info pt act f pi (.inl at_)
    rw [row]
    exact .finish _ True.intro
  · have early : (leavePhase 0 ≤ 8) = False := eq_false (by decide)
    simp only [stmtRow, at_, early, ↓reduceIte]
    exact RowFinishes.of_edge (fun _ => True.intro) fun _ _ _ _ => True.intro

theorem holdRow_quiet (mk : SourcePt → List Passed → P) (prm : RowParams) (src : Source) (pt : SourcePt)
    (act : ActId) (pi : PosInfo) (m : PartMove) (second : Nat) :
    RowFinishes Quiet (holdRow mk prm src pt act pi m second) := by
  unfold holdRow
  split
  · exact .outside _
  · generalize m.held = held
    induction held with
    | nil =>
      simp only [holdAll]
      exact .finish _ True.intro
    | cons entry _ ih =>
      obtain ⟨x, a⟩ := entry
      simp only [holdAll]
      exact RowFinishes.of_withAtom fun v => .write _ v _ ih

theorem listRow_quiet (mk : SourcePt → List Passed → P) (prm : RowParams) (src : Source) (pt : SourcePt)
    (act : ActId) (pi : PosInfo) (es : List Tree) (i : Nat) (second : Bool) :
    RowFinishes Quiet (listRow mk prm src pt act pi es i second) := by
  unfold listRow
  simp only [callRow, ObjectOp.apply]
  repeat' first
    | exact .outside _
    | exact .finish _ True.intro
    | exact holdRow_quiet mk prm src pt act pi _ _
    | exact RowFinishes.of_targetRow (fun _ _ _ _ => True.intro) (fun _ _ _ _ _ _ => True.intro)
        (fun _ _ _ _ => True.intro)
    | apply RowFinishes.write
    | (apply RowFinishes.read; intro)
    | (apply RowFinishes.of_withArgs; intro)
    | (apply RowFinishes.of_withAtom; intro)
    | (apply RowFinishes.of_withExpr; intro)
    | dsimp only
    | split

/-- A source's row begins an atomic statement only at the first row of one, where
such a statement's other rows are those of its completion. -/
theorem sourceRow_quiet (mk : SourcePt → List Passed → P) (prm : RowParams) (src : Source) (info : PosLookup)
    (pt : SourcePt) (act : ActId)
    (away : ∀ f pi, src.fn? pt.fn = some f → info f pt.pos = some pi → pi.stmt.prod = "atomic_stmt" →
      pt.phase = 7 ∨ pt.phase = 8) : RowFinishes Quiet (sourceRowWith mk prm src info pt act) := by
  cases ordinary : pt.caller with
  | some =>
    simp only [sourceRowWith, ordinary]
    exact .outside _
  | none =>
  cases hf : src.fn? pt.fn with
  | none =>
    simp only [sourceRowWith, ordinary, hf]
    exact .outside _
  | some f =>
  cases hi : info f pt.pos with
  | none =>
    simp only [sourceRowWith, ordinary, hf, hi]
    exact .outside _
  | some pi =>
  cases stage : listStage? prm src pt.fn pi.stmt pt.phase with
  | some found =>
    obtain ⟨es, i, second⟩ := found
    simp only [sourceRowWith, ordinary, hf, hi, stage]
    exact listRow_quiet mk prm src pt act pi es i second
  | none =>
  by_cases kind : pi.stmt.prod = "atomic_stmt"
  · simp only [sourceRowWith, ordinary, hf, hi, stage, Opening.whole_atomic kind]
    exact stmtRow_past mk prm src info pt act f pi (away f pi hf hi kind)
  cases moves : partMove? pi.scope pi.stmt with
  | none =>
    simp only [sourceRowWith, ordinary, hf, hi, stage, moves]
    exact stmtRow_quiet mk prm src info pt act f pi kind
  | some m =>
    by_cases start : pt.phase = 0
    · simp only [sourceRowWith, ordinary, hf, hi, stage, moves, ite_eq_left start]
      exact holdRow_quiet mk prm src pt act pi m _
    · simp only [sourceRowWith, ordinary, hf, hi, stage, moves, ite_eq_right start]
      refine stmtRow_quiet mk prm src info _ act f _ ?_
      dsimp only
      rw [Formed.partMove_prod moves]
      exact kind

variable {prm : RowParams} {src : Source} {act : ActId} {p : SourcePt} {f : SourceFn} {t : Tree}

/-- A row that began an atomic statement stood at the first row of one, where a
strand comes to such a statement's rows at those phases only. -/
theorem begun_first {reach : StrandReach} {store store' : Store} {evs : List RowEvent} {o : ObjId} {hd : Atomic}
    {n : SourcePt} (fn : src.fn? p.fn = some f) (at' : stmtAt f.body p.pos = some t)
    (phases : t.stmt.prod = "atomic_stmt" → p.phase = 0 ∨ p.phase = 7 ∨ p.phase = 8)
    (ran : execRow reach (sourceRowOf prm src posInfo p act) store [] = .ok store' evs (.atomicBegin o hd n)) :
    t.stmt.prod = "atomic_stmt" ∧ p.phase = 0 := by
  by_cases first : t.stmt.prod = "atomic_stmt" ∧ p.phase = 0
  · exact first
  have quiet : RowFinishes Quiet (sourceRowOf prm src posInfo p act) := by
    refine sourceRow_quiet _ prm src posInfo p act fun g pi found hi kind => ?_
    obtain rfl := Option.some.inj (fn.symm.trans found)
    simp only [posInfo, at', Option.map_some, Option.some.injEq] at hi
    have same : t.stmt.prod = "atomic_stmt" := by
      rw [← hi] at kind
      exact kind
    exact (phases same).resolve_left fun zero => first ⟨same, zero⟩
  exact (own_execRow_finishes reach quiet ran : Quiet (.atomicBegin o hd n)).elim

/-- A row that ends by a write makes that write last. -/
theorem binds_writes {Q : Place → Held → Control P → Prop} {r : StrandReach} (plain : r.redirect = [])
    {start row : Row P} {initial : Store} (h : Binds Q row) :
    ∀ {s : Store} {acc : List RowEvent} {s' : Store} {evs : List RowEvent} {ctl : Control P},
      RowPrefix r start initial row s acc → execRow r row s acc = .ok s' evs ctl →
      ∃ p v, Q p v ctl ∧ WritesTo r start initial s' evs ctl p := by
  induction h with
  | read p k _ ih =>
    intro s acc s' evs ctl pre ran
    simp only [execRow] at ran
    split at ran
    · rename_i hd hg
      exact ih _ (pre.step (.read rfl hd hg)) ran
    · cases ran
  | consume p k _ ih =>
    intro s acc s' evs ctl pre ran
    simp only [execRow] at ran
    split at ran
    · rename_i hd hg hp
      exact ih _ (pre.step (.consume rfl hd hg hp)) ran
    · cases ran
  | write p v c q =>
    intro s acc s' evs ctl pre ran
    simp only [execRow] at ran
    split at ran
    · rename_i hd put
      cases ran
      have same : p.redirectBy r.redirect = p := by
        rw [plain]
        rfl
      exact ⟨p, v, q, _, _, _, _, _, _, _, pre, .write rfl hd put, rfl, by simp, same⟩
    · cases ran
  | outside why =>
    intro s acc s' evs ctl pre ran
    cases ran

/-- The row of an atomic statement writes the reference to the state of the object it
begins on into the statement's binding. -/
theorem begins_writes {reach : StrandReach} {store store' : Store} {evs : List RowEvent} {o : ObjId} {hd : Atomic}
    {n : SourcePt} (redirect : reach.redirect = []) (fn : src.fn? p.fn = some f) (plain : p.caller = none)
    (at' : stmtAt f.body p.pos = some t) (kind : t.stmt.prod = "atomic_stmt") (phase : p.phase = 0)
    (ran : execRow reach (sourceRowOf prm src posInfo p act) store [] = .ok store' evs (.atomicBegin o hd n)) :
    ∃ x target, atomicTargets t.stmt = [(x, target)] ∧
      WritesTo reach (sourceRowOf prm src posInfo p act) store store' evs (.atomicBegin o hd n)
        (Place.binding act (binderName x (p.pos ++ [0]))) := by
  obtain ⟨q, v, ⟨x, target, targets, rfl, _⟩, writes⟩ :=
    binds_writes redirect (atomicRow_binds (prm := prm) (act := act) fn plain at' kind phase) .entry ran
  exact ⟨x, target, targets, writes⟩

end Rows

/-! ## The wait -/

section Waits

variable {C P : Type} [Code C P] {c : C} {env : Env} {m u : Machine P} {ms : List (Machine P)} {s : StrandId}

/-- Where the strand waits at an atomic statement on an object, it executed the
statement's row in one of the machines, in the frame it waits in. -/
def Waited (c : C) (ms : List (Machine P)) (y : Strand P) : Prop :=
  ∀ o hd seen next, y.mode = .atomic o hd seen next →
    ∃ n later z f callers store evs, (n :: later) <:+ ms ∧ y.frames = f :: callers ∧ Ready n y.id f ∧
      n.strand? y.id = some z ∧
      execRow z.reach (Code.rowAt c f.point f.act) n.store [] = .ok store evs (.atomicBegin o hd next)

theorem Waited.running {y : Strand P} (mode : y.mode = .run) : Waited c ms y := fun o hd seen next eq => by
  rw [mode] at eq
  cases eq

theorem Waited.later {y : Strand P} (h : Waited c ms y) : Waited c (m :: ms) y := fun o hd seen next eq => by
  obtain ⟨n, later, z, f, callers, store, evs, sub, rest⟩ := h o hd seen next eq
  exact ⟨n, later, z, f, callers, store, evs, sub.trans (List.suffix_cons _ _), rest⟩

theorem Waited.same {x y : Strand P} (h : Waited c ms x) (id : y.id = x.id) (frames : y.frames = x.frames)
    (mode : ∀ o hd seen next, y.mode = .atomic o hd seen next → ∃ seen', x.mode = .atomic o hd seen' next) :
    Waited c ms y := fun o hd seen next eq => by
  obtain ⟨seen', eq⟩ := mode o hd seen next eq
  rw [id, frames]
  exact h o hd seen' next eq

theorem goto_mode (st : Strand P) (p : P) : (st.goto p).mode = st.mode := by
  unfold Strand.goto
  split <;> rfl

/-- A step of a strand. -/
theorem waited_step {x : Strand P} {es : List Effect} (here : m.strand? s = some x) (old : Waited c ms x)
    (raw : stepStrand c env m s = .next u es) : ∀ t ∈ u.strands, t ∈ m.strands ∨ Waited c (m :: ms) t := by
  obtain ⟨live, ⟨x', here', going⟩, room⟩ := stepStrand_next_shape raw
  obtain rfl := Option.some.inj (here.symm.trans here')
  have one : ∀ {X : Strand P}, u.strands = Strands.setL m.strands X → Waited c (m :: ms) X →
      ∀ t ∈ u.strands, t ∈ m.strands ∨ Waited c (m :: ms) t := by
    intro X e h t ht
    rw [e] at ht
    rcases out_set ht with rfl | old
    · exact .inr h
    · exact .inl old
  cases owes : x.pending with
  | cons job rest =>
    rw [stepStrand_pending live here going room owes] at raw
    rcases ReplaySteps.pending_strands raw with ⟨_, _, _, e⟩ | ⟨_, _, e⟩
    · exact one e (old.later.same rfl rfl fun _ _ seen _ eq => ⟨seen, eq⟩)
    · exact one e (old.later.same rfl rfl fun _ _ seen _ eq => ⟨seen, eq⟩)
  | nil =>
    cases mode : x.mode with
    | joining ids cells next =>
      exact one (ReplaySteps.joining_strands live here going room owes mode raw) (.running (goto_mode _ _))
    | host k dest writes next produced =>
      exact one (ReplaySteps.resume_strands live here going room owes mode raw) (.running (goto_mode _ _))
    | atomic o hd seen next =>
      obtain ⟨_, _, _, g, callers, _, _, _, frames, _⟩ := old o hd seen next mode
      obtain ⟨X, strands, id, _, _, _, _, _, which⟩ :=
        Strands.atomic_strands live here going room owes mode frames raw
      refine one strands ?_
      rcases which with ⟨_, frames', seen', mode'⟩ | ⟨_, mode', _⟩
      · refine old.later.same id frames' fun o' hd' seen'' next' eq => ?_
        rw [mode'] at eq
        cases eq
        exact ⟨seen, mode⟩
      · exact .running mode'
    | run =>
      cases frames : x.frames with
      | nil =>
        unfold stepStrand at raw
        simp only [live, here, room, going, owes, mode, Bool.false_eq_true, ↓reduceIte] at raw
        unfold rowStep at raw
        simp only [frames] at raw
        cases raw
      | cons f fs =>
        obtain ⟨store, evs, ctl, row, control⟩ := ReplaySteps.rowRaw raw here owes mode frames
        have back : ∀ t ∈ u.strands, t ∈ (ReplaySteps.rowMachine m x.id store evs).strands ∨ Waited c (m :: ms) t := by
          by_cases begins : ∃ o hd n, ctl = .atomicBegin o hd n
          · obtain ⟨o, hd, n, rfl⟩ := begins
            obtain ⟨_, strands⟩ := Strands.ctlAtomicBegin_strands control
            intro t ht
            rw [strands] at ht
            rcases out_set ht with rfl | old
            · refine .inr fun o' hd' seen next eq => ?_
              cases eq
              have sid : x.id = s := ExitOthers.strand_id here
              refine ⟨m, ms, x, f, fs, store, evs, List.suffix_refl _, frames, ?_, ?_, row⟩
              · show Ready m x.id f
                rw [sid]
                exact ⟨live, x, here, going, owes, mode, fs, frames⟩
              · show m.strand? x.id = some x
                rw [sid]
                exact here
            · exact .inl old
          · intro t ht
            rcases control_ran (new := fun _ => True) (st := { x with steps := x.steps + 1 }) frames mode
              (c := c) ⟨_, _, _, _, row⟩ (fun _ _ => trivial) control t ht with old | ⟨moved, _⟩ | born
            · exact .inl old
            · refine .inr fun o hd seen next eq => ?_
              rw [eq] at moved
              cases moved with
              | enter _ _ _ judged _ =>
                obtain ⟨o', next', eq⟩ := judged hd rfl
                exact absurd ⟨o', hd, next', eq⟩ begins
            · exact .inr (.running born.1)
        intro t ht
        rcases back t ht with same | waited
        · rw [ReplaySteps.rowMachine_strands] at same
          exact .inl same
        · exact .inr waited

variable [BEq P] [PointReading P]

/-- A strand that waits at an atomic statement executed its row before. -/
theorem waited_from : ∀ (prior : List (Machine P)) (m : Machine P), Execution c env (m :: prior) →
    ∀ y ∈ m.strands, Waited c prior y := by
  intro prior
  induction prior with
  | nil =>
    intro m ex y mem
    have start : m = Machine.start c := ex
    rw [start] at mem
    obtain rfl := List.mem_singleton.1 mem
    exact .running rfl
  | cons m0 before ih =>
    intro m ex y mem
    obtain ⟨⟨from_, step⟩, earlier⟩ := execution_tail ex
    have old := ih m0 earlier
    cases from_ with
    | terminate =>
      rw [HeldLive.terminateStrands step] at mem
      exact (old y mem).later
    | host t =>
      obtain ⟨z, k, dest, writes, next, _, _, mem0, _, _, mode, strands⟩ := HostCalls.produced_strands step
      rw [strands] at mem
      rcases HostCalls.mem_setL mem with rfl | ⟨mem, _⟩
      · exact fun o hd seen next' eq => by cases eq
      · exact (old y mem).later
    | strand t =>
      obtain ⟨u, es, raw⟩ := stepBy_next step
      have eq : m = commit u es := ReplaySteps.commitOf step raw
      obtain ⟨_, ⟨z, hz, _⟩, _⟩ := stepStrand_next_shape raw
      have hy : y ∈ u.strands := by
        rw [eq] at mem
        exact mem
      rcases waited_step hz (old z (List.mem_of_find?_eq_some hz)) raw y hy with same | waited
      · exact (old y same).later
      · exact waited

end Waits

end DescribeProof.BeginRows

end Kernel
