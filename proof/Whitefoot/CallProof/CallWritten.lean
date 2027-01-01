module

public import Whitefoot.CallProof.OutsideKept
public import Whitefoot.CallProof.RowOutside
public import Whitefoot.CallProof.Unopened
public import Whitefoot.ConcurrencyProof.CopiesUnnamed
public import Whitefoot.ConcurrencyProof.HandleMoves
public import Whitefoot.ConcurrencyProof.LateSteps
public import Whitefoot.OwnProofs.CallHistory
public import Whitefoot.OwnProofs.CallWaits
public import Whitefoot.OwnProofs.PassedValid
public import Whitefoot.OwnProofs.ReturnStep
public import Whitefoot.Unlaunched

/-!
# Each write of a call lies under its callee's row [EFF-2, EFF-5]

While a call runs, `Spares` says of each write at a root that was there before
the call that it lies under a place the call's written paths select, so the root
is one a parameter of the callee refers to. `RowPremises.done`, the induction
of `coveredUntilLeft`, then puts it under
an entry of the callee's row, read in the store the callee first runs in, and
`WritesStandAtEntry` under one that stands there (`write_covered`): until the
callee ends it writes no destination of its results (`left_gone`). At every
earlier turn and after the callee's last row, each place apart from the row
keeps its content and each place under no entry keeps its head
(`CallTurns.beforeRow`, `CallTurns.keeps_outside`).

Nothing here formalizes a sentence of the specification: it is proof machinery
over part L1's machine.
-/

@[expose] public section


namespace Kernel
namespace CallProof

open CallWrites

/-! ## The step that ends an activation -/

section
variable {P : Type} {env : Env} {m n : Machine P} {st : Strand P} {f : Frame P} {fs : List (Frame P)}
  {accs : List Access} {eff e : List Effect}

/-- A return that does not end the execution leaves the strand the frames below. -/
theorem return_frames {rs : List Owned} (h : applyControl env m st f fs (.ret rs) accs eff = .next n e)
    (going : n.ended = none) :
    ∃ X : Strand P, X.id = st.id ∧ X.frames = fs ∧ n.strands = Strands.setL m.strands X := by
  cases fs with
  | nil =>
    simp only [applyControl] at h
    repeat' split at h
    all_goals first
      | (cases h; done)
      | (cases h; rw [emit_ended] at going; cases going; done)
      | (rename_i written; have same := lifecycleWrite_strands written; cases h
         rw [Strands.setStrand_strands, same]
         refine ⟨_, ?_, ?_, rfl⟩ <;> rfl)
      | (cases h
         rw [Strands.setStrand_strands, Machine.lastReturn_strands]
         refine ⟨_, ?_, ?_, rfl⟩ <;> rfl)
  | cons g rest =>
    simp only [applyControl] at h
    repeat' split at h
    all_goals first
      | (cases h; done)
      | (cases h; rw [emit_ended] at going; cases going; done)
      | (rename_i written; have same := writePairs_strands written; cases h
         rw [Strands.setStrand_strands, same]
         simp only [Machine.dropActivation, Machine.dropActivations, Machine.emit_strands]
         refine ⟨_, ?_, ?_, rfl⟩ <;> rfl)

end

section
variable {C P : Type} [Code C P] {c : C} {env : Env} {m n : Machine P}

/-- After the step that runs the row that ends an activation, no frame is of it. -/
theorem left_gone {s : StrandId} {st : Strand P} {f : Frame P} {store : Store} {evs : List RowEvent} {ctl : Control P}
    (run : RunningFrame c env m s st f) (step : stepBy c env m s = some n) (going : n.ended = none)
    (ran : execRow st.reach (Code.rowAt c f.point f.act) m.store [] = .ok store evs ctl)
    (ends : (∃ vs, ctl = .ret vs) ∨ ∃ entry args rel, ctl = .tail entry args rel) :
    ∀ y ∈ n.strands, f.act ∉ framed y := by
  obtain ⟨reach, _, look, owes, mode, fs, frames⟩ := id run
  have W := FrameReach.struct_reaches reach
  have mem := List.mem_of_find?_eq_some look
  obtain ⟨stamp, windows, m₂, es, control, done⟩ := ReplaySteps.rowNextOfWith step look owes mode frames ran
  have going : m₂.ended = none := by
    rw [done] at going
    exact going
  have top : f.act ∈ framed st := head_framed frames
  have below : f.act ∉ fs.map (·.act) := by
    have once : (framed st).Nodup := (List.nodup_append.mp (W.once st mem)).1
    rw [framed_cons frames] at once
    exact (List.nodup_cons.mp once).1
  have others : ∀ y ∈ m.strands, y.id ≠ st.id → f.act ∉ framed y := fun y hy ne here =>
    ne ((W.apart st mem y hy f.act (List.mem_append_left _ top)).1 f.act (List.mem_append_left _ here) rfl).symm
  have fresh : f.act ≠ (f.origin, (m.counts f.origin).acts) := by
    intro eq
    have al := (running_allocated run).1
    rw [eq] at al
    exact Nat.lt_irrefl _ al
  have gone : ∀ X : Strand P, X.id = st.id → f.act ∉ framed X → m₂.strands = Strands.setL m.strands X →
      ∀ y ∈ n.strands, f.act ∉ framed y := by
    intro X same away strands y hy
    have hy : y ∈ m₂.strands := by
      rw [done] at hy
      exact hy
    rw [strands] at hy
    rcases set_cases hy with rfl | ⟨was, ne⟩
    · exact away
    · exact others y was (same ▸ ne)
  rcases ends with ⟨vs, rfl⟩ | ⟨entry, args, rel, rfl⟩
  · obtain ⟨X, same, now, strands⟩ := return_frames control going
    rw [ReplaySteps.stamped_strands] at strands
    refine gone X same (fun here => below ?_) strands
    obtain ⟨h, hh, act⟩ := mem_framed.mp here
    exact List.mem_map.mpr ⟨h, now ▸ hh, act⟩
  · have strands := Strands.tail_strands control
    rw [ReplaySteps.stamped_strands] at strands
    have counts := ReplaySteps.stamped_counts m st.id store evs stamp
    refine gone _ ?_ (fun here => ?_) strands
    · rfl
    obtain ⟨h, hh, act⟩ := mem_framed.mp here
    rcases List.mem_cons.mp hh with rfl | hh
    · exact fresh (act.symm.trans (by simp only [counts]))
    · exact below (List.mem_map.mpr ⟨h, hh, act⟩)

/-- A departure cannot precede a turn still containing the activation. -/
theorem left_bound {ms : Nat → Machine P} {p q i : Nat} (run : RunTo c env ms p) (lt : i < p)
    {s : StrandId} {st : Strand P} {f : Frame P} {store : Store} {evs : List RowEvent} {ctl : Control P}
    (running : RunningFrame c env (ms q) s st f) (step : stepBy c env (ms q) s = some (ms (q + 1)))
    (ran : execRow st.reach (Code.rowAt c f.point f.act) (ms q).store [] = .ok store evs ctl)
    (ends : (∃ vs, ctl = .ret vs) ∨ ∃ entry args rel, ctl = .tail entry args rel)
    (present : (ms i).hasFrame f.act) : i ≤ q := by
  apply Nat.le_of_not_gt
  intro early
  obtain ⟨_, later⟩ := run.2 (q + 1) (Nat.lt_of_le_of_lt early lt)
  obtain ⟨z, hz, g, hg, same⟩ := frame_between run (Nat.le_succ q) early (Nat.le_of_lt lt)
    (running_has running) present
  exact left_gone running step (LateSteps.goingBefore later) ran ends z hz (mem_framed.mpr ⟨g, hg, same⟩)

/-- Two departures of the same activation in one execution coincide. -/
theorem tail_is_departure {ms : Nat → Machine P} {p q i : Nat} (run : RunTo c env ms p)
    (ip : i < p) (qp : q < p) {s u : StrandId} {st y : Strand P} {f g : Frame P} {store store' : Store}
    {evs evs' : List RowEvent} {ctl : Control P} {entry : P} {args : List (String × Held)}
    {rel : List (Place × (Owned → List ObjId))}
    (here : RunningFrame c env (ms i) s st f) (move : stepBy c env (ms i) s = some (ms (i + 1)))
    (tail : execRow st.reach (Code.rowAt c f.point f.act) (ms i).store [] = .ok store evs (.tail entry args rel))
    (there : RunningFrame c env (ms q) u y g) (step : stepBy c env (ms q) u = some (ms (q + 1)))
    (ran : execRow y.reach (Code.rowAt c g.point g.act) (ms q).store [] = .ok store' evs' ctl)
    (ends : (∃ vs, ctl = .ret vs) ∨ ∃ en xs rs, ctl = .tail en xs rs) (same : g.act = f.act) :
    q = i ∧ ctl = .tail entry args rel := by
  have eq := Nat.le_antisymm
    (left_bound run qp here move tail (.inr ⟨_, _, _, rfl⟩) (same ▸ running_has there))
    (left_bound run ip there step ran ends (by rw [same]; exact running_has here))
  subst q
  have W := FrameReach.struct_reaches here.1
  obtain ⟨hs, hf⟩ := running_mem here
  obtain ⟨hy, hg⟩ := running_mem there
  have ids := (W.apart st hs y hy f.act (List.mem_append_left _ (mem_framed.mpr ⟨f, hf, rfl⟩))).1
    g.act (List.mem_append_left _ (mem_framed.mpr ⟨g, hg, rfl⟩)) (congrArg Prod.fst same.symm)
  rw [ExitOthers.strand_id here.2.2.1, ExitOthers.strand_id there.2.2.1] at ids
  subst u
  obtain rfl := Option.some.inj (here.2.2.1.symm.trans there.2.2.1)
  obtain ⟨_, _, _, _, _, _, first⟩ := here
  obtain ⟨_, _, _, _, _, _, last⟩ := there
  obtain ⟨rfl, _⟩ := List.cons.inj (first.symm.trans last)
  cases tail.symm.trans ran
  exact ⟨rfl, rfl⟩

/-- An object that a step creates was none before it. -/
theorem creates_new {src : StepSource} (reach : Reaches c env (Machine.start c) m) (step : stepAt c env m src = some n)
    (rows : RowsStayLocalIn c env n) (counted : HandlesCountedIn n) (good : MemberStands.Good c env m) {o : ObjId}
    {e : Event} (mem : e ∈ stepEvents m n) (made : e.kind = .create o) : m.obj? o = none := by
  have use := MemberObjects.objectUse handlesMove reach step rows good.counted counted good.all mem
    (o := o) (b := false) (by rw [made]; rfl)
  rw [made] at use
  cases use with
  | made _ absent _ => exact absent
  | counts eq _ => rcases eq with eq | eq | eq | eq <;> cases eq
  | statement eq _ _ _ => rcases eq with ⟨_, eq⟩ | eq <;> cases eq
  | over eq _ => cases eq

end

/-! ## The places a call's written paths select -/

/-- A place a written entry selects from what a parameter's entry binding holds
is at a root that the parameter refers to, and at no member's copy where the
store holds no reference to one. -/
theorem held_refers {S : Store} {act : ActId} {path : RowPath} {x : String} {h : Held}
    (root : S.root? (.binding act (entryName x)) = some h) {q : Place} (mem : q ∈ heldRowPlaces path (some h)) :
    RefersTo S act q.root ∧ (StorePlain S → ¬ CopyRoot q.root) := by
  obtain ⟨z, hz, rfl⟩ := heldRowPlaces_target mem
  constructor
  · cases h with
    | owned v => cases hz
    | ref p ks =>
      exact ⟨x, .one p, by simp only [rootSel, root], fun ok all => all.1 z hz⟩
    | range b es ks =>
      exact ⟨x, .elems b es, by simp only [rootSel, root], fun ok all => all.1 z hz⟩
  · rintro plain ⟨a, i, copy⟩
    have outside := plain _ _ root z (List.mem_append_left _ hz)
    have copy : z.root = .binding a (copyName i) := copy
    have plainName := (outside.named a (copyName i) copy).plain
    have starts : (copyName i).startsWith copyPrefix = true := by
      rw [copyName, String.startsWith_string_iff, String.toList_append]
      exact List.prefix_append _ _
    exact Bool.false_ne_true (plainName.symm.trans starts)

/-- `held_refers` of what a call passed. -/
theorem written_refers {S store : Store} {act : ActId} {args : List (String × Held)} (names : (args.map Prod.fst).Nodup)
    (stored : S = bindArgs store act args) {path : RowPath} {x : String} {h : Held} (given : (entryName x, h) ∈ args)
    {q : Place} (mem : q ∈ heldRowPlaces path (some h)) :
    RefersTo S act q.root ∧ (StorePlain S → ¬ CopyRoot q.root) :=
  held_refers (by rw [stored]; exact bindArgs_lookup store act args names given) mem

/-! ## The writes of a call -/

section
variable {T K C P Ty : Type} [DecidableEq T] [TypeSys T] [ContractReads K] [Code C P] [DecidableEq Ty]
  {R : Realized C P Ty} {w : Ongoing R.run} {prog : Prog T K} {r : Realization T P} {ms : Nat → Machine P} {p j a₀ e : Nat}

omit [DecidableEq T] [TypeSys T] [ContractReads K] in
/-- The actual transfer begins exactly one activation. A delivery through
the old frame must therefore pass through this new frame. -/
theorem transfer_delivery {s : StrandId} {st : Strand P} {k : Nat} (le : w.call.act.2 ≤ k)
    (run : RunTo R.code R.env ms p) (jp : j < p)
    (h : R.run.StepFrom (ms j) s st (ms (j + 1))) (change_ : w.Transfer (ms j) s st k)
    (now : (w.atNumber k le).At (ms (j + 1))) :
    (∃ f : Frame P, f.act = w.call.act ∧ BeginsAt R.code R.env (ms j) s st f (ms (j + 1)) (w.atNumber k le).call.act) ∧
    ∀ t n, t < p → Leaves R.code R.env ms t n w.call.act →
      Leaves R.code R.env ms t n (w.atNumber k le).call.act := by
  obtain ⟨rfl, rfl, f, store, evs, entry, args, rel, frames, act, going, tail⟩ := change_
  have here := Realized.run_running.mp going
  obtain ⟨y, above, g, look, shape, fresh, _⟩ := now.stack
  have hy := List.mem_of_find?_eq_some look
  have hg : g ∈ y.frames := by rw [shape]; simp
  constructor
  · refine ⟨f, act, here, h.2.2.2.1, ?_, y, hy, g, hg, fresh⟩
    intro z hz l hl eq
    have old := (frame_allocated here.1 hz (mem_framed.mpr ⟨l, hl, eq⟩)).1
    exact Nat.lt_irrefl _ old
  intro t n tp delivery
  rw [← fresh]
  suffices ∀ A, f.act = A → Leaves R.code R.env ms t n A → Leaves R.code R.env ms t n g.act from
    this _ act delivery
  intro A same leaves
  cases leaves with
  | returned there step ran bound =>
    have eq := tail_is_departure run jp (by omega) here h.2.2.2.1 tail there step ran
      (.inl ⟨_, rfl⟩) same.symm
    cases eq.2
  | @transfer q _ _ _ _ _ _ _ _ _ begins ran less later =>
    have eq := tail_is_departure run jp (Nat.lt_trans less tp) here h.2.2.2.1 tail begins.running begins.step ran
      (.inr ⟨_, _, _, rfl⟩) same.symm
    have turn := eq.1
    subst q
    obtain ⟨_, _, X, strands, _, _, _, stack⟩ := h.tailControl here.2.2.2.1 here.2.2.2.2.1 frames tail
    obtain ⟨z, hz, l, hl, is⟩ := begins.begun
    rw [strands] at hz hy
    rcases set_cases hz with sameZ | ⟨was, _⟩
    rotate_left
    · exact (begins.fresh z was l hl is).elim
    subst X
    have top : ∀ b ∈ z.frames, (∀ v ∈ (ms j).strands, ∀ a ∈ v.frames, a.act ≠ b.act) → b = l := by
      intro b hb new
      rw [stack] at hb hl
      have was := fun a (ha : a ∈ w.below) =>
        show a ∈ st.frames by rw [frames]; exact List.mem_cons_of_mem _ ha
      rcases List.mem_cons.mp hl with rfl | below
      · rcases List.mem_cons.mp hb with rfl | below
        · rfl
        · exact (new st (running_mem here).1 b (was b below) rfl).elim
      · exact (begins.fresh st (running_mem here).1 l (was l below) is).elim
    have new : ∀ v ∈ (ms j).strands, ∀ a ∈ v.frames, a.act ≠ g.act := by
      intro v hv a ha equal
      have bound := (frame_allocated here.1 hv (mem_framed.mpr ⟨a, ha, equal.trans fresh⟩)).1
      exact Nat.lt_irrefl _ bound
    rcases set_cases hy with sameY | ⟨was, _⟩
    · subst y
      have eq := top g hg new
      rw [eq, is]
      exact later
    · exact (new y was g hg rfl).elim

/-- A call that the step from turn `j` makes and that is under way until turn
`e`, at which its callee's last row runs. The activation first runs at turn
`a₀`, which follows the step at an ordinary call and the cleanup of the
replaced activation at a transfer. -/
structure CallTurns (w : Ongoing R.run) (prog : Prog T K) (r : Realization T P) (ms : Nat → Machine P)
    (p j a₀ e : Nat) :
    Prop where
  premises : RowPremises prog R.code r R.env ms p
  untouched : ∀ i s st g A, BeginsAt R.code R.env (ms i) s st g (ms (i + 1)) A → i < p → ¬ SuppliedRun r ms p A →
    RowUntouchedFromOutside R.code R.env r ms p i A
  source : ¬ SuppliedRun r ms p w.call.act
  reached : R.run.Reached (ms p)
  rows : RowsStayLocalIn R.code R.env (ms p)
  begins : ∃ s st g, BeginsAt R.code R.env (ms j) s st g (ms (j + 1)) w.call.act
  first : FirstRuns R.code R.env ms j w.call.act a₀
  after : j < e
  ran : a₀ ≤ e
  last : e < p
  initial : w.At (ms (j + 1))
  deep : ∀ i, j + 1 < i → i ≤ e → FrameReach.Deep (ms i) w.call.strand w.call.depth
  numbered : ∀ d : ActId, d.1 = w.call.act.1 → d.2 < w.call.act.2 → FrameStep.Allocated (ms j) d
  counted : ∀ i, i ≤ p → MemberStands.Good R.code R.env (ms i)
  refers : ∀ d, w.chosen d → RefersTo (ms (j + 1)).store w.call.act d.root ∧ ¬ CopyRoot d.root
  unopened : ∀ o, w.Old (.state o) → ¬ OpenedUnder R.code R.env r ms p w.call.act e o
  standing : WritesStandAtEntry R.code R.env prog r ms p

theorem CallTurns.run (F : CallTurns w prog r ms p j a₀ e) : RunTo R.code R.env ms p := F.premises.run

/-- Turn the call that chapter 7 tracks (`call_begun`) into the interval
used for the effect proof. The call itself allocates the next number of
its origin, and a written place is selected by an actual entry binding. -/
theorem CallTurns.of_begun {s : StrandId} {st : Strand P} {g : Frame P} {callers : List (Frame P)}
    {store : Store} {resume : P} {args : List (String × Held)} {writes : List (RPlace Ty)} {callee : Nat}
    {body : Body Ty} {pos : Rising R.run (g.origin, ((ms j).counts g.origin).acts)}
    (premises : RowPremises prog R.code r R.env ms p)
    (untouched : ∀ i s st g A, BeginsAt R.code R.env (ms i) s st g (ms (i + 1)) A → i < p → ¬ SuppliedRun r ms p A →
      RowUntouchedFromOutside R.code R.env r ms p i A) (standing : WritesStandAtEntry R.code R.env prog r ms p)
    (reached : R.run.Reached (ms p))
    (rows : RowsStayLocalIn R.code R.env (ms p)) (counted : ∀ i, i ≤ p → MemberStands.Good R.code R.env (ms i))
    (running : RunningFrame R.code R.env (ms j) s st g)
    (step : stepBy R.code R.env (ms j) s = some (ms (j + 1)))
    (begun : CallWrites.Begun (calling R.run (ms j) s st g callers store resume args writes callee body pos) (ms (j + 1)) store args)
    (plain : StorePlain (ms (j + 1)).store) (after : j < e) (last : e < p)
    (deep : ∀ i, j + 1 < i → i ≤ e → FrameReach.Deep (ms i) s st.frames.length)
    {vm : ViewMap} (agree : RunsAgree vm R.nodeOf r R.val)
    (waiting : WaitsDeclared R.prog prog vm) (opens : OpensOnlyWhereWaiting prog r)
    {under : Strand P} {fr : Frame P} {fn : String} {i : Nat} {f : Fn T K} {b : BodyView T}
    (entryFrame : RunningFrame R.code R.env (ms (j + 1)) s under fr)
    (act : fr.act = (g.origin, ((ms j).counts g.origin).acts)) (node : AtNode prog r fr.point fn i f b) :
    CallTurns (calling R.run (ms j) s st g callers store resume args writes callee body pos) prog r ms p j (j + 1) e := by
  let A : ActId := (g.origin, ((ms j).counts g.origin).acts)
  obtain ⟨y, h, ready, is⟩ := begun.running
  have starts : BeginsAt R.code R.env (ms j) s st g (ms (j + 1)) A := by
    refine ⟨running, step, ?_, ?_⟩
    · intro z hz k hk eq
      have old := (frame_allocated running.1 hz (mem_framed.mpr ⟨k, hk, eq⟩)).1
      exact Nat.lt_irrefl _ old
    · obtain ⟨_, _, look, _, _, fs, frames⟩ := id ready
      exact ⟨y, List.mem_of_find?_eq_some look, h, by rw [frames]; exact List.mem_cons_self, is⟩
  have first : FirstRuns R.code R.env ms j A (j + 1) :=
    ⟨Nat.lt_succ_self _, ⟨s, y, h, ⟨Realized.run_at.mp ready.1, ready.2⟩, is⟩, fun _ _ _ _ gt lt => by omega⟩
  have source := not_supplied premises.run premises.laid premises.paths starts (Nat.lt_trans after last)
    (Nat.le_trans after (Nat.le_of_lt last)) entryFrame act node
  refine ⟨premises, untouched, source, reached, rows, ⟨s, st, g, starts⟩, first, after, after, last, begun.under, deep, ?_, counted,
    ?_, unopened_of_begun premises agree waiting opens starts (Nat.lt_trans after last) begun (Nat.le_of_lt last),
    standing⟩
  · intro d same lt
    have eq : d.1 = g.origin := same
    obtain ⟨_, _, look, _, _, fs, frames⟩ := id running
    have inv := FrameStep.inv_reaches running.1 (FrameStep.inv_start R.code)
    refine ⟨?_, ?_⟩
    · rw [eq]
      exact lt
    · rw [eq]
      exact inv.frames st (List.mem_of_find?_eq_some look) g (by rw [frames]; exact List.mem_cons_self)
  · rintro d ⟨_, _, _, entry, _, _, v, arg, selected⟩
    obtain ⟨refers, outside⟩ := written_refers begun.distinct begun.stored arg selected
    exact ⟨refers, outside plain⟩

/-- The places the callee's `writes` entries lead to where it first runs. -/
def CallTurns.Covered (_ : CallTurns w prog r ms p j a₀ e) (d : Place) : Prop :=
  StandsUnderRow R.code R.env prog r (ms a₀) w.call.act d

/-- A step inside the call keeps its strand above the caller's depth. -/
theorem CallTurns.more (F : CallTurns w prog r ms p j a₀ e) {i : Nat} (gt : j < i) (lt : i < e) :
    R.run.PassesAbove w.call.strand w.call.depth (ms i) (ms (i + 1)) ∧ R.run.Reached (ms i) ∧
    R.run.Reached (ms (i + 1)) ∧ (ms (i + 1)).ended = none := by
  have ip : i + 1 < p := Nat.lt_of_le_of_lt lt F.last
  have bound : i < p := Nat.lt_trans lt F.last
  obtain ⟨src, step⟩ := F.run.2 i bound
  obtain ⟨_, next⟩ := F.run.2 _ ip
  exact ⟨.step _ _ _ src step (F.deep _ (Nat.succ_lt_succ gt) lt) (.refl _),
    F.reached.earlier (Realized.run_at.mpr (F.run.started (Nat.le_of_lt bound)))
      (Realized.run_passes.mpr (F.run.reaches (Nat.le_of_lt bound) (Nat.le_refl p))),
    F.reached.earlier (Realized.run_at.mpr (F.run.started (Nat.le_of_lt ip)))
      (Realized.run_passes.mpr (F.run.reaches (Nat.le_of_lt ip) (Nat.le_refl p))),
    LateSteps.goingBefore next⟩

/-- The activation now at the original depth descends from the first.
Any result delivery owed by the first is still owed by this activation. -/
theorem CallTurns.progress (F : CallTurns w prog r ms p j a₀ e) (i : Nat) (gt : j < i) :
    i ≤ e → (∃ k le, (w.atNumber k le).At (ms i) ∧
      BegunFrom R.code R.env ms p w.call.act (w.atNumber k le).call.act ∧
      ∀ t n, t < p → Leaves R.code R.env ms t n w.call.act →
        Leaves R.code R.env ms t n (w.atNumber k le).call.act) ∧
    ∀ q, w.Old q → Standing q (ms (j + 1)).store → Standing q (ms i).store := by
  change j + 1 ≤ i at gt
  induction gt with
  | refl => exact fun _ => ⟨⟨_, Nat.le_refl _, F.initial, .self, fun _ _ _ h => h⟩, fun _ _ h => h⟩
  | @step i gt ih =>
    intro lt
    obtain ⟨⟨k, le, at_, from_, delivery⟩, stays⟩ := ih (Nat.le_of_succ_le lt)
    have ip : i + 1 < p := Nat.lt_of_le_of_lt lt F.last
    have bound : i < p := Nat.lt_trans (Nat.lt_succ_self i) ip
    obtain ⟨path, here, next, live⟩ := F.more (i := i) gt lt
    obtain ⟨src, step⟩ := F.run.2 i bound
    have deep := F.deep _ (Nat.succ_lt_succ gt) lt
    refine ⟨?_, fun q old was => (at_.moves here.2.2.1 path next (fun _ => live) old (stays q old was)).1⟩
    rcases at_.advance here (next.edge here.2.2.1 (src := src) step) step deep with
      same | ⟨s, st, l, more, rfl, h, transfer, now⟩
    · exact ⟨k, le, same, from_, delivery⟩
    obtain ⟨⟨f, act, begins⟩, pass⟩ :=
      transfer_delivery (w := w.atNumber k le) (Nat.le_of_lt more) F.run bound h transfer now
    refine ⟨l, Nat.le_trans le (Nat.le_of_lt more), now, .step ?_ begins bound,
      fun t n tp leaves => pass t n tp (delivery t n tp leaves)⟩
    rw [act]
    exact from_

/-- Between turns the original roots stay protected, even if the
entry bindings of a replaced activation are dropped. -/
theorem CallTurns.spares (F : CallTurns w prog r ms p j a₀ e) (i : Nat) (gt : j < i) (lt : i < e) :
    ∃ k le, ∀ ev ∈ stepEvents (ms i) (ms (i + 1)), (w.atNumber k le).Spares ev := by
  obtain ⟨k, le, at_, _⟩ := (F.progress i gt (Nat.le_of_lt lt)).1
  obtain ⟨_, here, next, live⟩ := F.more gt lt
  obtain ⟨src, step⟩ := F.run.2 i (Nat.lt_trans lt F.last)
  obtain ⟨new, grows, all⟩ := at_.once here (next.edge here.2.2.1 (src := src) step) step
    (F.deep _ (Nat.succ_lt_succ gt) lt) (fun _ => live)
  rw [StepCounts.stepEvents_append (m := ms i) (n := ms (i + 1)) (new := new) (by rw [grows]; simp)]
  exact ⟨k, le, all⟩

/-- The actor and the old root suffice to trace the argument. This also
applies to an access in a row evaluated without a recorded successor. -/
theorem CallTurns.passed_access (F : CallTurns w prog r ms p j a₀ e) {t : Nat}
    (first_ : a₀ ≤ t) (le : t ≤ e) {x : ActId} {a : Access}
    (actor : ∃ st, (ms t).strand? w.call.strand = some st ∧ st.actor = some x)
    (old : w.Old a.place.root) (moves : ∀ k, a.place.root ≠ .constant k)
    (under : ∃ d, w.chosen d ∧ d.covers a.place = true) :
    BegunFrom R.code R.env ms p w.call.act x ∧ PassedTo R.code R.env r ms p w.call.act t a.place ∧
      ¬ OwnRelease (ms t) w.call.strand a ∧ RefersTo (ms a₀).store w.call.act a.place.root := by
  have gt : j < t := Nat.lt_of_lt_of_le F.first.after first_
  have lt : t < p := Nat.lt_of_le_of_lt le F.last
  have ltj : j < p := Nat.lt_trans F.after F.last
  obtain ⟨s₀, st₀, g₀, begins⟩ := F.begins
  obtain ⟨y, look, act⟩ := actor
  have hy := List.mem_of_find?_eq_some look
  obtain ⟨k, hk, at_, chain, _⟩ := (F.progress t gt le).1
  obtain ⟨above, g, shape, is, _⟩ := at_.parts look
  have from_ : BegunFrom R.code R.env ms p w.call.act x :=
    (sorted F.run begins F.first first_ (Nat.le_of_lt lt) y hy).actor act
      (mem_framed.mpr ⟨g, by rw [shape]; simp, is⟩) chain
  obtain ⟨d, hd, over⟩ := under
  have plain := (F.refers d hd).2
  have root : a.place.root = d.root := HandleOrder.covers_root over
  rw [← root] at plain
  -- An object a waiting statement holds has a handle all through the call.
  have held : ∀ {o : ObjId}, a.place.root = .state o → ∀ {i : Nat}, j < i → i ≤ e → HeldLive.Counted (ms i) o := by
    intro o is i gt le
    rw [is] at old
    obtain ⟨mem, opened⟩ : o ∈ w.held ∧ ∃ x ∈ w.below, StateHeld.Opened R.run x := old
    obtain ⟨_, _, at_i, _⟩ := (F.progress i gt le).1
    obtain ⟨z, _, _, there, _⟩ := at_i.stack
    obtain ⟨_, _, _, _, _, _, holding⟩ := at_i.parts there
    have mem : o ∈ z.holding := by
      rw [holding opened]
      exact mem
    exact (F.counted i (Nat.le_trans le (Nat.le_of_lt F.last))).holds there (.inl mem)
  have passed : PassedTo R.code R.env r ms p w.call.act t a.place := by
    refine ⟨plain, ?_⟩
    cases is : a.place.root with
    | binding b i =>
      refine .inl ⟨b, i, rfl, fun from' => begun_after F.run begins ltj from' ?_⟩
      rw [is] at old
      have old : b.1 = w.call.act.1 ∧ b.2 < w.first.val := old
      exact F.numbered b old.1 (Nat.lt_of_lt_of_le old.2 w.first.property)
    | state o =>
      refine .inr ⟨o, rfl, fun op => F.unopened o (is ▸ old) ?_, ?_⟩
      · obtain ⟨t₀, y, h, fn, i, S, le₀, rest⟩ := op
        exact ⟨t₀, y, h, fn, i, S, Nat.le_trans le₀ le, rest⟩
      · rintro ⟨t₀, s₁, st₁, x₁, le₀, step, ⟨ev, mem, is'⟩, look₁, act₁, from₁⟩
        have lt₀ : t₀ < p := Nat.lt_of_le_of_lt le₀ lt
        have reach₀ := F.run.started (Nat.le_of_lt lt₀)
        have gt₀ : j < t₀ := begun_later F.run begins ltj from₁ (Nat.le_of_lt lt₀)
          (actor_allocated reach₀ (List.mem_of_find?_eq_some look₁) act₁)
        exact MemberStands.counted_there (held is gt₀ (Nat.le_trans le₀ le))
          (creates_new (src := .strand s₁) reach₀ step (MemberRestriction.localRows (F.run.reaches lt₀ (Nat.le_refl p)) F.rows) (F.counted _ lt₀).counted
          (F.counted _ (Nat.le_of_lt lt₀)) mem is')
    | constant k => exact (moves k is).elim
    | frozen o => rw [is] at old; exact (show False from old).elim
    | word o => rw [is] at old; exact (show False from old).elim
  have kept : ¬ OwnRelease (ms t) w.call.strand a := by
    rintro ⟨_, ⟨k, o, eq, zero⟩, _⟩
    have is : a.place.root = k.root o := by rw [eq]
    cases k with
    | shared => exact MemberObjects.not_zero (held is gt le) zero
    | frozen => rw [is] at old; exact (show False from old).elim
    | word => rw [is] at old; exact (show False from old).elim
  -- The references it was given are the ones it starts with.
  have refers := F.premises.refers_same (Nat.lt_trans F.after F.last) (Nat.le_trans F.ran (Nat.le_of_lt F.last))
    begins.begun F.first.has (F.refers d hd).1
  rw [← root] at refers
  exact ⟨from_, passed, kept, refers⟩

/-- Read a final row access in its own prefix store. In a run without
launches the running activation cannot be an installed group member. -/
theorem CallTurns.final_node (F : CallTurns w prog r ms p j a₀ e) (never : LaunchesNone R.code R.env)
    {st : Strand P} {fr : Frame P} {store : Store} {evs : List RowEvent} {ctl : Control P}
    {fn : String} {i : Nat} {f : Fn T K} {b : BodyView T} {n : Nat} {a : Access}
    (run : RunningFrame R.code R.env (ms e) w.call.strand st fr)
    (node : AtNode prog r fr.point fn i f b)
    (ran : execRow st.reach (Code.rowAt R.code fr.point fr.act) (ms e).store [] = .ok store evs ctl)
    (here : (RowEvent.accesses evs)[n]? = some a)
    (old : w.Old a.place.root) (moves : ∀ k, a.place.root ≠ .constant k)
    (under : ∃ d, w.chosen d ∧ d.covers a.place = true) :
    BegunFrom R.code R.env ms p w.call.act fr.act ∧ PassedTo R.code R.env r ms p w.call.act e a.place ∧
      ∃ now, rowStoreBefore R.code (ms e) st fr n = some now ∧
        NodeReaches prog r (ms e) fr now fn i b a.writes a.place := by
  obtain ⟨from_, passed, _⟩ := F.passed_access (a := a) (x := fr.act) F.ran (Nat.le_refl e)
    ⟨st, run.2.2.1, running_actor run⟩ old moves under
  obtain ⟨now, hnow⟩ := prefix_store (point := fr.point) ran (List.getElem?_eq_some_iff.mp here).1
  have atStore : rowStoreBefore R.code (ms e) st fr n = some now := hnow
  obtain ⟨hy, hh⟩ := running_mem run
  refine ⟨from_, passed, now, atStore, F.premises.rows e F.last w.call.strand st fr fn i f b store evs ctl n a now
    run node ran here atStore
    (passed_in passed (Nat.le_refl e) hy hh from_ node.site (.inr ⟨n, atStore⟩)) passed.1 ?_⟩
  rintro ⟨q, s, y, g, members, cells, next, _, start, ⟨_, _, _, _, out, events, launch⟩, _⟩
  exact never (ms q) s y g start.running out events members cells next launch

/-- **A write of the call's strand at a root of before the call** lies under an
entry of the callee's row, from the turn the callee first runs at up to its last
row and through that row's own accesses. -/
theorem CallTurns.write_covered (F : CallTurns w prog r ms p j a₀ e) {t n : Nat} (first_ : a₀ ≤ t) (le : t ≤ e) {x : ActId}
    {a : Access} (made : MadeAt ms t n w.call.strand x a) (writes : a.writes = true) (old : w.Old a.place.root)
    (moves : ∀ k, a.place.root ≠ .constant k) (under : ∃ d, w.chosen d ∧ d.covers a.place = true)
    (before : t = e → ∀ st f store evs ctl, RunningFrame R.code R.env (ms e) w.call.strand st f →
      execRow st.reach (Code.rowAt R.code f.point f.act) (ms e).store [] = .ok store evs ctl →
      n < (RowEvent.accesses evs).length) :
    F.Covered a.place := by
  have lt : t < p := Nat.lt_of_le_of_lt le F.last
  have ltj : j < p := Nat.lt_trans F.after F.last
  obtain ⟨s₀, st₀, g₀, begins⟩ := F.begins
  obtain ⟨from_, passed, kept, refers⟩ := F.passed_access (a := a) first_ le made.actor old moves under
  rcases F.premises.done F.untouched t lt n _ x a made kept j s₀ st₀ g₀ w.call.act begins ltj F.source from_ passed with
    (⟨_, delivery⟩ | ⟨e₀, _, first, q, s, st, fr, fn, i, f, b, le', rest⟩) | transfer | installed
  · exfalso
    -- A delivery by this access must be a delivery by the last
    -- activation. Its departure cannot be earlier than turn e.
    obtain ⟨_, _, last, _, pass⟩ := (F.progress e F.after (Nat.le_refl e)).1
    obtain ⟨q, s', st, f, store, evs, ctl, running, is, step, ran, ends, when_⟩ := (pass t n lt delivery).first
    obtain ⟨z, above, h, there, frames, id, _⟩ := last.stack
    have bound := left_bound F.run F.last running step ran ends
      ⟨z, List.mem_of_find?_eq_some there, h, by rw [frames]; simp, id.trans is.symm⟩
    have qe : q = e := by omega
    subst q
    have te : t = e := by omega
    subst t
    have W := FrameReach.struct_reaches running.1
    obtain ⟨hs, hf⟩ := running_mem running
    have same := (W.apart st hs z (List.mem_of_find?_eq_some there) f.act
      (List.mem_append_left _ (mem_framed.mpr ⟨f, hf, rfl⟩))).1 h.act
      (List.mem_append_left _ (mem_framed.mpr ⟨h, by rw [frames]; simp, rfl⟩))
      (congrArg Prod.fst (is.trans id.symm))
    rw [ExitOthers.strand_id running.2.2.1, ExitOthers.strand_id there] at same
    have many := before rfl st f store evs ctl (same ▸ running) ran
    omega
  · obtain rfl : e₀ = a₀ := by
      rcases Nat.lt_trichotomy a₀ e₀ with less | eq | more
      · obtain ⟨s₁, st₁, fr₁, running, is⟩ := F.first.runs
        exact (first.first a₀ s₁ st₁ fr₁ F.first.after less running is).elim
      · exact eq.symm
      · obtain ⟨s₁, st₁, fr₁, running, is⟩ := first.runs
        exact (F.first.first e₀ s₁ st₁ fr₁ first.after more running is).elim
    rw [writes] at rest
    exact F.standing j w.call.act e₀ F.first t n _ x a lt made from_ passed writes
      ⟨q, s, st, fr, fn, i, f, b, le', rest⟩
  · exact ((F.premises.handBack t lt).separate n _ x a j s₀ st₀ g₀ w.call.act a₀
      begins F.source made transfer from_ passed F.first first_ refers).elim
  · exact (installed.not_refers F.first refers).elim

/-- The roots of before the call whose places it can change. -/
def CallTurns.Kept (_ : CallTurns w prog r ms p j a₀ e) (q : Root) : Prop :=
  w.Old q ∧ (∀ k, q ≠ .constant k) ∧ Standing q (ms (j + 1)).store

/-- Each write of a step within the call at such a root lies under an entry of
the callee's row. -/
theorem CallTurns.step_under (F : CallTurns w prog r ms p j a₀ e) {i : Nat} (first_ : a₀ ≤ i) (lt : i < e) :
    StepUnder F.Kept F.Covered (ms i) (ms (i + 1)) := by
  have gt : j < i := Nat.lt_of_lt_of_le F.first.after first_
  intro ev he a kind writes old
  have ip : i < p := Nat.lt_trans lt F.last
  have reach := F.run.started (Nat.le_of_lt ip)
  have here : R.run.Reached (ms i) := F.reached.earlier (Realized.run_at.mpr reach) (Realized.run_passes.mpr (F.run.reaches (Nat.le_of_lt ip) (Nat.le_refl p)))
  have next : R.run.Reached (ms (i + 1)) := F.reached.earlier (Realized.run_at.mpr (F.run.started ip)) (Realized.run_passes.mpr (F.run.reaches ip (Nat.le_refl p)))
  have ne : a.kind ≠ .read := fun read => by simp [Access.writes, read] at writes
  obtain ⟨_, _, spares⟩ := F.spares i gt lt
  obtain ⟨d, hd, over, _⟩ := (spares ev he).changes a kind ne old.1
  obtain ⟨n, listed⟩ : ∃ n, (stepAccesses (ms i) (ms (i + 1)))[n]? = some (ev.strand, a) :=
    List.mem_iff_getElem?.mp (List.mem_filterMap.mpr ⟨ev, he, by rw [kind]⟩)
  obtain ⟨src, step⟩ := F.run.2 i ip
  obtain ⟨con, live, y, look, _⟩ := cause reach step listed
  obtain ⟨_, _, under, _⟩ := (F.progress i gt (Nat.le_of_lt lt)).1
  obtain ⟨z, above, g, there, frames, _⟩ := under.stack
  by_cases mine : ev.strand = w.call.strand
  · rw [mine] at listed look
    have actor : ∃ x, y.actor = some x := by
      obtain rfl := Option.some.inj (look.symm.trans there)
      unfold Strand.actor
      cases y.pending.findSome? Pending.retires with
      | some x => exact ⟨x, rfl⟩
      | none =>
        cases shape : y.frames with
        | nil =>
          rw [shape] at frames
          simp at frames
        | cons f fs => exact ⟨f.act, rfl⟩
    obtain ⟨x, act⟩ := actor
    exact F.write_covered first_ (Nat.le_of_lt lt) ⟨listed, y, look, act⟩ writes old.1 old.2.1 ⟨d, hd, over⟩
      fun eq => absurd eq (Nat.ne_of_lt lt)
  · exfalso
    have going : (ms i).ended = none := LateSteps.goingBefore step
    have readable := kept_readable under here going there (.inl old.1)
    have quiet : ∀ {new : List Event}, (ms (i + 1)).trace = (ms i).trace ++ new.toArray →
        (∀ e ∈ new, StrandLocal.EvApart (StrandLocal.Readable id w.call.strand z.holding) e) → False := by
      intro new grows apart
      rw [StepCounts.stepEvents_append (m := ms i) (n := ms (i + 1)) (new := new)
        (by rw [grows]; simp)] at he
      exact (apart ev he).2.1 a kind ne readable
    cases src with
    | strand s =>
      have con : s = ev.strand := con
      have byStep : stepBy R.code R.env (ms i) s = some (ms (i + 1)) := step
      obtain ⟨_, _, taken, _⟩ := ConsumeKeeps.stepBy_commit byStep
      obtain ⟨_, ⟨st, found, _⟩, _⟩ := stepStrand_next_shape taken
      have run := allAgree_of_agreeing returnAgrees R.run (ms i) here
      obtain ⟨new, grows, apart⟩ := OtherStrands.other_events_apart
        (⟨here, run.agree, found, byStep, run.share, run, next.edge here.2.2.1 (src := .strand s) byStep, byStep⟩ : R.run.StepFrom (ms i) s st (ms (i + 1)))
        (fun eq => mine (con.symm.trans eq.symm)) there (by rw [frames]; simp)
      exact quiet grows apart
    | host s =>
      have con : s = ev.strand := con
      obtain ⟨new, grows, apart⟩ := (OtherStrands.production_quiet here (ExitHistory.recording here) step
        (fun eq => mine (con.symm.trans eq.symm)) there).events
      exact quiet grows fun e he => (apart e he).1
    | terminate => exact live rfl

/-- Every intermediate store, including the one before the last row. -/
theorem CallTurns.beforeRow (F : CallTurns w prog r ms p j a₀ e) (i : Nat) (first_ : a₀ ≤ i) (le : i ≤ e) :
    KeptOutside F.Kept F.Covered (ms a₀).store (ms i).store :=
  outside_kept (Z := F.Kept) (D := F.Covered) (j := a₀) (F.run.before (Nat.le_of_lt F.last))
    (fun q hq n after upto => (F.progress n (Nat.lt_of_lt_of_le F.first.after after) upto).2 q hq.1 hq.2.2)
    (fun _ after lt => F.step_under after lt) i first_ le

/-- A standing selection covering an ancestor also covers the descendant. -/
theorem CallTurns.covered_below (F : CallTurns w prog r ms p j a₀ e) {d q : Place}
    (covered : F.Covered d) (below : d.covers q = true) : F.Covered q := by
  obtain ⟨s, st, fr, fn, i, f, b, run, act, node, entry, mem, writes, ts, resolved, x, root, variants,
    y, sel, z, hz, over⟩ := covered
  exact ⟨s, st, fr, fn, i, f, b, run, act, node, entry, mem, writes, ts, resolved, x, root, variants,
    y, sel, z, hz, ov_covers_trans over below⟩

/-- Before this access, no ancestor was written either in an earlier
step or in the prefix of the final row itself. The latter has its own
access list even when the next recorded step is a host termination. -/
def FirstRowWrite (ms : Nat → Machine P) (start finish : Nat) (evs : List RowEvent) (k : Nat) (q : Place) : Prop :=
  ¬ Touched ms start finish 0 q ∧
    ¬ ∃ i < k, ∃ x : Access, (RowEvent.accesses evs)[i]? = some x ∧ x.writes = true ∧ x.place.covers q = true

/-- At the final row, the ownership proof already locates a covering
entry. Relate that entry to the positions selected at first readiness
without requiring the machine to have committed the row. -/
theorem CallTurns.keeps_outside_of (F : CallTurns w prog r ms p j a₀ e)
    {st : Strand P} {f : Frame P} {store : Store} {evs : List RowEvent} {ctl : Control P}
    (running : RunningFrame R.code R.env (ms e) w.call.strand st f)
    (ran : R.result (ms e) st f = .ok store evs ctl)
    (cover : ∀ (k : Nat) (a : Access), (RowEvent.accesses evs)[k]? = some a → a.writes = true → F.Kept a.place.root →
      FirstRowWrite ms a₀ e evs k a.place → ∀ d, w.chosen d → d.covers a.place = true → F.Covered a.place) :
    KeptOutside F.Kept F.Covered (ms a₀).store store := by
  have kept := F.beforeRow e F.ran (Nat.le_refl e)
  have reach := F.run.started (Nat.le_of_lt F.last)
  have here : R.run.Reached (ms e) :=
    F.reached.earlier (Realized.run_at.mpr reach) (Realized.run_passes.mpr (F.run.reaches (Nat.le_of_lt F.last) (Nat.le_refl p)))
  have bound := (FrameStep.inv_reaches reach (FrameStep.inv_start R.code)).bound
  refine row_outside (row := Code.rowAt R.code f.point f.act) (r := st.reach) ran bound kept ?_
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
    intro a at_ writes old
    by_cases prior : Touched ms a₀ e 0 a.place
    · obtain ⟨i, n, s, x, b, first, pre, made, wrote, above⟩ := prior
      have lt : i < e := by unfold Precedes at pre; omega
      obtain ⟨ev, hit, kind, _⟩ := made_event made
      have keptRoot : F.Kept b.place.root := (HandleOrder.covers_root above) ▸ old
      exact F.covered_below (F.step_under first lt ev hit b kind wrote keptRoot) above
    by_cases prefixHit : ∃ i < k, ∃ x : Access,
        (RowEvent.accesses evs)[i]? = some x ∧ x.writes = true ∧ x.place.covers a.place = true
    · obtain ⟨i, lt, b, here, wrote, above⟩ := prefixHit
      have keptRoot : F.Kept b.place.root := (HandleOrder.covers_root above) ▸ old
      exact F.covered_below (ih i lt b here wrote keptRoot) above
    obtain ⟨ev, mem, same⟩ := List.mem_filterMap.mp (List.mem_of_getElem? at_)
    have kind : ev.toEvKind = .access a := by
      cases ev with
      | access b v => cases same; rfl
      | refBind => cases same
    have run := allAgree_of_agreeing returnAgrees R.run (ms e) here
    obtain ⟨_, _, last, _⟩ := (F.progress e F.after (Nat.le_refl e)).1
    obtain ⟨d, hd, over, _⟩ := (last.row here run (Realized.run_running.mpr running) ran mem
      (e := ⟨w.call.strand, ev.toEvKind, w.call.strand, false⟩) rfl).changes a kind
        (fun read => by simp [Access.writes, read] at writes) old.1
    exact cover k a at_ writes old ⟨prior, prefixHit⟩ d hd over

/-- At each old root, the edits through the last row lie under entries of the
callee's row in the store of its first row. -/
theorem CallTurns.keeps_outside (F : CallTurns w prog r ms p j a₀ e)
    {st : Strand P} {f : Frame P} {store : Store} {evs : List RowEvent} {ctl : Control P}
    (running : RunningFrame R.code R.env (ms e) w.call.strand st f)
    (step : stepBy R.code R.env (ms e) w.call.strand = some (ms (e + 1)))
    (ran : R.result (ms e) st f = .ok store evs ctl) :
    KeptOutside F.Kept F.Covered (ms a₀).store store := by
  obtain ⟨_, _, look, owes, mode, fs, frames⟩ := id running
  have actor := running_actor running
  apply F.keeps_outside_of running ran
  intro k a at_ writes old _ d hd over
  have listed := row_listed running.1 step look ⟨owes, mode, frames, ran⟩ at_
  refine F.write_covered (a := (rowStamp R.code (ms e) store st f fs ctl).access a) F.ran (Nat.le_refl e)
    ⟨listed, st, look, actor⟩ writes old.1 old.2.1 ⟨d, hd, over⟩
    fun _ st' f' store' evs' ctl' running' ran' => ?_
  obtain rfl := Option.some.inj (look.symm.trans running'.2.2.1)
  obtain ⟨_, _, _, _, _, fs', frames'⟩ := running'
  obtain ⟨rfl, _⟩ := List.cons.inj (frames.symm.trans frames')
  have both := (show execRow st.reach (Code.rowAt R.code f.point f.act) (ms e).store [] = _ from ran).symm.trans ran'
  cases both
  exact (List.getElem?_eq_some_iff.mp at_).1

end

end CallProof
end Kernel
