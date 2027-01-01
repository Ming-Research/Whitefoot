import Fixtures.CaptureJoins
import Fixtures.CaptureWaits
import Fixtures.TerminalCaptures
import Whitefoot.SafetyProof.ChosenAnswers

/-! # One assignment read by the consumers of a whole prefix -/

namespace CapturePrefixes

open Kernel CaptureArrival CapturePrefix

section Consumers

variable {C P Ty : Type} [Code C P] [PointReading P] [DecidableEq Ty]
  {Q : Realized C P Ty} {ms : Nat → Machine P} {ss : Nat → StepSource} {N : Nat} {b : Body Ty}
  {reads : Nat → ActId → List (Nat × Nat)}

/-- The ownership inputs of every turn and the history of every activation
come with the same assignment, also when the last step ends the execution. -/
theorem wholePrefix (s : Supply Q ms ss N b reads) :
    ∃ val tracks vs k, k ≤ N ∧ N ≤ k + 1 ∧ (Q.withVal val).InputsOn ms ss N ∧
      (∀ j ≤ k, val (ms j) = fun f => vs j f.readAct) ∧
      ∀ i ≤ k, ∀ a, ∃ j ≤ i, tracks i a = tracks j a ∧ DeliveredAt Q ms ss b tracks vs a j := by
  obtain ⟨val, tracks, vs, k, h⟩ := s.covered
  exact ⟨val, tracks, vs, k, h.last.1, h.last.2, h.inputs, h.held, fun i hi a => h.cut.delivered a i hi⟩

/-- An assignment that changes any symbol of a waiting frame is not the one of
a prefix, whether or not a reference names the symbol. -/
theorem changed {val : Machine P → Frame P → Valuation} {tracks : Nat → ActId → Holder Ty → Loc Ty → Prop}
    {vs : Nat → ActId → Valuation} {i j k : Nat} {f g : Frame P} (le : i ≤ j) (hk : j ≤ k)
    (same : g.readAct = f.readAct) (still : ∀ l, i ≤ l → l < j → Rests ms f.readAct l) {x : Sym}
    (other : val (ms j) g x ≠ val (ms i) f x) : ¬ Covered Q ms ss N b reads val tracks vs k :=
  fun h => other (congrFun (h.waits le hk same still) x)

end Consumers

/-! ## Stretches of actual executions through which an activation waits -/

section Waiting

open OwnFixture

attribute [local instance] PointReading.own

def stops (y : Strand Pt) : Bool :=
  match y.mode with
  | .joining _ _ _ => true
  | .atomic _ _ _ _ => true
  | _ => false

theorem stops_halted {y : Strand Pt} (h : stops y = true) : Halted y := by
  unfold stops at h
  split at h
  · rename_i mode
    exact .join mode
  · rename_i mode
    exact .guard mode
  · cases h

def restsAt (m n : Machine Pt) (s : StrandId) (a : ActId) : Bool :=
  (decide (a ∈ waitingActs m) && decide (a ∈ waitingActs n)) ||
    match n.strand? s with
    | some y => stops y && y.frames.any fun g => g.act == a
    | none => false

theorem rests_at {ms : Nat → Machine Pt} {j : Nat} {s : StrandId} {a : ActId}
    (h : restsAt (ms j) (ms (j+1)) s a = true) : Rests ms a j := by
  unfold restsAt at h
  rcases Bool.or_eq_true_iff.1 h with both | halted
  · obtain ⟨here, there⟩ := Bool.and_eq_true_iff.1 both
    exact .inl ⟨of_decide_eq_true here, of_decide_eq_true there⟩
  · split at halted
    · rename_i y look
      obtain ⟨mode, inside⟩ := Bool.and_eq_true_iff.1 halted
      obtain ⟨g, mem, act⟩ := List.any_eq_true.1 inside
      exact .inr ⟨s, y, look, stops_halted mode, g, mem, by simpa using act⟩
    · cases halted

def along {C : Type} [Code C Pt] (c : C) (env : Env) (order : List StepSource) (i : Nat) : Machine Pt :=
  ((order.take i).foldl (fun m s => m.bind fun x => stepAt c env x s) (some (Machine.start c))).getD (Machine.start c)

/-- The callee runs three rows of its own before it returns. The scope
exit then releases its two bindings, a turn each. -/
def calling : Lowered := { prog := [
  { nodes := [nd [.call 1 [] [] [] false] [1], nd [retStatus 0] []] },
  { locals := [("a", "u64", .own), ("b", "u64", .own)],
    nodes := [nd [.init "a" (.leaf (lit (u 1)))] [1], nd [.init "b" (.leaf (lit (u 2)))] [2],
      nd [.scopeExit [["a", "b"]]] [3], nd [.ret [] none] []] }] }

def called : Nat → Machine Pt := along calling {} (List.replicate 7 (.strand []))

theorem caller_rests : ∀ l, 1 ≤ l → l < 6 → Rests called ([], 0) l := by
  intro l lo hi
  have each : l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 ∨ l = 5 := by omega
  rcases each with rfl | rfl | rfl | rfl | rfl <;> exact rests_at (s := []) (by decide +kernel)

-- The callee returns in the turn after them.
#guard !restsAt (called 6) (called 7) [] ([], 0)

/-- The starter stands at its join while the started function runs. -/
def joining : Nat → Machine Pt :=
  along f3 {} ([.strand [], .strand []] ++ List.replicate 3 (.strand [0]))

theorem join_rests : ∀ l, 1 ≤ l → l < 5 → Rests joining ([], 0) l := by
  intro l lo hi
  have each : l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 := by omega
  rcases each with rfl | rfl | rfl | rfl <;> exact rests_at (s := []) (by decide +kernel)

/-- A guard is read false, another strand changes its word, and the guard is
read again before the statement begins. -/
def retrying : Nat → Machine Pt :=
  along Probe.FrameReads.claimedByAnother (Env.unordered {}) (Probe.FrameReads.started ++
    [.strand [1], .strand [1], .strand [0], .strand [1], .strand [1], .strand [1]])

theorem retry_rests : ∀ l, 7 ≤ l → l < 12 → Rests retrying ([1], 0) l := by
  intro l lo hi
  have each : l = 7 ∨ l = 8 ∨ l = 9 ∨ l = 10 ∨ l = 11 := by omega
  rcases each with rfl | rfl | rfl | rfl | rfl <;> exact rests_at (s := [1]) (by decide +kernel)

-- The next turn begins the statement.
#guard !restsAt (retrying 12) (retrying 13) [1] ([1], 0)

variable {Ty : Type} [DecidableEq Ty] {ss : Nat → StepSource} {N k : Nat} {b : Body Ty}
  {reads : Nat → ActId → List (Nat × Nat)} {val : Machine Pt → Frame Pt → Valuation}
  {tracks : Nat → ActId → Holder Ty → Loc Ty → Prop} {vs : Nat → ActId → Valuation} {f g : Frame Pt}

/-- One assignment serves the caller at every extension until its callee returns. -/
theorem caller_keeps {Q : Realized Lowered Pt Ty} (h : Covered Q called ss N b reads val tracks vs k) (far : 6 ≤ k)
    (hf : f.readAct = ([], 0)) (hg : g.readAct = ([], 0)) : val (called 6) g = val (called 1) f :=
  h.waits (by decide) far (hg.trans hf.symm) (by rw [hf]; exact caller_rests)

theorem join_keeps {Q : Realized Lowered Pt Ty} (h : Covered Q joining ss N b reads val tracks vs k) (far : 5 ≤ k)
    (hf : f.readAct = ([], 0)) (hg : g.readAct = ([], 0)) : val (joining 5) g = val (joining 1) f :=
  h.waits (by decide) far (hg.trans hf.symm) (by rw [hf]; exact join_rests)

theorem retry_keeps {Q : Realized Probe.Script Pt Ty} (h : Covered Q retrying ss N b reads val tracks vs k)
    (far : 12 ≤ k) (hf : f.readAct = ([1], 0)) (hg : g.readAct = ([1], 0)) :
    val (retrying 12) g = val (retrying 7) f :=
  h.waits (by decide) far (hg.trans hf.symm) (by rw [hf]; exact retry_rests)

/-- The caller's change at a symbol its rows never name is refused as well. -/
theorem caller_changed {Q : Realized Lowered Pt Ty} (far : 6 ≤ k) (hf : f.readAct = ([], 0))
    (hg : g.readAct = ([], 0)) (other : val (called 6) g (.at 99) ≠ val (called 1) f (.at 99)) :
    ¬ Covered Q called ss N b reads val tracks vs k :=
  changed (by decide) far (hg.trans hf.symm) (by rw [hf]; exact caller_rests) other

end Waiting

/-! ## A last step that rebinds a reference and ends the run -/

section Ending

open OwnFixture TerminalCaptures

attribute [local instance] PointReading.own

def ending : Nat → Machine Pt := along rebind {} (List.replicate 3 (.strand []))

def endingProgram : Realized Lowered Pt T :=
  { code := rebind, env := {}, tc := cells, pr := rebind.pr, prog := rebind.prog, nodeOf := { node := some },
    val := fun _ _ _ => 0 }

def lastNode : Option (AState T) :=
  rebind.prog[0]?.bind fun b => ((analyzeBody cells (rebind.pr 0) b).pass.ins[2]?).bind id

theorem names_x : (lastNode.any fun q => q.holders.any fun x =>
    x.name == "r" && (x.invalid.isNone && x.targets.all fun l => l == .path (B "x"))) = true := by
  decide +kernel

theorem ending_stands : CaptureJoins.standsAt (ending 2) 2 = true := by decide +kernel

/-- The last edge has its capture evidence, and the history before it still
gives `r` the path that the last row replaces. -/
theorem finished {b : Body T} {reads : Nat → ActId → List (Nat × Nat)}
    (s : Supply endingProgram ending (fun _ => .strand []) 3 b reads) :
    ∃ val tracks vs, Covered endingProgram ending (fun _ => .strand []) 3 b reads val tracks vs 2 ∧
      CapturesKeptOn rebind {} cells rebind.pr rebind.prog endingProgram.nodeOf val (ending 2) (ending 3) (.strand []) ∧
      (∃ x : Holder T, x.name = "r" ∧ tracks 2 ([], 0) x (.path (B "x"))) ∧
      ∃ t ≤ 2, tracks 2 ([], 0) = tracks t ([], 0) ∧
        DeliveredAt endingProgram ending (fun _ => .strand []) b tracks vs ([], 0) t := by
  obtain ⟨val, tracks, vs, k, h⟩ := s.covered
  have stop : (ending 3).ended.isSome = true := by decide +kernel
  have near := h.last
  have before : k ≠ 3 := by
    rintro rfl
    rw [h.live] at stop
    cases stop
  obtain rfl : k = 2 := by omega
  refine ⟨val, tracks, vs, h, h.inputs.kept 2 (by decide), ?_, h.cut.delivered _ 2 (Nat.le_refl 2)⟩
  obtain ⟨st, f, here⟩ := CaptureJoins.stands ending_stands
  obtain ⟨q, state, some_⟩ := (Option.any_eq_true _ _).1 names_x
  obtain ⟨x, mem, good⟩ := List.any_eq_true.1 some_
  obtain ⟨name, rest⟩ := Bool.and_eq_true_iff.1 good
  obtain ⟨valid, only⟩ := Bool.and_eq_true_iff.1 rest
  unfold lastNode at state
  obtain ⟨c, decl, state⟩ := Option.bind_eq_some_iff.1 state
  obtain ⟨o, look, same⟩ := Option.bind_eq_some_iff.1 state
  have ins : (analyzeBody endingProgram.tc (endingProgram.pr 0) c).pass.ins[2]? = some (some q) :=
    look.trans (congrArg some same)
  obtain ⟨G, paths, _⟩ := h.cut.path (Nat.le_refl 2) here.found here.speaks
    (fn := 0) (j := 2) (c := c) (by rw [here.point]; rfl) decl ins
  obtain ⟨w, wit, track⟩ := paths.selected x mem (by simpa using valid)
  have place : w.loc = .path (B "x") := by simpa using List.all_eq_true.1 only w.loc wit.1.2.2.1
  have act : f.readAct = ([], 0) := here.act
  rw [act, place] at track
  exact ⟨x, by simpa using name, track⟩

end Ending

/-! ## Two orders that reach one machine -/

section Orders

open Kernel.ArrivalValues

/-- Each order has an assignment of its own. -/
theorem eachOrder {Ty : Type} [PointReading Probe.Pt] [DecidableEq Ty] {Q : Realized Probe.Script Probe.Pt Ty}
    {b : Body Ty} {reads : Bool → Nat → ActId → List (Nat × Nat)}
    (s : ∀ first, Supply Q (turn first) (fun i => .strand (order first i)) 3 b (reads first)) (first : Bool) :
    ∃ val tracks vs k, Covered Q (turn first) (fun i => .strand (order first i)) 3 b (reads first) val tracks vs k :=
  (s first).covered

/-- Assignments of two prefixes may differ at a machine both reach, so none is
asked to serve every execution. `sameEnd` runs such a pair. -/
theorem differ {C P : Type} [Code C P] {c : C} {env : Env} {ms ms' : Nat → Machine P} {ss ss' : Nat → StepSource}
    {N N' : Nat} (path : SelectedPrefix c env ms ss N) (path' : SelectedPrefix c env ms' ss' N')
    (meet : ms N = ms' N') : ∃ v w : Machine P → Frame P → Valuation,
      (∀ i ≤ N, v (ms i) = fun _ _ => 1) ∧ (∀ i ≤ N', w (ms' i) = fun _ _ => 0) ∧ v (ms N) ≠ w (ms N) := by
  have left := fun i (hi : i ≤ N) => valuation_at path.run hi (fun _ _ _ => 1) (fun _ _ _ => 0)
  have right := fun i (hi : i ≤ N') => valuation_at path'.run hi (fun _ _ _ => 0) (fun _ _ _ => 0)
  refine ⟨_, _, left, right, ?_⟩
  intro same
  have one := left N (Nat.le_refl N)
  have zero := right N' (Nat.le_refl N')
  rw [← meet] at zero
  have equal := one.symm.trans (same.trans zero)
  have bad : (1 : Nat) = 0 := congrFun (congrFun equal (StartState.frame c)) (.at 0)
  cases bad

end Orders

/-! ## The two sides composed at one turn -/

section Composed

open JointInduction PrefixInduction ReadyArrivalsProof CallProof StateProof

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart}
  {received : start.Formed} {w : Witness R}
  {atNode : Nat → Nat → Option (State (R.setting src))} {heads : Nat → Nat → Option String}
  {sites : ArrivalValues.ReaderSites R src w.nodeOf.node atNode heads}
  {ms : Nat → Machine SourcePt} {ss : Nat → StepSource} {N i : Nat} {b : Body R.BodyTy}
  {reads : Nat → ActId → List (Nat × Nat)}
  {B : ∀ val, ReaderCalls (w.withValues val) src start received}
  {tracks : Nat → ActId → Holder R.BodyTy → Loc R.BodyTy → Prop} {vs : Nat → ActId → Valuation}
  {val : Machine SourcePt → Frame SourcePt → Valuation}

/-- At any turn, one after a loop's head included, the walks give the inputs
the prefix theorem asks there. The ownership inputs are of earlier turns, and
no premise is an answer or a reached row of this one. -/
theorem composed (h : WalkPrefix env sites B ms ss N b reads) (lt : i < N)
    (cut : Cut (w.realized src env start received) ms ss b reads i tracks vs) (held : Assigns val ms vs i)
    (own : ((w.withValues val).realized src env start received).InputsOn ms ss i) :
    ((w.withValues val).realized src env start received).TurnInputs (ms i) :=
  h.readPrefix.supply.turns i lt tracks vs cut val held own

/-- The same walks give the whole prefix its one assignment. -/
theorem composedPrefix (h : WalkPrefix env sites B ms ss N b reads) :
    ∃ val tracks vs k, ((w.withValues val).realized src env start received).InputsOn ms ss N ∧
      Covered (w.realized src env start received) ms ss N b reads val tracks vs k :=
  h.readPrefix.covered

end Composed

#print axioms wholePrefix
#print axioms changed
#print axioms caller_keeps
#print axioms join_keeps
#print axioms retry_keeps
#print axioms caller_changed
#print axioms finished
#print axioms differ
#print axioms composed
#print axioms composedPrefix

end CapturePrefixes
