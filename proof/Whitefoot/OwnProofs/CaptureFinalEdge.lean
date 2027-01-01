module

public import Whitefoot.OwnProofs.CaptureTerminalInput
public import Whitefoot.OwnProofs.CaptureFrames
public import Whitefoot.CallProof.ExecutionEnd
public import Whitefoot.ConcurrencyProof.HeldLive

/-! # Closing a chosen prefix without requiring another input account -/

@[expose] public section


namespace Kernel.CaptureArrival

open CapturePrefix ReadyArrivalsProof

variable {C P Ty : Type} [Code C P] {m n : Machine P} {src : StepSource}

private theorem final_stacks {c : C} {env : Env}
    (step : stepAt c env m src = some n) (live : m.ended = none) (ended : n.ended ≠ none) :
    n.strands = m.strands := by
  rcases endsOnlyByItsSource C P c env m n src step live ended with
    rfl | ⟨s, fs, ctl, rfl, ⟨st, f, store, evs, look, pending, mode, frames, exec⟩, how⟩
  · exact HeldLive.terminateStrands step
  obtain ⟨stamp, windows, u, e, control, eq⟩ :=
    ReplaySteps.rowNextOfWith (show stepBy c env m s = some n from step) look pending mode frames exec
  rw [eq]
  show u.strands = m.strands
  refine Eq.trans ?_ (ReplaySteps.stamped_strands m st.id store evs stamp)
  rcases how with ⟨root, rfl, results, rfl⟩ | ⟨fn, args, status, dest, rfl⟩
  · have empty : st.id = [] := (ReplaySteps.foundId look).trans root
    rw [empty]
    simp only [applyControl, empty, List.isEmpty_nil, Bool.and_self, ↓reduceIte] at control
    split at control
    · cases control
    · cases control
      rw [Machine.emit_strands]
  · simp only [applyControl] at control
    split at control
    · cases control
    · cases control
      rw [Strands.setCounts_strands, Machine.emit_strands]

variable [PointReading P] [DecidableEq Ty] {own : Realized C P Ty}
  {tracks : ActId → Holder Ty → Loc Ty → Prop} {reads : ActId → List (Nat × Nat)}
  {old : ActId → Valuation}

omit [DecidableEq Ty] in
/-- A top and a lower caller cannot ask for different readings of one
activation. The stack and its uniqueness are those before the last row. -/
private theorem same_speaker (free : own.MemberFree)
    (reach : Reaches own.code own.env (Machine.start own.code) m)
    {s t : StrandId} {st y : Strand P} {f g : Frame P}
    (left : m.strand? s = some st) (right : m.strand? t = some y)
    (hf : f ∈ speakers st.frames) (hg : g ∈ speakers y.frames)
    (eq : f.readAct = g.readAct) : st = y ∧ f = g ∧
      ∀ rest, speakers st.frames = f :: rest → g ∉ rest := by
  have plain := free.stack reach left
  have other := free.stack reach right
  rw [speakers_plain plain] at hf ⊢
  rw [speakers_plain other] at hg
  have acts := (plain f hf).symm.trans (eq.trans (other g hg))
  have origins := (StrandOrigins.homes reach _ _ left f hf).symm.trans
    ((congrArg Prod.fst acts).trans (StrandOrigins.homes reach _ _ right g hg))
  obtain rfl := StrandOrigins.originsApart reach left right hf hg origins
  have same := Option.some.inj (left.symm.trans right)
  subst y
  have nd : (st.frames.map Frame.act).Nodup :=
    (List.nodup_append.mp (StrandOrigins.everyone reach _ _ left).nodup).1
  refine ⟨rfl, ?_, ?_⟩
  · have flat : ∀ fs : List (Frame P), fs.flatMap (fun h => [h.act]) = fs.map Frame.act := by
      intro fs
      induction fs with
      | nil => rfl
      | cons h fs ih => simp only [List.flatMap_cons, List.singleton_append, List.map_cons, ih]
    rw [← flat] at nd
    exact flatMap_member_unique nd hf hg (x := f.act) List.mem_cons_self (List.mem_singleton.mpr acts)
  · intro rest stack mem
    rw [stack, List.map_cons, List.nodup_cons] at nd
    exact nd.1 (List.mem_map.mpr ⟨g, mem, acts.symm⟩)

def FinalAt (own : Realized C P Ty) (m n : Machine P) (act : ActId)
    (old v : Valuation) : Prop :=
  ∀ t st f rest, m.strand? t = some st → speakers st.frames = f :: rest → f.readAct = act →
    ∀ fn j b a, own.nodeOf.stateNode f.point = some (fn, j) → own.prog[fn]? = some b →
      (analyzeBody own.tc (own.pr fn) b).pass.ins[j]? = some (some a) →
      CapturesCarried own.tc (reboundAt b j) a old v n.store act ∧
      HeaderLayouts own.tc b (reboundAt b j) a v n.store
        (stackRootTy own.prog own.nodeOf (readFrames own.nodeOf st.frames) n.store) act

private theorem final_at (free : own.MemberFree)
    (reach : Reaches own.code own.env (Machine.start own.code) m)
    (shape : ∀ (fn : Nat) (b : Body Ty), own.prog[fn]? = some b → CaptureFresh.sourceShape b = true)
    (ordinary : ∀ (fn : Nat) (b : Body Ty), own.prog[fn]? = some b →
      CaptureFresh.ordinaryTargets own.tc (own.pr fn) b = true)
    (accounts : ∀ act, Account own m act (tracks act) (reads act) (old act))
    (act : ActId) :
    ∃ v, FinalAt own m n act (old act) v ∧
      ∀ t st head rest g, m.strand? t = some st → speakers st.frames = head :: rest →
        g ∈ rest → g.readAct = act → v = old act := by
  classical
  by_cases asks : ∃ t st f rest fn j b a, m.strand? t = some st ∧ speakers st.frames = f :: rest ∧
      f.readAct = act ∧ own.nodeOf.stateNode f.point = some (fn, j) ∧ own.prog[fn]? = some b ∧
      (analyzeBody own.tc (own.pr fn) b).pass.ins[j]? = some (some a)
  · obtain ⟨t, st, f, rest, fn, j, b, a, look, stack, same, point, body, state⟩ := asks
    have top : f ∈ speakers st.frames := by rw [stack]; exact List.mem_cons_self
    obtain ⟨_, paths⟩ := (accounts act).paths t st f look top same fn j b a point body state
    obtain ⟨v, result⟩ := terminal_input (shape fn b body) (ordinary fn b body) state paths.good (old act) n.store
      (stackRootTy own.prog own.nodeOf (readFrames own.nodeOf st.frames) n.store) act
    refine ⟨v, ?_, ?_⟩
    · intro u y g tail found frames eq i k c d pos decl ins
      have mem : g ∈ speakers y.frames := by rw [frames]; exact List.mem_cons_self
      obtain ⟨rfl, rfl, _⟩ := same_speaker free reach look found top mem (same.trans eq.symm)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (pos.symm.trans point))
      obtain rfl := Option.some.inj (decl.symm.trans body)
      obtain rfl := Option.some.inj (Option.some.inj (ins.symm.trans state))
      exact result
    · intro u y head tail g found frames mem eq
      have lower : g ∈ speakers y.frames := by rw [frames]; exact List.mem_cons_of_mem _ mem
      obtain ⟨rfl, _, apart⟩ := same_speaker free reach look found top lower (same.trans eq.symm)
      have tails := (List.cons.inj (stack.symm.trans frames)).2
      exact (apart rest stack (tails.symm ▸ mem)).elim
  · refine ⟨old act, ?_, fun _ _ _ _ _ _ _ _ _ => rfl⟩
    intro t st f rest found frames eq fn j b a point body state
    exact (asks ⟨t, st, f, rest, fn, j, b, a, found, frames, eq, point, body, state⟩).elim

/-- An ending row supplies the capture judgment at its actual last store.
The caller installs the final values only at this turn. -/
theorem final_edge (free : own.MemberFree)
    (reach : Reaches own.code own.env (Machine.start own.code) m)
    (shape : ∀ (fn : Nat) (b : Body Ty), own.prog[fn]? = some b → CaptureFresh.sourceShape b = true)
    (ordinary : ∀ (fn : Nat) (b : Body Ty), own.prog[fn]? = some b →
      CaptureFresh.ordinaryTargets own.tc (own.pr fn) b = true)
    (accounts : ∀ act, Account own m act (tracks act) (reads act) (old act))
    (step : stepAt own.code own.env m src = some n) (live : m.ended = none) (ended : n.ended ≠ none) :
    ∃ next : ActId → Valuation, ∀ val : Machine P → Frame P → Valuation,
      (∀ f, val m f = old f.readAct) → (∀ f, val n f = next f.readAct) →
      CapturesKeptOn own.code own.env own.tc own.pr own.prog own.nodeOf val m n src := by
  have stacks := final_stacks step live ended
  by_cases terminal : src = .terminate
  · refine ⟨old, ?_⟩
    intro val before after t u st y f g reach' none ne
    exact (ne terminal).elim
  have pick := final_at (n := n) free reach shape ordinary accounts
  refine ⟨fun act => (pick act).choose, ?_⟩
  intro val before after t u st y f g _ _ _ _ left mem right eq
  unfold Machine.strand? at right
  rw [stacks] at right
  have chosen := (pick g.readAct).choose_spec
  refine ⟨?_, ?_, ?_⟩
  · intro rest frames fn j b a point body state
    rw [before, after, ← eq]
    exact chosen.1 u y g rest right frames rfl fn j b a point body state
  · intro rest head tail first frames below
    have lower : g ∈ speakers y.frames := by rw [frames]; exact List.mem_cons_of_mem _ below
    obtain ⟨rfl, _, apart⟩ := same_speaker free reach left right mem lower eq.symm
    have tails := (List.cons.inj (first.symm.trans frames)).2
    exact (apart rest first (tails.symm ▸ below)).elim
  · intro _ _ head tail _ _ frames below
    rw [before, after, ← eq]
    exact chosen.2 u y head tail g right frames below rfl

/-- The final valuation agrees with the live prefix at every earlier
machine. In particular earlier capture proofs see both endpoints unchanged. -/
theorem Chosen.finish {ms : Nat → Machine P} {ss : Nat → StepSource} {k : Nat}
    {origins : Nat → ActId → Holder Ty → Loc Ty → Prop}
    {operands : Nat → ActId → List (Nat × Nat)} {vs : Nat → ActId → Valuation}
    (chosen : Chosen own ms ss origins operands k vs)
    (run : RunTo own.code own.env ms k) (free : own.MemberFree)
    (shape : ∀ (fn : Nat) (b : Body Ty), own.prog[fn]? = some b → CaptureFresh.sourceShape b = true)
    (ordinary : ∀ (fn : Nat) (b : Body Ty), own.prog[fn]? = some b →
      CaptureFresh.ordinaryTargets own.tc (own.pr fn) b = true)
    (step : stepAt own.code own.env (ms k) (ss k) = some (ms (k+1)))
    (live : (ms k).ended = none) (ended : (ms (k+1)).ended ≠ none)
    (outside : Machine P → Frame P → Valuation) :
    ∃ val : Machine P → Frame P → Valuation,
      (∀ i ≤ k, val (ms i) = fun f => vs i f.readAct) ∧
      (∀ i ≤ k, CapturesKeptOn own.code own.env own.tc own.pr own.prog own.nodeOf val
        (ms i) (ms (i+1)) (ss i)) ∧
      ∀ src, stepAt own.code own.env (ms (k+1)) src = none := by
  have reach := execution_reaches (PrefixInduction.actual run) _ _ (fromStart_last _ _)
  obtain ⟨next, last⟩ := final_edge free reach shape ordinary (chosen.accounts k (Nat.le_refl _)) step live ended
  have full : RunTo own.code own.env ms (k+1) := by
    refine ⟨run.1, ?_⟩
    intro i hi
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | lt
    · exact ⟨_, step⟩
    · exact run.2 i lt
  let values := fun i (f : Frame P) => if i ≤ k then vs i f.readAct else next f.readAct
  let val := valuation ms (k+1) values outside
  have earlier (i) (hi : i ≤ k) : val (ms i) = fun f => vs i f.readAct := by
    rw [show val (ms i) = values i from valuation_at full (Nat.le_succ_of_le hi) values outside]
    funext f
    exact ite_eq_left hi
  refine ⟨val, earlier, ?_, ExecutionEnd.final (Option.isSome_iff_ne_none.mpr ended)⟩
  intro i hi
  rcases Nat.eq_or_lt_of_le hi with rfl | lt
  · refine last val (congrFun (earlier _ (Nat.le_refl _))) ?_
    intro f
    exact (congrFun (valuation_at full (Nat.le_refl _) values outside) f).trans
      (ite_eq_right (Nat.not_succ_le_self _))
  · have kept := chosen.captures ordinary run outside i lt
    intro t u st y f g
    specialize kept t u st y f g
    rw [valuation_at run hi, valuation_at run (i := i+1) lt] at kept
    rw [earlier i hi, earlier (i+1) lt]
    exact kept

end Kernel.CaptureArrival
