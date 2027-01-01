module

public import Whitefoot.SafetyProof.PrefixInduction
public import Whitefoot.ViewsAgree

/-! # One valuation for both views of a selected execution prefix -/

@[expose] public section


namespace Kernel.CapturePrefix

open ReadyArrivalsProof

variable {C P : Type} [Code C P] {c : C} {env : Env}

private theorem taken_grows {ms : Nat → Machine P} {n : Nat} (run : RunTo c env ms n) :
    ∀ j ≤ n, ∀ i < j, (ms i).taken < (ms j).taken := by
  have inc (j) (hj : j < n) : (ms j).taken < (ms (j + 1)).taken := by
    obtain ⟨src, step⟩ := run.2 j hj
    have earlier : RunTo c env ms j := ⟨run.1, fun k hk => run.2 k (Nat.lt_trans hk hj)⟩
    exact StrandSteps.taken_lt
      (execution_reaches (PrefixInduction.actual earlier) _ _ (fromStart_last _ _)) step
  intro j
  induction j with
  | zero => intro _ i hi; omega
  | succ j ih =>
    intro hj i hi
    have step := inc j hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | rfl
    · exact Nat.lt_trans (ih (by omega) i h) step
    · exact step

/-- Use the indexed values on this execution, and a common extension
elsewhere. Distinct executions may give the same machine different values. -/
noncomputable def valuation (ms : Nat → Machine P) (n : Nat) (values : Nat → Frame P → Valuation)
    (outside : Machine P → Frame P → Valuation) (m : Machine P) : Frame P → Valuation := by
  classical
  exact if ∃ i, i ≤ n ∧ ms i = m then
    values (Classical.epsilon fun i => i ≤ n ∧ ms i = m)
  else outside m

private theorem valuation_of_growth {ms : Nat → Machine P} {n i : Nat}
    (grows : ∀ j ≤ n, ∀ k < j, (ms k).taken < (ms j).taken)
    (hi : i ≤ n) (values : Nat → Frame P → Valuation) (outside : Machine P → Frame P → Valuation) :
    valuation ms n values outside (ms i) = values i := by
  classical
  have ex : ∃ j, j ≤ n ∧ ms j = ms i := ⟨i, hi, rfl⟩
  have unique (j) (hj : j ≤ n) (same : ms j = ms i) : j = i := by
    rcases Nat.lt_trichotomy j i with h | h | h
    · exact False.elim ((Nat.ne_of_lt (grows i hi j h)) (congrArg Machine.taken same))
    · exact h
    · exact False.elim ((Nat.ne_of_lt (grows j hj i h)) (congrArg Machine.taken same.symm))
  have found := Classical.epsilon_spec ex
  simp only [valuation, ite_eq_left ex, unique _ found.1 found.2]

theorem valuation_at {ms : Nat → Machine P} {n i : Nat} (run : RunTo c env ms n)
    (hi : i ≤ n) (values : Nat → Frame P → Valuation) (outside : Machine P → Frame P → Valuation) :
    valuation ms n values outside (ms i) = values i := by
  exact valuation_of_growth (taken_grows run) hi values outside

/-- Restricting to an earlier prefix preserves the whole function of the
frame at every turn retained by that prefix. -/
theorem valuation_restrict {ms : Nat → Machine P} {n k i : Nat} (run : RunTo c env ms n)
    (hk : k ≤ n) (hi : i ≤ k) (values : Nat → Frame P → Valuation)
    (outside : Machine P → Frame P → Valuation) :
    valuation ms n values outside (ms i) = valuation ms k values outside (ms i) := by
  have initial : RunTo c env ms k := ⟨run.1, fun j hj => run.2 j (Nat.lt_of_lt_of_le hj hk)⟩
  exact (valuation_at run (Nat.le_trans hi hk) values outside).trans
    (valuation_at initial hi values outside).symm

section Projected

variable {Ty : Type} {S : SeqRun C P Ty} {ms : Nat → Machine P} {n : Nat}

/-- The source and both machines belong to one occurrence of the edge. -/
def traceEdges (qs : Nat → Machine P) (src : Nat → StepSource) (limit : Nat)
    (a : Machine P) (t : StepSource) (b : Machine P) : Prop :=
  ∃ i < limit, a = qs i ∧ t = src i ∧ b = qs (i + 1)

variable {src : Nat → StepSource}

omit [Code C P] in
theorem tracePath (edges : S.Goes = traceEdges ms src n) {i j : Nat} (le : i ≤ j) (bound : j ≤ n) :
    S.Passes (ms i) (ms j) := by
  induction j with
  | zero =>
    have eq : i = 0 := by omega
    subst i
    exact .refl _
  | succ j ih =>
    rcases Nat.lt_or_eq_of_le le with lt | rfl
    · have path : StepPath S.Goes (ms i) (ms j) := ih (Nat.le_of_lt_succ lt) (Nat.le_of_succ_le bound)
      apply path.tail (src := src j)
      rw [edges]
      exact ⟨j, bound, rfl, rfl, rfl⟩
    · exact .refl _

omit [Code C P] in
private theorem traceEnd (edges : S.Goes = traceEdges ms src n) {a b : Machine P}
    (first : ∃ i ≤ n, a = ms i) (path : S.Passes a b) : ∃ j ≤ n, b = ms j := by
  change StepPath S.Goes a b at path
  induction path with
  | refl => exact first
  | step _ _ _ _ step _ ih =>
    rw [edges] at step
    obtain ⟨i, lt, _, _, eq⟩ := step
    exact ih ⟨i + 1, lt, eq⟩

/-- Check the run on the finite history. A nonmoving strand in the
middle of a split step is witnessed on this same history. -/
theorem traceSound (edges : S.Goes = traceEdges ms src n)
    (first : ms 0 = Machine.start S.code) (order : S.order.Lawful) (idle : S.Idles)
    (homes : ∀ i ≤ n, ∀ x ∈ (ms i).strands, S.order.home x.id = x.id)
    (tails : ∀ i ≤ n, S.Calm (ms i) → (ms i).ended = none →
      ∀ s st, (ms i).strand? s = some st → st.pending = [] → st.mode = .run →
        ∀ f rest, st.frames = f :: rest → S.order.home f.origin = S.order.home f.act.1 →
          ∀ u es entry args rel, S.result (ms i) st f = .ok u es (.tail entry args rel) → f.origin = f.act.1)
    (split : ∀ i ≤ n, S.Calm (ms i) ∨
      ((ms i).exhausted S.env = true ∧
       ∀ s st, (ms i).strand? s = some st → ∀ f rest, st.frames = f :: rest → S.idle f.point = false →
         ∃ j ≤ i, S.Calm (ms j) ∧ (ms j).ended = none ∧ (ms j).strand? s = some st))
    (steps : ∀ i < n, S.Steps (ms i) (src i) (ms (i + 1))) : S.Sound := by
  have initial : ∃ i ≤ n, Machine.start S.code = ms i := ⟨0, Nat.zero_le _, first.symm⟩
  refine ⟨⟨order, idle, ?_⟩, ?_⟩
  · intro m path
    obtain ⟨i, hi, rfl⟩ := traceEnd edges initial path
    exact tails i hi
  intro m path
  refine ⟨?_, ?_⟩
  · obtain ⟨i, hi, rfl⟩ := traceEnd edges initial path
    refine ⟨homes i hi, ?_⟩
    rcases split i hi with calm | ⟨spent, earlier⟩
    · exact .inl calm
    refine .inr ⟨spent, ?_⟩
    intro s st found f rest stack active
    obtain ⟨j, le, saved⟩ := earlier s st found f rest stack active
    refine ⟨ms j, ?_, tracePath edges le hi, saved⟩
    rw [← first]
    exact tracePath edges (Nat.zero_le _) (Nat.le_trans le hi)
  · intro t b step
    rw [edges] at step
    obtain ⟨i, hi, rfl, rfl, rfl⟩ := step
    exact steps i hi

#print axioms traceSound

theorem projected_growth (start : S.At (ms 0))
    (goes : ∀ i < n, ∃ src, S.Goes (ms i) src (ms (i + 1))) :
    ∀ j ≤ n, ∀ i < j, (ms i).taken < (ms j).taken := by
  have reach (i) (hi : i ≤ n) : S.At (ms i) := by
    induction i with
    | zero => exact start
    | succ i ih =>
      obtain ⟨_, step⟩ := goes i hi
      exact (ih (Nat.le_of_succ_le hi)).tail step
  intro j hj
  induction j with
  | zero => intro i hi; omega
  | succ j ih =>
    intro i hi
    obtain ⟨_, step⟩ := goes j hj
    have more := (reach j (Nat.le_of_succ_le hj)).taken_lt step
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt | rfl
    · exact Nat.lt_trans (ih (Nat.le_of_succ_le hj) i lt) more
    · exact more

private theorem indexBefore (start : S.At (ms 0))
    (goes : ∀ i < n, ∃ src, S.Goes (ms i) src (ms (i + 1)))
    {k i : Nat} {u : Machine P} (before : S.StrictlyBefore (ms k) u)
    (hi : i < n) (eq : u = ms i) : i < k := by
  obtain ⟨atU, v, src, step, path⟩ := before
  have grows : ∀ a b, S.At a → S.Passes a b → a.taken ≤ b.taken := by
    intro a b atA passed
    change StepPath S.Goes a b at passed
    induction passed with
    | refl => exact Nat.le_refl _
    | step _ _ _ _ first _ ih =>
      exact Nat.le_trans (Nat.le_of_lt (atA.taken_lt first)) (ih (atA.tail first))
  have less := Nat.lt_of_lt_of_le (atU.taken_lt step) (grows v _ (atU.tail step) path)
  rw [eq] at less
  rcases Nat.lt_trichotomy i k with lt | same | later
  · exact lt
  · exact False.elim (Nat.ne_of_lt less (congrArg (fun j => (ms j).taken) same))
  · exact False.elim (Nat.lt_asymm less (projected_growth start goes i (Nat.le_of_lt hi) k later))

/-- A path to a cut cannot use an edge from that cut or a later one. -/
theorem projected_before (start : S.At (ms 0))
    (goes : ∀ i < n, ∃ src, S.Goes (ms i) src (ms (i + 1)))
    (indexed : ∀ a src b, S.Goes a src b → ∃ i < n, a = ms i ∧ b = ms (i + 1))
    {k : Nat} {u : Machine P} (before : S.StrictlyBefore (ms k) u) :
    ∃ i < k, u = ms i := by
  obtain ⟨v, t, step, _⟩ := before.2
  obtain ⟨i, hi, eq, _⟩ := indexed u t v step
  exact ⟨i, indexBefore start goes before hi eq, eq⟩

/-- Keep the source of the actual step, including when it is a shift. -/
theorem traceCrossed (start : S.At (ms 0)) (edges : S.Goes = traceEdges ms src n)
    {k : Nat} (cut : k ≤ n) {a b : Machine P} {t : StepSource} :
    S.Crossed (ms k) a t b ↔ traceEdges ms src k a t b := by
  constructor
  · rintro ⟨reach, step, rest⟩
    have before : S.StrictlyBefore (ms k) a := ⟨reach, b, t, step, rest⟩
    rw [edges] at step
    obtain ⟨i, hi, ha, ht, hb⟩ := step
    refine ⟨i, indexBefore start ?_ before hi ha, ha, ht, hb⟩
    rw [edges]
    exact fun j hj => ⟨src j, j, hj, rfl, rfl, rfl⟩
  · rintro ⟨i, hi, rfl, rfl, rfl⟩
    have lt := Nat.lt_of_lt_of_le hi cut
    refine ⟨⟨start.1, start.2.trans (tracePath edges (Nat.zero_le _) (Nat.le_of_lt lt))⟩,
      ?_, tracePath edges (i := i + 1) hi cut⟩
    rw [edges]
    exact ⟨i, lt, rfl, rfl, rfl⟩

theorem traceBefore (start : S.At (ms 0)) (edges : S.Goes = traceEdges ms src n)
    {k : Nat} (cut : k ≤ n) {u : Machine P} :
    S.StrictlyBefore (ms k) u ↔ ∃ i < k, u = ms i := by
  constructor
  · rintro ⟨reach, v, t, step, rest⟩
    obtain ⟨i, lt, eq, _, _⟩ := (traceCrossed start edges cut (a := u) (t := t) (b := v)).mp
      ⟨reach, step, rest⟩
    exact ⟨i, lt, eq⟩
  · rintro ⟨i, lt, rfl⟩
    have hit : S.Crossed (ms k) (ms i) (src i) (ms (i + 1)) :=
      (traceCrossed start edges cut).mpr ⟨i, lt, rfl, rfl, rfl⟩
    exact ⟨hit.1, ms (i + 1), src i, hit.2⟩

theorem traceUpTo (start : S.At (ms 0)) (edges : S.Goes = traceEdges ms src n)
    {k : Nat} (cut : k ≤ n) {u : Machine P} :
    S.UpTo (ms k) u ↔ ∃ i ≤ k, u = ms i := by
  constructor
  · rintro (earlier | ⟨_, eq⟩)
    · obtain ⟨i, lt, eq⟩ := (traceBefore start edges cut).mp earlier
      exact ⟨i, Nat.le_of_lt lt, eq⟩
    · exact ⟨k, Nat.le_refl _, eq⟩
  · rintro ⟨i, le, eq⟩
    rcases Nat.lt_or_eq_of_le le with lt | rfl
    · exact .inl ((traceBefore start edges cut).mpr ⟨i, lt, eq⟩)
    · exact .inr ⟨trivial, eq⟩

#print axioms traceCrossed
#print axioms traceUpTo
#print axioms projected_before

/-- A projection may shift between machine steps. Use the run's own edges. -/
theorem projected_at (start : S.At (ms 0))
    (goes : ∀ i < n, ∃ src, S.Goes (ms i) src (ms (i + 1)))
    (values : Nat → Frame P → Valuation) :
    ∀ k ≤ n, ∀ i ≤ k,
      ({ S with val := valuation ms k values S.val } : SeqRun C P Ty).val (ms i) = values i := by
  classical
  have grows := projected_growth start goes
  intro k hk i hi
  exact valuation_of_growth (n := k) (ms := ms)
    (fun j hj => grows j (Nat.le_trans hj hk)) hi values S.val

/-- Include every occurrence of a frame, even on an unselected strand. -/
theorem projected_values (start : S.At (ms 0))
    (goes : ∀ i < n, ∃ src, S.Goes (ms i) src (ms (i + 1)))
    (need : Nat → Frame P → Valuation → Prop)
    (agree : ∀ i ≤ n, ∀ g a b, need i g a → need i g b → a = b) :
    ∃ values : Nat → Frame P → Valuation, ∀ k ≤ n, ∀ i ≤ k, ∀ g a, need i g a →
      ({ S with val := valuation ms k values S.val } : SeqRun C P Ty).val (ms i) g = a := by
  classical
  let values := fun i g => if h : ∃ a, need i g a then Classical.choose h else S.val (ms i) g
  refine ⟨values, ?_⟩
  intro k hk i hi g a ha
  rw [projected_at start goes values k hk i hi]
  have ex : ∃ b, need i g b := ⟨a, ha⟩
  simp only [values, dite_eq_left ex]
  exact agree i (Nat.le_trans hi hk) g _ a (Classical.choose_spec ex) ha

#print axioms projected_at
#print axioms projected_values

end Projected

section Waiting

variable [PointReading P]

/-- The machines themselves identify suspended callers, including the
innermost activation while its host call is outstanding. -/
def waitingActs (m : Machine P) : List ActId :=
  m.strands.flatMap fun st =>
    ((speakers st.frames).drop 1).map Frame.readAct ++
      match st.mode with
      | .host .. => (speakers st.frames).head?.toList.map Frame.readAct
      | _ => []

theorem waiting_below {m : Machine P} {st : Strand P} {s : StrandId} {g f : Frame P}
    {rest : List (Frame P)} (strand : m.strand? s = some st) (stack : speakers st.frames = f :: rest)
    (member : g ∈ rest) : g.readAct ∈ waitingActs m := by
  apply List.mem_flatMap.mpr
  refine ⟨st, List.mem_of_find?_eq_some strand, ?_⟩
  apply List.mem_append_left
  rw [stack]
  exact List.mem_map.mpr ⟨g, member, rfl⟩

theorem waiting_host {m : Machine P} {st : Strand P} {s : StrandId} {f : Frame P}
    {rest : List (Frame P)} {call : Nat} {dest : Place} {writes : List Place}
    {resume : P} {produced : Option Held} (strand : m.strand? s = some st)
    (stack : speakers st.frames = f :: rest) (host : st.mode = .host call dest writes resume produced) :
    f.readAct ∈ waitingActs m := by
  apply List.mem_flatMap.mpr
  refine ⟨st, List.mem_of_find?_eq_some strand, ?_⟩
  rw [host, stack]
  exact List.mem_append_right _ (by simp)

/-- A caller receives its continuation valuation on the edge into a wait.
While it keeps waiting, the whole function is copied from the preceding
turn, including identities that none of its current paths reads. -/
def nextValues (m m' : Machine P) (old renewed : ActId → Valuation) (act : ActId) : Valuation :=
  if (waitingActs m).contains act && (waitingActs m').contains act then old act else renewed act

theorem nextValues_wait {m m' : Machine P} {old renewed : ActId → Valuation} {act : ActId}
    (before : act ∈ waitingActs m) (after : act ∈ waitingActs m') :
    nextValues m m' old renewed act = old act := by
  simp [nextValues, before, after]

theorem nextValues_renew {m m' : Machine P} {old renewed : ActId → Valuation} {act : ActId}
    (change : act ∉ waitingActs m ∨ act ∉ waitingActs m') :
    nextValues m m' old renewed act = renewed act := by
  rcases change with before | after
  · simp [nextValues, before]
  · simp [nextValues, after]

/-- Indexed values consult the earlier update and the two machines of
each executed edge. A prefix ending at turn zero has the initial values. -/
def valuesAlong (ms : Nat → Machine P) (initial : ActId → Valuation)
    (renew : Nat → (ActId → Valuation) → ActId → Valuation) : Nat → ActId → Valuation
  | 0 => initial
  | i + 1 =>
    let old := valuesAlong ms initial renew i
    nextValues (ms i) (ms (i + 1)) old (renew i old)

omit [Code C P] in
/-- Lift the stack's uninterrupted-wait rule to the shared valuation. -/
theorem waiting_values {m m' : Machine P} {old renewed : ActId → Valuation} {s s' : StrandId}
    {st st' : Strand P} {f f' g g' : Frame P} {rest rest' : List (Frame P)}
    (before : m.strand? s = some st) (after : m'.strand? s' = some st')
    (stack : speakers st.frames = f :: rest) (stack' : speakers st'.frames = f' :: rest')
    (older : g ∈ rest) (older' : g' ∈ rest') (same : g'.readAct = g.readAct) :
    nextValues m m' old renewed g'.readAct = old g.readAct := by
  have atPrior : g'.readAct ∈ waitingActs m := by
    rw [same]
    exact waiting_below before stack older
  rw [nextValues_wait atPrior (waiting_below after stack' older'), same]

end Waiting

omit [Code C P] in
/-- The program reading supplies the correspondences of nodes and linked points.
Both views use the same function on this prefix and on its extension. -/
theorem views_agree {Ty : Type} (own : Realized C P Ty) (calls : Realization Ty P) (vm : ViewMap)
    (ownToCall : ∀ pt fn j, own.nodeOf pt = some (fn, j) → calls.site pt = some (vm.name fn, vm.node fn j))
    (callToOwn : ∀ pt name i, calls.site pt = some (name, i) → ∃ fn j, own.nodeOf pt = some (fn, j))
    (supplied : ∀ pt a, own.nodeOf.supplied pt = some a →
      own.nodeOf pt = none ∧ calls.supplied pt = some (vm.name a.fn) ∧
        (a.entry = true ↔ calls.entry (vm.name a.fn) = some pt))
    (marked : ∀ pt name, calls.supplied pt = some name → ∃ a, own.nodeOf.supplied pt = some a)
    (ms : Nat → Machine P) (n : Nat) (values : Nat → Frame P → Valuation)
    (outside : Machine P → Frame P → Valuation) :
    let own' := { own with val := valuation ms n values outside }
    let calls' := { calls with val := valuation ms n values outside }
    RunsAgree vm own'.nodeOf calls' own'.val :=
  ⟨ownToCall, callToOwn, fun _ _ => rfl, supplied, marked⟩

end Kernel.CapturePrefix
