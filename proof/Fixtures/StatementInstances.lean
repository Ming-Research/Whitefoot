import Whitefoot.SecondCaseWalk
import Whitefoot.StateReadingProof
import Fixtures.FirstCaseCorners
import Fixtures.ActChecks

/-!
# Each statement of the second whole program is its symbolic step

The pieces of `Whitefoot/DescribeStatements.lean` say that a row the machine
executes is the symbolic step of its edge. This fixture proves it of every
step of the second whole program's run: from the arrival at one point, the
acts of the symbolic code's edges to the next point are taken (`ActTaken`) one
after another, what they leave is what the machine holds there at each root of
that point's state and at the name of what the root refers to, and the state
covers both. A row that returns reaches the
end of the symbolic code whose value is what it returns.

Each instance is under the valuation of its own arrival, given by the
activation's witness. The statement of the pieces (`ActsTaken`) is about every
valuation a run admits, which no computation decides.

`steps` runs the machine and checks each step, and `steps_taken` says what a
passing check proves. A symbolic code of a source with one other operation is
the control: the steps of that statement fail, and no others.
-/

namespace StatementInstances

open Kernel

/-! ## The second program's run -/

abbrev Code2 := SrcCode secondCaseStateSetting

/-- A step of the program: from a point to the next point its activation is
at, a call's callee having run between them; or from a point whose row
returns. -/
abbrev Step := SourcePt × Option SourcePt

def start (c : Code2) : FactsCarry :=
  factsStart (SecondCaseWalk.spec c) (Machine.start secondCaseCode)

/-- The machine and the records after one step and more, or none. -/
inductive After (c : Code2) : FactsCarry → FactsCarry → Prop
  | refl (k : FactsCarry) : After c k k
  | step (k0 k : FactsCarry) (m : Machine SourcePt) :
      After c k0 k → m ∈ nextMachines secondCaseCode ({} : Env).unordered k.prev →
      After c k0 (SecondCaseWalk.advance c k m)

def reading (k : FactsCarry) (f : Frame SourcePt) : ArrivalAt secondCaseStateSetting :=
  arrivalRead secondCaseStateSetting ValidityDigest.ofTrace referentBinding (some k.records) [] f k.prev

def valuation (k : FactsCarry) (f : Frame SourcePt) : SValuation :=
  witnessValuation secondCaseSource (reading k f) f.act f.point ((k.wits.lookup f.act).getD { last := f.point })

/-- What the row of a frame returns, where it returns. -/
def rowReturns (k : FactsCarry) (f : Frame SourcePt) : Option Owned :=
  match k.prev.strand? [] with
  | none => none
  | some st =>
    match execRow st.reach (Code.rowAt secondCaseCode f.point f.act) k.prev.store [] with
    | .ok _ _ (.ret [v]) => some v
    | _ => none

/-- The frame of another activation than `act` that the next step runs: a
callee's, whose row returns. -/
def calleeOf (k : FactsCarry) (act : ActId) : Option (Frame SourcePt) :=
  match readyOf k.prev with
  | [(_, g)] => if g.act = act then none else some g
  | _ => none

/-- What a call returns: what the callee's row returns, or what the operation
gives where the row makes the call itself. -/
def returnedBy (k : FactsCarry) (act : ActId) (callee : String) (args : List Owned) : Option Owned :=
  match calleeOf k act with
  | some g => rowReturns k g
  | none => secondCaseStateSetting.apply callee args

/-- The names an arrival at a state is compared at: the state's roots, and for
each the name of what it refers to, which a binding that holds a reference
gives though it is no root of the state. -/
def namesOf {σ : StateSetting} (st : State σ) : List String := st.roots.flatMap fun r => [r.1, referentName r.1]

/-- The activation at `p` goes on to `q`, and the machine's arrival there is
where the edges of the symbolic code from `p` lead. -/
def GoesOn (c : Code2) (p q : SourcePt) : Prop :=
  ∃ (k0 k : FactsCarry) (m : Machine SourcePt) (f f' : Frame SourcePt)
    (b : ArrivalAt secondCaseStateSetting) (w : SValuation) (st : State secondCaseStateSetting),
    After c (start c) k0 ∧ After c k0 k ∧ m ∈ nextMachines secondCaseCode ({} : Env).unordered k.prev ∧
    readyOf k0.prev = [([], f)] ∧ readyOf m = [([], f')] ∧ f.point = p ∧ f'.point = q ∧ f.act = f'.act ∧
    Way c secondCaseDerives (returnedBy k f.act) (SPt.of p) (reading k0 f) (valuation k0 f) (SPt.of q) b w ∧
    stateAt c secondCaseDerives (SPt.of q) = some st ∧
    (∀ r ∈ namesOf st, b.place r = (reading (SecondCaseWalk.advance c k m) f').place r ∧
      ∀ x, b.place r = some x →
        b.store.get? x = (reading (SecondCaseWalk.advance c k m) f').store.get? x) ∧
    CoversUnder secondCaseStateSetting st (reading (SecondCaseWalk.advance c k m) f')
      (placed w (reading (SecondCaseWalk.advance c k m) f'))

/-- The row at `p` returns, and an end of the symbolic code the edges from `p`
lead to names the value it returns. -/
def Ends (c : Code2) (p : SourcePt) : Prop :=
  ∃ (k : FactsCarry) (f : Frame SourcePt) (x : ExitPoint secondCaseStateSetting)
    (b : ArrivalAt secondCaseStateSetting) (w : SValuation) (st : State secondCaseStateSetting) (v : Owned),
    After c (start c) k ∧ readyOf k.prev = [([], f)] ∧ f.point = p ∧ x ∈ c.exits ∧
    { x.point with tag := "" } = SPt.of p ∧ rowReturns k f = some v ∧
    Way c secondCaseDerives (returnedBy k f.act) (SPt.of p) (reading k f) (valuation k f) x.point b w ∧
    stateAt c secondCaseDerives x.point = some st ∧
    contentIn (evalAll secondCaseStateSetting w st) (st.canon x.value) = some (.owned v)

def Taken (c : Code2) : Step → Prop
  | (p, some q) => GoesOn c p q
  | (p, none) => Ends c p

def goesOnB (c : Code2) (k0 k : FactsCarry) (m : Machine SourcePt) (f f' : Frame SourcePt) : Bool :=
  let k' := SecondCaseWalk.advance c k m
  (reach c secondCaseDerives (returnedBy k f.act) ((calleeOf k f.act).map fun _ => k.prev.store) (valuation k' f')
      (SPt.of f.point) (reading k0 f) (valuation k0 f) 6 (SPt.of f'.point)).any fun x =>
    (stateAt c secondCaseDerives (SPt.of f'.point)).any fun st =>
      ((namesOf st).all fun r => decide (x.1.place r = (reading k' f').place r) &&
        (x.1.place r).all fun p => sameHeld (x.1.store.get? p) ((reading k' f').store.get? p)) &&
      coversB st (reading k' f') x.2

def endsB (c : Code2) (k : FactsCarry) (f : Frame SourcePt) (v : Owned) : Bool :=
  c.exits.any fun x => decide ({ x.point with tag := "" } = SPt.of f.point) &&
    (reach c secondCaseDerives (returnedBy k f.act) none (valuation k f) (SPt.of f.point) (reading k f)
        (valuation k f) 6 x.point).any fun y =>
      (stateAt c secondCaseDerives x.point).any fun st =>
        sameHeld (contentIn (evalAll secondCaseStateSetting y.2 st) (st.canon x.value)) (some (.owned v))

/-- The frame that runs a row next, where the machine has one strand. -/
def atPoint (m : Machine SourcePt) : Option (Frame SourcePt) :=
  match readyOf m with
  | [([], f)] => some f
  | _ => none

theorem atPoint_ready {m : Machine SourcePt} {f : Frame SourcePt} (h : atPoint m = some f) :
    readyOf m = [([], f)] := by
  unfold atPoint at h
  split at h
  · rename_i e
    cases h
    exact e
  · cases h

/-- The return of the row at `k`, where it returns. -/
def returnsAt (c : Code2) (k : FactsCarry) : List (Step × Bool) :=
  ((atPoint k.prev).bind fun f => (rowReturns k f).map fun v => ((f.point, none), endsB c k f v)).toList

/-- The step from `k` to `m`, from where the activation it reaches was last at
a point. -/
def goesOnAt (c : Code2) (lasts : List (ActId × FactsCarry)) (k : FactsCarry) (m : Machine SourcePt) :
    List (Step × Bool) :=
  ((atPoint m).bind fun f' => (lasts.lookup f'.act).bind fun k0 => (atPoint k0.prev).map fun f =>
    ((f.point, some f'.point), decide (f.act = f'.act) && goesOnB c k0 k m f f')).toList

/-- Where each activation was last at a point, `k` counted. -/
def lastsAt (lasts : List (ActId × FactsCarry)) (k : FactsCarry) : List (ActId × FactsCarry) :=
  ((atPoint k.prev).map fun f => (f.act, k)).toList ++ lasts

/-- The steps of the run from `k`, each with whether it is its symbolic step. -/
def steps (c : Code2) : Nat → FactsCarry → List (ActId × FactsCarry) → List (Step × Bool)
  | 0, _, _ => []
  | n + 1, k, lasts =>
    returnsAt c k ++
      match nextMachines secondCaseCode ({} : Env).unordered k.prev with
      | [m] => goesOnAt c (lastsAt lasts k) k m ++ steps c n (SecondCaseWalk.advance c k m) (lastsAt lasts k)
      | _ => []

theorem lookup_mem {α β : Type} [BEq α] {a : α} {b : β} :
    ∀ {l : List (α × β)}, l.lookup a = some b → ∃ a', (a', b) ∈ l
  | [], h => by simp at h
  | (x, y) :: l, h => by
    rw [List.lookup_cons] at h
    split at h
    · cases h
      exact ⟨x, List.mem_cons_self⟩
    · obtain ⟨a', ha⟩ := lookup_mem h
      exact ⟨a', List.mem_cons_of_mem _ ha⟩

theorem noConstants (x : String) : secondCaseStateSetting.constant x = none := rfl

theorem goesOnB_sound {c : Code2} {k0 k : FactsCarry} {m : Machine SourcePt} {f f' : Frame SourcePt}
    (at0 : After c (start c) k0) (later : After c k0 k)
    (next : m ∈ nextMachines secondCaseCode ({} : Env).unordered k.prev) (ready : readyOf k0.prev = [([], f)])
    (ready' : readyOf m = [([], f')]) (act : f.act = f'.act) (h : goesOnB c k0 k m f f' = true) :
    GoesOn c f.point f'.point := by
  simp only [goesOnB, Option.any_eq_true, Bool.and_eq_true] at h
  obtain ⟨x, hx, st, hst, roots, cov⟩ := h
  refine ⟨k0, k, m, f, f', x.1, x.2, st, at0, later, next, ready, ready', rfl, rfl, act,
    reach_sound noConstants hx, hst, fun r hr => ?_, coversB_sound cov⟩
  have e := List.all_eq_true.mp roots r hr
  simp only [Bool.and_eq_true, decide_eq_true_eq] at e
  refine ⟨e.1, fun p hp => ?_⟩
  have e2 := e.2
  rw [hp, Option.all_some] at e2
  exact sameHeld_eq e2

theorem endsB_sound {c : Code2} {k : FactsCarry} {f : Frame SourcePt} {v : Owned} (at_ : After c (start c) k)
    (ready : readyOf k.prev = [([], f)]) (returns : rowReturns k f = some v) (h : endsB c k f v = true) :
    Ends c f.point := by
  simp only [endsB, List.any_eq_true, Option.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨x, hx, point, y, hy, st, hst, value⟩ := h
  exact ⟨k, f, x, y.1, y.2, st, v, at_, ready, rfl, hx, point, returns, reach_sound noConstants hy, hst,
    sameHeld_eq value⟩

/-- Each step the run passes is its symbolic step. -/
theorem steps_taken {c : Code2} :
    ∀ (n : Nat) (k : FactsCarry) (lasts : List (ActId × FactsCarry)), After c (start c) k →
      (∀ x ∈ lasts, After c (start c) x.2 ∧ After c x.2 k) →
      ∀ s : Step, (s, true) ∈ steps c n k lasts → Taken c s
  | 0, _, _, _, _, _, h => by simp [steps] at h
  | n + 1, k, lasts, at_, before, s, h => by
    rw [steps] at h
    have before' : ∀ x ∈ lastsAt lasts k, After c (start c) x.2 ∧ After c x.2 k := by
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · simp only [Option.mem_toList, Option.map_eq_some_iff] at hx
        obtain ⟨_, _, rfl⟩ := hx
        exact ⟨at_, .refl k⟩
      · exact before x hx
    rcases List.mem_append.mp h with h | h
    · simp only [returnsAt, Option.mem_toList, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨f, ready, v, returns, rfl, ok⟩ := h
      exact endsB_sound at_ (atPoint_ready ready) returns ok
    · split at h
      · rename_i m next
        have next' : m ∈ nextMachines secondCaseCode ({} : Env).unordered k.prev := by
          rw [next]
          exact List.mem_singleton.mpr rfl
        rcases List.mem_append.mp h with h | h
        · simp only [goesOnAt, Option.mem_toList, Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq,
            Bool.and_eq_true, decide_eq_true_eq] at h
          obtain ⟨f', ready', k0, found, f, ready, rfl, act, ok⟩ := h
          obtain ⟨_, hk⟩ := lookup_mem found
          obtain ⟨at0, later⟩ := before' _ hk
          exact goesOnB_sound at0 later next' (atPoint_ready ready) (atPoint_ready ready') act ok
        · exact steps_taken n _ _ (.step _ k m at_ next')
            (fun x hx => ⟨(before' x hx).1, .step _ k m (before' x hx).2 next'⟩) s h
      · cases h

/-! ## Every statement of the program -/

def rows : List (Step × Bool) := steps secondCaseSym 86 (start secondCaseSym) []

/-- The statements the run executes, each by its text, its function and its
position: every kind the program has. -/
def statements : List (String × String × SPos) := [
  ("for (i in 0_u64..count)", "fill", [0]),
  ("let v = base +wrap i;", "fill", [0, 0, 0]),
  ("set values^[i] = v;", "fill", [0, 0, 1]),
  ("return unit;", "fill", [1]),
  ("let sum = 0_u64;", "total", [0]),
  ("for (i in 0_u64..4_u64)", "total", [1]),
  ("let v = values^[i];", "total", [1, 0, 0]),
  ("set sum = sum +wrap v;", "total", [1, 0, 1]),
  ("return sum;", "total", [2]),
  ("let values = array_filled::<u64, 4>(value: 0_u64);", "main", [0]),
  ("fill(values: &values, count: 4_u64, base: 3_u64);", "main", [1]),
  ("let sum = total(values: &values);", "main", [2]),
  ("if sum == 18_u64", "main", [3]),
  ("return exit_status(code: 0_u8);", "main", [3, 0, 0])]

/-- The run ends within the steps taken, every step it passes is its symbolic
step, and each statement is among them. -/
theorem rows_pass :
    (rows.all (·.2) && statements.all fun x => rows.any fun s => s.1.1.fn == x.2.1 && s.1.1.pos == x.2.2) = true := by
  decide +kernel

/-- Each statement of the second program has a step of the run that is the
symbolic step of its edge. -/
theorem statements_taken : ∀ x ∈ statements, ∃ s : Step, s.1.fn = x.2.1 ∧ s.1.pos = x.2.2 ∧
    Taken secondCaseSym s := by
  intro x hx
  obtain ⟨all, each⟩ := Bool.and_eq_true_iff.mp rows_pass
  obtain ⟨⟨s, ok⟩, hs, at_⟩ := List.any_eq_true.mp (List.all_eq_true.mp each x hx)
  simp only [Bool.and_eq_true, beq_iff_eq] at at_
  obtain rfl : ok = true := List.all_eq_true.mp all _ hs
  exact ⟨s, at_.1, at_.2, steps_taken 86 _ [] (.refl _) (fun _ h => by cases h) s hs⟩

/-! ## The control: another operation -/

/-- The symbolic code of the program with `sum -wrap v` for `sum +wrap v`. -/
def otherSym : Code2 :=
  secondCaseSymOf (readSource (.node "program" (judgedItems (linesBytes
    (secondCaseLines.map fun l => if l == "    set sum = sum +wrap v;" then "    set sum = sum -wrap v;" else l)))))

/-- The statements some step of which is not its symbolic step. -/
def failing (c : Code2) : List (String × SPos) :=
  ((steps c 86 (start c) []).filterMap fun s => if s.2 then none else some (s.1.1.fn, s.1.1.pos)).eraseDups

#guard (steps secondCaseSym 87 (start secondCaseSym) []).length == rows.length
#guard failing secondCaseSym == []
#guard failing otherSym == [("total", [1, 0, 1])]

end StatementInstances
