import Whitefoot.ForgetProof
import Whitefoot.WalkChoice

/-!
# The walk of every machine an endless execution reaches

`walk` (`Walk.lean`) follows every sequence of steps up to a number of
steps, so it covers an execution only if every execution ends within that
number. An execution of a member that loops never ends, and its trace and its
strands' counts of steps grow at every step. `Machine.forget` sets both
aside, and no step reads them (`StepsIgnoreTraceAndCounts`), so the machines
such an execution reaches, with both set aside, may be finitely many.

`closureFrom` gathers them: from the start, it takes every step of every
strand, sets the trace and the counts aside, and keeps each machine it has
not met, comparing machines with `Machine.sameB`. `closes` checks that what
it gathered is closed under the steps (`closedUnder`), that the start is
among it, and that every machine of it passes a test. When the kernel finds
`closes` true, every machine an execution reaches passes the test with its
trace and counts set aside (`closes_reaches`), under every environment that
chooses as the walked one does at the one key the strands read the choice
at, as `walk_safe_choice` carries a walk.

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine, for part L14's variant of the first case of
automatic overlap whose first member never returns.
-/

namespace Kernel

variable {C P : Type}

deriving instance DecidableEq for Frame
deriving instance DecidableEq for Store
deriving instance DecidableEq for Counts

/-! ## Comparing machines

A machine may hold functions: an object's walk, a pending release's walk, an
atomic statement's test and a cell's family. `Machine.sameB` compares two
machines that hold none, and says `false` of any that does; when it says
`true` the two are equal (`Machine.eq_of_sameB`). -/

/-- Whether two lists are alike element by element under `f`. -/
def listSameB {α : Type} (f : α → α → Bool) : List α → List α → Bool
  | [], [] => true
  | a :: l, b :: l' => f a b && listSameB f l l'
  | _, _ => false

/-- Whether two modes are equal: `false` for an atomic statement, whose
header holds a test, and for a join that reduces into cells. -/
def Mode.sameB [DecidableEq P] : Mode P → Mode P → Bool
  | .run, .run => true
  | .joining ids [] next, .joining ids' [] next' => decide (ids = ids') && decide (next = next')
  | .host d n, .host d' n' => decide (d = d') && decide (n = n')
  | _, _ => false

/-- Whether two pending steps are equal: `false` for a release, which holds
its walk. -/
def Pending.sameB : Pending → Pending → Bool
  | .endOfLife o r, .endOfLife o' r' => decide (o = o') && decide (r = r')
  | _, _ => false

/-- Whether two strands are equal, their modes and pending steps compared by
`Mode.sameB` and `Pending.sameB`. -/
def Strand.sameB [DecidableEq P] (x y : Strand P) : Bool :=
  decide (x.id = y.id) && decide (x.frames = y.frames) && x.mode.sameB y.mode &&
    listSameB Pending.sameB x.pending y.pending && decide (x.holding = y.holding) &&
    decide (x.readOnly = y.readOnly) && decide (x.completed = y.completed) &&
    decide (x.member = y.member) && decide (x.starter = y.starter) &&
    decide (x.redirect = y.redirect) && decide (x.within = y.within) &&
    decide (x.withinReadOnly = y.withinReadOnly) && decide (x.resultTo = y.resultTo) &&
    decide (x.result = y.result) && decide (x.steps = y.steps)

/-- Whether two machines are equal: `false` when either holds an object's
walk, and as `Strand.sameB` says for their strands. -/
def Machine.sameB [DecidableEq P] (m n : Machine P) : Bool :=
  decide (m.store = n.store) && decide (m.objects = n.objects) &&
    listSameB Strand.sameB m.strands n.strands && decide (m.trace = n.trace) &&
    decide (m.record = n.record) && decide (m.ended = n.ended) && decide (m.shared = n.shared) &&
    decide (m.hostDone = n.hostDone) && decide (m.ends = n.ends) && m.walks.isEmpty &&
    n.walks.isEmpty && decide (m.origins = n.origins) && decide (m.members = n.members)

/-- Whether a list holds a machine equal to `m` by `Machine.sameB`. -/
def Machine.memB [DecidableEq P] (S : List (Machine P)) (m : Machine P) : Bool :=
  S.any (Machine.sameB m)

private theorem eq_of_listSameB {α : Type} {f : α → α → Bool}
    (hf : ∀ {x y}, f x y = true → x = y) {xs ys : List α}
    (h : listSameB f xs ys = true) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [listSameB]
  | cons x xs ih =>
    cases ys with
    | nil => simp [listSameB] at h
    | cons y ys =>
      simp only [listSameB, Bool.and_eq_true] at h
      obtain ⟨he, ht⟩ := h
      rw [hf he, ih ht]

private theorem Mode.eq_of_sameB [DecidableEq P] {x y : Mode P} (h : x.sameB y = true) :
    x = y := by
  cases x with
  | run => cases y <;> simp_all [Mode.sameB]
  | atomic => cases y <;> simp [Mode.sameB] at h
  | host => cases y <;> simp [Mode.sameB] at h ⊢ <;> exact h
  | joining ids cs p =>
    cases y with
    | joining ids' cs' p' =>
      cases cs <;> cases cs' <;> simp [Mode.sameB] at h ⊢ <;> exact h
    | _ => cases cs <;> simp [Mode.sameB] at h

private theorem Pending.eq_of_sameB {x y : Pending} (h : x.sameB y = true) : x = y := by
  cases x <;> cases y <;> simp [Pending.sameB] at h ⊢ <;> exact h

private theorem Strand.eq_of_sameB [DecidableEq P] {x y : Strand P} (h : x.sameB y = true) :
    x = y := by
  cases x
  cases y
  simp only [Strand.sameB, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at h
  obtain ⟨rfl, rfl, hm, hp, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
  rw [Mode.eq_of_sameB hm, eq_of_listSameB Pending.eq_of_sameB hp]

/-- A positive comparison suffices for membership. A negative comparison
may make the gathering run out of fuel, but can never hide a successor. -/
theorem Machine.eq_of_sameB [DecidableEq P] {m n : Machine P} (h : m.sameB n = true) :
    m = n := by
  cases m
  cases n
  simp only [Machine.sameB, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff, and_assoc] at h
  obtain ⟨rfl, rfl, hs, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
  rw [eq_of_listSameB Strand.eq_of_sameB hs]

private theorem Machine.mem_of_memB [DecidableEq P] {m : Machine P} {S : List (Machine P)}
    (h : Machine.memB S m = true) : m ∈ S := by
  obtain ⟨n, hn, he⟩ := List.any_eq_true.mp h
  exact (Machine.eq_of_sameB he).symm ▸ hn

/-! ## Gathering the machines -/

/-- What `closureFrom` gives: the machines it gathered, once none is left
to take a step from; the first machine it found that fails the test; or that
it ran out of fuel. -/
inductive ClosureResult (P : Type) where
  | closed (seen : List (Machine P))
  | failed (m : Machine P)
  | outOfFuel

section Gather

variable [Code C P] [DecidableEq P]

/-- Add each machine of `xs`, with its trace and counts set aside, to the
machines met, `sf.1`, and to those to take steps from, `sf.2`, unless it has
been met. -/
def addMet (sf : List (Machine P) × List (Machine P)) (xs : List (Machine P)) :
    List (Machine P) × List (Machine P) :=
  xs.foldl (fun sf x =>
    let x := x.forget
    if Machine.memB sf.1 x then sf else (x :: sf.1, sf.2 ++ [x])) sf

/-- Take the steps of every strand from each machine of `frontier`, first to
last, testing each, and keep each machine they give that has not been met;
at most `fuel` machines are taken. -/
def closureFrom (c : C) (env : Env) (test : Machine P → Bool) :
    Nat → List (Machine P) → List (Machine P) → ClosureResult P
  | _, seen, [] => .closed seen
  | 0, _, _ :: _ => .outOfFuel
  | n + 1, seen, m :: frontier =>
    if test m then
      let sf := addMet (seen, frontier) (nextMachines c env m)
      closureFrom c env test n sf.1 sf.2
    else .failed m

/-- The machines an execution reaches from the start of `c`, with the trace
and counts set aside, gathered within `fuel`. -/
def closureOf (c : C) (env : Env) (test : Machine P → Bool) (fuel : Nat) : ClosureResult P :=
  closureFrom c env test fuel [(Machine.start c).forget] [(Machine.start c).forget]

/-- Whether every machine of `S` passes `test`, and every step from it gives
a machine that, with its trace and counts set aside, is one of `S`. -/
def closedUnder (c : C) (env : Env) (test : Machine P → Bool) (S : List (Machine P)) : Bool :=
  S.all fun m => test m && (nextMachines c env m).all fun x => Machine.memB S x.forget

/-- Whether `closureOf` gathers, within `fuel`, machines closed under the
steps, the start among them, each passing `test`. -/
def closes (c : C) (env : Env) (test : Machine P → Bool) (fuel : Nat) : Bool :=
  match closureOf c env test fuel with
  | .closed S => closedUnder c env test S && Machine.memB S (Machine.start c).forget
  | _ => false

end Gather

/-! ## From a closed set to every execution

Only the checks on the returned set matter to the proof. In particular
neither the order of gathering nor its fuel bounds an execution. -/

section Soundness

variable [Code C P] {c : C} {k : StrandId × Nat} {e₀ env : Env} {m : Machine P}

private theorem checked_step_choice (h : checkedAt c e₀ k m = true)
    (hk : env.overlap k.1 k.2 = e₀.overlap k.1 k.2) (s : StrandId) :
    stepStrand c env.unordered m s = stepStrand c e₀.unordered m s := by
  obtain ⟨hin, _, hch⟩ := checkedAt_parts m h
  apply stepStrand_choice (readsInputs_of_inputFree hin s)
  intro st hst k' hk'
  rw [key_of_choiceAt hch (mem_of_strand? hst) hk']
  exact hk

private theorem checked_step_forget (h : checkedAt c e₀ k m.forget = true)
    (hk : env.overlap k.1 k.2 = e₀.overlap k.1 k.2) (s : StrandId) :
    (stepBy c e₀.unordered m.forget s).map Machine.forget =
      (stepBy c env.unordered m s).map Machine.forget := by
  rw [← stepBy_of_stepStrand (checked_step_choice h hk s)]
  exact stepBy_forget c env.unordered m s (fun _ _ => rfl)

private theorem checked_not_stuck (h : checkedAt c e₀ k m.forget = true)
    (hk : env.overlap k.1 k.2 = e₀.overlap k.1 k.2) (s : StrandId) (why : String) :
    stepStrand c env.unordered m s ≠ .stop (.stuck why) := by
  intro hs
  have he := stepsIgnoreTraceAndCounts C P c env.unordered m s (fun _ _ => rfl)
  rw [checked_step_choice h hk s, hs] at he
  apply stepStrand_not_stuck (checkedAt_parts _ h).2.1 s why
  generalize stepStrand c e₀.unordered m.forget s = x at he ⊢
  cases x <;> simp_all only [StrandStep.map, StrandStep.stop.injEq, reduceCtorEq]

private theorem checked_final (h : checkedAt c e₀ k m.forget = true)
    (hk : env.overlap k.1 k.2 = e₀.overlap k.1 k.2) :
    Final c env.unordered m ↔ Final c e₀.unordered m.forget := by
  constructor
  · intro hf s
    have he := checked_step_forget h hk s
    rw [hf s] at he
    simpa using he
  · intro hf s
    have he := (checked_step_forget h hk s).symm
    rw [hf s] at he
    simpa using he

variable [DecidableEq P] {test : Machine P → Bool}

private theorem closedUnder_reaches {S : List (Machine P)} {start : Machine P}
    (hc : closedUnder c e₀.unordered test S = true)
    (ht : ∀ x, test x = true → checkedAt c e₀ k x = true)
    (hk : env.overlap k.1 k.2 = e₀.overlap k.1 k.2)
    (hr : Reaches c env.unordered start m) (hs : start.forget ∈ S) : m.forget ∈ S := by
  induction hr with
  | refl => exact hs
  | step u v w s hstep _ ih =>
    apply ih
    obtain ⟨hu, hnext⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hc u.forget hs)
    have he := checked_step_forget (ht _ hu) hk s
    rw [hstep, Option.map_some] at he
    obtain ⟨v', hv', heq⟩ := Option.map_eq_some_iff.mp he
    rw [← heq]
    exact Machine.mem_of_memB (List.all_eq_true.mp hnext v' (mem_nextMachines hv'))

/-- Every prefix under the same choice reaches a machine whose projection
passes the test. No strand is stuck in the original machine, and it is
final exactly when its projection under the checked environment is. -/
theorem closes_reaches {fuel : Nat} (hc : closes c e₀.unordered test fuel = true)
    (ht : ∀ x, test x = true → checkedAt c e₀ k x = true)
    (hk : env.overlap k.1 k.2 = e₀.overlap k.1 k.2)
    (hr : Reaches c env.unordered (Machine.start c) m) :
    test m.forget = true ∧
      (∀ s why, stepStrand c env.unordered m s ≠ .stop (.stuck why)) ∧
      (Final c env.unordered m ↔ Final c e₀.unordered m.forget) := by
  unfold closes at hc
  split at hc
  · obtain ⟨hclosed, hstart⟩ := Bool.and_eq_true_iff.mp hc
    have hmem := closedUnder_reaches hclosed ht hk hr (Machine.mem_of_memB hstart)
    have hm := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp hclosed m.forget hmem)).1
    exact ⟨hm, checked_not_stuck (ht _ hm) hk, checked_final (ht _ hm) hk⟩
  · contradiction

end Soundness

end Kernel
