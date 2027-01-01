module

public import Whitefoot.ForgetProof
public import Whitefoot.WalkChoice

/-!
# The walk of every machine an endless execution reaches

`walk` in `Walk.lean` needs a bound on the length of every execution.
When a member loops, internal events and strand step counts can grow
without bound. Projecting each machine by `Machine.forget` can leave a
finite set even then.

`closureFrom` takes each possible next step and queues each new projected
machine. `same` compares two machines but for the functions their code
supplies, and `fix` puts those back in a kept machine (`MachineKey.lean`).
`closes` checks that the resulting set contains the projected
start, passes a test at every machine and is closed under projected steps.
`closes_reaches` transfers the test to every reachable machine after
projection, or to the machine whose execution the host terminated. As in
`walk_safe_choice`, the set is gathered under an environment that names no
termination, and the test checks that no strand reads an input and that all
choices read the same key. This covers every environment with orders open
that chooses alike at that key.
-/

@[expose] public section


namespace Kernel

variable {C P : Type}

deriving instance DecidableEq for Frame
deriving instance DecidableEq for Store
deriving instance DecidableEq for Counts

/-! ## Comparing machines

An object's walk, a pending release, an atomic statement, a cell's family or
the elements a cell stands for may hold a function. The comparisons here decline these cases;
`Machine.compareWith` takes how to compare them. -/

/-- Whether two lists are alike element by element under `f`. -/
def listSameB {α : Type} (f : α → α → Bool) : List α → List α → Bool
  | [], [] => true
  | a :: l, b :: l' => f a b && listSameB f l l'
  | _, _ => false

/-- Compare modes except atomic statements and joins that reduce into cells. -/
def Mode.sameB [DecidableEq P] : Mode P → Mode P → Bool
  | .run, .run => true
  | .joining ids [] next, .joining ids' [] next' => decide (ids = ids') && decide (next = next')
  | .host k d w n v, .host k' d' w' n' v' =>
    decide (k = k') && decide (d = d') && decide (w = w') && decide (n = n') && decide (v = v')
  | _, _ => false

/-- Compare pending ends of life. A release holds a walk. -/
def Pending.sameB : Pending → Pending → Bool
  | .endOfLife o r, .endOfLife o' r' => decide (o = o') && decide (r = r')
  | .drop a, .drop a' => decide (a = a')
  | _, _ => false

/-- Compare redirects, except of cells that stand for elements. -/
def redirectSameB : CellPlaces × Place → CellPlaces × Place → Bool
  | (⟨p, none⟩, q), (⟨p', none⟩, q') => decide (p = p') && decide (q = q')
  | _, _ => false

/-- Compare a suspended header at the frame where the statement began.
The running frame may be in an arbitrarily deep helper. -/
def sameAttempt [DecidableEq P] (mode : List (Frame P) → Mode P → Mode P → Bool) :
    Option (GuardAttempt P) → Option (GuardAttempt P) → Bool
  | none, none => true
  | some a, some b =>
    decide (a.frames = b.frames) && decide (a.receiver = b.receiver) && decide (a.name = b.name) &&
      decide (a.origin = b.origin) && decide (a.base = b.base) &&
      mode a.frames (.atomic a.target a.header [] a.entry) (.atomic b.target b.header [] b.entry)
  | _, _ => false

/-- The fields shared by the raw and normalized strand comparisons. -/
def Strand.compareWith [DecidableEq P] (mode : List (Frame P) → Mode P → Mode P → Bool)
    (pending : Pending → Pending → Bool)
    (walk : Option (Owned → List ObjId) → Option (Owned → List ObjId) → Bool) (x y : Strand P) : Bool :=
  decide (x.id = y.id) && decide (x.frames = y.frames) && mode x.frames x.mode y.mode &&
    listSameB pending x.pending y.pending && decide (x.holding = y.holding) &&
    decide (x.readOnly = y.readOnly) && decide (x.completed = y.completed) &&
    decide (x.member = y.member) && decide (x.starter = y.starter) &&
    listSameB redirectSameB x.redirect y.redirect && decide (x.within = y.within) &&
    decide (x.withinReadOnly = y.withinReadOnly) && decide (x.resultTo = y.resultTo) &&
    decide (x.result = y.result) && walk x.resultRelease y.resultRelease && decide (x.steps = y.steps) &&
    decide (x.windows = y.windows) && sameAttempt mode x.attempt y.attempt &&
    decide (x.waitStates = y.waitStates) && decide (x.waitTurn = y.waitTurn)

/-- Compare all machine fields, specifying how to compare the two that can hold functions. -/
def Machine.compareWith [DecidableEq P] (strand : Strand P → Strand P → Bool)
    (walks : List (ObjId × (Owned → List ObjId)) → List (ObjId × (Owned → List ObjId)) → Bool)
    (m n : Machine P) : Bool :=
  decide (m.store = n.store) && decide (m.objects = n.objects) &&
    listSameB strand m.strands n.strands && decide (m.trace = n.trace) &&
    decide (m.record = n.record) && decide (m.ended = n.ended) &&
    decide (m.endedByHost = n.endedByHost) && decide (m.shared = n.shared) &&
    decide (m.hostDone = n.hostDone) && decide (m.ends = n.ends) && walks m.walks n.walks &&
    decide (m.origins = n.origins) && decide (m.members = n.members) &&
    decide (m.endedBindings = n.endedBindings) && decide (m.launches = n.launches) && decide (m.memberWindows = n.memberWindows) &&
    decide (m.retiredOverlap = n.retiredOverlap) && decide (m.retiredTaken = n.retiredTaken)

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

theorem redirect_eq_of_sameB {xs ys : List (CellPlaces × Place)}
    (h : listSameB redirectSameB xs ys = true) : xs = ys := by
  refine eq_of_listSameB (fun {x y} same => ?_) h
  obtain ⟨⟨p, e⟩, q⟩ := x
  obtain ⟨⟨p', e'⟩, q'⟩ := y
  cases e <;> cases e' <;> simp [redirectSameB] at same ⊢
  exact same

theorem Mode.eq_of_sameB [DecidableEq P] {x y : Mode P} (h : x.sameB y = true) :
    x = y := by
  cases x with
  | run => cases y <;> simp_all [Mode.sameB]
  | atomic => cases y <;> simp [Mode.sameB] at h
  | host k d w n v =>
    cases y with
    | host k' d' w' n' v' =>
      simp only [Mode.sameB, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
      rfl
    | _ => simp [Mode.sameB] at h
  | joining ids cs p =>
    cases y with
    | joining ids' cs' p' =>
      cases cs <;> cases cs' <;> simp [Mode.sameB] at h ⊢ <;> exact h
    | _ => cases cs <;> simp [Mode.sameB] at h

/-! ## Gathering the machines -/

/-- Gathering finishes with the machines visited, finds a machine failing
the test or runs out of fuel. -/
inductive ClosureResult (P : Type) where
  | closed (seen : List (Machine P))
  | failed (m : Machine P)
  | outOfFuel

section Gather

variable [Code C P]

/-- Whether a list holds a machine `same` finds like `m`. -/
def memLike (same : Machine P → Machine P → Bool) (S : List (Machine P)) (m : Machine P) : Bool :=
  S.any (same m)

/-- Add each machine of `xs`, with its trace and counts set aside, to the
machines met, `sf.1`, and to those to take steps from, `sf.2`, unless it has
been met. -/
def addMet (same : Machine P → Machine P → Bool) (sf : List (Machine P) × List (Machine P)) (xs : List (Machine P)) :
    List (Machine P) × List (Machine P) :=
  xs.foldl (fun sf x =>
    let x := x.forget
    if memLike same sf.1 x then sf else (x :: sf.1, sf.2 ++ [x])) sf

/-- Test at most `fuel` machines, taking them in order from `frontier`.
Queue new successors of each machine that passes. -/
def closureFrom (c : C) (env : Env) (test : Machine P → Bool) (fix : Machine P → Machine P)
    (same : Machine P → Machine P → Bool) :
    Nat → List (Machine P) → List (Machine P) → ClosureResult P
  | _, seen, [] => .closed seen
  | 0, _, _ :: _ => .outOfFuel
  | n + 1, seen, m :: frontier =>
    if test (fix m) then
      let sf := addMet same (seen, frontier) (nextMachines c env (fix m))
      closureFrom c env test fix same n sf.1 sf.2
    else .failed m

/-- The machines an execution reaches from the start of `c`, with the trace
and counts set aside, gathered within `fuel`. -/
def closureOf (c : C) (env : Env) (test : Machine P → Bool) (fix : Machine P → Machine P)
    (same : Machine P → Machine P → Bool) (fuel : Nat) : ClosureResult P :=
  closureFrom c env test fix same fuel [(Machine.start c).forget] [(Machine.start c).forget]

/-- Whether every machine of `S` passes `test`, and every step from it gives
a machine that, with its trace and counts set aside, `same` finds in `S`. -/
def closedUnder (c : C) (env : Env) (test : Machine P → Bool) (fix : Machine P → Machine P)
    (same : Machine P → Machine P → Bool) (S : List (Machine P)) : Bool :=
  S.all fun m => test (fix m) && (nextMachines c env (fix m)).all fun x => memLike same S x.forget

/-- Whether `closureOf` gathers, within `fuel`, machines closed under the
steps, the start among them, each passing `test`. -/
def closes (c : C) (env : Env) (test : Machine P → Bool) (fix : Machine P → Machine P)
    (same : Machine P → Machine P → Bool) (fuel : Nat) : Bool :=
  match closureOf c env test fix same fuel with
  | .closed S => closedUnder c env test fix same S && memLike same S (Machine.start c).forget
  | _ => false

end Gather

/-! ## From a closed set to every execution

Only the checks on the returned set matter to the proof. In particular
neither the order of gathering nor its fuel bounds an execution. The set is
gathered under an environment that names no termination; an execution under
another environment reaches the same machines, after projection, and the
host's termination of one of them. -/

section Soundness

variable [Code C P] {c : C} {k : StrandId × Nat} {e₀ env : Env} {m : Machine P}

/-- Whether a strand's next step reads an input does not depend on the trace
or on the counts of steps. -/
private theorem readsInputs_forget (m : Machine P) (s : StrandId) :
    readsInputs c m.forget s = readsInputs c m s := by
  unfold readsInputs
  rw [Machine.forget_strand?]
  cases m.strand? s with
  | none => rfl
  | some st => rfl

/-- Whether the host may terminate depends only on the count of host effects. -/
private theorem terminateStep_forget {env : Env} {m : Machine P} (h : terminateStep env m = none) :
    terminateStep env m.forget = none := by
  unfold terminateStep at h ⊢
  split
  · rename_i k v ht
    rw [ht] at h
    have hk : ¬ k ≤ m.hostDone := fun hk => by simp [hk] at h
    exact ite_eq_right hk
  · rfl

/-- A strand's step under `env` from a machine whose projection passes the
checks under `e₀`, which names no termination, is a step under `e₀` from the
projection, up to projection. -/
private theorem checked_step_forget (h0 : e₀.inputs.termination = none)
    (h : checkedAt c e₀ k m.forget = true) (hk : env.overlap k.1 k.2 = e₀.overlap k.1 k.2)
    {s : StrandId} {v : Machine P} (hs : stepBy c env.unordered m s = some v) :
    ∃ v', stepBy c e₀.unordered m.forget s = some v' ∧ v'.forget = v.forget := by
  obtain ⟨hin, _, _, hch⟩ := checkedAt_parts _ h
  have he := stepBy_forget c env.unordered m s (fun _ _ => rfl)
  rw [hs, Option.map_some] at he
  obtain ⟨v', hv', heq⟩ := Option.map_eq_some_iff.mp he
  exact ⟨v', stepBy_choice h0 (readsInputs_of_inputFree hin s) (agree_of_choiceAt hch hk s) hv', heq⟩

/-- The host produces no outcome where no strand reads an input. -/
private theorem checked_no_host (h : checkedAt c e₀ k m.forget = true) (s : StrandId) :
    stepAt c env.unordered m (.host s) = none := by
  simp only [stepAt]
  split
  · rename_i hmay
    have he : m.ended = none := by
      simp only [Machine.hostMay, Bool.and_eq_true, Option.isNone_iff_eq_none] at hmay
      exact hmay.1
    have hin := readsInputs_of_inputFree (checkedAt_parts _ h).1 s
    rw [readsInputs_forget] at hin
    exact produceStep_noInput hin he
  · rfl

private theorem checked_not_stuck (h : checkedAt c e₀ k m.forget = true)
    (hk : env.overlap k.1 k.2 = e₀.overlap k.1 k.2) (s : StrandId) (why : String) :
    stepStrand c env.unordered m s ≠ .stop (.stuck why) := by
  intro hs
  obtain ⟨hin, hns, _, hch⟩ := checkedAt_parts _ h
  have he := stepsIgnoreTraceAndCounts C P c env.unordered m s (fun _ _ => rfl)
  rw [stepStrand_choice (env₂ := e₀) (readsInputs_of_inputFree hin s) (agree_of_choiceAt hch hk s),
    hs] at he
  apply stepStrand_not_stuck hns s why
  generalize stepStrand c e₀.unordered m.forget s = x at he ⊢
  cases x <;> simp_all only [StrandStep.map, StrandStep.stop.injEq, reduceCtorEq]

/-- A machine at which no source steps under `env` has a projection at which
no source steps under `e₀`. -/
private theorem checked_final (h0 : e₀.inputs.termination = none)
    (h : checkedAt c e₀ k m.forget = true) (hk : env.overlap k.1 k.2 = e₀.overlap k.1 k.2)
    (hf : Final c env.unordered m) : Final c e₀.unordered m.forget := by
  obtain ⟨hin, _, one, hch⟩ := checkedAt_parts _ h
  cases he : m.ended with
  | some v => exact final_of_ended (by simp [Machine.forget, he])
  | none =>
    apply final_choice h0 hin hch hk one he
    intro src
    cases src with
    | strand s =>
      show stepBy c env.unordered m.forget s = none
      have hs := stepBy_forget c env.unordered m s (fun _ _ => rfl)
      rw [show stepBy c env.unordered m s = none from hf (.strand s)] at hs
      cases hx : stepBy c env.unordered m.forget s with
      | none => rfl
      | some y =>
        rw [hx] at hs
        simp at hs
    | host s =>
      simp only [stepAt]
      split
      · exact produceStep_noInput (readsInputs_of_inputFree hin s) he
      · rfl
    | terminate =>
      have ht := hf .terminate
      simp only [stepAt] at ht ⊢
      have hmay : m.forget.hostMay env.unordered = m.hostMay env.unordered := by
        simp [Machine.hostMay, exhausted_unordered, Machine.forget]
      rw [hmay]
      split
      · rename_i hm
        rw [ite_eq_left hm] at ht
        exact terminateStep_forget ht
      · rfl

variable {test : Machine P → Bool} {fix : Machine P → Machine P} {same : Machine P → Machine P → Bool}

/-- A list that holds a machine like `m` holds one `fix` makes `m`, where it
leaves `m` as it is. -/
private theorem kept_of_memLike (hsame : ∀ x y, same x y = true → fix x = fix y) {S : List (Machine P)}
    (h : memLike same S m = true) (hm : fix m = m) : ∃ y ∈ S, fix y = m := by
  obtain ⟨y, hy, he⟩ := List.any_eq_true.mp h
  exact ⟨y, hy, (hsame _ _ he).symm.trans hm⟩

private theorem closedUnder_reaches (h0 : e₀.inputs.termination = none) {S : List (Machine P)}
    {start : Machine P} (hc : closedUnder c e₀.unordered test fix same S = true)
    (ht : ∀ x, test x = true → checkedAt c e₀ k x = true)
    (hsame : ∀ x y, same x y = true → fix x = fix y)
    (hfix : ∀ x, Reaches c env.unordered (Machine.start c) x → fix x.forget = x.forget)
    (hk : env.overlap k.1 k.2 = e₀.overlap k.1 k.2)
    (hr : Reaches c env.unordered start m) (from₀ : Reaches c env.unordered (Machine.start c) start)
    (hs : ∃ y ∈ S, fix y = start.forget) :
    (∃ y ∈ S, fix y = m.forget) ∨ ∃ x, Reaches c env.unordered start x ∧ (∃ y ∈ S, fix y = x.forget) ∧
      stepAt c env.unordered x .terminate = some m := by
  induction hr with
  | refl => exact .inl hs
  | step u v w src hstep rest ih =>
    obtain ⟨y, hy, he⟩ := hs
    obtain ⟨hu, hnext⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp hc y hy)
    rw [he] at hu hnext
    cases src with
    | strand s =>
      obtain ⟨v', hv', heq⟩ := checked_step_forget h0 (ht _ hu) hk hstep
      have reach : Reaches c env.unordered (Machine.start c) v := from₀.tail hstep
      have hv : ∃ y ∈ S, fix y = v.forget := by
        apply kept_of_memLike hsame _ (hfix v reach)
        rw [← heq]
        exact List.all_eq_true.mp hnext v' (mem_nextMachines (s := .strand s) hv')
      rcases ih reach hv with hw | ⟨x, hx, hxs, hxt⟩
      · exact .inl hw
      · exact .inr ⟨x, Reaches.step _ _ _ _ hstep hx, hxs, hxt⟩
    | host s =>
      rw [checked_no_host (ht _ hu) s] at hstep
      cases hstep
    | terminate =>
      have hw : w = v := reaches_from_ended rest (terminate_shape hstep).1
      subst hw
      exact .inr ⟨u, Reaches.refl _, ⟨y, hy, he⟩, hstep⟩

/-- Every prefix under the same choice, with every order open, reaches a
machine whose projection passes the test, or the host's termination of one
that a prefix reaches, where `same` finds alike only machines `fix` makes
equal and `fix` leaves the projection of each machine an execution reaches as
it is. No strand is stuck in the original machine, and where
the projection passes the test, the original machine is final only if its
projection is final under the checked environment, which names no
termination. -/
theorem closes_reaches {fuel : Nat} (hc : closes c e₀.unordered test fix same fuel = true)
    (h0 : e₀.inputs.termination = none)
    (ht : ∀ x, test x = true → checkedAt c e₀ k x = true)
    (hsame : ∀ x y, same x y = true → fix x = fix y)
    (hfix : ∀ x, Reaches c env.unordered (Machine.start c) x → fix x.forget = x.forget)
    (hk : env.overlap k.1 k.2 = e₀.overlap k.1 k.2)
    (hr : Reaches c env.unordered (Machine.start c) m) :
    (∀ s why, stepStrand c env.unordered m s ≠ .stop (.stuck why)) ∧
      ((test m.forget = true ∧ (Final c env.unordered m → Final c e₀.unordered m.forget)) ∨
        ∃ x, Reaches c env.unordered (Machine.start c) x ∧ test x.forget = true ∧
          stepAt c env.unordered x .terminate = some m) := by
  unfold closes at hc
  split at hc
  · rename_i S _
    obtain ⟨hclosed, hstart⟩ := Bool.and_eq_true_iff.mp hc
    have passes : ∀ x : Machine P, (∃ y ∈ S, fix y = x) → test x = true := by
      rintro _ ⟨y, hy, rfl⟩
      exact (Bool.and_eq_true_iff.mp (List.all_eq_true.mp hclosed y hy)).1
    rcases closedUnder_reaches h0 hclosed ht hsame hfix hk hr (Reaches.refl _)
        (kept_of_memLike hsame hstart (hfix _ (Reaches.refl _))) with hmem | ⟨x, hx, hxs, hxt⟩
    · have hm := passes _ hmem
      exact ⟨checked_not_stuck (ht _ hm) hk, .inl ⟨hm, checked_final h0 (ht _ hm) hk⟩⟩
    · refine ⟨fun s why hs => ?_, .inr ⟨x, hx, passes _ hxs, hxt⟩⟩
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (terminate_shape hxt).1
      simp [stepStrand, hv] at hs
  · contradiction

end Soundness

end Kernel
