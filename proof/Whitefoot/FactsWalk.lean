import Whitefoot.StateWitness
import Whitefoot.ReadyArrivalsProof
import Whitefoot.CoverCheck
import Whitefoot.Walk

/-!
# The walk that checks each ready strand's state at every machine (part L8)

`CoveredRuns` (`ReadyArrivals.lean`) says that at every machine of every
execution each strand that executes a row next is covered by the state of its
point. This file decides it for a source program by a walk of every
interleaving (`walk`, `Walk.lean`) and proves that a true walk gives it
(`FactsWalkCovered`).

The walk's `node` sees only the machine and its `carry` only the machine a
step reaches, so the check is in the carry (`factsStep`). Along each sequence
of steps it keeps the machine before (`prev`); the records of the arrivals so
far, advanced by the step `arrivalRecords` takes (`arrivalsInto` over
`stepArrivals`); each activation's witness (`Wit`, `StateWitness.lean`), set
at each arrival from the edge it took (`SrcCode.arrive`); and the problems
found so far. At each machine it decides cover with `checkCovers` for every
ready strand (`readyOf`), reading the strand as `readyArrivals` reads it, and
adds each problem with its point, its strand and whether the strand arrived
at that step; an arrival over no edge of the code, or over more than one, is a
problem too. Where no strand has a step the walk tests that no problem was
found (`factsLeaf`). On a code whose states cover every machine the list stays
empty; on a wrong code it says where the check failed.

A true walk gives `CoveredRuns` under every environment with every order
open, provided its `node` holds only where no strand reads the environment
(`walk_unordered_envFree`): every machine of an execution is the end of a
path from the start, along which the carry's records are `arrivalRecords`'s
and its problems end with that machine's (`factsAlong_execution`); the path
goes on to a machine where no strand has a step (`walk_ends`), whose leaf
found no problem (`walk_final`); problems are only added
(`carryAlong_problems`); and a check with no problem gives cover
(`checkCovers_covers`). The witness bears on whether the walk passes, not on
what a true walk proves.

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L8's state and part L1's machine, for part L14's first
case (`FirstCaseFacts.lean`) and its division variants.
-/

namespace Kernel

/-- What the facts walk reads of a source program: the source, its symbolic
code, the one derivation, how the history is read of a trace, and the binding
that holds the reference a root stands for (`placesAt`). -/
structure FactsSpec (σ : StateSetting) where
  src : Source
  sym : SrcCode σ
  derives : State σ → Obligation → Bool
  hist : Array Event → σ.History
  referent : String → Option String

/-- A problem the facts walk found: the point and strand it is of, whether
the strand arrived at that point at that step, and what failed. -/
structure FactsProblem where
  point : SourcePt
  strand : StrandId
  arrived : Bool
  text : String

/-- What the facts walk carries along a sequence of steps: the machine it
reached, the records of the arrivals so far, each activation's witness and the
problems found so far. -/
structure FactsCarry where
  prev : Machine SourcePt
  records : ArrivalState SourcePt
  wits : List (ActId × Wit)
  problems : List FactsProblem

section
variable {σ : StateSetting}

/-- The witness an arrival `a` into machine `m` leaves its activation, with
the problem of its edge: where its point has a state and its activation a
witness, the one edge of the code from the activation's last point to this
one sets it (`witnessOver`), no edge or more than one being a problem; where
either is missing, the witness begins again. -/
def witAt (F : FactsSpec σ) (m : Machine SourcePt) (wits : List (ActId × Wit)) (a : StepArrival SourcePt) :
    Wit × List String :=
  match stateAt F.sym F.derives (SPt.of a.frame.point), wits.lookup a.frame.act with
  | some st, some w =>
    match F.sym.arrive w.last a.frame.point with
    | [x] =>
      ({ witnessOver st w x (placesAt m.store a.frame.act F.referent) m.store with last := a.frame.point }, [])
    | [] =>
      ({ w with last := a.frame.point },
        [s!"no edge of the symbolic code from {w.last.pos}, phase {w.last.phase}"])
    | _ =>
      ({ w with last := a.frame.point }, [s!"more than one edge from {w.last.pos}, phase {w.last.phase}"])
  | _, _ => ({ last := a.frame.point }, [])

/-- The witnesses after the arrivals `as` into machine `m`, in order, and the
problem of each arrival's edge with its strand. -/
def witsAfter (F : FactsSpec σ) (m : Machine SourcePt) (wits : List (ActId × Wit))
    (as : List (StepArrival SourcePt)) : List (ActId × Wit) × List (StrandId × String) :=
  as.foldl (fun (acc : List (ActId × Wit) × List (StrandId × String)) (a : StepArrival SourcePt) =>
    ((a.frame.act, (witAt F m acc.1 a).1) :: acc.1.filter (fun (p : ActId × Wit) => p.1 != a.frame.act),
      acc.2 ++ (witAt F m acc.1 a).2.map fun t => (a.strand, t))) (wits, [])

/-- The problems of the cover of strand `s` in frame `f` of machine `m`, read
from the records `records` as `readyArrivals` reads it, under the witness of
its activation: none where its point's state covers it by `checkCovers`. -/
def readyCheck (F : FactsSpec σ) (records : ArrivalState SourcePt) (wits : List (ActId × Wit))
    (m : Machine SourcePt) (s : StrandId) (f : Frame SourcePt) : List String :=
  match stateAt F.sym F.derives (SPt.of f.point) with
  | none => ["no state"]
  | some st =>
    (checkCovers σ st (arrivalRead σ F.hist F.referent (some records) s f m)
      (witnessValuation F.src (arrivalRead σ F.hist F.referent (some records) s f m) f.act f.point
        ((wits.lookup f.act).getD { last := f.point }))
      fun _ => "").problems

/-- The problems of every ready strand of machine `m`: its arrival's edge's,
then its cover's. -/
def readyProblems (F : FactsSpec σ) (records : ArrivalState SourcePt) (wits : List (ActId × Wit))
    (found : List (StrandId × String)) (arrived : List StrandId) (m : Machine SourcePt) : List FactsProblem :=
  (readyOf m).flatMap fun (sf : StrandId × Frame SourcePt) =>
    (((found.filter fun (p : StrandId × String) => p.1 == sf.1).map (·.2)) ++
        readyCheck F records wits m sf.1 sf.2).map
      fun t => ({ point := sf.2.point, strand := sf.1, arrived := arrived.contains sf.1, text := t } : FactsProblem)

/-- The carry after the arrivals `as` into machine `m`, from the records,
witnesses and problems before them. -/
def factsFrom (F : FactsSpec σ) (records : ArrivalState SourcePt) (wits : List (ActId × Wit))
    (problems : List FactsProblem) (as : List (StepArrival SourcePt)) (m : Machine SourcePt) : FactsCarry :=
  { prev := m,
    records := arrivalsInto F.sym.joinOf F.sym.preds records as m,
    wits := (witsAfter F m wits as).1,
    problems := problems ++
      readyProblems F (arrivalsInto F.sym.joinOf F.sym.preds records as m) (witsAfter F m wits as).1
        (witsAfter F m wits as).2 (as.map (·.strand)) m }

/-- The carry at an execution's start machine `m`: its arrivals are each
strand's running frame. -/
def factsStart (F : FactsSpec σ) (m : Machine SourcePt) : FactsCarry :=
  factsFrom F (fun _ _ => none) [] [] (startArrivals m) m

/-- The carry after the step to machine `m`. -/
def factsStep (F : FactsSpec σ) (k : FactsCarry) (m : Machine SourcePt) : FactsCarry :=
  factsFrom F k.records k.wits k.problems (stepArrivals k.prev m) m

/-- The test where no strand has a step: no problem was found. -/
def factsLeaf (k : FactsCarry) (_ : Machine SourcePt) : Bool := k.problems.isEmpty

/-- The facts walk of code `c` under `env`: every interleaving from the
start, `node` tested at each machine, cover at each ready strand of each
machine, and no sequence of steps taking `n` steps. -/
def factsWalk {C : Type} [Code C SourcePt] (F : FactsSpec σ) (c : C) (env : Env)
    (node : Machine SourcePt → Bool) (n : Nat) : Bool :=
  walk c env node (factsStep F) factsLeaf n (factsStart F (Machine.start c)) (Machine.start c)

/-- The carry after the steps of the strands `w` from the start. -/
def factsAlong {C : Type} [Code C SourcePt] (F : FactsSpec σ) (c : C) (env : Env) (w : List StrandId) :
    FactsCarry :=
  carryAlong c env (factsStep F) (factsStart F (Machine.start c)) (Machine.start c) w

end

/-- A true facts walk of a source program, whose `node` holds only where no
strand reads the environment, covers every ready strand of every machine of
every execution under every environment with every order open. -/
def FactsWalkCovered : Prop :=
  ∀ (σ : StateSetting) (C : Type) [Code C SourcePt] (F : FactsSpec σ) (c : C) (e₀ : Env)
    (node : Machine SourcePt → Bool) (n : Nat),
    (∀ x, node x = true → envFree c x = true) → factsWalk F c e₀.unordered node n = true →
    ∀ env : Env, CoveredRuns σ F.sym c env.unordered F.derives F.hist F.sym.joinOf F.sym.preds F.referent SPt.of

/-! ## What a true facts walk proves -/

section Proofs
open ReadyArrivalsProof

/-- The value carried along a sequence of steps and more steps after it is
the value at its end carried along the rest. -/
theorem carryAlong_append_path {C P α : Type} [Code C P] {c : C} {env : Env} {carry : α → Machine P → α} :
    ∀ {w w' : List StrandId} {a : α} {m m' : Machine P}, Confluence.Path (stepBy c env) m w m' →
      carryAlong c env carry a m (w ++ w') = carryAlong c env carry (carryAlong c env carry a m w) m' w'
  | [], w', a, m, m', hp => by
    cases hp
    first
      | rfl
      | simp [carryAlong]
  | s :: w, w', a, m, m', hp => by
    obtain ⟨m₁, hs, hp'⟩ := Confluence.Path.uncons hp
    rw [List.cons_append, carryAlong_cons hs, carryAlong_cons hs]
    exact carryAlong_append_path hp'

section
variable {P : Type} [BEq P] {joinOf : P → Option String} {preds : P → List P}

theorem recordsAfter_succ :
    ∀ (rest : List (Machine P)) (w : ArrivalState P) (m : Machine P) (j : Nat) {x y : Machine P}
      {r : ArrivalState P},
      (m :: rest)[j]? = some x → (m :: rest)[j + 1]? = some y →
      (w :: recordsAfter joinOf preds w m rest)[j]? = some r →
      (w :: recordsAfter joinOf preds w m rest)[j + 1]? =
        some (arrivalsInto joinOf preds r (stepArrivals x y) y)
  | [], _, _, _, _, _, _, _, hy, _ => by simp at hy
  | m' :: rest, w, m, 0, x, y, r, hx, hy, hr => by
    have e : recordsAfter joinOf preds w m (m' :: rest) =
        arrivalsInto joinOf preds w (stepArrivals m m') m' ::
          recordsAfter joinOf preds (arrivalsInto joinOf preds w (stepArrivals m m') m') m' rest := rfl
    rw [List.getElem?_cons_zero, Option.some.injEq] at hx hr
    rw [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hy
    rw [← hx, ← hy, ← hr, List.getElem?_cons_succ, e, List.getElem?_cons_zero]
  | m' :: rest, w, m, j + 1, x, y, r, hx, hy, hr => by
    have e : recordsAfter joinOf preds w m (m' :: rest) =
        arrivalsInto joinOf preds w (stepArrivals m m') m' ::
          recordsAfter joinOf preds (arrivalsInto joinOf preds w (stepArrivals m m') m') m' rest := rfl
    rw [List.getElem?_cons_succ] at hx hy hr ⊢
    rw [e] at hr ⊢
    exact recordsAfter_succ rest _ m' j hx hy hr

/-- The records after an execution's start are those of its start's
arrivals. -/
theorem arrivalRecords_zero {l : List (Machine P)} {m₀ : Machine P} (h : l[0]? = some m₀) :
    (arrivalRecords joinOf preds l)[0]? =
      some (arrivalsInto joinOf preds (fun _ _ => none) (startArrivals m₀) m₀) := by
  cases l with
  | nil => simp at h
  | cons x rest =>
    rw [List.getElem?_cons_zero, Option.some.injEq] at h
    have e : arrivalRecords joinOf preds (x :: rest) =
        arrivalsInto joinOf preds (fun _ _ => none) (startArrivals x) x ::
          recordsAfter joinOf preds (arrivalsInto joinOf preds (fun _ _ => none) (startArrivals x) x) x rest :=
      rfl
    rw [← h, e, List.getElem?_cons_zero]

/-- The records after each step are those before it advanced by the step's
arrivals. -/
theorem arrivalRecords_succ {l : List (Machine P)} {j : Nat} {x y : Machine P} {r : ArrivalState P}
    (hx : l[j]? = some x) (hy : l[j + 1]? = some y) (hr : (arrivalRecords joinOf preds l)[j]? = some r) :
    (arrivalRecords joinOf preds l)[j + 1]? = some (arrivalsInto joinOf preds r (stepArrivals x y) y) := by
  cases l with
  | nil => simp at hx
  | cons m₀ rest =>
    have e : arrivalRecords joinOf preds (m₀ :: rest) =
        arrivalsInto joinOf preds (fun _ _ => none) (startArrivals m₀) m₀ ::
          recordsAfter joinOf preds (arrivalsInto joinOf preds (fun _ _ => none) (startArrivals m₀) m₀) m₀ rest :=
      rfl
    rw [e] at hr ⊢
    exact recordsAfter_succ rest _ m₀ j hx hy hr

/-- Each member of `readyArrivals` is a ready strand of a machine of the
list, read from the records after that machine's step. -/
theorem mem_readyArrivals_of {σ : StateSetting} {hist : Array Event → σ.History}
    {referent : String → Option String} {l : List (Machine P)} {x : P × ArrivalAt σ}
    (h : x ∈ readyArrivals σ hist joinOf preds referent l) :
    ∃ (i : Nat) (m : Machine P) (s : StrandId) (f : Frame P), l[i]? = some m ∧ (s, f) ∈ readyOf m ∧
      x = (f.point, arrivalRead σ hist referent (arrivalRecords joinOf preds l)[i]? s f m) := by
  unfold readyArrivals at h
  obtain ⟨i, _, hx⟩ := List.mem_flatMap.mp h
  revert hx
  cases hm : l[i]? with
  | none => intro hx; simp at hx
  | some m =>
    intro hx
    obtain ⟨⟨s, f⟩, hsf, e⟩ := List.mem_map.mp hx
    exact ⟨i, m, s, f, hm, hsf, e.symm⟩

end

variable {σ : StateSetting}

/-- A carry kept for machine `m`: it reached `m`, and its problems end with
the problems of `m`'s ready strands under its records and witnesses. -/
abbrev FactsKept (F : FactsSpec σ) (k : FactsCarry) (m : Machine SourcePt) : Prop :=
  k.prev = m ∧ ∃ (pre : List FactsProblem) (found : List (StrandId × String)) (arrived : List StrandId),
    k.problems = pre ++ readyProblems F k.records k.wits found arrived m

theorem factsFrom_kept (F : FactsSpec σ) (r : ArrivalState SourcePt) (w : List (ActId × Wit))
    (p : List FactsProblem) (as : List (StepArrival SourcePt)) (m : Machine SourcePt) :
    FactsKept F (factsFrom F r w p as m) m :=
  ⟨rfl, p, (witsAfter F m w as).2, as.map (·.strand), rfl⟩

theorem factsStep_problems (F : FactsSpec σ) (k : FactsCarry) (m : Machine SourcePt) :
    ∃ Y, (factsStep F k m).problems = k.problems ++ Y :=
  ⟨readyProblems F (factsStep F k m).records (factsStep F k m).wits
    (witsAfter F m k.wits (stepArrivals k.prev m)).2 ((stepArrivals k.prev m).map (·.strand)) m, rfl⟩

/-- Along any steps, the facts walk only adds problems. -/
theorem carryAlong_problems {C : Type} [Code C SourcePt] {F : FactsSpec σ} {c : C} {env : Env} :
    ∀ (w : List StrandId) (k : FactsCarry) (m : Machine SourcePt),
      ∃ X, (carryAlong c env (factsStep F) k m w).problems = k.problems ++ X
  | [], k, m => ⟨[], by simp [carryAlong]⟩
  | s :: w, k, m => by
    cases hs : stepBy c env m s with
    | none => exact ⟨[], by simp [carryAlong, hs]⟩
    | some m' =>
      obtain ⟨Y, hY⟩ := factsStep_problems F k m'
      obtain ⟨X, hX⟩ := carryAlong_problems (F := F) (c := c) (env := env) w (factsStep F k m') m'
      exact ⟨Y ++ X, by rw [carryAlong_cons hs, hX, hY, List.append_assoc]⟩

theorem factsAlong_nil {C : Type} [Code C SourcePt] (F : FactsSpec σ) (c : C) (env : Env) :
    factsAlong F c env [] = factsStart F (Machine.start c) := rfl

/-- At each machine of an execution, the carry along the steps that reach it
from the start reached it, has the records `arrivalRecords` gives there, and
its problems end with that machine's. -/
theorem factsAlong_execution {C : Type} [Code C SourcePt] {F : FactsSpec σ} {c : C} {env : Env}
    {ms : List (Machine SourcePt)} (ex : Execution c env ms) :
    ∀ (i : Nat) (m : Machine SourcePt), (fromStart ms)[i]? = some m →
      ∃ w, Confluence.Path (stepBy c env) (Machine.start c) w m ∧ FactsKept F (factsAlong F c env w) m ∧
        (arrivalRecords F.sym.joinOf F.sym.preds (fromStart ms))[i]? = some (factsAlong F c env w).records
  | 0, m, hm => by
    have h0 := (execution_steps ex).1
    rw [h0] at hm
    cases hm
    refine ⟨[], Confluence.Path.nil _, ?_, ?_⟩
    · rw [factsAlong_nil]
      exact factsFrom_kept _ _ _ _ _ _
    · rw [factsAlong_nil]
      exact arrivalRecords_zero h0
  | i + 1, m', hm' => by
    obtain ⟨m, hm⟩ := prev_some hm'
    obtain ⟨w, hp, ⟨hprev, _⟩, hr⟩ := factsAlong_execution (F := F) ex i m hm
    obtain ⟨s, hs⟩ := (execution_steps ex).2 i m m' hm hm'
    have e : factsAlong F c env (w ++ [s]) = factsStep F (factsAlong F c env w) m' :=
      carryAlong_append_step hp hs
    refine ⟨w ++ [s], hp.append (Confluence.Path.cons m m' m' s [] hs (Confluence.Path.nil m')), ?_, ?_⟩
    · rw [e]
      exact factsFrom_kept _ _ _ _ _ _
    · rw [e, arrivalRecords_succ hm hm' hr]
      show some _ = some (arrivalsInto F.sym.joinOf F.sym.preds (factsAlong F c env w).records
        (stepArrivals (factsAlong F c env w).prev m') m')
      rw [hprev]

/-- Where no problem is found of a ready strand, its point's state covers
it. -/
theorem readyCheck_covers {F : FactsSpec σ} {records : ArrivalState SourcePt} {wits : List (ActId × Wit)}
    {m : Machine SourcePt} {s : StrandId} {f : Frame SourcePt} (h : readyCheck F records wits m s f = []) :
    ∃ st, stateAt F.sym F.derives (SPt.of f.point) = some st ∧
      Covers σ st (arrivalRead σ F.hist F.referent (some records) s f m) := by
  unfold readyCheck at h
  split at h
  · simp at h
  · rename_i st hst
    exact ⟨st, hst, checkCovers_covers h rfl rfl⟩

/-- Where a machine's ready strands have no problem, none of them has. -/
theorem readyProblems_nil {F : FactsSpec σ} {records : ArrivalState SourcePt} {wits : List (ActId × Wit)}
    {found : List (StrandId × String)} {arrived : List StrandId} {m : Machine SourcePt}
    (h : readyProblems F records wits found arrived m = []) {s : StrandId} {f : Frame SourcePt}
    (hm : (s, f) ∈ readyOf m) : readyCheck F records wits m s f = [] := by
  unfold readyProblems at h
  have h1 := List.flatMap_eq_nil_iff.mp h (s, f) hm
  simp only [List.map_eq_nil_iff, List.append_eq_nil_iff] at h1
  exact h1.2

/-- A true facts walk covers every ready strand of every execution under
every environment with every order open. -/
theorem factsWalk_covered {C : Type} [Code C SourcePt] {F : FactsSpec σ} {c : C} {e₀ : Env}
    {node : Machine SourcePt → Bool} {n : Nat} (hnode : ∀ x, node x = true → envFree c x = true)
    (h : factsWalk F c e₀.unordered node n = true) (env : Env) :
    CoveredRuns σ F.sym c env.unordered F.derives F.hist F.sym.joinOf F.sym.preds F.referent SPt.of := by
  have hw : walk c env.unordered node (factsStep F) factsLeaf n (factsStart F (Machine.start c))
      (Machine.start c) = true := by
    rw [walk_unordered_envFree (env₂ := e₀) hnode]
    exact h
  intro ms ex x hx
  obtain ⟨i, m, s, f, hm, hr, rfl⟩ := mem_readyArrivals_of hx
  obtain ⟨w, hp, ⟨_, pre, found, arrived, hprob⟩, hrec⟩ := factsAlong_execution (F := F) ex i m hm
  obtain ⟨m'', hr'', hfin⟩ := walk_ends hw (reaches_iff_path.mpr ⟨w, hp⟩)
  obtain ⟨w', hp'⟩ := reaches_iff_path.mp hr''
  have hleaf := walk_final hw (hp.append hp') hfin
  have hsplit : carryAlong c env.unordered (factsStep F) (factsStart F (Machine.start c)) (Machine.start c)
      (w ++ w') = carryAlong c env.unordered (factsStep F) (factsAlong F c env.unordered w) m w' :=
    carryAlong_append_path hp
  obtain ⟨X, hX⟩ := carryAlong_problems (F := F) (c := c) (env := env.unordered) w'
    (factsAlong F c env.unordered w) m
  have hend : (carryAlong c env.unordered (factsStep F) (factsAlong F c env.unordered w) m w').problems.isEmpty =
      true := by
    rw [← hsplit]
    exact hleaf
  rw [hX, List.isEmpty_iff, List.append_eq_nil_iff, hprob, List.append_eq_nil_iff] at hend
  rw [hrec]
  exact readyCheck_covers (readyProblems_nil hend.1.2 hr)

/-- A path from a machine that is the newest of an execution ends at the
newest machine of another. -/
theorem execution_of_path {C P : Type} [Code C P] {c : C} {env : Env} {m₀ m : Machine P}
    {w : List StrandId} (hp : Confluence.Path (stepBy c env) m₀ w m) :
    ∀ ms, Execution c env (m₀ :: ms) → ∃ ms', Execution c env (m :: ms') := by
  induction hp with
  | nil m => exact fun ms hms => ⟨ms, hms⟩
  | cons m₀ m₁ m₂ s w hs _ ih =>
    intro ms hms
    exact ih (m₀ :: ms)
      (show (∃ s, stepBy c env m₀ s = some m₁) ∧ Execution c env (m₀ :: ms) from ⟨⟨s, hs⟩, hms⟩)

/-- Every machine the start reaches is the newest of an execution. -/
theorem execution_of_reaches {C P : Type} [Code C P] {c : C} {env : Env} {m : Machine P}
    (h : Reaches c env (Machine.start c) m) : ∃ ms, Execution c env (m :: ms) := by
  obtain ⟨w, hp⟩ := reaches_iff_path.mp h
  exact execution_of_path hp [] (show Machine.start c = Machine.start c from rfl)

/-- Where every execution is covered, so is every ready strand of every
machine the start reaches, read from some records. -/
theorem covered_of_reaches {C P C' P' : Type} {σ : StateSetting} [BEq P] [SymCode C P σ] [Code C' P']
    [BEq P'] {sym : C} {code : C'} {env : Env} {derives : State σ → Obligation → Bool}
    {hist : Array Event → σ.History} {joinOf : P' → Option String} {preds : P' → List P'}
    {referent : String → Option String} {pointOf : P' → P}
    (cov : CoveredRuns σ sym code env derives hist joinOf preds referent pointOf) {m : Machine P'}
    (h : Reaches code env (Machine.start code) m) {s : StrandId} {f : Frame P'} (hr : Ready m s f) :
    ∃ (w : Option (ArrivalState P')) (st : State σ), stateAt sym derives (pointOf f.point) = some st ∧
      Covers σ st (arrivalRead σ hist referent w s f m) := by
  obtain ⟨ms, ex⟩ := execution_of_reaches h
  have hm : (fromStart (m :: ms))[ms.length]? = some m := fromStart_last m ms
  have nd := strandIds_nodup (execution_reaches ex _ _ hm)
  obtain ⟨st, hst, hc⟩ := cov (m :: ms) ex _ (mem_readyArrivals hm ((readyOf_iff nd).mpr hr))
  exact ⟨_, st, hst, hc⟩

theorem factsWalk_covers : FactsWalkCovered := by
  intro σ C _ F c e₀ node n hnode h env
  exact factsWalk_covered hnode h env

end Proofs

end Kernel
