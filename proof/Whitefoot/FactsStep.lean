module

public import Whitefoot.StateWitness
public import Whitefoot.ReadyArrivalsProof
public import Whitefoot.CoverCheck

/-!
# The check of each ready strand's state at one machine (part L8)

`CoveredRuns` (`ReadyArrivals.lean`) says that at every machine of every
execution each strand that executes a row next is covered by the state of its
point. This file gives the check of one step that the facts closure
(`FactsClosure.lean`) runs at each machine it gathers, and that the first
case's fixture folds along an execution (`Fixtures/FirstCaseStates.lean`):
the records of the arrivals so far, advanced by the step `arrivalRecords`
takes (`arrivalsInto` over `stepArrivals`); each activation's witness (`Wit`,
`StateWitness.lean`), set at each arrival from the edge it took
(`SrcCode.arrive`); and the problems found. At each machine it decides cover
with `checkCovers` for every ready strand (`readyOf`), reading the strand as
`readyArrivals` reads it, and adds each problem with its point, its strand
and whether the strand arrived at that step; an arrival over no edge of the
code, or over more than one, is a problem too. On a code whose states cover
every machine the list stays empty; on a wrong code it says where the check
failed. A check with no problem gives cover (`readyCheck_covers`). The
witness bears on whether the check passes, not on what a passing check
proves.

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L8's state and part L1's machine, for part L14's first
case (`FirstCaseFacts.lean`) and its division variants.
-/

@[expose] public section


namespace Kernel

/-- What the facts check reads of a source program: the source, its symbolic
code, the one derivation, how the history is read of a trace, and the binding
that holds the reference a root stands for (`placesAt`). -/
structure FactsSpec (σ : StateSetting) where
  src : Source
  sym : SrcCode σ
  derives : State σ → Obligation → Bool
  hist : Array Event → σ.History
  referent : String → Option String

/-- A problem the facts check found: the point and strand it is of, whether
the strand arrived at that point at that step, and what failed. -/
structure FactsProblem where
  point : SourcePt
  strand : StrandId
  arrived : Bool
  text : String

/-- What the facts check carries along a sequence of steps: the machine it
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
one sets it (`Wit.after`), no edge or more than one being a
problem; where either is missing, the witness begins again. `records` are the
records after the step into `m`, and `now` is the history there. -/
def witAt (F : FactsSpec σ) (records : ArrivalState SourcePt) (now : σ.History) (m : Machine SourcePt) (wits : List (ActId × Wit)) (a : StepArrival SourcePt) :
    Wit × List String :=
  match stateAt F.sym F.derives (SPt.of a.frame.point), wits.lookup a.frame.act with
  | some st, some w =>
    match F.sym.arrive w.last a.frame.point with
    | [x] =>
      let read := arrivalRead σ (fun _ => now) F.referent (some records) a.strand a.frame m
      ({ w.after (stateAt F.sym F.derives) st x read (witnessValuation F.src read a.frame.act a.frame.point)
            (rootHeldBy F.referent read.entry m.store read.place a.frame.act) with
          last := a.frame.point }, [])
    | [] =>
      ({ w with last := a.frame.point },
        [s!"no edge of the symbolic code from {w.last.pos}, phase {w.last.phase}"])
    | _ =>
      ({ w with last := a.frame.point }, [s!"more than one edge from {w.last.pos}, phase {w.last.phase}"])
  | _, _ => ({ last := a.frame.point }, [])

/-- The witnesses after the arrivals `as` into machine `m`, in order, and the
problem of each arrival's edge with its strand. -/
def witsAfter (F : FactsSpec σ) (records : ArrivalState SourcePt) (now : σ.History) (m : Machine SourcePt)
    (wits : List (ActId × Wit)) (as : List (StepArrival SourcePt)) : List (ActId × Wit) × List (StrandId × String) :=
  as.foldl (fun (acc : List (ActId × Wit) × List (StrandId × String)) (a : StepArrival SourcePt) =>
    ((a.frame.act, (witAt F records now m acc.1 a).1) :: acc.1.filter (fun (p : ActId × Wit) => p.1 != a.frame.act),
      acc.2 ++ (witAt F records now m acc.1 a).2.map fun t => (a.strand, t))) (wits, [])

/-- The problems of the cover of strand `s` in frame `f` of machine `m`, read
from the records `records` and the history `now` as `readyArrivals` reads it, under the witness of
its activation: none where its point's state covers it by `checkCovers`. -/
def readyCheck (F : FactsSpec σ) (records : ArrivalState SourcePt) (now : σ.History) (wits : List (ActId × Wit))
    (m : Machine SourcePt) (s : StrandId) (f : Frame SourcePt) : List String :=
  match stateAt F.sym F.derives (SPt.of f.point) with
  | none => ["no state"]
  | some st =>
    (checkCovers σ st (arrivalRead σ (fun _ => now) F.referent (some records) s f m)
      (witnessValuation F.src (arrivalRead σ (fun _ => now) F.referent (some records) s f m) f.act f.point
        ((wits.lookup f.act).getD { last := f.point }))
      fun _ => "").problems

/-- The problems of every ready strand of machine `m`: its arrival's edge's,
then its cover's. -/
def readyProblems (F : FactsSpec σ) (records : ArrivalState SourcePt) (now : σ.History) (wits : List (ActId × Wit))
    (found : List (StrandId × String)) (arrived : List StrandId) (m : Machine SourcePt) : List FactsProblem :=
  (readyOf m).flatMap fun (sf : StrandId × Frame SourcePt) =>
    (((found.filter fun (p : StrandId × String) => p.1 == sf.1).map (·.2)) ++
        readyCheck F records now wits m sf.1 sf.2).map
      fun t => ({ point := sf.2.point, strand := sf.1, arrived := arrived.contains sf.1, text := t } : FactsProblem)

/-- The carry after the arrivals `as` into machine `m`, from the records,
witnesses and problems before them. -/
def factsFrom (F : FactsSpec σ) (records : ArrivalState SourcePt) (wits : List (ActId × Wit))
    (problems : List FactsProblem) (as : List (StepArrival SourcePt)) (m : Machine SourcePt) : FactsCarry :=
  { prev := m,
    records := arrivalsInto F.sym.joinOf F.sym.preds F.sym.opens records as m,
    wits := (witsAfter F (arrivalsInto F.sym.joinOf F.sym.preds F.sym.opens records as m) (F.hist m.trace) m wits as).1,
    problems := problems ++
      readyProblems F (arrivalsInto F.sym.joinOf F.sym.preds F.sym.opens records as m) (F.hist m.trace)
        (witsAfter F (arrivalsInto F.sym.joinOf F.sym.preds F.sym.opens records as m) (F.hist m.trace) m wits as).1
        (witsAfter F (arrivalsInto F.sym.joinOf F.sym.preds F.sym.opens records as m) (F.hist m.trace) m wits as).2 (as.map (·.strand)) m }

/-- The carry at an execution's start machine `m`: its arrivals are each
strand's running frame. -/
def factsStart (F : FactsSpec σ) (m : Machine SourcePt) : FactsCarry :=
  factsFrom F [] [] [] (startArrivals m) m

/-- Witnesses use the same installation boundary as the records they read. -/
def survivingWits (wits : List (ActId × Wit)) (m n : Machine SourcePt) : List (ActId × Wit) :=
  match retiredAttempt? m n with
  | none => wits
  | some a => wits.filter fun e => !a.localAct e.1

/-- A step whose caller has also supplied the results of returns. -/
def factsAdvance (F : FactsSpec σ) (k : FactsCarry) (wits : List (ActId × Wit))
    (as : List (StepArrival SourcePt)) (m : Machine SourcePt) : FactsCarry :=
  factsFrom F (k.records.surviving k.prev m) (survivingWits wits k.prev m) k.problems as m

/-- The carry after the step to machine `m`. -/
def factsStep (F : FactsSpec σ) (k : FactsCarry) (m : Machine SourcePt) : FactsCarry :=
  factsAdvance F k k.wits (stepArrivals k.prev m) m

end

/-! ## What a passing check proves -/

section Proofs
open ReadyArrivalsProof

section
variable {P : Type} [BEq P] [PointReading P] {joinOf : JoinMap P} {preds : P → List P} {opens : P → List (String × String)}

theorem recordsAfter_succ :
    ∀ (rest : List (Machine P)) (w : ArrivalState P) (m : Machine P) (j : Nat) {x y : Machine P}
      {r : ArrivalState P},
      (m :: rest)[j]? = some x → (m :: rest)[j + 1]? = some y →
      (w :: recordsAfter joinOf preds opens w m rest)[j]? = some r →
      (w :: recordsAfter joinOf preds opens w m rest)[j + 1]? =
        some (arrivalsInto joinOf preds opens (r.surviving x y) (stepArrivals x y) y)
  | [], _, _, _, _, _, _, _, hy, _ => by simp at hy
  | m' :: rest, w, m, 0, x, y, r, hx, hy, hr => by
    have e : recordsAfter joinOf preds opens w m (m' :: rest) =
        arrivalsInto joinOf preds opens (w.surviving m m') (stepArrivals m m') m' ::
          recordsAfter joinOf preds opens (arrivalsInto joinOf preds opens (w.surviving m m') (stepArrivals m m') m') m' rest := rfl
    rw [List.getElem?_cons_zero, Option.some.injEq] at hx hr
    rw [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hy
    rw [← hx, ← hy, ← hr, List.getElem?_cons_succ, e, List.getElem?_cons_zero]
  | m' :: rest, w, m, j + 1, x, y, r, hx, hy, hr => by
    have e : recordsAfter joinOf preds opens w m (m' :: rest) =
        arrivalsInto joinOf preds opens (w.surviving m m') (stepArrivals m m') m' ::
          recordsAfter joinOf preds opens (arrivalsInto joinOf preds opens (w.surviving m m') (stepArrivals m m') m') m' rest := rfl
    rw [List.getElem?_cons_succ] at hx hy hr ⊢
    rw [e] at hr ⊢
    exact recordsAfter_succ rest _ m' j hx hy hr

/-- The records after an execution's start are those of its start's
arrivals. -/
theorem arrivalRecords_zero {l : List (Machine P)} {m₀ : Machine P} (h : l[0]? = some m₀) :
    (arrivalRecords joinOf preds opens l)[0]? =
      some (arrivalsInto joinOf preds opens [] (startArrivals m₀) m₀) := by
  cases l with
  | nil => simp at h
  | cons x rest =>
    rw [List.getElem?_cons_zero, Option.some.injEq] at h
    have e : arrivalRecords joinOf preds opens (x :: rest) =
        arrivalsInto joinOf preds opens [] (startArrivals x) x ::
          recordsAfter joinOf preds opens (arrivalsInto joinOf preds opens [] (startArrivals x) x) x rest :=
      rfl
    rw [← h, e, List.getElem?_cons_zero]

/-- The records after each step are those before it advanced by the step's
arrivals. -/
theorem arrivalRecords_succ {l : List (Machine P)} {j : Nat} {x y : Machine P} {r : ArrivalState P}
    (hx : l[j]? = some x) (hy : l[j + 1]? = some y) (hr : (arrivalRecords joinOf preds opens l)[j]? = some r) :
    (arrivalRecords joinOf preds opens l)[j + 1]? = some (arrivalsInto joinOf preds opens (r.surviving x y) (stepArrivals x y) y) := by
  cases l with
  | nil => simp at hx
  | cons m₀ rest =>
    have e : arrivalRecords joinOf preds opens (m₀ :: rest) =
        arrivalsInto joinOf preds opens [] (startArrivals m₀) m₀ ::
          recordsAfter joinOf preds opens (arrivalsInto joinOf preds opens [] (startArrivals m₀) m₀) m₀ rest :=
      rfl
    rw [e] at hr ⊢
    exact recordsAfter_succ rest _ m₀ j hx hy hr

/-- Each member of `readyArrivals` is a ready strand of a machine of the
list, read from the records after that machine's step. -/
theorem mem_readyArrivals_of {σ : StateSetting} {hist : Array Event → σ.History}
    {referent : String → Option String} {l : List (Machine P)} {x : P × ArrivalAt σ}
    (h : x ∈ readyArrivals σ hist joinOf preds opens referent l) :
    ∃ (i : Nat) (m : Machine P) (s : StrandId) (f : Frame P), l[i]? = some m ∧ (s, f) ∈ readyOf m ∧
      x = (f.point, arrivalRead σ hist referent (arrivalRecords joinOf preds opens l)[i]? s f m) := by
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

/-- Where no problem is found of a ready strand, its point's state covers
it. -/
theorem readyCheck_covers {F : FactsSpec σ} {records : ArrivalState SourcePt} {now : σ.History} {wits : List (ActId × Wit)}
    {m : Machine SourcePt} {s : StrandId} {f : Frame SourcePt} (h : readyCheck F records now wits m s f = []) :
    ∃ st, stateAt F.sym F.derives (SPt.of f.point) = some st ∧
      Covers σ st (arrivalRead σ (fun _ => now) F.referent (some records) s f m) := by
  unfold readyCheck at h
  split at h
  · simp at h
  · rename_i st hst
    exact ⟨st, hst, checkCovers_covers h rfl rfl⟩

/-- Where every execution is covered, so is every ready strand of every
machine of each, read from some records. -/
theorem covered_of_execution {C P C' P' : Type} {σ : StateSetting} [BEq P] [SymCode C P σ] [Code C' P']
    [BEq P'] [PointReading P'] {sym : C} {code : C'} {env : Env} {derives : State σ → Obligation → Bool}
    {hist : Array Event → σ.History} {joinOf : JoinMap P'} {preds : P' → List P'} {opens : P' → List (String × String)}
    {referent : String → Option String} {pointOf : P' → P}
    (cov : CoveredRuns σ sym code env derives hist joinOf preds opens referent pointOf) {ms : List (Machine P')}
    (ex : Execution code env ms) {m : Machine P'} (hm : m ∈ ms) {s : StrandId} {f : Frame P'}
    (hr : Ready m s f) :
    ∃ (w : Option (ArrivalState P')) (st : State σ), stateAt sym derives (pointOf f.point) = some st ∧
      Covers σ st (arrivalRead σ hist referent w s f m) := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp (List.mem_reverse.mpr hm)
  have hi' : (fromStart ms)[i]? = some m := hi
  have nd := strandIds_nodup (execution_reaches ex i m hi')
  obtain ⟨st, hst, hc⟩ := cov ms ex _ (mem_readyArrivals hi' ((readyOf_iff nd).mpr hr)) trivial
  exact ⟨_, st, hst, hc⟩

end Proofs

end Kernel
