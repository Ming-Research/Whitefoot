module

public import Whitefoot.ConcurrencyProof.HeldLive
public import Whitefoot.DescribeProof.ObjectsMade
public import Whitefoot.DescribeProof.UnheldStates
public import Whitefoot.OwnProofs.HandleMoves
public import Whitefoot.DescribeStatements.Others

/-!
# The states of shared objects along one execution prefix

`objects_prefix` proves `ObjectStatesHold` at the newest machine from the same
statement one machine earlier and from what the step between them did
(`ObjectStep`):

- it made the object, with a value of its type;
- it left the state of an object no strand held, or ended it;
- it completed the atomic statement that held the object, which waited for it
  earlier in this execution.

The invariants are asked only where no strand holds the object, so the writes
between a statement's rows owe nothing [SHARE-2, INV-2]. `guarded_at` then
gives what a guard reads. No premise mentions a description, an answer or
another execution.
-/

@[expose] public section


namespace Kernel.DescribeProof.ObjectPrefix

open ReadyArrivalsProof ObjectsMade

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {m m' : Machine SourcePt} {prior : List (Machine SourcePt)} {o : ObjId} {ty : (R.setting src).Ty} {own : R.BodyTy}

/-- A state that meets a type meets each other type the map gives the same. -/
theorem meets_other {sp : SourceStateParams (R.setting src)} {tc : TypeCells R.BodyTy}
    (types : TypesMatch sp tc (R.ownType src)) {m : Machine SourcePt} {o : ObjId} {t u : (R.setting src).Ty}
    {own : R.BodyTy} (ht : R.ownType src t = some own) (hu : R.ownType src u = some own)
    (met : R.StateMeets src m o t) : R.StateMeets src m o u := fun unheld =>
  ⟨(met unheld).1, fun v there =>
    let ⟨typed, invariants⟩ := (met unheld).2 v there
    ⟨types.typed t u own ht hu v typed, types.invariants t u own ht hu _ _ _ _ invariants⟩⟩

/-! ## One step -/

/-- A step at which an object appears, with the row and frame at its point. -/
structure Birth (R : Reader) (src : SourceProgram) (env : Env) (m m' : Machine SourcePt)
    (s : StrandId) (f : Frame SourcePt) (o : ObjId) : Prop where
  step : stepBy (R.code src) env m s = some m'
  ready : Ready m s f
  absent : m.obj? o = none
  present : m'.obj? o ≠ none

/-- Read the two consecutive machines of a creation from the execution
prefix ending just after it. -/
theorem birth_of {ms : List (Machine SourcePt)} {p : SourcePt} (made : R.MadeAt src env ms o p) :
    ∃ n n' later s f, (n' :: n :: later) <:+ ms ∧ Birth R src env n n' s f o ∧ f.point = p := by
  obtain ⟨j, n, n', s, f, first, second, absent, present, step, ready, point⟩ := made
  obtain ⟨more, before, eq, size⟩ := machine_at ms (j + 1) n' second
  cases before with
  | nil => simp at size
  | cons prev later =>
    have sub : (n' :: prev :: later) <:+ ms := ⟨more, eq.symm⟩
    have atPrev := place_of ((List.suffix_cons _ _).trans sub)
    rw [show later.length = j from Nat.succ.inj size] at atPrev
    have same : prev = n := Option.some.inj (atPrev.symm.trans first)
    subst prev
    exact ⟨n, n', later, s, f, sub, ⟨step, ready, absent, Option.isSome_iff_ne_none.1 present⟩, point⟩

/-- An atomic statement that waited for the object in `ms` left its state at
`m'` as the type it opened the state at asks. -/
def HandsBack (R : Reader) (src : SourceProgram) (ms : List (Machine SourcePt)) (m' : Machine SourcePt) (o : ObjId) :
    Prop :=
  ∃ (n : Machine SourcePt) (rest : List (Machine SourcePt)) (s : StrandId) (g : Frame SourcePt)
    (st0 : State (R.setting src)) (acts : List (Act (R.setting src))) (root ver : String) (u : (R.setting src).Ty)
    (site : String), (n :: rest) <:+ ms ∧ Reader.WaitsOn n s g o ∧ Reader.BoundObject n.store g.act o root ∧
      (SPt.of g.point, some st0, acts) ∈ (R.symbolic src).transfers (R.derives src) ∧
      Act.atomic root ver u site ∈ acts ∧ R.StateMeets src m' o u

/-- The types used to open an object in this execution prefix. -/
abbrev WaitsAs (R : Reader) := R.ShareWaits

/-- The local evidence about handing back, creating and waiting for objects. -/
structure ObjectActions (R : Reader) (src : SourceProgram) (env : Env) (m' m : Machine SourcePt)
    (rest : List (Machine SourcePt)) : Prop where
  handed : ∀ o, ∀ y ∈ m.strands, o ∈ y.holding → (∀ y ∈ m'.strands, o ∉ y.holding) → HandsBack R src (m :: rest) m' o
  born : ∀ s f o, Birth R src env m m' s f o → ∀ (acts : List (Act (R.setting src))) (x : String)
    (st : State (R.setting src)) (ty : (R.setting src).Ty), (SPt.of f.point, acts, x) ∈ (R.symbolic src).objects →
      R.stateAt src (SPt.of f.point) = some st → (st.applyAll acts).tyOf ((st.applyAll acts).canon x) = some ty →
      R.StateMeets src m' o ty
  waited : ∀ (o : ObjId) (p : SourcePt) (acts : List (Act (R.setting src))) (x : String) (st : State (R.setting src))
    (ty : (R.setting src).Ty) (own : R.BodyTy), R.MadeAt src env (m :: rest) o p →
      (SPt.of p, acts, x) ∈ (R.symbolic src).objects → R.stateAt src (SPt.of p) = some st →
      (st.applyAll acts).tyOf ((st.applyAll acts).canon x) = some ty → R.ownType src ty = some own →
      WaitsAs R src (m :: rest) o own
  supplied : ∀ s f o, Birth R src env m m' s f o → ∀ ty own,
    R.SuppliedShare src m s f o ty own → R.StateMeets src m' o ty

/-- What the step from `m`, with `rest` before it, to `m'` did to the shared
objects, and the one type each object made so far is waited for at. -/
structure ObjectStep (R : Reader) (src : SourceProgram) (env : Env) (m' m : Machine SourcePt)
    (rest : List (Machine SourcePt)) : Prop extends ObjectActions R src env m' m rest where
  left : ∀ o, m.obj? o ≠ none → (∀ y ∈ m.strands, o ∉ y.holding) → Kernel.UnheldStates.Left o m m'

/-- A previously recorded object either stays unheld or is handed back.
In the latter case use the type at the statement's own wait. -/
theorem preserved_at {sp : SourceStateParams (R.setting src)} {tc : TypeCells R.BodyTy}
    (types : TypesMatch sp tc (R.ownType src))
    (reach : Reaches (R.started src start received) env (Machine.start (R.started src start received)) m)
    {from_ : StepSource} (step : stepAt (R.started src start received) env m from_ = some m') (there : m.obj? o ≠ none)
    (left : (∀ y ∈ m.strands, o ∉ y.holding) → Kernel.UnheldStates.Left o m m')
    (handed : ∀ y ∈ m.strands, o ∈ y.holding → (∀ y ∈ m'.strands, o ∉ y.holding) → HandsBack R src (m :: prior) m' o)
    (type : R.ownType src ty = some own) (waits : WaitsAs R src (m :: prior) o own) (met : R.StateMeets src m o ty) :
    R.StateMeets src m' o ty := by
  by_cases unheld : ∀ y ∈ m.strands, o ∉ y.holding
  · exact UnheldStates.stateMeets_kept reach step (left unheld) unheld there met
  intro alone
  obtain ⟨y, mem, held⟩ : ∃ y ∈ m.strands, o ∈ y.holding :=
    Classical.byContradiction fun no => unheld fun y mem held => no ⟨y, mem, held⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, sub, wait, bound, edge, atomic, back⟩ := handed y mem held alone
  exact meets_other types (waits _ _ _ _ _ _ _ _ _ _ sub wait bound edge atomic) type back alone

/-! ## The execution -/

/-- At the start each object has the value it was brought with, and no row has
made one. -/
theorem objects_start (ex : Execution (R.started src start received) env [m]) :
    R.ObjectStatesHold src env start [m] := by
  constructor
  · intro _ _ _ _ _ _ _ _ created
    obtain ⟨_, _, _, _, _, sub, _⟩ := birth_of created
    have size := sub.length_le
    simp only [List.length_cons, List.length_nil] at size
    omega
  · intro n mem objectTy _ meets i x ty get shared as_
    have eq : m = n := Option.some.inj (show some m = some n from mem)
    subst n
    have initial : m = Machine.start (R.started src start received) := ex
    subst m
    have root : (Machine.start (R.started src start received) : Machine SourcePt).store.root?
        (x.kind.root ([], i)) = some (.owned x.value) :=
      Machine.start_root?_of_holds (.object get)
    rw [shared] at root
    refine fun _ => ⟨fun _ _ _ _ => ⟨x.value, root⟩, fun v there => ?_⟩
    cases root.symm.trans there
    exact meets i x get shared ty as_

  · rintro _ _ _ _ _ ⟨_, _, _, _, _, sub, _⟩
    have size := sub.length_le
    simp only [List.length_cons, List.length_nil] at size
    omega

/-- One step carries the states of the objects on. -/
theorem objects_step {sp : SourceStateParams (R.setting src)} {tc : TypeCells R.BodyTy}
    (types : TypesMatch sp tc (R.ownType src)) {rest : List (Machine SourcePt)}
    (ex : Execution (R.started src start received) env (m' :: m :: rest))
    (before : R.ObjectStatesHold src env start (m :: rest)) (step : ObjectStep R src env m' m rest) :
    R.ObjectStatesHold src env start (m' :: m :: rest) := by
  obtain ⟨⟨_, taken⟩, ex0⟩ := execution_tail ex
  have reach := newest_reached ex0
  constructor
  · intro n mem o p acts x st ty created listed at_ type own u as_ to_
    have eq : m' = n := Option.some.inj (show some m' = some n from mem)
    subst n
    obtain ⟨n, n', later, s, f, sub, birth, rfl⟩ := birth_of created
    rcases List.suffix_cons_iff.1 sub with eq | shorter
    · obtain ⟨rfl, tail⟩ := List.cons.inj eq
      obtain ⟨rfl, rfl⟩ := List.cons.inj tail
      exact meets_other types as_ to_ (step.born s f o birth acts x st ty listed at_ type)
    · have there := stays (reaches_between rest m ex0 shorter)
        (OtherStep.Inv.path (newest_reached (execution_suffix _ _ _ ex0 shorter)) (OtherStep.Inv.start _)) birth.present
      have old : R.MadeAt src env (m :: rest) o f.point :=
        ⟨later.length, n, n', s, f, place_of ((List.suffix_cons _ _).trans shorter), place_of shorter,
          birth.absent, Option.isSome_iff_ne_none.2 birth.present, birth.step, birth.ready, rfl⟩
      exact preserved_at types reach taken there (step.left o there) (step.handed o) to_
        (step.waited o _ acts x st ty own old listed at_ type as_)
        (before.made m rfl o _ acts x st ty old listed at_ type own u as_ to_)
  · intro n mem objectTy waited meets i x ty get shared as_
    have eq : m' = n := Option.some.inj (show some m' = some n from mem)
    subst n
    have here := Machine.start_obj?_of_get (c := R.started src start received) (record := true) (i := i) (x := x) get
    have there := stays reach (OtherStep.Inv.start _) (show
        (Machine.start (R.started src start received) : Machine SourcePt).obj? ([], i) ≠ none by
      rw [here]
      exact Option.some_ne_none _)
    refine preserved_at types reach taken there (step.left _ there) (step.handed _) as_ ?_
      (before.brought m rfl objectTy (fun n mem => waited n (List.mem_cons_of_mem _ mem)) meets i x ty get shared as_)
    intro n later s f st acts root ver u site sub wait bound edge atomic
    exact waited n (List.mem_cons_of_mem _ (sub.subset List.mem_cons_self)) s f i (Option.isSome_iff_exists.2 ⟨x, get⟩)
      wait st acts edge root ver u site atomic bound

  · rintro n mem o ty own ⟨a, b, earlier, s, f, sub, done, ready, absent, present, created⟩ waits u mapped
    have eq : m' = n := Option.some.inj (show some m' = some n from mem)
    subst n
    rcases List.suffix_cons_iff.1 sub with same | shorter
    · obtain ⟨rfl, tail⟩ := List.cons.inj same
      obtain ⟨rfl, rfl⟩ := List.cons.inj tail
      have met := step.supplied s f o ⟨done, ready, absent, present⟩ ty own created
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _,
        _entry, _marked, _decl, _named, _params, _required, as_, _⟩ := created
      exact meets_other types as_ mapped met
    · have there := stays (reaches_between rest m ex0 shorter)
        (OtherStep.Inv.path (newest_reached (execution_suffix _ _ _ ex0 shorter)) (OtherStep.Inv.start _)) present
      have old : R.SuppliedMade src env (m :: rest) o ty own :=
        ⟨a, b, earlier, s, f, shorter, done, ready, absent, present, created⟩
      have priorWaits : WaitsAs R src (m :: rest) o own :=
        fun n later sid g st acts root ver t site within =>
          waits n later sid g st acts root ver t site (within.trans (List.suffix_cons _ _))
      exact preserved_at types reach taken there (step.left o there) (step.handed o) mapped priorWaits
        (before.supplied m rfl o ty own old priorWaits u mapped)

/-- The states at the newest machine of an execution, from those one machine
earlier and the step between. -/
theorem objects_prefix {sp : SourceStateParams (R.setting src)} {tc : TypeCells R.BodyTy}
    (types : TypesMatch sp tc (R.ownType src)) (ex : Execution (R.started src start received) env (m :: prior))
    (before : ∀ n rest, prior = n :: rest → R.ObjectStatesHold src env start (n :: rest))
    (step : ∀ n rest, prior = n :: rest → ObjectStep R src env m n rest) :
    R.ObjectStatesHold src env start (m :: prior) := by
  cases prior with
  | nil => exact objects_start ex
  | cons n rest => exact objects_step types ex (before n rest rfl) (step n rest rfl)

/-! ## A guard -/

/-- The execution `ms` brought or made the object at a type the map gives the
same as `ty`. -/
inductive Recorded (R : Reader) (src : SourceProgram) (env : Env) (start : EntryStart) (ms : List (Machine SourcePt))
    (o : ObjId) (ty : (R.setting src).Ty) : Prop
  | brought (objectTy : Nat → R.BodyTy) (i : Nat) (x : StartObject) (is : o = ([], i))
      (get : start.objects[i]? = some x) (shared : x.kind = .shared) (waited : R.WaitedAs src start ms objectTy)
      (meets : StatesMeet (σ := R.setting src) (R.ownType src) (R.history src (R.startOf src start).trace)
        (R.startOf src start).store start objectTy)
      (type : R.ownType src ty = some (objectTy i))
  | made (p : SourcePt) (acts : List (Act (R.setting src))) (x : String) (st : State (R.setting src))
      (first : (R.setting src).Ty) (own : R.BodyTy) (created : R.MadeAt src env ms o p)
      (listed : (SPt.of p, acts, x) ∈ (R.symbolic src).objects) (at_ : R.stateAt src (SPt.of p) = some st)
      (type : (st.applyAll acts).tyOf ((st.applyAll acts).canon x) = some first) (as_ : R.ownType src first = some own)
      (to_ : R.ownType src ty = some own)

  | supplied (first : (R.setting src).Ty) (own : R.BodyTy) (created : R.SuppliedMade src env ms o first own)
      (waits : WaitsAs R src ms o own) (mapped : R.ownType src ty = some own)

/-- A recorded object's state meets the type it is recorded at. -/
theorem Recorded.meets (record : Recorded R src env start (m :: prior) o ty)
    (objects : R.ObjectStatesHold src env start (m :: prior)) : R.StateMeets src m o ty := by
  cases record with
  | brought objectTy i x is get shared waited meets type =>
    subst is
    exact objects.brought m rfl objectTy waited meets i x ty get shared type
  | made p acts x st first own created listed at_ type as_ to_ =>
    exact objects.made m rfl o p acts x st first created listed at_ type own ty as_ to_

  | supplied first own created waits mapped =>
    exact objects.supplied m rfl o first own created waits ty mapped

/-- An object keeps the kind it was made with. -/
theorem kind_along {C P : Type} [Code C P] {c : C} {env : Env} {n n' : Machine P} {o : ObjId}
    (path : Reaches c env n n') (inv : OtherStep.Inv n) {a b : Obj} (found : n.obj? o = some a)
    (found' : n'.obj? o = some b) : b.kind = a.kind := by
  induction path generalizing a with
  | refl =>
    cases found.symm.trans found'
    rfl
  | step k d e from_ first _ ih =>
    have next := OtherStep.Inv.step inv first
    have life := next.life o
    cases there : d.obj? o with
    | none =>
      rw [found, there] at life
      exact False.elim life
    | some x =>
      rw [found, there] at life
      exact (ih next.next there found').trans life.1

/-- A shared object that is live and that no strand holds has a value, of the
type its state meets. -/
theorem held_value (met : R.StateMeets src m o ty) (unheld : ∀ y ∈ m.strands, o ∉ y.holding)
    (live : HeldLive.Alive m o) (shared : HandleMoves.Shared m o) :
    ∃ w, m.store.get? { root := .state o, path := [] } = some (.owned w) ∧
      typedHeld (R.setting src) (.owned w) ty = true ∧
      InvariantsMet (R.setting src) (R.history src m.trace) m.store (.state o) w ty := by
  obtain ⟨there, value⟩ := met unheld
  obtain ⟨ob, found, alive⟩ := live
  obtain ⟨ob', found', kind⟩ := shared
  obtain rfl := Option.some.inj (found.symm.trans found')
  obtain ⟨v, get⟩ := there ob found kind alive
  obtain ⟨typed, invariants⟩ := value v get
  exact ⟨v, get, typed, invariants⟩

/-- Objects that statements hold or wait for are live at a machine whose strict
predecessors count their handles. -/
theorem all_live_at : ∀ (prior : List (Machine SourcePt)) (m : Machine SourcePt),
    Execution (R.started src start received) env (m :: prior) → (∀ n ∈ prior, HandlesCountedIn n) → HeldLive.All m
  | [], m, ex, _ => by
    have start_ : m = Machine.start (R.started src start received) := ex
    rw [start_]
    exact .initial _
  | m0 :: before, m, ex, counted => by
    obtain ⟨⟨_, step⟩, earlier⟩ := execution_tail ex
    exact (all_live_at before m0 earlier fun n mem => counted n (List.mem_cons_of_mem _ mem)).step
      (OtherStep.Inv.path (newest_reached earlier) (OtherStep.Inv.start _)) (counted m0 List.mem_cons_self) step

/-- What a guard's wait knows of the objects its statement names: the waiting
strand holds none yet, and each act that opens a state names one of them, bound
to the act's root, recorded at the act's type, and of the shared kind at some
earlier machine, such as the one whose row began the statement. -/
structure GuardOpens (R : Reader) (src : SourceProgram) (env : Env) (start : EntryStart) (m : Machine SourcePt)
    (prior : List (Machine SourcePt)) (f : Frame SourcePt) (st : Strand SourcePt) (os : List ObjId) : Prop where
  holds : st.holding = []
  opens : ∀ (st0 : State (R.setting src)) (acts : List (Act (R.setting src))) (root ver : String)
    (ty : (R.setting src).Ty) (site : String),
    (SPt.of f.point, some st0, acts) ∈ (R.symbolic src).transfers (R.derives src) → Act.atomic root ver ty site ∈ acts →
      ∃ o ∈ os, Reader.BoundObject m.store f.act o root ∧ Recorded R src env start (m :: prior) o ty ∧
        ∃ n rest, (n :: rest) <:+ (m :: prior) ∧ HandleMoves.Shared n o

/-- A guard reads a value of each named target's type that meets its
invariants. The machine may have ended: nothing here reads its next step. -/
theorem guarded_at (ex : Execution (R.started src start received) env (m :: prior))
    (objects : R.ObjectStatesHold src env start (m :: prior)) (counted : ∀ n ∈ prior, HandlesCountedIn n)
    (guards : ∀ s f st callers primary header seen next, m.strand? s = some st → st.pending = [] →
      st.mode = .atomic primary header seen next → st.frames = f :: callers →
        GuardOpens R src env start m prior f st (header.held primary)) : GuardedStates R src m := by
  intro s f st callers primary header seen next look owes mode frames alone st0 acts root ver ty site transfer act
  obtain ⟨holds, opens⟩ := guards s f st callers primary header seen next look owes mode frames
  obtain ⟨o, held, bound, record, n, rest, sub, a, found, kind⟩ := opens st0 acts root ver ty site transfer act
  have live := all_live_at prior m ex counted st (List.mem_of_find?_eq_some look) o
    (.inr (by rw [mode]; simp [Mode.begun, held]))
  have unheld : ∀ y ∈ m.strands, o ∉ y.holding := by
    intro y hy
    by_cases same : y.id = s
    · have here := strand?_of_nodup (strandIds_nodup (newest_reached ex)) hy
      rw [same, look] at here
      obtain rfl := Option.some.inj here
      rw [holds]
      exact List.not_mem_nil
    · exact alone y hy same o held
  refine ⟨o, held, bound, held_value (record.meets objects) unheld live ?_⟩
  obtain ⟨b, there, _⟩ := live
  exact ⟨b, there, (kind_along (reaches_between prior m ex sub)
    (OtherStep.Inv.path (newest_reached (execution_suffix _ _ _ ex sub)) (OtherStep.Inv.start _)) found there).trans kind⟩

end Kernel.DescribeProof.ObjectPrefix
