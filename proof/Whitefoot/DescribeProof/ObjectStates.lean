import Whitefoot.DescribeProof.OwnWriteTyped
import Whitefoot.DescribeProof.CreatedStates

/-!
# The unheld states in the description of a run (#2011)

The induction in `piecesDescribe` supplies the description at earlier machines.
The newest step either creates the object, completes a statement that held
it, or preserves its unheld state. At completion the statement that waited
fixes which type was checked. A created object's type agrees by the recorded
creation, and a brought object's by the agreement at waits [SHARE-1, SHARE-2].
-/

namespace Kernel
namespace DescribeProof.ObjectStates

open Others FormsProof ObjectsMade CreatedStates GuardedStates EndedStates

variable {R : Reader} {src : SourceProgram} {env : Env} {start : EntryStart} {received : start.Formed}
  {w : Witness R} {permits : HostPermits} {m m' : Machine SourcePt} {prior : List (Machine SourcePt)}
  {o : ObjId} {ty : (R.setting src).Ty} {own : R.BodyTy}

/-- Consecutive positions counted from the start give an execution prefix. -/
theorem adjacent {P : Type} {a b : Machine P} {j : Nat} : ∀ ms : List (Machine P),
    (fromStart ms)[j]? = some a → (fromStart ms)[j+1]? = some b → ∃ rest, (b :: a :: rest) <:+ ms
  | [], _, found => by simp [fromStart] at found
  | x :: xs, first, second => by
    have bound := (List.getElem?_eq_some_iff.1 second).1
    simp only [fromStart, List.length_reverse, List.length_cons] at bound
    by_cases lt : j + 1 < xs.length
    · unfold fromStart at first second
      rw [List.reverse_cons, List.getElem?_append_left (by rw [List.length_reverse]; omega)] at first second
      obtain ⟨rest, sub⟩ := adjacent xs first second
      exact ⟨rest, sub.trans (List.suffix_cons _ _)⟩
    · have eq : j + 1 = xs.length := by omega
      rw [eq] at second
      obtain rfl := Option.some.inj (second.symm.trans (place_of (List.suffix_refl (x :: xs))))
      cases xs with
      | nil => simp at eq
      | cons y rest =>
        obtain rfl : j = rest.length := Nat.succ.inj eq
        obtain rfl := Option.some.inj (first.symm.trans (place_of (List.suffix_cons x (y :: rest))))
        exact ⟨rest, List.suffix_refl _⟩

theorem birth_of {ms : List (Machine SourcePt)} {p : SourcePt} (made : R.MadeAt src env ms o p) :
    ∃ n n' later s f, (n' :: n :: later) <:+ ms ∧ Birth R src env n n' s f o ∧ f.point = p := by
  obtain ⟨_, n, n', s, f, first, second, absent, present, step, ready, point⟩ := made
  obtain ⟨later, sub⟩ := adjacent _ first second
  exact ⟨n, n', later, s, f, sub, ⟨step, ready, absent, Option.isSome_iff_ne_none.1 present⟩, point⟩

/-- The type of a creation agrees with the one type at a beginning in
the same execution. The beginning cannot predate creation. -/
theorem creation_type (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env)
    (ex : Execution (R.started src start received) env (m :: prior))
    {n n' : Machine SourcePt} {later : List (Machine SourcePt)} {s : StrandId} {f : Frame SourcePt}
    (sub : (n' :: n :: later) <:+ (m :: prior)) (birth : Birth R src env n n' s f o)
    {acts : List (Act (R.setting src))} {x : String} {st : State (R.setting src)}
    (listed : (SPt.of f.point, acts, x) ∈ (R.symbolic src).objects) (at_ : R.stateAt src (SPt.of f.point) = some st)
    (type : (st.applyAll acts).tyOf ((st.applyAll acts).canon x) = some ty)
    {a : Machine SourcePt} {earlier : List (Machine SourcePt)} (within : (a :: earlier) <:+ (m :: prior))
    (one : OneType w src env start received a o own) : R.ownType src ty = some own := by
  have before := (List.suffix_cons _ _).trans sub
  have ex0 := execution_suffix _ n later ex before
  have ex1 := execution_suffix _ a earlier ex within
  have le : later.length < earlier.length := by
    apply Classical.byContradiction
    intro no
    have path := reaches_between later n ex0
      (List.suffix_of_suffix_length_le within before (by simp only [List.length_cons]; omega))
    exact stays path (OtherStep.Inv.path (newest_reached ex1) (OtherStep.Inv.start _)) one.there birth.absent
  have path := reaches_between earlier a ex1
    (List.suffix_of_suffix_length_le sub within (by simp only [List.length_cons]; omega))
  have reach := newest_reached ex0
  obtain ⟨z, store, evs, k, walk, v, d, next, run, row, id⟩ := birth.row h free reach
  have creates : CreationsWalkTheirType (R.started src start received) env (R.cells src) (R.bodies src) w.nodeOf := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, all, _⟩ := (owned_reached h free reach).1.1
    exact all.1
  obtain ⟨g, j, b, node, y, from_, t, point, body, atNode, last, _⟩ := creates n s z f store evs k walk v d next run row
  have step := (stepBy_started (R.started src start received) env n s).trans birth.step
  obtain rfl := one.one t (.inr ⟨n, n', s, z, f, store, evs, k, walk, v, d, next, g, j, b, node, y, from_, run, row,
    point, body, atNode, last, id, step, path⟩)
  exact h.created f.point acts x st g j b node listed at_ point body atNode ty y from_ _ type last

/-- A previously recorded object either stays unheld or is handed back.
In the latter case use the type at the statement's own wait. -/
theorem preserved (h : DescribePremises w permits src env start received) (covered : StepStaysCovered)
    (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m' (m :: prior)) (there : m.obj? o ≠ none)
    (type : R.ownType src ty = some own) (met : R.StateMeets src m o ty)
    (atWait : ∀ n rest s g st0 acts root ver u site, (n :: rest) <:+ (m :: prior) → Reader.WaitsOn n s g o →
      (SPt.of g.point, some st0, acts) ∈ (R.symbolic src).transfers (R.derives src) →
      Act.atomic root ver u site ∈ acts → R.ownType src u = some own) :
    R.StateMeets src m' o ty := by
  obtain ⟨⟨_, step⟩, ex⟩ := execution_tail so.execution
  by_cases unheld : ∀ y ∈ m.strands, o ∉ y.holding
  · exact UnheldStates.stateMeets_step h free (newest_reached ex) step unheld there met
  intro alone
  obtain ⟨y, mem, held⟩ : ∃ y ∈ m.strands, o ∈ y.holding := by
    exact Classical.byContradiction fun no => unheld fun y mem held => no ⟨y, mem, held⟩
  have before := soFar_before so (List.suffix_refl _)
  obtain ⟨_, _, _, _, _, _, _, _, ready, E⟩ := ended_state h covered free before (so.before _ (List.suffix_refl _))
    step mem held alone
  obtain ⟨_, _, _, _, _, _, _, sub, wait, edge, atomic⟩ := E.waited h covered free before ready
  exact meets_other h.types (atWait _ _ _ _ _ _ _ _ _ _ sub wait edge atomic) type E.met alone

/-- The description for every object created so far. -/
theorem made (h : DescribePremises w permits src env start received) (covered : StepStaysCovered)
    (free : RaceFreeRuns (R.started src start received) env) (expressions : EveryDescribed ExpressionsTake)
    (so : DescribedSoFar (R := R) src env start received m' prior) {p : SourcePt}
    {acts : List (Act (R.setting src))} {x : String} {st : State (R.setting src)} {u : (R.setting src).Ty}
    (created : R.MadeAt src env (m' :: prior) o p) (listed : (SPt.of p, acts, x) ∈ (R.symbolic src).objects)
    (at_ : R.stateAt src (SPt.of p) = some st) (type : (st.applyAll acts).tyOf ((st.applyAll acts).canon x) = some ty)
    (as_ : R.ownType src ty = some own) (to_ : R.ownType src u = some own) : R.StateMeets src m' o u := by
  obtain ⟨n, n', later, s, f, sub, birth, rfl⟩ := birth_of created
  rcases List.suffix_cons_iff.1 sub with eq | shorter
  · obtain ⟨rfl, rfl⟩ := List.cons.inj eq
    have before := soFar_before so (List.suffix_refl _)
    exact meets_other h.types as_ to_ (birth.meets h covered free before (so.before _ (List.suffix_refl _))
      (expressions R w permits src env start received h free _ _ before) listed at_ type)
  cases prior with
  | nil => exact absurd (List.suffix_nil.1 shorter) (List.cons_ne_nil _ _)
  | cons m rest =>
    have ex := (execution_tail so.execution).2
    have there := stays (reaches_between rest m ex shorter)
      (OtherStep.Inv.path (newest_reached (execution_suffix _ _ _ ex shorter)) (OtherStep.Inv.start _)) birth.present
    have old : R.MadeAt src env (m :: rest) o f.point :=
      ⟨later.length, n, n', s, f, place_of ((List.suffix_cons _ _).trans shorter), place_of shorter,
        birth.absent, Option.isSome_iff_ne_none.2 birth.present, birth.step, birth.ready, rfl⟩
    have prev := (so.before _ (List.suffix_refl _)).2.made m rfl o _ acts x st ty old listed at_ type own u as_ to_
    refine preserved h covered free so there to_ prev ?_
    rintro a earlier t g _ _ _ _ _ _ within ⟨_, _, _, _, _, look, _, mode, frames⟩ edge atomic
    obtain ⟨_, _, _, sub', one, mapped, _⟩ := GuardedStates.begun_type h covered free (soFar_before so within)
      look mode frames edge atomic
    have eq := creation_type h free ex shorter birth listed at_ type (sub'.trans ((List.suffix_cons _ _).trans within)) one
    exact mapped.trans (eq.symm.trans as_)

/-- An object the entry brought has the value it brought. All later
completions of statements on it agree at their waits with the given typing. -/
theorem brought (h : DescribePremises w permits src env start received) (covered : StepStaysCovered)
    (free : RaceFreeRuns (R.started src start received) env)
    (so : DescribedSoFar (R := R) src env start received m' prior)
    {objectTy : Nat → R.BodyTy} (waited : R.WaitedAs src start (m' :: prior) objectTy)
    (meets : StatesMeet (σ := R.setting src) (R.ownType src) (R.history src (R.startOf src start).trace)
      (R.startOf src start).store start objectTy)
    {i : Nat} {x : StartObject} (get : start.objects[i]? = some x) (shared : x.kind = .shared)
    (as_ : R.ownType src ty = some (objectTy i)) (formed : carriedUnformed (R.setting src) ty = []) :
    R.StateMeets src m' ([], i) ty := by
  cases prior with
  | nil =>
    have initial : m' = Machine.start (R.started src start received) := so.execution
    subst m'
    have root : (Machine.start (R.started src start received) : Machine SourcePt).store.root?
        (x.kind.root ([], i)) = some (.owned x.value) :=
      Machine.start_root?_of_holds (.object get)
    rw [shared] at root
    refine fun _ => ⟨fun _ _ _ _ => ⟨x.value, root⟩, fun v there => ?_⟩
    cases root.symm.trans there
    exact meets i x get shared ty as_
  | cons m rest =>
    have ex := (execution_tail so.execution).2
    have here := Machine.start_obj?_of_get (c := R.started src start received) (record := true) (i := i) (x := x) get
    have there := stays (newest_reached ex) (OtherStep.Inv.start _) (show
        (Machine.start (R.started src start received) : Machine SourcePt).obj? ([], i) ≠ none by
      rw [here]
      exact Option.some_ne_none _)
    have prev := (so.before _ (List.suffix_refl _)).2.brought m rfl objectTy
      (fun n mem => waited n (List.mem_cons_of_mem _ mem)) meets i x ty get shared as_ formed
    refine preserved h covered free so there as_ prev ?_
    intro n later s f st acts root ver u site sub wait edge atomic
    exact waited n (List.mem_cons_of_mem _ (sub.subset List.mem_cons_self)) s f i (by rw [get]; rfl)
      wait st acts edge root ver u site atomic

end DescribeProof.ObjectStates

open DescribeProof.ObjectStates in
/-- The object part of the description follows from the expression and write
parts of the row proof. The description of every earlier machine is available
even when the strand has pending work after the creating row. -/
theorem objectStatesKept_of_parts (ways : WaysKept) (references : ReferencesSelect)
    (frames : FramesAgree) (reach : ParametersReachStorage) (led : WrittenPlacesLed)
    (expressions : ExpressionsTakeActs) : ObjectStatesKept := by
  intro covered formed typed others _ R w permits src env start received h free m prior so
  have ways := ways covered formed typed
  have writes := writesTakeActs covered formed ways references others frames reach led
  have values := expressions covered formed typed ways references writes others
  constructor
  · intro n mem o p acts x st ty created listed at_ type own u as_ to_
    have eq : m = n := Option.some.inj (show some m = some n from mem)
    subst n
    exact made h covered free values so created listed at_ type as_ to_
  · intro n mem objectTy waited meets i x ty get shared as_ formed_
    have eq : m = n := Option.some.inj (show some m = some n from mem)
    subst n
    exact brought h covered free so waited meets get shared as_ formed_

end Kernel
