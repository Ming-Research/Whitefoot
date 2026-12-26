import Whitefoot.OwnProofs.CountSteps
import Whitefoot.OwnProofs.ReleaseOwners
import Whitefoot.OwnProofs.TerminalHandles

/-!
# The handles an execution ends with

When the entry has returned, every other strand has completed: the entry
joins what it started before it returns, and so does each strand
(`StrandJoins.rest_done`). So no strand owes a step, holds an object or has a
result to be joined, and no activation left in the store owns anything
(`settled`). With a status that holds no handle, the handles left are those
the states and values of objects hold, and a state or value still there
belongs to an object with a handle left, since the end of its life would be
owed otherwise.
That is `HandlesEndedOrKept` (`terminalHandles`), and with the trace, the
count and the scope and return part it gives release exactly once
(`releasedExactlyOnce_of_obligations`).

A chain of objects, each with a handle in the state or value of the next, has
no last one, so a handle is left only where an object's state leads back to
the object (`HandlesEndedOrKept.allEnded`). A sequential program forms no such
state (`allHandlesEnded_of_sequential`).
-/

namespace Kernel
namespace HandlesAtEnd

open HandleCount HandleMoves StrandJoins Strands StrandCount

section Lists
variable {P : Type}

/-- Strands that join nothing and hold nothing have no handle outside the
store. -/
theorem hands_none {xs : List (Strand P)}
    (idle : ∀ y ∈ xs, kids y = [] ∧ y.holding = [] ∧ y.mode = .run) (o : ObjId) : hands xs o = 0 := by
  have none_ : claimed xs = [] := List.flatMap_eq_nil_iff.mpr fun y hy => (idle y hy).1
  unfold hands
  rw [none_]
  have zero : ∀ ys : List (Strand P), (∀ y ∈ ys, y.holding = [] ∧ y.mode = .run) →
      (ys.map fun y => part [] y o).sum = 0 := by
    intro ys
    induction ys with
    | nil => intro _; rfl
    | cons y ys ih =>
      intro h
      obtain ⟨holding, mode⟩ := h y List.mem_cons_self
      have rest := ih fun z hz => h z (List.mem_cons_of_mem _ hz)
      have mine : part [] y o = 0 := by simp [part, mark, holding, mode, Mode.begun]
      rw [List.map_cons, List.sum_cons, mine, rest]
  exact zero xs fun y hy => (idle y hy).2

/-- An object's root is the one its kind gives. -/
theorem object_root {r : Root} {o : ObjId} (h : r.object? = some o) : ∃ k : ObjKind, r = k.root o := by
  cases r <;> cases h
  · exact ⟨.shared, rfl⟩
  · exact ⟨.frozen, rfl⟩
  · exact ⟨.word, rfl⟩

theorem root_object (k : ObjKind) (o : ObjId) : (k.root o).object? = some o := by cases k <;> rfl

/-- Where only states and values of objects have handles, the store's are
theirs. -/
theorem state_handles {s : Store} (unique : Unique s)
    (h : ∀ r v, s.root? r = some v → r.object?.isSome = true ∨ v.handleList = []) :
    storeHandles s = stateHandles s := by
  have each : ∀ x ∈ s.roots, x.1.object?.isSome = true ∨ x.2.handleList = [] :=
    fun x hx => h x.1 x.2 (Store.root?_of_mem unique hx)
  unfold storeHandles stateHandles
  generalize s.roots = l at each
  induction l with
  | nil => rfl
  | cons x l ih =>
    have rest := ih fun y hy => each y (List.mem_cons_of_mem _ hy)
    obtain ⟨r, v⟩ := x
    rw [List.flatMap_cons, List.flatMap_cons, rest]
    congr 1
    rcases each (r, v) List.mem_cons_self with object | none_
    · exact (ite_eq_left object).symm
    · have none_ : v.handleList = [] := none_
      show v.handleList = if r.object?.isSome then v.handleList else []
      rw [none_]
      exact (ite_self _).symm

end Lists

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : Realized C P Ty} {m : Machine P}

/-- After the entry's return with a handle-free status, each object has as many
handles as the states and values of objects hold of it, and each state or
value still there belongs to an object with a handle. -/
theorem settled (row : RowEventsAgree) (frames : R.ReachableFrames) (starts : StartsWalkTheirType R)
    (graph : programReleasesOwners R.tc R.pr R.prog = true) (copies : ReturnedCopiesOwnNothing R)
    (reach : R.Reached m)
    (count : Count R (fun _ => 0) m) (done : m.ended.isSome = true)
    (status : ∀ v, m.ended = some (.owned v) → v.handles = []) :
    (∀ o, m.outstanding o = (stateHandles m.store).count o) ∧
      ∀ o, Home m.store o → m.outstanding o ≠ 0 := by
  have joins := reached_joins starts reach
  have returned := count.final done
  have over : ∀ y ∈ m.strands, y.completed = true →
      y.pending = [] ∧ kids y = [] ∧ y.mode = .run ∧ y.holding = [] ∧ y.frames = [] := by
    intro y hy completed
    have shape := (reached_strands reach.1 reach.2.2.1).2.2 y hy
    have none_ := shape.done completed
    have mode : y.mode = .run := by
      rcases shape.mode with mode | ⟨_, _, _, _, eq, _⟩ | ⟨_, _, _, _, _, _, eq, _⟩ |
        ⟨_, _, _, _, _, _, eq, _⟩
      · exact mode
      · rw [none_] at eq
        cases eq
      · rw [none_] at eq
        cases eq
      · rw [none_] at eq
        cases eq
    have holding := (Hold.hold_inv reach).sh y hy
    rw [none_] at holding
    simp only [ExitFacts.stackHolding] at holding
    exact ⟨joins.done y hy completed, by simp [kids, awaited, none_, mode], mode, holding, none_⟩
  have rest := rest_done joins (fun y hy root => (returned y hy root).2.1) fun y hy h => (over y hy h).2.1
  have idle : ∀ y ∈ m.strands, y.pending = [] ∧ kids y = [] ∧ y.mode = .run ∧ y.holding = [] := by
    intro y hy
    by_cases root : y.id = []
    · obtain ⟨h1, h2, h3, h4, _⟩ := returned y hy root
      exact ⟨h1, h2, h3, h4⟩
    · obtain ⟨h1, h2, h3, h4, _⟩ := over y hy (rest y hy root)
      exact ⟨h1, h2, h3, h4⟩
  have unique : Unique m.store := (reachableWellFormed C P R.code R.env m reach.2.2.1).2.1
  have clean : ∀ a ∈ m.store.acts, Clean m.store a := by
    intro a ha
    obtain ⟨y, hy, _, cover⟩ := count.cover a ha
    rcases cover with ⟨g, hg, act⟩ | owed | ⟨_, clean⟩
    · by_cases root : y.id = []
      · obtain ⟨_, _, _, _, f, eq, m₀, s, st, evs, r, before, running, result⟩ := returned y hy root
        rw [eq] at hg
        obtain rfl := List.mem_singleton.mp hg
        obtain ⟨fn, j, _, _, facts⟩ := Hold.row_facts before running result
        rw [← act]
        intro x v root
        cases v with
        | owned v => exact (rowReleases row frames graph copies before running facts.point result).2 r rfl x v root
        | _ => rfl
      · rw [(over y hy (rest y hy root)).2.2.2.2] at hg
        cases hg
    · rw [(idle y hy).1] at owed
      cases owed
    · exact clean
  have states : storeHandles m.store = stateHandles m.store := by
    refine state_handles unique fun r v root => ?_
    rcases count.registry.plain r v root with ⟨a, x, rfl⟩ | ⟨k, o, rfl⟩ | none_
    · right
      cases v with
      | owned v => exact no_handles (clean a (count.active a x _ root) x _ root)
      | _ => rfl
    · exact .inl (by simp [root_object])
    · exact .inr none_
  have free : ∀ o, heldCount o m.ended = 0 := by
    intro o
    cases h : m.ended with
    | none => rfl
    | some v =>
      cases v with
      | owned v => simp [heldCount, Held.handleList, status v h]
      | _ => rfl
  refine ⟨fun o => ?_, fun o home zero => ?_⟩
  · have balance := count.balance o
    rw [hands_none (fun y hy => ⟨(idle y hy).2.1, (idle y hy).2.2.2, (idle y hy).2.2.1⟩) o, free o, states]
      at balance
    omega
  · obtain ⟨y, hy, owes⟩ := count.due o zero home
    exact owes.not_empty (idle y hy).1

end HandlesAtEnd

/-- The terminal part of release exactly once holds of every realized program
whose reached machines agree with the analysis. -/
theorem terminalHandles {C P Ty : Type} [Code C P] [DecidableEq Ty] (R : Realized C P Ty)
    (hRun : ∀ m, R.Reached m → R.AgreedRun m) : R.TerminalHandles := by
  intro wf row _ frames keeps bare exits starts graph copies _ m premises trace _ done status noHost
  have reach := Realized.reached_of_premises premises
  rcases CountSteps.counted keeps bare exits starts reach (hRun m reach) with count | ⟨_, _, host⟩
  · obtain ⟨left, held⟩ := HandlesAtEnd.settled row frames starts graph copies reach count done status
    have balance := trace.2.1
    refine ⟨fun o => ?_, fun r o v object mem _ => ?_⟩
    · have := balance o
      have := left o
      omega
    · have root := Store.root?_of_mem (wf C P R.code R.env m reach.2.2.1).2.1 mem
      obtain ⟨k, rfl⟩ := HandlesAtEnd.object_root object
      have := held o (.of root)
      have := balance o
      omega
  · exact (noHost host).elim

/-- `ReleasedExactlyOnce` for every realized program: the trace proof joined to
the scope and return, count and terminal parts. The agreement of the machines
the run reaches is what `allAgree_of_reached` gives from the step obligations
of `FramesAgree`. -/
theorem releasedExactlyOnce_of_obligations
    (hWF : ReachableWellFormed) (hRow : RowEventsAgree) (hEdge : EdgeKeepsAgreement)
    {C P Ty : Type} [Code C P] [DecidableEq Ty] (R : Realized C P Ty)
    (hRun : ∀ m, R.Reached m → R.AgreedRun m) (m : Machine P) :
    R.premises m → RowsKeepHandles R → HostValuesHoldNoHandle R → ExitsWalkTheirType R → StartsWalkTheirType R →
    programReleasesOwners R.tc R.pr R.prog = true → ReturnedCopiesOwnNothing R →
    (∀ o, handlesEnded m.trace o ≤ handlesGiven m.trace o) ∧
    HandlesEndedOrKept m ∧
    (∀ (i n : Nat) (e : Event), m.trace[i]? = some e → e.kind = .free n →
      ∃ (d : Event) (a : Access), 0 < i ∧ m.trace[i - 1]? = some d ∧ d.strand = e.strand ∧
        d.kind = .access a ∧ a.kind = .consume) ∧
    R.OwnersReleasedAtRows m := by
  intro hm rows bare exits starts graph copies
  have hp := Realized.reached_of_premises hm
  have frames : R.ReachableFrames := fun m h => (hRun m h).agree
  have trace := ReleaseTrace.of_reaches (R := R) hWF hp.1 hp.2.2.1
  have owners := scopeAndReturn R hWF hRow hEdge frames rows exits graph copies
  have counted := countHandles R hRun hWF hRow hEdge frames rows bare exits starts m hp
  exact ⟨trace.ended_le,
    terminalHandles R hRun hWF hRow hEdge frames rows bare exits starts graph copies owners m hm trace counted,
    trace.free, owners m hm⟩

/-! ## Executions that end every handle -/

/-- Object `o` has a handle in the state or value of object `q`. -/
def HeldByState (s : Store) (o q : ObjId) : Prop :=
  ∃ r v, r.object? = some q ∧ (r, v) ∈ s.roots ∧ o ∈ v.handleList

/-- A set each of whose members leads to another member in a finite list has
none, where no object leads back to itself. -/
private theorem no_chain {H : ObjId → ObjId → Prop} (acyclic : ∀ o, ¬ Relation.TransGen H o o) :
    ∀ (l : List ObjId) (p : ObjId → Prop), (∀ o, p o → ∃ q ∈ l, H o q ∧ p q) → ∀ o, ¬ p o
  | [], _, step, o, h => by
    obtain ⟨_, mem, _⟩ := step o h
    cases mem
  | a :: l, p, step, o, h => by
    have first : ¬ p a := by
      intro ha
      have none_ := no_chain acyclic l (fun x => p x ∧ Relation.TransGen H a x) fun x ⟨hx, path⟩ => by
        obtain ⟨q, mem, leads, hq⟩ := step x hx
        have path := path.tail leads
        rcases List.mem_cons.mp mem with rfl | mem
        · exact (acyclic _ path).elim
        · exact ⟨q, mem, leads, hq, path⟩
      obtain ⟨q, _, leads, hq⟩ := step a ha
      exact none_ q ⟨hq, .single leads⟩
    refine no_chain acyclic l p (fun x hx => ?_) o h
    obtain ⟨q, mem, leads, hq⟩ := step x hx
    rcases List.mem_cons.mp mem with rfl | mem
    · exact (first hq).elim
    · exact ⟨q, mem, leads, hq⟩

/-- Where no object leads back to itself through the handles the states and
values of objects hold at the end, every handle has ended. -/
theorem HandlesEndedOrKept.allEnded {P : Type} {m : Machine P} (h : HandlesEndedOrKept m)
    (acyclic : ∀ o, ¬ Relation.TransGen (HeldByState m.store) o o) : AllHandlesEnded m := by
  intro done status noHost o
  obtain ⟨left, held⟩ := h done status noHost
  have none_ : ¬ handlesEnded m.trace o < handlesGiven m.trace o := by
    refine no_chain acyclic (m.store.roots.filterMap fun x => x.1.object?) (fun o => handlesEnded m.trace o < handlesGiven m.trace o) (fun o less => ?_) o
    have mem : o ∈ stateHandles m.store := by
      refine List.count_pos_iff.mp ?_
      have := left o
      omega
    obtain ⟨⟨r, v⟩, root, mem⟩ := List.mem_flatMap.mp mem
    have mem : o ∈ if r.object?.isSome then v.handleList else [] := mem
    cases object : r.object? with
    | none =>
      rw [object] at mem
      exact absurd (show o ∈ ([] : List ObjId) from mem) List.not_mem_nil
    | some q =>
      rw [object] at mem
      have mem : o ∈ v.handleList := mem
      exact ⟨q, List.mem_filterMap.mpr ⟨_, root, object⟩, ⟨r, v, object, root, mem⟩,
        held r q v object root fun none_ => by rw [none_] at mem; cases mem⟩
  have := left o
  omega

/-- Every handle of a sequential program has ended when its entry returns with
a handle-free status. -/
theorem allHandlesEnded_of_sequential
    (hWF : ReachableWellFormed) (hRow : RowEventsAgree) (hEdge : EdgeKeepsAgreement)
    {C P Ty : Type} [Code C P] [DecidableEq Ty] (R : Realized C P Ty)
    (hRun : ∀ m, R.Reached m → R.AgreedRun m) (hseq : R.prog.sequential = true) (m : Machine P)
    (hm : R.premises m) (rows : RowsKeepHandles R) (bare : HostValuesHoldNoHandle R) (exits : ExitsWalkTheirType R)
    (starts : StartsWalkTheirType R) (graph : programReleasesOwners R.tc R.pr R.prog = true)
    (copies : ReturnedCopiesOwnNothing R) : AllHandlesEnded m := by
  have hp := Realized.reached_of_premises hm
  have frames : R.ReachableFrames := fun m h => (hRun m h).agree
  exact Terminal.allHandlesEnded hseq hWF hRun rows bare
    (scopeAndReturn R hWF hRow hEdge frames rows exits graph copies) hm
    (ReleaseTrace.of_reaches (R := R) hWF hp.1 hp.2.2.1)
    (countHandles R hRun hWF hRow hEdge frames rows bare exits starts m hp m ⟨hp.2.2.1, .refl m⟩)

end Kernel
