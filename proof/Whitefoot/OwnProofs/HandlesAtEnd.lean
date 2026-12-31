module

public import Whitefoot.OwnProofs.CountSteps
public import Whitefoot.OwnProofs.ReleaseOwners
public import Whitefoot.OwnProofs.TerminalHandles

/-!
# The handles an execution ends with

When the entry has returned, every other strand has completed: the entry
joins what it started before it returns, and so does each strand
(`StrandJoins.rest_done`), and each member that ran in order has ended
(`SeqRun.MembersEnded`). So no strand owes a step, holds an object or has a
result to be joined, and no activation left in the store owns anything
but the storage the entry's caller lent
(`settled`). `terminalBalance` also counts every handle in the entry results.
When those results hold no handles, the handles left are those
the caller's storage and the states and values of objects hold, and a state still
there belongs to an object with a handle left, since the end of its life would
be owed otherwise.
That is `HandlesEndedOrKept` (`terminalHandles`), and with the trace, the
count and the scope and return part it gives release exactly once
(`releasedExactlyOnce_of_obligations`).

A chain of objects, each with a handle in the state of the next, ends only in
the caller's storage, so elsewhere a handle is left only where an object's
state leads back to the object (`HandlesEndedOrKept.fromCaller`), and where the
caller lent no storage none is left (`HandlesEndedOrKept.allEnded`). A
sequential program forms no such state (`fromCaller_of_sequential`,
`allHandlesEnded_of_sequential`).
-/

@[expose] public section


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

/-- Where only states and the caller's bindings have handles, the store's are
theirs. -/
theorem kept_handles {s : Store} {start : EntryStart} (unique : Unique s)
    (h : ∀ r v, s.root? r = some v → (∃ k : ObjKind, ∃ o, r = k.root o) ∨
      (start.caller.isEmpty = false ∧ ∃ x, r = .binding ([], 0) x) ∨ v.handleList = []) (o : ObjId) :
    (storeHandles s).count o = (stateHandles s).count o + (start.callerHandles s).count o := by
  have each : ∀ x ∈ s.roots, (∃ k : ObjKind, ∃ o, x.1 = k.root o) ∨
      (start.caller.isEmpty = false ∧ ∃ n, x.1 = .binding ([], 0) n) ∨ x.2.handleList = [] :=
    fun x hx => h x.1 x.2 (Store.root?_of_mem unique hx)
  unfold storeHandles stateHandles EntryStart.callerHandles
  generalize s.roots = l at each
  induction l with
  | nil => rfl
  | cons x l ih =>
    have rest := ih fun y hy => each y (List.mem_cons_of_mem _ hy)
    obtain ⟨r, v⟩ := x
    rw [List.flatMap_cons, List.flatMap_cons, List.flatMap_cons, List.count_append, List.count_append,
      List.count_append, rest]
    rcases each (r, v) List.mem_cons_self with ⟨k, q, eq⟩ | ⟨some_, n, eq⟩ | none_
    · have eq : r = k.root q := eq
      subst eq
      cases k <;> simp [ObjKind.root, Root.object?] <;> omega
    · have eq : r = .binding ([], 0) n := eq
      subst eq
      simp only [Root.object?, Option.isSome_none, Bool.false_eq_true, some_, and_self, ↓reduceIte, List.count_nil]
      omega
    · have none_ : v.handleList = [] := none_
      cases r <;> simp [Root.object?, none_]

end Lists

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : SeqRun C P Ty} {m : Machine P}

/-- After the entry's return with any results, each object has as many
handles as the results, states and caller's bindings hold of it, and each state still there belongs to an
object with a handle. -/
theorem settled (row : RowEventsAgree) (frames : R.ReachableFrames) (starts : R.StartsWalkTheirType)
    (graph : programReleasesOwners R.tc R.pr R.prog = true) (copies : R.ReturnedCopiesOwnNothing)
    (members : R.MembersEnded) (reach : R.Reached m)
    (count : Count R (fun _ => 0) m) (done : m.ended.isSome = true) :
    (∀ o, m.outstanding o = (stateHandles m.store).count o +
        ((Code.entryStart (P := P) R.code).callerHandles m.store).count o + (returnedHandles m.ended).count o) ∧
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
  have unique : Unique m.store := reach.2.2.1.wellFormed.2.1
  have clean : ∀ a ∈ m.store.acts, ¬ CallerAct R a → Clean m.store a := by
    intro a ha inner
    obtain ⟨y, hy, _, cover⟩ := ((count.cover a ha).resolve_left inner).resolve_left fun aside =>
      aside.2 (members m reach.2.2.1 done a ha aside.1)
    rcases cover with ⟨g, hg, act⟩ | owed | ⟨_, clean⟩
    · by_cases root : y.id = []
      · obtain ⟨_, _, _, _, f, eq, m₀, s, st, evs, r, before, running, result⟩ := returned y hy root
        rw [eq] at hg
        obtain rfl := List.mem_singleton.mp hg
        obtain ⟨fn, j, _, _, facts⟩ := Hold.row_facts before running result
        rw [← act]
        intro x v root
        cases v with
        | owned v => exact (rowReleases row frames graph copies before running facts.point result).2.1 r rfl x v root
        | _ => rfl
      · rw [(over y hy (rest y hy root)).2.2.2.2] at hg
        cases hg
    · rw [(idle y hy).1] at owed
      cases owed
    · exact clean
  have kept := kept_handles (start := Code.entryStart (P := P) R.code) unique fun r v root => by
    rcases count.registry.plain r v root with ⟨a, x, rfl⟩ | state | none_
    · by_cases outer : CallerAct R a
      · obtain ⟨rfl, some_⟩ := outer
        exact .inr (.inl ⟨by simpa using some_, x, rfl⟩)
      · right; right
        cases v with
        | owned v => exact no_handles (clean a (count.active a x _ root) outer x _ root)
        | _ => rfl
    · exact .inl state
    · exact .inr (.inr none_)
  refine ⟨fun o => ?_, fun o home zero => ?_⟩
  · have balance := count.balance o
    rw [hands_none (fun y hy => ⟨(idle y hy).2.1, (idle y hy).2.2.2, (idle y hy).2.2.1⟩) o, kept o]
      at balance
    omega
  · obtain ⟨y, hy, owes⟩ := count.due o zero home
    exact owes.not_empty (idle y hy).1

end HandlesAtEnd

/-- Every handle given is ended, retained in storage or delivered to the
build in one of the results. Each occurrence contributes to the count. -/
theorem terminalBalance {C P Ty : Type} [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty)
    (hRun : ∀ m, R.Reached m → R.AgreedRun m) (wf : SeqRun.MachinesWellFormed) (row : RowEventsAgree)
    (frames : R.ReachableFrames) (keeps : R.RowsKeepHandles) (bare : R.HostValuesHoldNoHandle)
    (exits : R.ExitsWalkTheirType) (starts : R.StartsWalkTheirType)
    (graph : programReleasesOwners R.tc R.pr R.prog = true) (copies : R.ReturnedCopiesOwnNothing)
    (members : R.MembersEnded) (m : Machine P) (premises : R.premises m) (trace : ReleaseTrace m)
    (done : m.ended.isSome = true) (noHost : ¬ EndsByHost m.trace) :
    (∀ o, handlesGiven m.trace o = handlesEnded m.trace o + (stateHandles m.store).count o +
      ((Code.entryStart (P := P) R.code).callerHandles m.store).count o + (returnedHandles m.ended).count o) ∧
    ∀ (r : Root) (o : ObjId) (v : Held), r.object? = some o → (r, v) ∈ m.store.roots → v.handleList ≠ [] →
      handlesEnded m.trace o < handlesGiven m.trace o := by
  have reach := SeqRun.reached_of_premises premises
  rcases CountSteps.counted keeps bare exits starts reach (hRun m reach) with count | ⟨_, _, host⟩
  · obtain ⟨left, held⟩ := HandlesAtEnd.settled row frames starts graph copies members reach count done
    have balance := trace.2.1
    refine ⟨fun o => ?_, fun r o v object mem _ => ?_⟩
    · have := balance o
      have := left o
      omega
    · have root := Store.root?_of_mem (wf _ _ _ R m reach.2.2.1).2.1 mem
      obtain ⟨k, rfl⟩ := HandlesAtEnd.object_root object
      have := held o (.of root)
      have := balance o
      omega
  · exact (noHost host).elim

/-- The terminal part of release exactly once holds of every realized program
whose reached machines agree with the analysis. -/
theorem terminalHandles {C P Ty : Type} [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty)
    (hRun : ∀ m, R.Reached m → R.AgreedRun m) : R.TerminalHandles := by
  intro wf row _ frames keeps bare exits starts graph copies members _ m premises trace _ done status noHost
  obtain ⟨balance, held⟩ := terminalBalance R hRun wf row frames keeps bare exits starts graph copies members m
    premises trace done noHost
  exact ⟨fun o => by simpa [status] using balance o, held⟩

/-- `ReleasedExactlyOnce` for every realized program: the trace proof joined to
the scope and return, count and terminal parts. The agreement of the machines
the run reaches is what `allAgree_of_reached` gives from the step obligations
of `FramesAgree`. -/
theorem releasedExactlyOnce_of_obligations
    (hWF : SeqRun.MachinesWellFormed) (hRow : RowEventsAgree) (hEdge : EdgeKeepsAgreement)
    {C P Ty : Type} [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty)
    (hRun : ∀ m, R.Reached m → R.AgreedRun m) (m : Machine P) :
    R.premises m → R.RowsKeepHandles → R.HostValuesHoldNoHandle → R.ExitsWalkTheirType → R.StartsWalkTheirType →
    programReleasesOwners R.tc R.pr R.prog = true → R.ReturnedCopiesOwnNothing → R.MembersEnded →
    (∀ o, handlesEnded m.trace o ≤ handlesGiven m.trace o) ∧
    HandlesEndedOrKept (Code.entryStart (P := P) R.code) m ∧
    (∀ (i n : Nat) (e : Event), m.trace[i]? = some e → e.kind = .free n →
      ∃ (d : Event) (a : Access), 0 < i ∧ m.trace[i - 1]? = some d ∧ d.strand = e.strand ∧
        d.kind = .access a ∧ a.kind = .consume) ∧
    R.OwnersReleasedAtRows m := by
  intro hm rows bare exits starts graph copies members
  have hp := SeqRun.reached_of_premises hm
  have frames : R.ReachableFrames := fun m h => (hRun m h).agree
  have trace := ReleaseTrace.of_reaches (R := R) hWF hp.1 hp.2.2.1
  have owners := scopeAndReturn R hWF hRow hEdge frames rows exits graph copies
  have counted := countHandles R hRun hWF hRow hEdge frames rows bare exits starts m hp
  exact ⟨trace.ended_le,
    terminalHandles R hRun hWF hRow hEdge frames rows bare exits starts graph copies members owners m hm trace counted,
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

/-- A binding of the entry's caller holds a handle of object `o`, or of an
object whose state leads to one. -/
def KeptByCaller (start : EntryStart) (s : Store) (o : ObjId) : Prop :=
  ∃ q ∈ start.callerHandles s, o = q ∨ Relation.TransGen (HeldByState s) o q

/-- Where no object leads back to itself through the handles the states hold at
the end, a handle is left only of an object the caller's storage leads to. -/
theorem HandlesEndedOrKept.fromCaller {P : Type} {start : EntryStart} {m : Machine P}
    (h : HandlesEndedOrKept start m) (acyclic : ∀ o, ¬ Relation.TransGen (HeldByState m.store) o o)
    (done : m.ended.isSome = true) (status : returnedHandles m.ended = [])
    (noHost : ¬ EndsByHost m.trace) (o : ObjId) :
    handlesEnded m.trace o = handlesGiven m.trace o ∨ KeptByCaller start m.store o := by
  obtain ⟨left, held⟩ := h done status noHost
  by_cases kept : KeptByCaller start m.store o
  · exact .inr kept
  have none_ : ¬ (handlesEnded m.trace o < handlesGiven m.trace o ∧ ¬ KeptByCaller start m.store o) := by
    refine no_chain acyclic (m.store.roots.filterMap fun x => x.1.object?) (fun o => handlesEnded m.trace o < handlesGiven m.trace o ∧ ¬ KeptByCaller start m.store o)
      (fun o open_ => ?_) o
    obtain ⟨less, free⟩ := open_
    have mem : o ∈ stateHandles m.store := by
      have away : (start.callerHandles m.store).count o = 0 :=
        List.count_eq_zero_of_not_mem fun mem => free ⟨o, mem, .inl rfl⟩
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
      refine ⟨q, List.mem_filterMap.mpr ⟨_, root, object⟩, ⟨r, v, object, root, mem⟩,
        held r q v object root fun none_ => (by rw [none_] at mem; cases mem), fun ⟨z, hz, leads⟩ => free ⟨z, hz, .inr ?_⟩⟩
      rcases leads with rfl | leads
      · exact .single ⟨r, v, object, root, mem⟩
      · have onward : ∀ {b}, Relation.TransGen (HeldByState m.store) q b →
            Relation.TransGen (HeldByState m.store) o b := by
          intro b path
          induction path with
          | single step => exact (Relation.TransGen.single ⟨r, v, object, root, mem⟩).tail step
          | tail _ step ih => exact ih.tail step
        exact onward leads
  have := left o
  by_cases less : handlesEnded m.trace o < handlesGiven m.trace o
  · exact (none_ ⟨less, kept⟩).elim
  · left
    omega

/-- Where moreover the entry's caller lent no storage that holds a handle,
every handle has ended. -/
theorem HandlesEndedOrKept.allEnded {P : Type} {start : EntryStart} {m : Machine P}
    (h : HandlesEndedOrKept start m) (lent : start.callerHandles m.store = [])
    (acyclic : ∀ o, ¬ Relation.TransGen (HeldByState m.store) o o) : AllHandlesEnded m := by
  intro done status noHost o
  refine (h.fromCaller acyclic done status noHost o).resolve_right fun ⟨q, hq, _⟩ => ?_
  rw [lent] at hq
  cases hq

/-- Where each state holds older objects only, none leads back to itself. -/
theorem StatesOlder.acyclic {s : Store} (h : StatesOlder s) (o : ObjId) :
    ¬ Relation.TransGen (HeldByState s) o o := by
  have less : ∀ {a b}, Relation.TransGen (HeldByState s) a b → a.2 < b.2 := by
    intro a b path
    induction path with
    | single step =>
      obtain ⟨r, v, obj, root, mem⟩ := step
      obtain ⟨k, rfl⟩ := HandlesAtEnd.object_root obj
      exact h k _ v root _ mem
    | tail _ step ih =>
      obtain ⟨r, v, obj, root, mem⟩ := step
      obtain ⟨k, rfl⟩ := HandlesAtEnd.object_root obj
      exact Nat.lt_trans ih (h k _ v root _ mem)
  exact fun path => Nat.lt_irrefl _ (less path)

/-- When the entry of a sequential program returns with handle-free results,
a handle is left only of an object the caller's storage leads to, where the
state of each object that existed before the entry held handles of earlier
ones only. A created object's state holds nothing else, since it is given its
handles before the object has one. -/
theorem fromCaller_of_sequential
    (hWF : SeqRun.MachinesWellFormed) (hRow : RowEventsAgree) (hEdge : EdgeKeepsAgreement)
    {C P Ty : Type} [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty) (busy : ∀ pt, R.idle pt = false)
    (hRun : ∀ m, R.Reached m → R.AgreedRun m) (hseq : R.prog.sequential = true)
    (given : ∀ (i : Nat) (x : StartObject), (Code.entryStart (P := P) R.code).objects[i]? = some x → ∀ o ∈ x.value.handles, o.2 < i)
    (m : Machine P) (hm : R.premises m) (rows : R.RowsKeepHandles)
    (bare : R.HostValuesHoldNoHandle) (exits : R.ExitsWalkTheirType)
    (starts : R.StartsWalkTheirType) (graph : programReleasesOwners R.tc R.pr R.prog = true)
    (copies : R.ReturnedCopiesOwnNothing) (members : R.MembersEnded)
    (done : m.ended.isSome = true) (status : returnedHandles m.ended = [])
    (noHost : ¬ EndsByHost m.trace) (o : ObjId) :
    handlesEnded m.trace o = handlesGiven m.trace o ∨
      KeptByCaller (Code.entryStart (P := P) R.code) m.store o :=
  (releasedExactlyOnce_of_obligations hWF hRow hEdge R hRun m hm rows bare exits starts graph copies
    members).2.1.fromCaller
    (Terminal.statesOlder busy hseq hRun rows bare given (SeqRun.reached_of_premises hm)).acyclic done status noHost o

/-- Where moreover the entry's caller lent no storage, every handle of a
sequential program has ended when its entry returns with handle-free
results. -/
theorem allHandlesEnded_of_sequential
    (hWF : SeqRun.MachinesWellFormed) (hRow : RowEventsAgree) (hEdge : EdgeKeepsAgreement)
    {C P Ty : Type} [Code C P] [DecidableEq Ty] (R : SeqRun C P Ty) (busy : ∀ pt, R.idle pt = false)
    (hRun : ∀ m, R.Reached m → R.AgreedRun m) (hseq : R.prog.sequential = true)
    (given : ∀ (i : Nat) (x : StartObject), (Code.entryStart (P := P) R.code).objects[i]? = some x → ∀ o ∈ x.value.handles, o.2 < i)
    (lent : (Code.entryStart (P := P) R.code).caller = []) (m : Machine P)
    (hm : R.premises m) (rows : R.RowsKeepHandles) (bare : R.HostValuesHoldNoHandle) (exits : R.ExitsWalkTheirType)
    (starts : R.StartsWalkTheirType) (graph : programReleasesOwners R.tc R.pr R.prog = true)
    (copies : R.ReturnedCopiesOwnNothing) (members : R.MembersEnded) : AllHandlesEnded m :=
  (releasedExactlyOnce_of_obligations hWF hRow hEdge R hRun m hm rows bare exits starts graph copies
    members).2.1.allEnded
    (EntryStart.callerHandles_nil lent _)
    (Terminal.statesOlder busy hseq hRun rows bare given (SeqRun.reached_of_premises hm)).acyclic

end Kernel
