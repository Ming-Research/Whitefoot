module

public import Whitefoot.OwnProofs.NamedTurns

/-!
# The controls that begin, join and end contexts, under other root names

A context goes by the same identity in both machines. What differs is the
binding its result goes to, which is named in each machine's own names, and the
points its frames stand at. Its own activation is no member's, so no renaming
moves it (`Fixed`).
-/

@[expose] public section


namespace Kernel.NamedSteps

variable {P Q : Type} {g : Root → Root} {k : List (Frame P) → List (Frame Q)} {f : Strand P → Strand Q}
  {m m' : Machine P} {n : Machine Q}

theorem renamed_place (R : Names g) (p q : Place) : p.renamed g = q.renamed g ↔ p = q := by
  obtain ⟨r, path⟩ := p
  obtain ⟨r', path'⟩ := q
  simp only [Place.renamed, Place.mk.injEq]
  exact ⟨fun e => ⟨R.inj _ _ e.1, e.2⟩, fun e => ⟨congrArg g e.1, e.2⟩⟩

private theorem same_destination (R : Names g) (o : Option Place) (d : Place) :
    (o.map (Place.renamed g) == some (d.renamed g)) = (o == some d) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  cases o with
  | none => exact ⟨fun e => (by cases e), fun e => (by cases e)⟩
  | some q =>
    rw [Option.map_some, Option.some.injEq, Option.some.injEq]
    exact renamed_place R q d

/-! ## The ends of activations -/

private theorem fold_dropped (R : Names g) : ∀ (acts : List ActId) (s : Store), Live g s →
    (∀ a ∈ acts, Fixed g a) →
      acts.foldl Store.dropActivation (s.renamed g) = (acts.foldl Store.dropActivation s).renamed g ∧
        Live g (acts.foldl Store.dropActivation s)
  | [], _, live, _ => ⟨rfl, live⟩
  | a :: acts, s, live, fixed => by
    rw [List.foldl_cons, List.foldl_cons, drop_renamed R (fixed a List.mem_cons_self)]
    exact fold_dropped R acts _ (live.drop R (fixed a List.mem_cons_self))
      fun b mem => fixed b (List.mem_cons_of_mem _ mem)

theorem Reading.drops (h : Reading g f m n) (R : Names g) {acts : List ActId} (fixed : ∀ a ∈ acts, Fixed g a) :
    Reading g f (m.dropActivations acts) (n.dropActivations acts) := by
  obtain ⟨same, live⟩ := fold_dropped R acts m.store h.live fixed
  exact ⟨(congrArg (acts.foldl Store.dropActivation) h.store).trans same, live, h.objects, h.strands, h.walks,
    h.origins, h.members, h.ended, h.endedByHost, h.shared, h.hostDone, h.ends⟩

/-- What a strand's last return leaves of its running activation. -/
theorem Reading.last (h : Reading g f m n) (R : Names g) (s : StrandId) {act : ActId} (fix : Fixed g act) :
    Reading g f (m.lastReturn s act) (n.lastReturn s act) := by
  unfold Machine.lastReturn
  split
  · exact h
  · exact (h.emit s s (activationEnd m act) (activationEnd n act)).drop R fix

/-- What a strand does next, with its frames, given in both readings. -/
theorem Reading.setMoving {st : Strand P} {md : StrandId → Mode P → Mode Q} (h : Reading g f m n) (F : StrandMap g k f)
    (M : ModeMap md f) {fs : List (Frame P)} {fs' : List (Frame Q)} {x : Mode P} {x' : Mode Q} (stack : k fs = fs')
    (mode : md st.id x = x') :
    Reading g f (m.setStrand { st with mode := x, frames := fs })
      (n.setStrand { f st with mode := x', frames := fs' }) := by
  have same := h.setStrand F { st with mode := x, frames := fs }
  have read : f { st with mode := x, frames := fs } = { f st with mode := x', frames := fs' } :=
    (F.frames { st with mode := x } fs).trans (by rw [M.mode st x, stack, mode])
  rw [read] at same
  exact same

/-! ## The results a join writes -/

/-- The results of joined contexts, each an owned value, written to the
bindings that receive them. -/
theorem Reading.results {p : P → Q} {tests : StrandId → List Held → Test} {steps : StrandId → Nat → Nat}
    (R : Names g) {y y' : StrandId} {r : StrandReach} (straight : r.redirect = []) :
    ∀ {ids : List StrandId} {m m' : Machine P} {n : Machine Q}, Reading g (namedStrand g p tests k steps) m n →
      (∀ x ∈ m.strands, ∀ v, x.result = some v → v.renamed g = v) → joinResults m y r ids = .ok m' →
        ∃ n', joinResults n y' r ids = .ok n' ∧ Reading g (namedStrand g p tests k steps) m' n'
  | [], _, _, n, h, _, ok => by
    cases ok
    exact ⟨n, rfl, h⟩
  | i :: ids, m, m', n, h, plain, ok => by
    have to : ∀ q : Place, q.redirectBy r.redirect = q := by
      rw [straight]
      exact fun _ => rfl
    have seen : n.strand? i = (m.strand? i).map (namedStrand g p tests k steps) := by
      unfold Machine.strand?
      rw [h.strands, List.find?_map]
      rfl
    cases found : m.strand? i with
    | none =>
      have found' : n.strand? i = none := by rw [seen, found, Option.map_none]
      simp only [joinResults, found] at ok
      simp only [joinResults, found']
      exact Reading.results R straight h plain ok
    | some x =>
      have found' : n.strand? i = some (namedStrand g p tests k steps x) := by rw [seen, found, Option.map_some]
      have own : (namedStrand g p tests k steps x).result = x.result := rfl
      cases to_ : x.resultTo with
      | none =>
        have to' : (namedStrand g p tests k steps x).resultTo = none := congrArg (Option.map (Place.renamed g)) to_
        simp only [joinResults, found, to_] at ok
        simp only [joinResults, found', to']
        exact Reading.results R straight h plain ok
      | some d =>
        have to' : (namedStrand g p tests k steps x).resultTo = some (d.renamed g) :=
          congrArg (Option.map (Place.renamed g)) to_
        cases left : x.result with
        | none =>
          simp only [joinResults, found, to_, left] at ok
          cases ok
        | some v =>
          simp only [joinResults, found, to_, left, to] at ok
          split at ok <;> try contradiction
          rename_i m₁ first
          obtain ⟨n₁, e₁, h₁⟩ := h.write (y' := y') R first
          rw [plain x (List.mem_of_find?_eq_some found) v left] at e₁
          simp only [joinResults, found', to', own, left, to, e₁]
          refine Reading.results R straight h₁ ?_ ok
          rw [lifecycleWrite_strands first]
          exact plain

/-! ## The controls -/

section Controls

variable {p : P → Q} {tests : StrandId → List Held → Test} {steps : StrandId → Nat → Nat} {env env' : Env}
  {st : Strand P} {a : Frame P} {as : List (Frame P)} {b : Frame Q} {bs : List (Frame Q)} {xs xs' : List Access}
  {es es' : List Effect}

/-- The frame a started context begins with. -/
def contextFrame {X : Type} (entry : X) (child : StrandId) : Frame X :=
  { point := entry, act := (child, 0), origin := child }

theorem Reading.starts (h : Reading g (namedStrand g p tests k steps) m n) (R : Names g)
    (empty : ∀ fs, (k fs).isEmpty = fs.isEmpty) {entry next : P} {entry' next' : Q} {args : List (String × Held)}
    {dest : Option Place} {walk : Option (Owned → List ObjId)} (origin : b.origin = a.origin)
    (zero : ∀ s, steps s 0 = 0) (fix : Fixed g (a.origin ++ [(m.counts a.origin).started], 0))
    (first : k [contextFrame entry (a.origin ++ [(m.counts a.origin).started])] =
      [contextFrame entry' (a.origin ++ [(m.counts a.origin).started])])
    (stack : k ({ a with
          point := next, children := a.children ++ [a.origin ++ [(m.counts a.origin).started]] } :: as) =
      { b with point := next', children := b.children ++ [a.origin ++ [(m.counts a.origin).started]] } :: bs)
    (ok : applyControl env m st a as (.start entry args dest next walk) xs es = .next m' es') :
    ∃ n', applyControl env' n (namedStrand g p tests k steps st) b bs (.start entry'
        (args.map fun x => (x.1, x.2.renamed g)) (dest.map (Place.renamed g)) next' walk) xs' es = .next n' es' ∧
      Reading g (namedStrand g p tests k steps) m' n' := by
  obtain ⟨point, act, sent, children, o⟩ := b
  change o = a.origin at origin
  subst origin
  have F := namedStrand_map (g := g) p tests steps empty
  simp only [applyControl, h.counts] at ok ⊢
  cases ok
  refine ⟨_, rfl, ?_⟩
  have more : Reading g (namedStrand g p tests k steps)
      { m with
        store := bindArgs m.store (a.origin ++ [(m.counts a.origin).started], 0) args
        strands := m.strands ++ [{
          id := a.origin ++ [(m.counts a.origin).started]
          frames := [contextFrame entry (a.origin ++ [(m.counts a.origin).started])]
          resultTo := dest
          resultRelease := walk }] }
      { n with
        store := bindArgs n.store (a.origin ++ [(m.counts a.origin).started], 0)
          (args.map fun x => (x.1, x.2.renamed g))
        strands := n.strands ++ [{
          id := a.origin ++ [(m.counts a.origin).started]
          frames := [contextFrame entry' (a.origin ++ [(m.counts a.origin).started])]
          resultTo := dest.map (Place.renamed g)
          resultRelease := walk }] } := by
    refine { h.bind R fix args with strands := ?_ }
    show n.strands ++ _ = (m.strands ++ _).map _
    rw [h.strands, List.map_append]
    refine congrArg (m.strands.map (namedStrand g p tests k steps) ++ ·) ?_
    exact (congrArg (fun z : List (Frame Q) × Nat => [({
      id := a.origin ++ [(m.counts a.origin).started], frames := z.1, resultTo := dest.map (Place.renamed g)
      resultRelease := walk, steps := z.2 } : Strand Q)]) (congr (congrArg Prod.mk first) (zero _))).symm
  exact ((more.setCounts a.origin _).emit st.id st.id _ _).setFrames F stack

/-- A strand that goes to wait at a join, its frames given in both readings. -/
private theorem Reading.joining (h : Reading g (namedStrand g p tests k steps) m n)
    (empty : ∀ fs, (k fs).isEmpty = fs.isEmpty) {ids : List StrandId} {cells : List Cell} {next : P}
    {fs : List (Frame P)} {fs' : List (Frame Q)} (stack : k fs = fs') :
    Reading g (namedStrand g p tests k steps)
      (m.setStrand { st with mode := .joining ids cells next, frames := fs })
      (n.setStrand { namedStrand g p tests k steps st with mode := .joining ids cells (p next), frames := fs' }) := by
  subst stack
  exact h.setStrand (namedStrand_map (g := g) p tests steps empty)
    { st with mode := .joining ids cells next, frames := fs }

theorem Reading.join (h : Reading g (namedStrand g p tests k steps) m n)
    (empty : ∀ fs, (k fs).isEmpty = fs.isEmpty) {next : P} (children : b.children = a.children)
    (stack : k ({ a with children := [] } :: as) = { b with children := [] } :: bs)
    (ok : applyControl env m st a as (.join next) xs es = .next m' es') :
    ∃ n', applyControl env' n (namedStrand g p tests k steps st) b bs (.join (p next)) xs' es = .next n' es' ∧
      Reading g (namedStrand g p tests k steps) m' n' := by
  simp only [applyControl] at ok ⊢
  rw [children]
  cases ok
  exact ⟨_, rfl, h.joining empty stack⟩

/-- Whether a started context's result goes to the binding. -/
def goesTo (m : Machine P) (dest : Place) (i : StrandId) : Bool :=
  match m.strand? i with
  | some x => x.resultTo == some dest
  | none => false

theorem joinOne_control (env : Env) (m : Machine P) (st : Strand P) (a : Frame P) (as : List (Frame P))
    (dest : Place) (next : P) (xs : List Access) (es : List Effect) :
    applyControl env m st a as (.joinOne dest next) xs es =
      match a.children.find? (goesTo m dest) with
      | some i => .next (m.setStrand { st with
          mode := .joining [i] [] next
          frames := { a with children := a.children.filter (· != i) } :: as }) es
      | none => .stop (.stuck "a join of a binding that no context this activation started writes") := rfl

/-- The join of the context whose result goes to one binding: the same context
in both, since no two bindings have one name. -/
theorem Reading.joinOne (h : Reading g (namedStrand g p tests k steps) m n) (R : Names g)
    (empty : ∀ fs, (k fs).isEmpty = fs.isEmpty) {dest : Place} {next : P} (children : b.children = a.children)
    (stack : ∀ i, k ({ a with children := a.children.filter (· != i) } :: as) =
      { b with children := a.children.filter (· != i) } :: bs)
    (ok : applyControl env m st a as (.joinOne dest next) xs es = .next m' es') :
    ∃ n', applyControl env' n (namedStrand g p tests k steps st) b bs (.joinOne (dest.renamed g) (p next)) xs' es =
        .next n' es' ∧ Reading g (namedStrand g p tests k steps) m' n' := by
  have same : goesTo n (dest.renamed g) = goesTo m dest := by
    funext i
    have seen : n.strand? i = (m.strand? i).map (namedStrand g p tests k steps) := by
      unfold Machine.strand?
      rw [h.strands, List.find?_map]
      rfl
    unfold goesTo
    rw [seen]
    cases m.strand? i with
    | none => rfl
    | some x => exact same_destination R x.resultTo dest
  have run := joinOne_control env' n (namedStrand g p tests k steps st) b bs (dest.renamed g) (p next) xs' es
  rw [children, same] at run
  rw [joinOne_control] at ok
  cases child : a.children.find? (goesTo m dest) with
  | none =>
    rw [child] at ok
    cases ok
  | some i =>
    rw [child] at ok run
    cases ok
    exact ⟨_, run, h.joining empty (stack i)⟩

theorem Reading.endsExecution (h : Reading g f m n) (member : (f st).member = st.member) {fn : HostFn}
    {args : List Owned} {status : Held} {dest dest' : Option Place} (origin : b.origin = a.origin)
    (ok : applyControl env m st a as (.endExecution fn args status dest) xs es = .next m' es') :
    ∃ n', applyControl env' n (f st) b bs (.endExecution fn args status dest') xs' es = .next n' es' ∧
      Reading g f m' n' := by
  obtain ⟨point, act, sent, children, o⟩ := b
  change o = a.origin at origin
  subst origin
  simp only [applyControl, h.counts] at ok ⊢
  rw [member]
  split at ok
  · cases ok
  rename_i own
  rw [ite_eq_right own]
  cases ok
  have over : Reading g f { m with ended := some [status] } { n with ended := some [status] } :=
    { h with ended := rfl }
  exact ⟨_, rfl, (over.emit st.id (f st).id _ _).setCounts a.origin _⟩

/-- A call that waits leaves the strand at the host, its places in the names
of each. -/
theorem Reading.waits (h : Reading g (namedStrand g p tests k steps) m n)
    (empty : ∀ fs, (k fs).isEmpty = fs.isEmpty) {a : Frame P} {as : List (Frame P)} {b : Frame Q}
    {bs : List (Frame Q)} {xs xs' : List Access} {es es' : List Effect} {fn : HostFn} {args : List Owned}
    {dest : Place} {writes : List Place} {next : P} (origin : b.origin = a.origin)
    (stack : k ({ a with point := next } :: as) = { b with point := p next } :: bs)
    (ok : applyControl env m st a as (.host fn args true dest writes next) xs es = .next m' es') :
    ∃ n', applyControl env' n (namedStrand g p tests k steps st) b bs
        (.host fn args true (dest.renamed g) (writes.map (Place.renamed g)) (p next)) xs' es = .next n' es' ∧
      Reading g (namedStrand g p tests k steps) m' n' := by
  obtain ⟨point, act, sent, children, o⟩ := b
  change o = a.origin at origin
  subst origin
  have F := namedStrand_map (g := g) p tests steps empty
  have M := namedStrand_modes (g := g) (k := k) p tests steps
  simp only [applyControl, ↓reduceIte] at ok ⊢
  rw [h.counts]
  split at ok
  · cases ok
  rename_i own
  cases ok
  exact ⟨_, ite_eq_right own, ((h.setCounts a.origin _).emit st.id st.id _ _).setMoving F M stack rfl⟩

/-- A strand's last return: of the root context, which ends the execution, or
of a context, whose result waits for its join or is released by the context. -/
theorem Reading.lastRet (h : Reading g (namedStrand g p tests k steps) m n) (R : Names g)
    (empty : ∀ fs, (k fs).isEmpty = fs.isEmpty) {results : List Owned} (straight : st.redirect = [])
    (act : b.act = a.act) (fix : Fixed g a.act) (children : b.children.isEmpty = a.children.isEmpty)
    (ok : applyControl env m st a [] (.ret results) xs es = .next m' es') :
    ∃ n', applyControl env' n (namedStrand g p tests k steps st) b [] (.ret results) xs' es = .next n' es' ∧
      Reading g (namedStrand g p tests k steps) m' n' := by
  have F := namedStrand_map (g := g) p tests steps empty
  have nil_ : k [] = [] := List.isEmpty_iff.mp (empty [])
  have id_ : (namedStrand g p tests k steps st).id = st.id := rfl
  have to_ : (namedStrand g p tests k steps st).resultTo = st.resultTo.map (Place.renamed g) := rfl
  have walk_ : (namedStrand g p tests k steps st).resultRelease = st.resultRelease := rfl
  have member_ : (namedStrand g p tests k steps st).member = st.member := rfl
  have none_ : (st.resultTo.map (Place.renamed g)).toList.isEmpty = st.resultTo.toList.isEmpty := by
    cases st.resultTo <;> rfl
  have length : (st.resultTo.map (Place.renamed g)).toList.length = st.resultTo.toList.length := by
    cases st.resultTo <;> rfl
  have work : (n.store.held a.act ((namedStrand g p tests k steps st).redirect.map (·.2))).any Held.releaseWork =
      (m.store.held a.act (st.redirect.map (·.2))).any Held.releaseWork := by
    rw [F.redirect, straight]
    show (n.store.held a.act []).any _ = (m.store.held a.act []).any _
    rw [held_plain, held_plain, h.store]
    exact activation_work R fix m.store
  have kept : (discardedResultPlace a.act).renamed g = discardedResultPlace a.act :=
    congrArg (fun r => (⟨r, []⟩ : Place)) (fix "%spawn-result")
  simp only [applyControl, List.isEmpty_nil, Bool.and_true, ↓reduceIte] at ok ⊢
  rw [children, act, id_, to_, walk_, member_, none_, length, work, F.writes]
  by_cases joined : (!a.children.isEmpty) = true
  · rw [ite_eq_left joined] at ok
    cases ok
  rw [ite_eq_right joined] at ok ⊢
  by_cases root : st.id.isEmpty = true
  · rw [ite_eq_left root] at ok ⊢
    cases ok
    have over : Reading g (namedStrand g p tests k steps) { m with ended := some (results.map Held.owned) }
        { n with ended := some (results.map Held.owned) } := { h with ended := rfl }
    exact ⟨_, rfl, over.emit st.id st.id _ _⟩
  rw [ite_eq_right root] at ok ⊢
  by_cases each : (!st.resultTo.toList.isEmpty && results.length != st.resultTo.toList.length) = true
  · rw [ite_eq_left each] at ok
    cases ok
  rw [ite_eq_right each] at ok ⊢
  by_cases left : (m.store.held a.act (st.redirect.map (·.2))).any Held.releaseWork = true
  · rw [ite_eq_left left] at ok
    cases ok
  rw [ite_eq_right left] at ok ⊢
  by_cases owes : (!!st.resultTo.toList.isEmpty && results.any Owned.releaseWork) = true
  · rw [ite_eq_left owes] at ok ⊢
    by_cases member : st.member = true
    · rw [ite_eq_left member] at ok
      cases ok
    rw [ite_eq_right member] at ok ⊢
    by_cases first : a.act.1 = st.id
    · rw [ite_eq_left first] at ok ⊢
      cases to : st.resultTo with
      | some d =>
        simp only [to] at ok
        cases ok
      | none =>
        cases release : st.resultRelease with
        | none =>
          simp only [to, release] at ok
          cases ok
        | some walk =>
          simp only [to, release] at ok
          split at ok <;> try contradiction
          rename_i m₁ write
          cases ok
          obtain ⟨n₁, e₁, h₁⟩ := h.write (y' := st.id) R write
          rw [kept] at e₁
          have e₂ : lifecycleWrite n st.id st.writes (discardedResultPlace a.act) (.owned (packResults results)) =
            .ok n₁ := e₁
          simp only [Option.map_none, e₂]
          refine ⟨_, rfl, ?_⟩
          have done := h₁.setStrand F { st with
            frames := [], resultRelease := none
            pending := [.release (discardedResultPlace a.act) walk, .drop a.act] }
          have read : namedStrand g p tests k steps { st with
                frames := [], resultRelease := none
                pending := [.release (discardedResultPlace a.act) walk, .drop a.act] } =
              { namedStrand g p tests k steps st with
                frames := [], resultRelease := none
                pending := [.release (discardedResultPlace a.act) walk, .drop a.act] } := by
            show ({ namedStrand g p tests k steps st with
              frames := k [], resultRelease := none
              pending := [.release ((discardedResultPlace a.act).renamed g) walk, .drop a.act] } : Strand Q) = _
            rw [nil_, kept]
          have to' : (namedStrand g p tests k steps st).resultTo = none := congrArg (Option.map (Place.renamed g)) to
          rw [read] at done
          simp only [to, to'] at done
          exact done
    · rw [ite_eq_right first] at ok
      cases ok
  rw [ite_eq_right owes] at ok ⊢
  cases ok
  refine ⟨_, rfl, ?_⟩
  have done := (h.last R st.id fix).setStrand F { st with
    completed := true, frames := []
    result := if (!st.resultTo.toList.isEmpty) = true then results.head?.map Held.owned else none }
  have read : namedStrand g p tests k steps { st with
        completed := true, frames := []
        result := if (!st.resultTo.toList.isEmpty) = true then results.head?.map Held.owned else none } =
      { namedStrand g p tests k steps st with
        completed := true, frames := []
        result := if (!st.resultTo.toList.isEmpty) = true then results.head?.map Held.owned else none } := by
    show ({ namedStrand g p tests k steps st with
      completed := true, frames := k []
      result := if (!st.resultTo.toList.isEmpty) = true then results.head?.map Held.owned else none } : Strand Q) = _
    rw [nil_]
  rw [read] at done
  exact done

end Controls

#print axioms Reading.drops
#print axioms Reading.results
#print axioms Reading.starts
#print axioms Reading.join
#print axioms Reading.joinOne
#print axioms Reading.endsExecution
#print axioms Reading.lastRet
#print axioms Reading.waits

end Kernel.NamedSteps
