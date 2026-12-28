import Whitefoot.OwnProofs.StackLocal
import Whitefoot.DescribeProof.Expressions.BeginResolution
import Whitefoot.DescribeProof.Forms.Hidden
import Whitefoot.DescribeProof.Forms.Walks

/-!
# From a successful begin to the repeated resolution

The original continuation fetches the handle. The validity check stops
just before that fetch. Both continuations have the same prefix of
accesses. A later arrival may miss a lookup, but any lookup it does
make on this path must still find the original value.
-/

namespace Kernel.DescribeProof

variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

/-- Each place the operands read is in the scope of the source or selected
by an open reference, so none is at a reserved name. -/
def ReadsOpen {Q : Type} : Row Q → Prop
  | .read p k => p.Open ∧ ∀ h : Held, h.Plain → ReadsOpen (k h)
  | .consume p k _ => p.Open ∧ ∀ h : Held, h.Plain → ReadsOpen (k h)
  | .outside _ | .finish _ | .write .. | .claim .. => True

theorem readsOpen_closed {Q : Type} : SourceCopies.WalkClosed (ReadsOpen (Q := Q)) where
  outside := fun _ => by rw [ReadsOpen]; trivial
  read := fun open_ go => by rw [ReadsOpen]; exact ⟨open_, go⟩
  consume := fun open_ go => by rw [ReadsOpen]; exact ⟨open_, go⟩

theorem prefix_open {Q : Type} {r : StrandReach} {start row : Row Q} {s u : Store} {es : List RowEvent}
    (path : RowPrefix r start s row u es) (plain : r.redirect = []) (first : ReadsOpen start) (store : StorePlain s)
    (reads : ∀ a ∈ RowEvent.accesses es, a.kind = .read) :
    ReadsOpen row ∧ StorePlain u ∧ ∀ a ∈ RowEvent.accesses es, a.place.Open := by
  induction path with
  | entry => exact ⟨first, store, fun _ mem => by cases mem⟩
  | @step before v prior a added next last path move ih =>
    rw [RowEvent.accesses_append, move.one_access] at reads ⊢
    obtain ⟨here, held, old⟩ := ih fun b mem => reads b (List.mem_append_left _ mem)
    have kind := reads a (List.mem_append_right _ List.mem_cons_self)
    cases move with
    | read eq _ got =>
      rw [ReadsOpen] at here
      refine ⟨here.2 _ (held.get got), held, fun b mem => ?_⟩
      rcases List.mem_append.mp mem with mem | mem
      · exact old b mem
      · rw [List.mem_singleton.mp mem, eq, plain]
        exact here.1
    | consume eq _ _ _ | write eq _ _ | claim eq _ _ _ _ => rw [eq] at kind; cases kind

/-- Remove the fetch and the binder write by their positions, even if
the fetch is of a place already encountered during resolution. -/
theorem resolution_count (d : RowRun C P Ty) {n : String} {p : RPlace Ty} {guard : List (RPlace Ty)}
    (only : d.node.evs = [.atomicBegin n p guard]) {es : List RowEvent} {fetch bind : Access}
    (events : RowEvent.accesses d.events = RowEvent.accesses es ++ [fetch, bind]) :
    (RowEvent.accesses es).length = (resolveAccesses d.widths d.context d.input p).length := by
  have count := d.access_count
  simpa [events, only, nodeAccesses, nodeAccessesFrom, evAccesses] using count

private theorem read_admitted {r : StrandReach} {u v : Store} {row next : Row P}
    {a : Access} {added : List RowEvent} (step : RowAdvance r row u a added next v)
    (read : a.kind = .read) : a.admitted r.holding = true := by
  cases step with
  | read _ defined _ => exact (Bool.and_eq_true_iff.mp defined).2
  | consume eq _ _ _ | write eq _ _ | claim eq _ _ _ _ => rw [eq] at read; cases read

theorem resolution_prefix (d : RowPart C P Ty) (headers : HeadersMatchTheirStatements d.R)
    (named : programPlacesNamed d.R.tc d.R.pr d.R.prog = true)
    (states : readOnlyStatesKept d.R.tc d.R.pr d.R.prog = true)
    {n : String} {p : RPlace Ty} {guard : List (RPlace Ty)} (only : d.node.evs = [.atomicBegin n p guard])
    {row : Row P} {s : Store} {es : List RowEvent}
    (path : RowPrefix d.st.reach (Code.rowAt d.R.code d.f.point d.f.act) d.m.store row s es)
    (bound : (RowEvent.accesses es).length ≤ (resolveAccesses d.widths d.context d.input p).length) :
    s = d.m.store ∧ ∀ a ∈ RowEvent.accesses es, a.kind = .read ∧
      (d.st.reach.holding = [] → StrandLocal.Readable d.f.act.1 [] a.place.root) ∧
      ∀ x h, a.place = Place.binding d.f.act x → d.m.store.get? a.place = some h →
        h.targets = none ∨ FirstEvent.Valid d.input.holders x := by
  induction path with
  | entry => exact ⟨rfl, fun _ mem => by cases mem⟩
  | @step row u prior a added next t path move ih =>
    rw [RowEvent.accesses_append, move.one_access, List.length_append, List.length_singleton] at bound
    obtain ⟨same, previous⟩ := ih (Nat.le_of_succ_le bound)
    obtain ⟨v, starts, _⟩ := move.attempted
    obtain ⟨sa, index, tried⟩ := resolution_at (d.cut path) only bound starts
    have read : a.kind = .read := (RowOwners.match_loc tried.matched).1.trans
      (resolveAccesses_read (List.mem_of_getElem? index))
    refine ⟨(move.read_store read).trans same, ?_⟩
    rw [RowEvent.accesses_append, move.one_access]
    intro b mem
    rcases List.mem_append.mp mem with old | last
    · exact previous b old
    have equal := List.mem_singleton.mp last
    subst b
    have accessible : d.st.reach.holding = [] → StrandLocal.Readable d.f.act.1 [] a.place.root := by
      intro unheld
      have matched := tried.matched
      change accessMatches d.R.tc (d.R.val d.m d.f) d.m.store u d.f.act [a.place] a sa = true at matched
      rw [same] at matched
      obtain ⟨_, _, _, hit⟩ := RowOwners.match_loc matched
      refine StrandLocal.readable_of_accessible (act := d.f.act) rfl _
        (StackOrder.entry_accessible d.reached hit) ?_
      have admitted := read_admitted move read
      rw [Access.admitted, unheld] at admitted
      cases eq : a.place.root with
      | state o => rw [eq] at admitted; cases admitted
      | _ => trivial
    refine ⟨read, accessible, fun x h at_ holds => resolution_holder (d.cut path) headers named states only bound starts
      (acc := a) ⟨by simp [read], at_, ?_⟩⟩
    change u.get? (Place.binding d.f.act x) = some h
    rwa [same, ← at_]

/-- Separate the state binding written by the begin from roots preserved
by the steps while the strand waits. -/
theorem resolution_unchanged (d : RowPart C P Ty) (headers : HeadersMatchTheirStatements d.R)
    (named : programPlacesNamed d.R.tc d.R.pr d.R.prog = true)
    (states : readOnlyStatesKept d.R.tc d.R.pr d.R.prog = true)
    {n : String} {p : RPlace Ty} {guard : List (RPlace Ty)} (only : d.node.evs = [.atomicBegin n p guard])
    {row : Row P} {s t : Store} {es : List RowEvent}
    (path : RowPrefix d.st.reach (Code.rowAt d.R.code d.f.point d.f.act) d.m.store row s es)
    (bound : (RowEvent.accesses es).length ≤ (resolveAccesses d.widths d.context d.input p).length)
    (unheld : d.st.reach.holding = []) {z : Root}
    (kept : StrandLocal.SameOn (fun r => StrandLocal.Readable d.f.act.1 [] r ∧ r ≠ z) d.m.store t)
    (apart : ∀ a ∈ RowEvent.accesses es, a.place.root ≠ z) :
    ∀ a ∈ RowEvent.accesses es, t.get? a.place = d.m.store.get? a.place := by
  intro a mem
  have readable := ((resolution_prefix d headers named states only path bound).2 a mem).2.1 unheld
  exact kept.get? a.place.path ⟨readable, apart a mem⟩

variable {m : Machine SourcePt} {act : ActId} {t : Store}

/-- Transfer only successful lookups. In particular, this does not
assume that the two stores agree on unrelated bindings. -/
theorem resolution_again {r : StrandReach} {start row : Row SourcePt} {s u : Store} {es : List RowEvent}
    (path : RowPrefix r start s row u es) (plain : r.redirect = [])
    (reads : ∀ a ∈ RowEvent.accesses es, a.kind = .read ∧
      ∀ h, t.get? a.place = some h → s.get? a.place = some h ∧
        ∀ y, a.place = Place.binding act y → h.targets = none ∨ Kernel.refValid m.trace (.binding act y) = true) :
    u = s ∧ (HandleReads m act t row → HandleReads m act t start) := by
  induction path with
  | entry => exact ⟨rfl, id⟩
  | @step before v prior a added next last path move ih =>
    rw [RowEvent.accesses_append, move.one_access] at reads
    obtain ⟨same, earlier⟩ := ih fun b mem => reads b (List.mem_append_left _ mem)
    obtain ⟨kind, here⟩ := reads a (List.mem_append_right _ List.mem_cons_self)
    refine ⟨(move.read_store kind).trans same, fun done => earlier ?_⟩
    cases move with
    | read eq _ got =>
      rw [eq, plain] at here got
      rw [same] at got
      rw [HandleReads]
      intro h lookup
      obtain ⟨holds, ok⟩ := here h lookup
      obtain rfl := Option.some.inj (holds.symm.trans got)
      exact ⟨ok, done⟩
    | consume eq _ _ _ | write eq _ _ | claim eq _ _ _ _ => rw [eq] at kind; cases kind

/-- The entry row and the walk with the stopping continuation have
the same records. Recover validity at the waiting frame from the
holder at each cut of the entry row. -/
theorem resolution_walk {D : Type} [Code D SourcePt] (d : RowPart D SourcePt Ty) (headers : HeadersMatchTheirStatements d.R)
    (named : programPlacesNamed d.R.tc d.R.pr d.R.prog = true)
    (states : readOnlyStatesKept d.R.tc d.R.pr d.R.prog = true)
    {n : String} {p : RPlace Ty} {guard : List (RPlace Ty)} (only : d.node.evs = [.atomicBegin n p guard])
    {s : StrandId} {st : Strand SourcePt} {f : Frame SourcePt} {callers : List (Frame SourcePt)}
    {o : ObjId} {hd : Atomic} {seen : List (Held × Nat)} {next : SourcePt}
    (reach : d.R.Reached m) (live : m.ended = none) (hs : m.strand? s = some st)
    (hp : st.pending = []) (hm : st.mode = .atomic o hd seen next) (hf : st.frames = f :: callers)
    (point : f.point = d.f.point) (activation : f.readAct = d.f.act) (localAct : f.readAct = f.act)
    (plain : d.st.reach.redirect = []) {W : (KeyedPlace → Row SourcePt) → Row SourcePt}
    {k : KeyedPlace → Row SourcePt} (start : Code.rowAt d.R.code d.f.point d.f.act = W k)
    {u : Store} {es : List RowEvent} {place : KeyedPlace}
    (passes : FormsProof.Passes d.st.reach d.m.store W (.gives u es place))
    (bound : (RowEvent.accesses es).length ≤ (resolveAccesses d.widths d.context d.input p).length)
    (same : ∀ a ∈ RowEvent.accesses es, ∀ h, t.get? a.place = some h → d.m.store.get? a.place = some h) :
    HandleReads m f.readAct t (W fun _ => .outside "end of handle resolution") := by
  have path := passes k
  rw [← start] at path
  have reads := (resolution_prefix d headers named states only path bound).2
  refine (resolution_again (passes fun _ => .outside "end of handle resolution") plain
    (m := m) (act := f.readAct) (t := t) ?_).2 (by rw [HandleReads]; trivial)
  intro a mem
  refine ⟨(reads a mem).1, fun h got => ⟨same a mem h got, fun y loc => ?_⟩⟩
  rw [activation] at loc
  rcases (reads a mem).2.2 y h loc (same a mem h got) with owned | valid
  · exact .inl owned
  · right
    have now := waiting_holder d reach live hs hp hm hf point valid
    rwa [localAct]

end Kernel.DescribeProof
