module

public import Whitefoot.OwnProofs.EventReadsTyped
public import Whitefoot.OwnProofs.PartBoundaries
public import Whitefoot.OwnProofs.RowEntries
public import Whitefoot.OwnProofs.WholeRuns

/-!
# Each read of a reached row gives a value of its place's kind (part L4)

`EventReadsTyped` speaks of one event's reads from what the store holds before
the event. A realized run holds that at every boundary a row reaches,
completed or stuck (`PartBoundariesHold`), so each read and consumption of a
reached row gives a value of the kind chapter 7's view gives its place, and so
does each read of a guard a strand evaluates (`readsTyped_of`).

- `boundaryFacts_start` gives the facts before a row's first event from the
  frame's data, including the kinds of its declared references.
- `facts_at` gives them at each boundary of a run.
- `moves_from` finds the boundary before the event a cut lies in, and the
  accesses the event has made since.
-/

@[expose] public section


namespace Kernel
namespace ReadsTyped

open AttemptsRealized RowOwners StrandLocal CutRow FirstAccess

/-! ## The start of a row -/

section Start
variable {P T : Type} [DecidableEq T]

/-- At the start of a row, the facts before an event are those of the frame
invariant, with the type of the state of the statement open on entry, that
no parameter was passed such a state, and what a reference variable holds. -/
theorem boundaryFacts_start (d : RowSite P T) (h : d.Entered)
    (opened : ∀ l ∈ d.b.openState d.j d.entry d.f.act, ∃ t o, l = ⟨.state o, []⟩ ∧
      d.types d.entry l.root = some t ∧ holdsFitExcept d.tc d.entry t l [] = true)
    (apart : StatesOpened d.b d.entry d.entry d.f.act)
    (refs : RefsKinded d.tc d.b d.runs d.entry d.f.act) :
    BoundaryFacts d [] d.entry d.history [] := by
  obtain ⟨G, shared⟩ := h.shared
  have agree := h.agrees
  unfold frameAgrees fitsIn refsTyped at agree
  simp only [Bool.and_eq_true] at agree
  obtain ⟨⟨⟨⟨live, _⟩, _⟩, ⟨_, _, holders⟩, formed⟩, _⟩ := agree
  refine {
    constants := h.constants
    live := live
    entries := EventReads.entry_fits h
    opened := opened
    held := fun g mem valid => ?_
    shared := ⟨G, shared.1⟩
    params := fun _ => rfl
    wellFormed := formed
    apart := apart
    newest := fun _ _ _ _ => .inl rfl
    refs := refs }
  · obtain ⟨v, ts, root, places, _, exist, there, fit⟩ := holder_of_frameAgrees h.agrees mem valid
    have hit := List.all_eq_true.mp shared.1 g mem
    simp only [valid, Option.isSome_none, Bool.false_or, root, places, Bool.and_eq_true, List.any_eq_true] at hit
    obtain ⟨qualified, loc, member, ⟨selected, known⟩, _⟩ := hit
    have typed := List.all_eq_true.mp holders g mem
    simp only [valid, Option.isSome_none, Bool.false_or] at typed
    refine ⟨⟨v, ts, loc⟩, selectedIn_iff.mpr ⟨root, places, member, selected, exist, there, typed,
      fun _ => heldFitsWithHoles T _ _ _ _ _ _ fit⟩, qualified, known, ?_⟩
    unfold heldFits at fit
    split at fit
    · exact (Bool.and_eq_true_iff.mp fit).2
    · cases fit

end Start

section Run
variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

/-- The data of a running frame's row that `EventReadsTyped` reads. -/
def site (d : RowPart C P Ty) (runs : String → Option Bool) : RowSite P Ty where
  tc := d.R.tc
  pr := d.R.pr
  prog := d.R.prog
  nodeOf := d.R.nodeOf
  frames := d.st.frames
  f := d.f
  fn := d.fn
  j := d.j
  b := d.b
  node := d.node
  input := d.input
  val := d.R.val d.m d.f
  entry := d.m.store
  history := d.m.trace
  runs := runs

/-- The bodies a run's code realizes are judged. -/
theorem judged {R : SeqRun C P Ty} {m : Machine P} (reached : R.Reached m)
    (named : programPlacesNamed R.tc R.pr R.prog = true) :
    BodiesJudged R.tc R.pr R.prog := by
  obtain ⟨accepted, formed, apart, calls, tails, rows, writes, refs, names, _, _, _, _, _, law⟩ := reached.1
  exact ⟨accepted, formed, apart, calls, tails, rows, writes, refs, names, named, law⟩

theorem entered (d : RowPart C P Ty) (runs : String → Option Bool)
    (named : programPlacesNamed d.R.tc d.R.pr d.R.prog = true) : (site d runs).Entered where
  bodies := judged d.reached named
  top := d.running.2.2.2.2.2
  point := d.point
  body := d.body
  atNode := d.nodeAtRow
  constants := d.reached.2.2.1.constantsHeld d.reached.2.2.2.1
  agrees := d.agrees
  shared := d.shared

theorem answered (d : RowPart C P Ty) (runs : String → Option Bool) : (site d runs).Judged where
  answers := d.reached.known.answers _ _ _ _ _ d.running d.point
  grounds := by
    intro p q yes
    exact source_ground_at d.reached.1 d.running d.point d.body (fun _ => .inr ⟨trivial, rfl⟩) p q yes

/-- What the store of a run holds before an event is what `EventReadsTyped`
asks of it. -/
theorem facts_at {d : RowPart C P Ty} {runs : String → Option Bool} {pre post : List (Ev Ty)} {e : Ev Ty}
    (split : d.node.evs = pre ++ e :: post) (at_ : d.At pre)
    (boundary : d.Boundary pre)
    (refs : RefsKinded d.R.tc d.b runs d.store d.f.act) :
    BoundaryFacts (site d runs) pre d.store (d.m.afterRow d.strand d.store d.events).trace d.events := by
  obtain ⟨h⟩ := standing_at split at_
  have compared := h.row.comparisonAt h.row.finalBoundary
  obtain ⟨G, entry⟩ := d.shared
  have shared : targetsShared d.R.tc (d.R.val d.m d.f) d.store (d.R.rootTy d.st.frames d.store) d.b d.f.act G
      (d.after pre) = true := by
    rw [← h.state]
    exact RowShares.shared_of_witnesses
      (RowShares.rowBoundaryWitnesses C P Ty h.row G entry.1 pre d.store d.events h.row.finalBoundary)
  have params : ∀ x, rootSel d.store d.f.act (.refParam x) = rootSel d.m.store d.f.act (.refParam x) := compared.2
  have formed : heldWellFormed d.store d.f.act = true := compared.1.held
  have apart : StatesOpened d.b d.m.store d.store d.f.act := StatesApart.at_boundary h.row.toInput h.row.finalBoundary
  exact {
    constants := constantsHeld_same d.consts (d.reached.2.2.1.constantsHeld d.reached.2.2.2.1)
    live := boundary.live
    entries := fun _ mem => h.entry_at mem
    opened := fun _ mem => h.open_at mem
    held := fun g mem valid => by
      obtain ⟨w, selected, qualified, known, keys, _⟩ := boundary.held g mem valid
      exact ⟨w, selected, qualified, known, keys⟩
    shared := ⟨G, shared⟩
    params := params
    wellFormed := formed
    apart := apart
    newest := fun x sel ks held => RowBinding.prefix_newest d.path
      (CutRow.claims_owned (d := d)) d.f.act x held
    refs := refs }

/-! ## The accesses of one event -/

/-- The access of an event after the ones `left` is the node's after those of
the events before it. -/
theorem event_index {d : RowPart C P Ty} {pre post : List (Ev Ty)} {e : Ev Ty} {left right : List (SAccess Ty)}
    {sa : SAccess Ty} (split : d.node.evs = pre ++ e :: post)
    (parts : evAccesses d.widths d.context (d.after pre) pre.length e = left ++ sa :: right) :
    (nodeAccesses d.widths d.context d.input d.node.evs)[
      (nodeAccesses d.widths d.context d.input pre).length + left.length]? = some sa := by
  unfold RowPart.after at parts
  rw [split]
  unfold nodeAccesses
  rw [nodeAccessesFrom_append, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
    nodeAccessesFrom, Nat.zero_add, parts, List.append_assoc, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
  rfl

/-- A cut inside an event lies after a boundary, and between the two the row
has made the first of the event's accesses. -/
theorem moves_from (d : RowPart C P Ty) (runs : String → Option Bool) {pre post : List (Ev Ty)} {e : Ev Ty}
    (split : d.node.evs = pre ++ e :: post) {row : Row P} {u : Store} {acc : List RowEvent}
    (path : RowPrefix d.st.reach (Code.rowAt d.R.code d.f.point d.f.act) d.m.store row u acc) :
    ∀ (left right : List (SAccess Ty)),
      evAccesses d.widths d.context (d.after pre) pre.length e = left ++ right →
      (RowEvent.accesses acc).length = (nodeAccesses d.widths d.context d.input pre).length + left.length →
      ∃ (row₀ : Row P) (s₀ : Store) (acc₀ : List RowEvent)
        (path₀ : RowPrefix d.st.reach (Code.rowAt d.R.code d.f.point d.f.act) d.m.store row₀ s₀ acc₀),
        (d.cut path₀).At pre ∧ EventMoves (site d runs) d.st.reach row₀ s₀ acc₀ left row u acc := by
  induction path with
  | entry =>
    intro left right _ count
    cases left with
    | nil => exact ⟨_, _, _, .entry, ⟨⟨_, split.symm⟩, count⟩, .start⟩
    | cons x xs =>
      rw [List.length_cons] at count
      have none_ : (RowEvent.accesses ([] : List RowEvent)).length = 0 := rfl
      omega
  | @step row₁ u₁ acc₁ a added next t path move ih =>
    intro left right parts count
    rcases List.eq_nil_or_concat left with rfl | ⟨left, sa, rfl⟩
    · exact ⟨_, _, _, .step path move, ⟨⟨_, split.symm⟩, count⟩, .start⟩
    · rw [List.concat_eq_append] at parts count ⊢
      rw [count_step acc₁ move, List.length_append, List.length_singleton] at count
      have count : (RowEvent.accesses acc₁).length =
          (nodeAccesses d.widths d.context d.input pre).length + left.length := by omega
      rw [List.append_assoc, List.singleton_append] at parts
      obtain ⟨row₀, s₀, acc₀, path₀, at_, moves⟩ := ih left (sa :: right) parts count
      obtain ⟨value, starts, _⟩ := move.attempted
      obtain ⟨sa', marked, index, matched, held, _⟩ := (d.cut path).next starts
      have index : (nodeAccesses d.widths d.context d.input d.node.evs)[(RowEvent.accesses acc₁).length]? =
        some sa' := index
      rw [count, event_index split parts] at index
      cases index
      exact ⟨row₀, s₀, acc₀, path₀, at_, moves.step ⟨marked, matched, held⟩ move⟩

/-! ## Rows -/

/-- What `ReferencesKinded` says of the row: its declared variables before each
event. -/
def RowKinded (d : RowPart C P Ty) (runs : String → Option Bool) : Prop :=
  ∀ (pre post : List (Ev Ty)) (e : Ev Ty) (row : Row P) (u : Store) (acc : List RowEvent),
    d.node.evs = pre ++ e :: post →
    RowPrefix d.st.reach (Code.rowAt d.R.code d.f.point d.f.act) d.m.store row u acc →
    (RowEvent.accesses acc).length = (nodeAccesses d.widths d.context d.input pre).length →
    RefsKinded d.R.tc d.b runs u d.f.act

/-- An access a row is about to make belongs to an event of its node,
and what `EventReadsTyped` asks before that event holds of the run: what the
store held there, and that the row has made the event's earlier accesses since. -/
theorem event_stands (d : RowPart C P Ty) (boundaries : PartBoundariesHold)
    (named : programPlacesNamed d.R.tc d.R.pr d.R.prog = true) {runs : String → Option Bool}
    (refs : RowKinded d runs)
    {sa : SAccess Ty}
    (index : (nodeAccesses d.widths d.context d.input d.node.evs)[d.made]? = some sa) :
    ∃ (pre : List (Ev Ty)) (e : Ev Ty) (post : List (Ev Ty)) (left right : List (SAccess Ty)) (row₀ : Row P)
      (s₀ : Store) (acc₀ : List RowEvent) (trace : History),
      d.node.evs = pre ++ e :: post ∧
      d.made = (nodeAccesses d.widths d.context d.input pre).length + left.length ∧
      BoundaryFacts (site d runs) pre s₀ trace acc₀ ∧
      evAccesses d.widths d.context (d.after pre) pre.length e = left ++ sa :: right ∧
      EventMoves (site d runs) d.st.reach row₀ s₀ acc₀ left d.row d.store d.events := by
  obtain ⟨pre, e, post, left, right, split, inside, count⟩ :=
    nodeAccesses_at d.widths d.context d.node.evs 0 d.input d.made sa index
  rw [Nat.zero_add] at inside
  have inside : evAccesses d.widths d.context (d.after pre) pre.length e = left ++ sa :: right := inside
  obtain ⟨row₀, s₀, acc₀, path₀, at_, moves⟩ := moves_from d runs split d.path left (sa :: right) inside count
  have boundary := boundaries C P Ty (d.cut path₀) named pre e post split row₀ s₀ acc₀ path₀ at_
  have facts := facts_at (d := d.cut path₀) (runs := runs) (post := post) (e := e) split at_
    boundary (refs _ _ _ _ _ _ split path₀ at_.2)
  exact ⟨pre, e, post, left, right, row₀, s₀, acc₀, _, split, count, facts, inside, moves⟩

/-- Whatever a row does next, it is its node's next access, and what it reads
is of that access's kind. -/
theorem read_typed (d : RowPart C P Ty) (boundaries : PartBoundariesHold)
    (named : programPlacesNamed d.R.tc d.R.pr d.R.prog = true) {runs : String → Option Bool}
    (refs : RowKinded d runs)
    {a : Access} {value : Option Held} (starts : d.row.attempt d.st.reach = .access a value) :
    ∃ sa, (nodeAccesses d.widths d.context d.input d.node.evs)[d.made]? = some sa ∧
      a.kind = sa.kind ∧ (sa.kind ≠ .write → ∀ (holding : List ObjId) (h : Held), a.defined d.store holding = true →
        d.store.get? a.place = some h → Kind.admitsAt d.R.tc (accessKind d.context runs sa) h) := by
  obtain ⟨sa, marked, index, matched, held, _⟩ := d.next starts
  refine ⟨sa, index, (matched_kind matched).1, fun reads holding h defined got => ?_⟩
  obtain ⟨pre, e, post, left, right, _, _, _, _, split, _, facts, inside, moves⟩ :=
    event_stands d boundaries named refs index
  exact (eventReadsTyped P Ty (site d runs) (entered d runs named)).1 (answered d runs) pre post e left right
    sa d.st.reach _ d.row _ d.store _ _ d.events a holding h split facts inside reads moves
    ⟨marked, matched, held⟩ defined got

omit [DecidableEq Ty] in
/-- The kinds of the accesses from one on. -/
theorem tape_step [DecidableEq Ty] {c : Ctx Ty} {runs : String → Option Bool} {accs : List (SAccess Ty)} {n : Nat}
    {sa : SAccess Ty} (at_ : accs[n]? = some sa) :
    tapeOf c runs (accs.drop n) = (if sa.kind = .write then [] else [accessKind c runs sa]) ++
      tapeOf c runs (accs.drop (n + 1)) := by
  obtain ⟨lt, eq⟩ := List.getElem?_eq_some_iff.mp at_
  rw [List.drop_eq_getElem_cons lt, eq]
  unfold tapeOf
  by_cases write : sa.kind = .write <;> simp [write]

/-- What a row's reads give is of the kinds of a list of accesses, in order,
from every cut on, where at each cut the next access is the list's next. The
row and the store it starts from are any. -/
theorem answers_of_cuts {tc : TypeCells Ty} {c : Ctx Ty} {runs : String → Option Bool} {accs : List (SAccess Ty)}
    {r : StrandReach} {first : Row P} {store : Store}
    (each : ∀ {row : Row P} {s : Store} {acc : List RowEvent}, RowPrefix r first store row s acc →
      ∀ {a : Access} {value : Option Held}, row.attempt r = .access a value →
        ∃ sa, accs[(RowEvent.accesses acc).length]? = some sa ∧ a.kind = sa.kind ∧
          (sa.kind ≠ .write → ∀ (holding : List ObjId) (h : Held), a.defined s holding = true →
            s.get? a.place = some h → Kind.admitsAt tc (accessKind c runs sa) h)) :
    ∀ (row : Row P) (s : Store) (acc : List RowEvent), RowPrefix r first store row s acc →
      RowAnswers tc r row (tapeOf c runs (accs.drop (RowEvent.accesses acc).length)) s := by
  intro row
  induction row with
  | read p k ih =>
    intro s acc path
    obtain ⟨sa, index, kind, typed⟩ := each path rfl
    have reads : sa.kind ≠ .write := fun w => by rw [w] at kind; cases kind
    rw [tape_step index, ite_eq_right reads, List.singleton_append]
    unfold RowAnswers
    intro h defined got
    have move : RowAdvance r (.read p k) s _ _ (k h) s := .read rfl defined got
    have rest := ih h s _ (path.step move)
    rw [count_step acc move] at rest
    exact ⟨typed reads _ h defined got, rest⟩
  | consume p k mark ih =>
    intro s acc path
    obtain ⟨sa, index, kind, typed⟩ := each path rfl
    have reads : sa.kind ≠ .write := fun w => by rw [w] at kind; cases kind
    rw [tape_step index, ite_eq_right reads, List.singleton_append]
    unfold RowAnswers
    intro h t defined got put
    have move : RowAdvance r (.consume p k mark) s _ _ (k h) t := .consume rfl defined got put
    have rest := ih h t _ (path.step move)
    rw [count_step acc move] at rest
    exact ⟨typed reads _ h defined got, rest⟩
  | write p v next ih =>
    intro s acc path
    obtain ⟨sa, index, kind, _⟩ := each path rfl
    have writes : sa.kind = .write := kind.symm
    rw [tape_step index, ite_eq_left writes, List.nil_append]
    unfold RowAnswers
    intro t defined put
    have move : RowAdvance r (.write p v next) s _ _ next t := .write rfl defined put
    have rest := ih t _ (path.step move)
    rw [count_step acc move] at rest
    exact rest
  | claim p u k _ =>
    intro _ _ _
    unfold RowAnswers
    trivial
  | outside why =>
    intro _ _ _
    unfold RowAnswers
    trivial
  | finish ctl =>
    intro _ _ _
    unfold RowAnswers
    trivial

/-- From every cut on, what a row's reads give is of the kinds of its node's
accesses from there on. -/
theorem row_answers (d : RowPart C P Ty) (boundaries : PartBoundariesHold)
    (named : programPlacesNamed d.R.tc d.R.pr d.R.prog = true) {runs : String → Option Bool}
    (refs : RowKinded d runs) :
    ∀ (row : Row P) (s : Store) (acc : List RowEvent),
      RowPrefix d.st.reach (Code.rowAt d.R.code d.f.point d.f.act) d.m.store row s acc →
      RowAnswers d.R.tc d.st.reach row (tapeOf d.context runs
        ((nodeAccesses d.widths d.context d.input d.node.evs).drop (RowEvent.accesses acc).length)) s :=
  answers_of_cuts fun path => read_typed (d.cut path) boundaries named refs

/-- The tape for one running frame, from the run up to this machine.
The node and the reference kinds belong to this frame and its own row.
No later step, including the completion of the row, is required. -/
theorem runningRow (boundaries : PartBoundariesHold) {R : SeqRun C P Ty}
    {m : Machine P} {s : StrandId} {st : Strand P} {f : Frame P}
    (reached : R.Reached m) (attempts : RowPart.FrameAttempts R m st f)
    (running : R.Running m s st f)
    (named : programPlacesNamed R.tc R.pr R.prog = true) {runs : Nat → String → Option Bool}
    (refs : ∀ fn j b node input (point : R.nodeOf f.point = some (fn, j)) (body : R.prog[fn]? = some b)
      (atNode : b.nodes[j]? = some node) (state : R.stateAt fn j = some input),
      RowKinded (RowPart.ofFramePrefix reached attempts running point body atNode state .entry) (runs fn)) :
    ∃ fn j cx a node, R.nodeOf f.point = some (fn, j) ∧
      nodeAt? R.tc R.prog R.pr fn j = some (cx, a, node) ∧
      RowAnswers R.tc st.reach (Code.rowAt R.code f.point f.act)
        (nodeTape (keyWidths (R.val m f)).key cx (runs fn) a node) m.store := by
  obtain ⟨fn, j, b, node, input, point, body, atNode, state⟩ := RowPart.node_of reached running
  let d := RowPart.ofFramePrefix reached attempts running point body atNode state .entry
  exact ⟨fn, j, d.context, input, node, point, d.nodeAtRow, row_answers d boundaries named
    (refs fn j b node input point body atNode state) _ _ _ .entry⟩

#print axioms runningRow

/-! ## Guards -/

/-- What an evaluation of a guard's test reads is of the kinds of its node's
guard reads, where each of those is. -/
theorem test_answers {tc : TypeCells Ty} {holding : List ObjId} {s : Store} {check : Test → List Access → Bool} {c : Ctx Ty}
    {runs : String → Option Bool} {accs : List (SAccess Ty)}
    (each : ∀ (p : Place) (k : Held → Test) (acc : List Access), check (.read p k) acc = true →
      ∃ sa, accs[acc.length]? = some sa ∧ sa.kind ≠ .write ∧ ∀ h,
        ({ kind := .read, place := p } : Access).defined s holding = true → s.get? p = some h →
          Kind.admitsAt tc (accessKind c runs sa) h) :
    ∀ (t : Test) (acc : List Access), t.attemptsAll holding check s acc = true →
      TestAnswers tc holding t (tapeOf c runs (accs.drop acc.length)) s := by
  intro t
  induction t with
  | read p k ih =>
    intro acc all
    have now : check (.read p k) acc = true := by
      simp only [Test.attemptsAll, Bool.and_eq_true] at all
      exact all.1
    obtain ⟨sa, index, reads, typed⟩ := each p k acc now
    rw [tape_step index, ite_eq_right reads, List.singleton_append]
    unfold TestAnswers
    intro h plain defined got
    refine ⟨typed h defined got, ?_⟩
    have rest : (k h).attemptsAll holding check s (acc ++ [{ kind := .read, place := p }]) = true := by
      cases root : p.root with
      | word w => exact absurd root (plain w)
      | _ =>
        simp only [Test.attemptsAll, root, defined, got, Bool.and_eq_true] at all
        exact all.2
    have next := ih h _ rest
    rwa [List.length_append, List.length_singleton] at next
  | result b =>
    intro _ _
    unfold TestAnswers
    trivial
  | outside why =>
    intro _ _
    unfold TestAnswers
    trivial

end Run

end ReadsTyped

open ReadsTyped in
/-- The reads of one row give values of the kinds of its node's accesses, from
what holds at its machine and at those on a way to it. -/
theorem rowTypedAt (boundaries : PartBoundariesHold) {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : SeqRun C P Ty}
    {runs : Nat → String → Option Bool} {m : Machine P} {s : StrandId} {x : Strand P} {f : Frame P}
    (reached : R.Reached m) (attempts : R.RowsAttemptTheirNode) (named : programPlacesNamed R.tc R.pr R.prog = true)
    (running : R.Running m s x f)
    (refs : ∀ (fn j : Nat) (b : Body Ty), R.nodeOf f.point = some (fn, j) → R.prog[fn]? = some b →
      ∀ (input : AState Ty) (node : Node Ty) (pre post : List (Ev Ty)) (e : Ev Ty) (row : Row P) (u : Store)
        (acc : List RowEvent),
        nodeAt? R.tc R.prog R.pr fn j = some (ctxAt R.tc (R.pr fn) b j, input, node) →
        node.evs = pre ++ e :: post → RowPrefix x.reach (Code.rowAt R.code f.point f.act) m.store row u acc →
        (RowEvent.accesses acc).length =
          (nodeAccesses (keyWidths (R.val m f)) (ctxAt R.tc (R.pr fn) b j) input pre).length →
        RefsKinded R.tc b (runs fn) u f.act) :
    ∃ fn j cx a node, R.nodeOf f.point = some (fn, j) ∧ nodeAt? R.tc R.prog R.pr fn j = some (cx, a, node) ∧
      RowAnswers R.tc x.reach (Code.rowAt R.code f.point f.act)
        (nodeTape (keyWidths (R.val m f)).key cx (runs fn) a node) m.store := by
  refine runningRow (runs := runs) boundaries reached (fun k i cx a nd => attempts m s x f k i cx a nd running) running
    named ?_
  intro fn j b node input point body atNode state
  let d := RowPart.ofPrefix reached attempts running point body atNode state .entry
  exact fun pre post e row u acc split path count =>
    refs fn j b point body input node pre post e row u acc d.nodeAtRow split path count

open ReadsTyped in
/-- OWN-1, OWN-17, REF-4 and TYPE-1: in a realized run whose rows attempt what
their nodes do, each read of a row and of a guard gives a value of the kind
chapter 7's view gives its place, once each event's reads do from the facts
before it. -/
theorem flatReadsTyped_of (boundaries : PartBoundariesHold) {C P Ty : Type} [Code C P] [PointReading P]
    [DecidableEq Ty] {R : Realized C P Ty} {runs : Nat → String → Option Bool} (free : R.MemberFree)
    (reached : ∀ m, Reaches R.code R.env (Machine.start R.code) m → R.run.Reached m) (attempts : RowsAttemptTheirNode R)
    (headers : HeadersMatchTheirStatements R)
    (named : programPlacesNamed R.tc R.pr R.prog = true) (refs : ReferencesKinded R runs) :
    FlatReadsTyped R.code R.env R.tc R.pr R.prog R.nodeOf.node runs R.val := by
  intro m s x f fs reach live look _ none_ frames
  refine ⟨fun run => ?_, fun o h seen next waits all others => ?_⟩
  · have running : R.run.Running m s x f := Realized.run_running.mpr ⟨reach, live, look, none_, run, fs, frames⟩
    exact rowTypedAt (R := R.run) boundaries (reached m reach) (Realized.run_attempts free attempts) named running
      fun fn j b point body => (refs m s x f fs fn j b reach live look none_ frames point body).2 run
  · have here := reached m reach
    have words : h.words[seen.length]? = none := List.getElem?_eq_none_iff.mpr all
    obtain ⟨fn, j, b, node, a, G, y, p, guard, _, point, body, atNode, state, only, agree, shared, bound⟩ :=
      GuardReads.waiting_at here live Realized.run_calm look none_ waits words others frames
    change R.nodeOf f.point = some (fn, j) at point
    change R.prog[fn]? = some b at body
    change R.stateAt fn j = some a at state
    have found : nodeAt? R.tc R.prog R.pr fn j = some (ctxAt R.tc (R.pr fn) b j, a, node) := by
      simp [nodeAt?, body, Realized.ins_of_stateAt body state, atNode, ctxAt]
    let d : RowSite P Ty :=
      { tc := R.tc, pr := R.pr, prog := R.prog, nodeOf := R.nodeOf, frames := x.frames, f := f, fn := fn, j := j,
        b := b, node := node, input := a, val := R.val m f, entry := m.store, history := m.trace, runs := runs fn }
    have entered : d.Entered := {
      bodies := judged here named
      top := ⟨fs, frames⟩
      point := point
      body := body
      atNode := found
      constants := here.2.2.1.constantsHeld here.2.2.2.1
      agrees := agree
      shared := ⟨G, shared⟩ }
    have header := Realized.run_headers free headers m s x f fs o h seen next fn j _ a node (Realized.run_at.mpr reach)
      Realized.run_calm live look none_ waits words others frames point
      found
    refine ⟨fn, j, ctxAt R.tc (R.pr fn) b j, a, node, point, found,
      by simp [Node.beginsAtomic, only], ?_⟩
    refine test_answers (accs := guardReads (keyWidths (R.val m f)) (ctxAt R.tc (R.pr fn) b j) a node)
      (fun q k acc ok => ?_) _ [] header.2
    simp only [guardRealizes] at ok
    obtain ⟨sa, index, ok⟩ := any_witness ok
    obtain ⟨matched, held⟩ := Bool.and_eq_true_iff.mp ok
    refine ⟨sa, index, fun w => ?_, fun v defined got => ?_⟩
    · have kind := (matched_kind matched).1
      rw [w] at kind
      cases kind
    · exact (eventReadsTyped P Ty d entered).2 y p guard (h.held o) sa q v only bound
        (refs m s x f fs fn j b reach live look none_ frames point body).1 (List.mem_of_getElem? index)
        ⟨fun claim => by simp at claim, matched, held⟩ defined got

/-- Only the source construct table owes the correspondence between the
captured symbols and the operands of the walk. The generic proof above
provides the typed answers under the very valuation used there. -/
theorem readsTyped_of (boundaries : PartBoundariesHold) {Ty : Type} [DecidableEq Ty]
    {R : Realized (Started SiteCode) SourcePt Ty} {types : SourceTypes Ty} {origins : KeyOrigins}
    (free : R.MemberFree)
    (reached : ∀ m, Reaches R.code R.env (Machine.start R.code) m → R.run.Reached m)
    (attempts : RowsAttemptTheirNode R) (headers : HeadersMatchTheirStatements R)
    (keys : KeysFollowTheirNode R.code R.env R.tc R.pr R.prog R.nodeOf.node types R.val origins)
    (named : programPlacesNamed R.tc R.pr R.prog = true) (refs : ReferencesKinded R types.runs) :
    ReadsTyped R.code R.env R.tc R.pr R.prog R.nodeOf.node types :=
  ⟨R.val, origins, flatReadsTyped_of boundaries free reached attempts headers named refs, keys⟩

end Kernel
