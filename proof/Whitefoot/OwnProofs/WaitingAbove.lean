import Whitefoot.StopStatements
import Whitefoot.OwnProofs.OpenBelow

/-!
# A statement begins where its strand holds nothing and names no state

`WaitsFormed` (`WaitingForm.lean`) judges on the program alone which functions
wait. Along a run it keeps this: where a frame's function waits, no frame
below has an atomic statement open, since a call of a function that waits
stands where the caller has none open, in a function that waits itself
(`waitingTracking`). A function that begins a statement waits, so no frame
below the beginning one has one open, and `programFormed` keeps the beginning
frame's own closed. The strand then holds no object
(`beginsUnheld_of_waits`) [SHARE-2, WAIT-1].

A frame names only states its strand holds (`StateRootsHeld`), so a strand
that begins a statement with nothing held names none. A frame passed a state
has a frame below with a statement open, and then no binding of its own
statements names anything (`OpenBelow.lean`). The two give what a row owes of
the states its strand names (`outsideState_of_unheld`).

Both hold whatever is known of the machines passed, so the proof of the
facts of `MachineFacts` reads them at each machine it reaches.
-/

namespace Kernel

/-- Each running frame whose row begins an atomic statement belongs to a
strand that holds no object [SHARE-2]. -/
def BeginsUnheld {C P Ty : Type} [Code C P] [DecidableEq Ty] (R : Realized C P Ty) (m : Machine P) : Prop :=
  ∀ (s : StrandId) (st : Strand P) (f : Frame P), RunningFrame R.code R.env m s st f →
    ∀ (u : Store) (es : List RowEvent) (o : ObjId) (hd : Atomic) (n : P),
      R.result m st f = .ok u es (.atomicBegin o hd n) → st.holding = []

namespace WaitingAbove

open ExitFacts ExitHistory StateRuns

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : Realized C P Ty} {K : Machine P → Prop}
  {m : Machine P} {s : StrandId} {st : Strand P} {f : Frame P} {callers : List (Frame P)}
  {u : Store} {es : List RowEvent} {ctl : Control P}

/-! ## A fact of the points of a stack -/

/-- A fact of a frame that reads its point and the frames below it alone. Its
steps are the moves of the frame within its function and the calls it makes. -/
def pointTracking (R : Realized C P Ty) (K : Machine P → Prop) (F : P → List (Frame P) → Prop)
    (empty : ∀ p, F p [])
    (goes : ∀ {p n : P} {rest : List (Frame P)} {fn j k : Nat}, R.nodeOf p = some (fn, j) →
      R.nodeOf n = some (fn, k) → F p rest → F n rest)
    (calls : ∀ {m : Machine P} {s : StrandId} {st : Strand P} {f : Frame P} {callers : List (Frame P)}
      {u : Store} {es : List RowEvent} {entry n : P} {args : List (String × Held)} {dests : List Place},
      R.ReachedWith K m → RunningFrame R.code R.env m s st f → st.frames = f :: callers →
      R.result m st f = .ok u es (.call entry args dests n) → F f.point callers →
      F entry ({ f with point := n } :: callers))
    (tails : ∀ {m : Machine P} {s : StrandId} {st : Strand P} {f : Frame P} {callers : List (Frame P)}
      {u : Store} {es : List RowEvent} {entry : P} {args : List (String × Held)}
      {rel : List (Place × (Owned → List ObjId))},
      R.ReachedWith K m → RunningFrame R.code R.env m s st f →
      R.result m st f = .ok u es (.tail entry args rel) → F f.point callers → F entry callers) : FrameSteps.Tracking R K where
  At _ _ _ g rest := F g.point rest
  Wait _ _ _ _ _ := True
  Closed _ := True
  keep _ k := k
  keepWait _ _ := trivial
  children _ k := k
  childrenWait _ _ := trivial
  reheld _ _ _ k := k
  closed _ _ _ _ _ _ := trivial
  initial _ := empty _
  landing {m s st f callers u es ctl} reach run _ res _idle input := by
    obtain ⟨fn, j, b, node, rf⟩ := Hold.row_facts reach run res
    have go : ∀ n, (∃ k, R.nodeOf n = some (fn, k)) → F n callers := fun _ ⟨_, hk⟩ => goes rf.point hk input
    have to : ∀ {n}, Strands.EdgeTo R.nodeOf fn node n → F n callers := fun ⟨k, hk, _⟩ => go _ ⟨k, hk⟩
    have edge := rf.edge
    cases ctl
    case goto => exact to edge.2
    case scopeExit => exact to edge.2
    case call => exact to edge.2.2
    case ret => exact True.intro
    case tail => exact True.intro
    case create kind walk value dest n =>
      cases kind
      · exact to edge.2
      all_goals exact edge.elim
    case start => exact to edge.2.2
    case join => exact ⟨to edge.2, trivial⟩
    case joinOne => exact ⟨to edge.2, trivial⟩
    case share => exact to edge.2
    case atomicBegin => exact ⟨to edge.1, trivial⟩
    case atomicEnd => exact to edge.1
    case input => exact to edge.2
    case host => exact to edge.2
    case endExecution => exact True.intro
    all_goals exact edge.elim
  call reach run stack res input _ _ _ := calls reach run stack res input
  tail reach run _ res input _ _ _ _ := tails reach run res input
  start _ _ _ _ _ _ _ _ := empty _

/-- A tracked fact at a running frame. -/
theorem at_top (T : FrameSteps.Tracking R K) (reach : R.ReachedWith K m) (run : RunningFrame R.code R.env m s st f)
    (stack : st.frames = f :: callers) : T.At m.store m.trace st.holding f callers := by
  have ready := FrameSteps.ready T reach run.2.1 (List.mem_of_find?_eq_some run.2.2.1)
  have all := ready.running run.2.2.2.2.1
  rw [stack] at all
  simp only [FrameSteps.Stack] at all
  exact all.1.2.2

/-! ## Where a caller resumes -/

/-- The event of a call's node calls the function whose entry the control
names. -/
private theorem call_event {c : Ctx Ty} {fn : Nat} {prog : OwnProgram Ty} {nodeOf : P → Option (Nat × Nat)}
    {val : Valuation} {st0 : AState Ty} {evs : List (Ev Ty)} {store : Store} {act : ActId} {entry n : P}
    {args : List (String × Held)} {dests : List Place}
    (h : controlMatches c fn prog nodeOf val st0 evs store act (.call entry args dests n) = true) :
    ∃ e f, evs.getLast? = some e ∧ e.strandCallee? = some f ∧ nodeOf entry = some (f, 0) := by
  unfold controlMatches at h
  generalize nodeReleases c st0 evs = pair at h
  obtain ⟨_, _⟩ := pair
  have last := (Bool.and_eq_true_iff.mp h).2
  split at last
  · rename_i heq
    simp only [Bool.and_eq_true, beq_iff_eq] at last
    exact ⟨_, _, heq, rfl, last.1.1.1⟩
  · rename_i heq
    simp only [Bool.and_eq_true, beq_iff_eq] at last
    exact ⟨_, _, heq, rfl, last.1.1.1⟩
  · contradiction

omit [Code C P] [DecidableEq Ty] in
private theorem edge_mem {fn : Nat} {node : Node Ty} {nodeOf : P → Option (Nat × Nat)} {n : P}
    (edge : Strands.EdgeTo nodeOf fn node n) :
    ∃ k, nodeOf n = some (fn, k) ∧ (k ∈ node.succ ∨ node.back = some k) := by
  obtain ⟨k, hk, next⟩ := edge
  simp only [Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at next
  exact ⟨k, hk, next⟩

/-- A frame whose point is a node the analysis reads. -/
def Stated (R : Realized C P Ty) (g : Frame P) : Prop :=
  ∃ fn j c a node, R.nodeOf g.point = some (fn, j) ∧ nodeAt? R.tc R.prog R.pr fn j = some (c, a, node)

/-- Every frame below another is at a node the analysis reads: it resumes
there along an edge of its call's node. -/
def statedTracking (R : Realized C P Ty) (K : Machine P → Prop) : FrameSteps.Tracking R K :=
  pointTracking R K (fun _ rest => ∀ x ∈ rest, Stated R x) (fun _ _ hx => absurd hx List.not_mem_nil)
    (fun _ _ k => k) (by
      intro m s st f callers u es entry n args dests reach run _ res input x hx
      rcases List.mem_cons.mp hx with rfl | below
      · obtain ⟨fn, j, b, node, rf⟩ := Hold.row_facts reach run res
        obtain ⟨k, hk, edge⟩ := edge_mem rf.edge.2.2
        have inside := ExitHistory.edge_lt (R := R) reach.1.2.1 rf.body rf.hn edge
        obtain ⟨_, pass⟩ := Joins.final_pass reach.1.1 reach.1.2.1 rf.body
        have ins := (pass.atNode inside).before
        have atNode := List.getElem?_eq_getElem inside
        have hat : ∃ c a node, nodeAt? R.tc R.prog R.pr fn k = some (c, a, node) := by
          simp only [nodeAt?, rf.body, ins, atNode, Option.bind_some, id]
          exact ⟨_, _, _, rfl⟩
        obtain ⟨c, a, nd, hat⟩ := hat
        exact ⟨fn, k, c, a, nd, hk, hat⟩
      · exact input x below) (fun _ _ _ input => input)

/-! ## Which functions wait, along a run -/

/-- Where the function at point `p` waits, no frame of `rest` has a statement
open. -/
def Above (R : Realized C P Ty) (waits : Nat → Bool) (p : P) (rest : List (Frame P)) : Prop :=
  ∀ fn j, R.nodeOf p = some (fn, j) → waits fn = true → ∀ x ∈ rest, StateRuns.Closed R x

/-- A caller of a function that waits has no statement open where it
resumes. -/
private theorem caller_closed {waits : Nat → Bool} (formed : WaitsFormed waits R.prog) (reach : R.ReachedWith K m)
    (run : RunningFrame R.code R.env m s st f) (stack : st.frames = f :: callers) {entry n : P}
    {args : List (String × Held)} {dests : List Place} (res : R.result m st f = .ok u es (.call entry args dests n))
    {callee i : Nat} (enters : R.nodeOf entry = some (callee, i)) (waiting : waits callee = true) :
    (∃ fn j, R.nodeOf f.point = some (fn, j) ∧ waits fn = true) ∧ StateRuns.Closed R { f with point := n } := by
  obtain ⟨fn, j, b, node, rf⟩ := Hold.row_facts reach run res
  obtain ⟨e, g, last, calls, entry0⟩ : ∃ e g, node.evs.getLast? = some e ∧ e.strandCallee? = some g ∧
      R.nodeOf entry = some (g, 0) := by
    obtain ⟨fn', j', point, hz⟩ := realizes_at reach.1 run
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (rf.point.symm.trans point))
    have exec := res
    unfold Realized.result at exec
    rw [exec] at hz
    obtain ⟨_, _, _, hat, acts, _⟩ := stepRealizes_ok hz
    obtain ⟨b', body, _, hn, rfl⟩ := nodeAt?_some hat
    obtain rfl := Option.some.inj (rf.body.symm.trans body)
    obtain rfl := Option.some.inj (rf.hn.symm.trans hn)
    simp only [stepActs, Bool.and_eq_true] at acts
    exact call_event acts.2
  obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj (entry0.symm.trans enters))
  obtain ⟨here, shut⟩ := formed.call_waits rf.body rf.hn (Ev.mem_of_getLast? last) calls waiting
  refine ⟨⟨fn, j, rf.point, here⟩, ?_⟩
  obtain ⟨k, hk, edge⟩ := edge_mem rf.edge.2.2
  have plain := rf.plain rf.edge.1
  intro fn' k' b' x point body label
  change R.nodeOf n = some (fn', k') at point
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hk.symm.trans point))
  obtain rfl := Option.some.inj (rf.body.symm.trans body)
  have holding := (atomicStackHolds C P Ty R m s st reach run.2.1 run.2.2.1).1
  rw [stack] at holding
  obtain ⟨fn₁, j₁, b₁, hn₁, hb₁, state⟩ := HoldingChanges.stackHolding_cons holding
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (rf.point.symm.trans hn₁))
  obtain rfl := Option.some.inj (rf.body.symm.trans hb₁)
  rcases state with ⟨none, _⟩ | ⟨atomic, lab, _⟩ | ⟨y, o, _, lab, _⟩
  · exact label_closed none k x label
  · obtain ⟨out, ho⟩ := StateLanding.closed_out rf.closed rf.hn lab
    obtain rfl := Node.openAfter_plain plain.1 plain.2 ho
    have next := StateLanding.label_next rf.closed rf.edges atomic rf.hn edge lab ho
    rw [next] at label
    cases label
  · unfold Body.closedAt at shut
    rw [lab] at shut
    cases shut

/-- The fact of which functions wait as one of the induction over a run. -/
def waitingTracking {waits : Nat → Bool} (formed : WaitsFormed waits R.prog) (K : Machine P → Prop) :
    FrameSteps.Tracking R K :=
  pointTracking R K (Above R waits) (fun _ _ _ _ _ _ hx => absurd hx List.not_mem_nil)
    (by
      intro p n rest fn j k hp hn input fn' k' point waiting
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hn.symm.trans point))
      exact input fn j hp waiting)
    (by
      intro m s st f callers u es entry n args dests reach run stack res input callee i enters waiting x hx
      obtain ⟨⟨fn, j, point, here⟩, closed⟩ := caller_closed formed reach run stack res enters waiting
      rcases List.mem_cons.mp hx with rfl | below
      · exact closed
      · exact input fn j point here x below)
    (by
      intro m s st f callers u es entry args rel reach run res input callee i enters waiting
      obtain ⟨fn, j, _, _, rf⟩ := Hold.row_facts reach run res
      obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj (rf.edge.2.symm.trans enters))
      exact input fn j rf.point waiting)

omit [Code C P] [DecidableEq Ty] in
/-- Frames none of which has a statement open account for no holding. -/
private theorem closed_empty {store : Store} {objs : List ObjId} :
    ∀ fs : List (Frame P), stackHolding R store fs objs → (∀ g ∈ fs, StateRuns.Closed R g) → objs = [] := by
  intro fs
  induction fs with
  | nil => exact fun h _ => h
  | cons g rest ih =>
    intro h closed
    have below := fun x hx => closed x (List.mem_cons_of_mem _ hx)
    obtain ⟨fn, j, b, hn, hb, state⟩ := HoldingChanges.stackHolding_cons h
    rcases state with ⟨_, tail⟩ | ⟨_, _, tail⟩ | ⟨x, _, _, lab, _⟩
    · exact ih tail below
    · exact ih tail below
    · exact absurd lab (closed g List.mem_cons_self fn j b x hn hb)

/-! ## The states a frame names -/

/-- A reference into no held state passes both tests on the states it
reaches. -/
private theorem states_of {v : Held} {test : ObjId → Bool}
    (h : ∀ ts, v.targets = some ts → ∀ o, UsesState ts v.support o → test o = true) :
    v.allStates test = true ∧ v.selectorStates test = true := by
  have key : ∀ p : Place, (∀ o, p.root = .state o → test o = true) →
      (match p.root with
        | .state o => test o
        | _ => true) = true := by
    intro p hp
    split
    · rename_i o root
      exact hp o root
    · rfl
  cases v with
  | owned w => exact ⟨rfl, rfl⟩
  | ref p ks =>
    simp only [Held.allStates, Held.selectorStates, Bool.and_eq_true, List.all_eq_true]
    exact ⟨⟨rfl, fun q hq => key q fun o root => h [p] rfl o (.inl (.inl ⟨q, hq, root⟩))⟩,
      fun q hq => key q fun o root => h [p] rfl o (.inr ⟨q, hq, root⟩)⟩
  | range b ts ks =>
    simp only [Held.allStates, Held.selectorStates, Bool.and_eq_true, List.all_eq_true]
    exact ⟨⟨key b fun o root => h ts rfl o (.inl (.inr ⟨b, rfl, root⟩)),
      fun q hq => key q fun o root => h ts rfl o (.inl (.inl ⟨q, hq, root⟩))⟩,
      fun q hq => key q fun o root => h ts rfl o (.inr ⟨q, hq, root⟩)⟩

private theorem unheld_unused {ts : List Place} {support : RefSupport} (h : rootsOf ts support (stateHeld []))
    (o : ObjId) : ¬ UsesState ts support o := by
  have none : ∀ q : Place, stateHeld [] q.root → q.root ≠ .state o := by
    intro q held root
    rw [root] at held
    exact List.not_mem_nil held
  rintro ((⟨q, hq, root⟩ | ⟨q, hb, root⟩) | ⟨q, hq, root⟩)
  · exact none q (h.1 q hq) root
  · exact none q (h.2 q (List.mem_append_left _ (by rw [hb]; exact List.mem_cons_self))) root
  · exact none q (h.2 q (List.mem_append_right _ hq)) root

omit [Code C P] in
/-- A test of what a root holds passes where nothing is there. -/
private theorem root_test {r : Root} {test : Held → Bool}
    (h : ∀ v, m.store.root? r = some v → test v = true) : (m.store.root? r).all test = true := by
  cases get : m.store.root? r with
  | none => rfl
  | some v => exact h v get

/-- What an entry target of a frame selects or depends on, the frame
names. -/
private theorem entry_named (reach : R.ReachedWith K m) {g : Frame P} {x : String} {v : Held}
    (get : m.store.root? (.binding g.act (entryName x)) = some v) :
    ∀ ts, v.targets = some ts → ∀ o, UsesState ts v.support o → StateHeld.Names m.trace g o := by
  intro ts ht o sel
  obtain ⟨k, _, last, _⟩ := recordedAt reach _ v ts get ht
  exact .inl ⟨x, k, ts, v.support, last, sel⟩

/-- No frame of a strand that holds nothing has a reference into state it can
still use. -/
private theorem refs_outside (reach : R.ReachedWith K m) (live : m.ended = none) (hs : m.strand? s = some st)
    (holding : st.holding = []) {g : Frame P} (hg : g ∈ st.frames) {fn j : Nat} {c : Ctx Ty} {a : AState Ty}
    {node : Node Ty} (point : R.nodeOf g.point = some (fn, j))
    (hat : nodeAt? R.tc R.prog R.pr fn j = some (c, a, node)) :
    c.body.refsOutsideState g.act a m.store = true ∧
      ∀ h ∈ a.holders, h.invalid = none → ∀ v, m.store.root? (.binding g.act h.name) = some v →
        v.selectorStates (fun _ => false) = true := by
  obtain ⟨b, body, hi, _, rfl⟩ := nodeAt?_some hat
  have held := (stateRootsHeld C P Ty R m s st reach live hs g hg).2 fn j b a point body (Realized.stateAt_of body hi)
  rw [holding] at held
  have free : ∀ name, selectionHeld m.store [] g.act name → ∀ v, m.store.root? (.binding g.act name) = some v →
      v.allStates (fun _ => false) = true ∧ v.selectorStates (fun _ => false) = true :=
    fun name sel v get => states_of fun ts ht o uses => absurd uses (unheld_unused (sel v ts get ht) o)
  refine ⟨?_, fun h hh valid v get => (free h.name (held.1 h hh valid) v get).2⟩
  unfold Body.refsOutsideState
  refine Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mpr fun k _ => ?_, List.all_eq_true.mpr fun h hh => ?_⟩
  · split
    · rename_i x t param
      refine root_test fun v get => (states_of fun ts ht o uses => ?_).1
      have mem := StateHeld.named_held atomicStackHolds reach live hs g hg o (entry_named reach get ts ht o uses)
      rw [holding] at mem
      exact absurd mem List.not_mem_nil
    · rfl
  · cases valid : h.invalid with
    | some why => rfl
    | none =>
      exact Bool.or_eq_true_iff.mpr
        (.inr (root_test fun v get => (free h.name (held.1 h hh valid) v get).1))

omit [Code C P] [DecidableEq Ty] in
/-- The control of a node with a begin is the begin's. -/
private theorem begin_control {fn j : Nat} {b : Body Ty} {node : Node Ty} (rf : Hold.RowFacts R f u ctl fn j b node)
    {x : String} {h : RPlace Ty} {g : List (RPlace Ty)} (mem : Ev.atomicBegin x h g ∈ node.evs) :
    ∃ o hd n, ctl = .atomicBegin o hd n := by
  have last : node.evs.getLast? = some (.atomicBegin x h g) := by
    cases hl : node.evs.getLast? with
    | none =>
      rw [List.getLast?_eq_none_iff.mp hl] at mem
      cases mem
    | some e =>
      obtain ⟨pre, eq⟩ := List.getLast?_eq_some_iff.mp hl
      have steps := rf.steps
      rw [eq, List.dropLast_concat] at steps
      rw [eq] at mem
      rcases List.mem_append.mp mem with early | late
      · cases steps _ early
      · rw [List.mem_singleton.mp late]
  have edge := rf.edge
  cases ctl
  case atomicBegin o hd n => exact ⟨o, hd, n, rfl⟩
  case atomicEnd n =>
    obtain ⟨_, y, eq⟩ := edge
    rw [last] at eq
    cases eq
  case create kind walk value dest n =>
    cases kind
    · exact absurd last (edge.1.1 x h g)
    all_goals exact edge.elim
  case tail =>
    obtain ⟨e, among, is⟩ := List.any_eq_true.mp edge.1
    obtain ⟨pre, eq⟩ := List.getLast?_eq_some_iff.mp last
    have steps := rf.steps
    rw [eq, List.dropLast_concat] at steps
    rw [eq] at among
    rcases List.mem_append.mp among with early | late
    · have goes := steps e early
      cases e <;> simp_all [Ev.isTailCall, Ev.endsStep]
    · rw [List.mem_singleton.mp late] at is
      cases is
  all_goals first
    | exact absurd last (edge.1.1 x h g)
    | exact absurd last (edge.1 x h g)
    | exact edge.elim

/-- The bindings of a function's statements name no state its frame names,
in any store that keeps them as the row found them. -/
private theorem names_apart (reach : R.ReachedWith K m) (run : RunningFrame R.code R.env m s st f)
    {fn j : Nat} {b : Body Ty} (point : R.nodeOf f.point = some (fn, j)) (body : R.prog[fn]? = some b)
    {v : Store} (same : ∀ y ∈ b.atomicBinders, v.root? (.binding f.act y) = m.store.root? (.binding f.act y))
    {o : ObjId} (named : StateHeld.Names m.trace f o) : b.stateApart f.act v o = true := by
  unfold Body.stateApart
  refine List.all_eq_true.mpr fun y hy => ?_
  rw [same y hy]
  split
  · rename_i o' ks get
    refine bne_iff_ne.mpr fun eq => ?_
    subst eq
    exact OpenBelow.binder_unnamed reach run point body hy
      ⟨_, _, get, rfl, .inl (.inl ⟨_, List.mem_cons_self, rfl⟩)⟩ named
  · rfl

end WaitingAbove

open WaitingAbove

section
variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : Realized C P Ty} {K : Machine P → Prop} {m : Machine P}

/-- A strand that begins an atomic statement holds no object, from which
functions the program lets wait [SHARE-2, WAIT-1]. -/
theorem beginsUnheld_of_waits (waiting : ∃ waits, WaitsFormed waits R.prog) (reach : R.ReachedWith K m) :
    BeginsUnheld R m := by
  obtain ⟨waits, formed⟩ := waiting
  intro s st f run u es o hd n res
  obtain ⟨callers, stack⟩ := run.2.2.2.2.2
  obtain ⟨fn, j, b, node, rf⟩ := Hold.row_facts reach run res
  obtain ⟨x, h, gd, last, _⟩ := rf.opens o hd n rfl
  have mem := Ev.mem_of_getLast? last
  have closed : ∀ g ∈ callers, StateRuns.Closed R g :=
    (show Above R waits f.point callers from at_top (waitingTracking formed K) reach run stack) fn j rf.point
      (formed.begin_waits rf.body (List.mem_of_getElem? rf.hn) mem rfl)
  have holding := (atomicStackHolds C P Ty R m s st reach run.2.1 run.2.2.1).1
  rw [stack] at holding
  obtain ⟨fn', j', b', point, body, state⟩ := HoldingChanges.stackHolding_cons holding
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (rf.point.symm.trans point))
  obtain rfl := Option.some.inj (rf.body.symm.trans body)
  rcases state with ⟨_, tail⟩ | ⟨_, _, tail⟩ | ⟨y, _, _, lab, _⟩
  · exact closed_empty callers tail closed
  · exact closed_empty callers tail closed
  · exact absurd rfl ((rf.quiet y lab _ mem).1 x h gd)

/-- The machine does not stop for a statement begun inside another: its test
of the holding fails at every begin. -/
theorem BeginsUnheld.not_nested (unheld : BeginsUnheld R m) (reach : R.ReachedWith K m) {s : StrandId} {st : Strand P} {f : Frame P}
    (run : RunningFrame R.code R.env m s st f) {u : Store} {es : List RowEvent} {o : ObjId} {hd : Atomic} {n : P}
    (res : R.result m st f = .ok u es (.atomicBegin o hd n)) : (!st.reach.holding.isEmpty) = false := by
  have within : st.within = [] :=
    ((reached_strands reach.1 reach.2.2.1).2.2 st (List.mem_of_find?_eq_some run.2.2.1)).within
  have empty : st.reach.holding = [] := by simp [Strand.reach, unheld s st f run u es o hd n res, within]
  rw [empty]
  rfl

/-- Where each strand that begins a statement holds nothing, a begin finds no
frame of its strand naming state, and a frame passed a state reaches it
through no statement of its own (`rowOutsideState`) [SHARE-2, WAIT-1]. -/
theorem outsideState_of_unheld (unheld : BeginsUnheld R m) (reach : R.ReachedWith K m) :
    OutsideState R.code R.env R.tc R.pr R.prog R.nodeOf m := by
  intro s st f fn j run point
  unfold rowOutsideState
  split
  case h_2 => rfl
  rename_i c a node u es ctl hat exec
  have res : R.result m st f = .ok u es ctl := exec
  obtain ⟨callers, stack⟩ := run.2.2.2.2.2
  have here : f ∈ st.frames := by rw [stack]; exact List.mem_cons_self
  obtain ⟨fn', j', b, node', rf⟩ := Hold.row_facts reach run res
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (rf.point.symm.trans point))
  obtain ⟨b', body, hi, hn, eq⟩ := nodeAt?_some hat
  obtain rfl := Option.some.inj (rf.body.symm.trans body)
  obtain rfl := Option.some.inj (rf.hn.symm.trans hn)
  have hb : c.body = b := by rw [eq]
  have held : node'.beginsAtomic = true → st.holding = [] := by
    intro begins
    obtain ⟨e, mem, is⟩ := List.any_eq_true.mp begins
    split at is
    · obtain ⟨o, hd, n, rfl⟩ := begin_control rf mem
      exact unheld s st f run u es o hd n res
    · cases is
  have clear : ∀ o, StateHeld.Names m.trace f o → (!node'.beginsAtomic) = true := by
    intro o named
    cases begins : node'.beginsAtomic with
    | false => rfl
    | true =>
      have mem := StateHeld.named_held atomicStackHolds reach run.2.1 run.2.2.1 f here o named
      rw [held begins] at mem
      exact absurd mem List.not_mem_nil
  have before : ∀ o, StateHeld.Names m.trace f o → b.stateApart f.act m.store o = true := fun o named =>
    names_apart reach run rf.point rf.body (fun _ _ => rfl) named
  have after : ∀ o, StateHeld.Names m.trace f o → b.stateApart f.act u o = true := by
    intro o named
    refine names_apart reach run rf.point rf.body (fun y hy => ?_) named
    have untyped : ∀ s', R.rootTy st.frames s' (.binding f.act y) = none := fun s' =>
      BinderSet.rootTy_none reach
        ⟨f, b, y, ⟨st, List.mem_of_find?_eq_some run.2.2.1, here, _, _, rf.point, rf.body, hy⟩, rfl⟩
        (List.mem_of_find?_eq_some run.2.2.1) s'
    refine BinderSet.row_keeps reach run res rf.point rf.body rf.hn untyped
      (fun z eq => (Root.binding.inj eq).2 ▸ hy) (fun z _ e he h g begin_ => ?_)
    have no := clear o named
    have yes : node'.beginsAtomic = true := List.any_eq_true.mpr ⟨e, he, by rw [begin_]⟩
    rw [yes] at no
    cases no
  have entries : ∀ x v, m.store.root? (.binding f.act (entryName x)) = some v →
      v.allStates (fun o => !node'.beginsAtomic && b.stateApart f.act m.store o && b.stateApart f.act u o) = true ∧
        v.selectorStates (fun o => !node'.beginsAtomic && b.stateApart f.act m.store o) = true := by
    intro x v get
    have named := entry_named reach get
    exact ⟨(states_of fun ts ht o uses => by
        rw [clear o (named ts ht o uses), before o (named ts ht o uses), after o (named ts ht o uses)]
        rfl).1,
      (states_of fun ts ht o uses => by
        rw [clear o (named ts ht o uses), before o (named ts ht o uses)]
        rfl).2⟩
  have outside := fun begins : node'.beginsAtomic = true =>
    refs_outside reach run.2.1 run.2.2.1 (held begins) here rf.point hat
  refine Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩
  · unfold atomicSources
    refine Bool.and_eq_true_iff.mpr ⟨?_, List.all_eq_true.mpr fun x _ => ?_⟩
    · cases begins : node'.beginsAtomic with
      | false => rfl
      | true =>
        refine Bool.and_eq_true_iff.mpr ⟨(outside begins).1, ?_⟩
        unfold callersOutsideState
        rw [stack]
        refine List.all_eq_true.mpr fun g hg => ?_
        change g ∈ callers at hg
        obtain ⟨fg, jg, cg, ag, ng, pointG, hatG⟩ :=
          (show ∀ x ∈ callers, WaitingAbove.Stated R x from at_top (statedTracking R K) reach run stack) g hg
        simp only [pointG, Option.bind_some, hatG]
        exact (refs_outside reach run.2.1 run.2.2.1 (held begins)
          (by rw [stack]; exact List.mem_cons_of_mem _ hg) pointG hatG).1
    · obtain ⟨x, t, mode⟩ := x
      refine Bool.or_eq_true_iff.mpr (.inr ?_)
      rw [hb]
      exact root_test fun v get => (entries x v get).1
  · unfold atomicSelectors
    refine Bool.and_eq_true_iff.mpr ⟨?_, List.all_eq_true.mpr fun x _ => ?_⟩
    · cases begins : node'.beginsAtomic with
      | false => rfl
      | true =>
        refine List.all_eq_true.mpr fun h hh => ?_
        cases valid : h.invalid with
        | some why => rfl
        | none =>
          exact Bool.or_eq_true_iff.mpr (.inr (root_test fun v get => (outside begins).2 h hh valid v get))
    · rw [hb]
      exact root_test fun v get => (entries x.1 v get).2

end

end Kernel
