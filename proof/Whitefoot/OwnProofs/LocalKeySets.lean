module

public import Whitefoot.OwnProofs.ReferenceTracking
public import Whitefoot.OwnProofs.RowEditShares
public import Whitefoot.OwnProofs.RowKeySets
public import Whitefoot.OwnProofs.StackOrder

/-!
# Where the key sets a reference depends on lie in its own activation [PRE-1, REF-2]

A reference depends on the key sets it was selected by. One that lies in the
reference's own activation lies in a binding that activation declares, of a
type that is not primitive (`Stored`). So a consumption of a binding that
holds a number moves no such key set.

A row gives a reference a key set where one of its events forms it: the key
set is then an argument's, which lies outside the activation, or is selected
by a location of the analysis, which has a type at every step
(`bound_stored`). A call passes references that depend on older key sets
alone, and a started function is passed none. So it holds of every frame of a
run, whether or not the reference is still valid, by the induction of
`FrameSteps.lean` (`tracking`).
-/

@[expose] public section


namespace Kernel.LocalKeySets

open ExitHistory

section Names
variable {Ty : Type}

/-- Each place of `ks` in a binding of activation `act` is in one the body
declares with a type that is not primitive. -/
def Stored (tc : TypeCells Ty) (b : Body Ty) (act : ActId) (ks : List Place) : Prop :=
  ∀ q ∈ ks, ∀ y, q.root = .binding act y → ∃ t, b.decl? y = some (t, .own) ∧ tc.primitive t = false

/-- The key sets of each reference held at a root of `O` are so. -/
def HeldIn (tc : TypeCells Ty) (b : Body Ty) (O : Root → Prop) (u : Store) (act : ActId) : Prop :=
  ∀ r, O r → ∀ held, u.root? r = some held → Stored tc b act held.selectors

/-- The same of the last record of each binding that holds a reference. -/
def RecordedIn (tc : TypeCells Ty) (b : Body Ty) (u : Store) (t : History) (act : ActId) : Prop :=
  ∀ x, (∃ r, RootPoints u act x r) → ∀ k ts support, lastBind t (.binding act x) = some (k, ts, support) →
    Stored tc b act support.selectors

/-- The roots of the activation's own bindings. -/
def Own (act : ActId) (r : Root) : Prop := ∃ x, r = .binding act x

variable {tc : TypeCells Ty} {b : Body Ty} {u v : Store} {t t' : History} {act : ActId}

theorem Stored.outside {support : RefSupport} (h : support.places.all (outsideAct act) = true) :
    Stored tc b act support.selectors := by
  intro q hq y root
  have out := List.all_eq_true.mp h q (List.mem_append_right _ hq)
  simp [outsideAct, root] at out

theorem RecordedIn.keep (k : FrameSteps.Holds u t v t' act) (h : RecordedIn tc b u t act) :
    RecordedIn tc b v t' act :=
  fun x ⟨r, p⟩ i ts support last => h x ⟨r, k.1 x r p⟩ i ts support ((k.2 x).symm.trans last)

theorem RecordedIn.held (log : Logged u t) (h : RecordedIn tc b u t act) : HeldIn tc b (Own act) u act := by
  rintro _ ⟨x, rfl⟩ held get q hq
  obtain ⟨ts, ht⟩ := StateLanding.targets_of_selector hq
  obtain ⟨k, _, last, _⟩ := log _ held _ get ht
  exact h x (WritableStates.held_points get ht) k _ held.support last q hq

theorem HeldIn.recorded (log : Logged u t) (h : HeldIn tc b (Own act) u act) : RecordedIn tc b u t act := by
  intro x
  rintro ⟨r, held, ts', get, ht, _⟩ k ts support last
  obtain ⟨_, _, logged, _⟩ := log _ held ts' get ht
  have same := last.symm.trans logged
  simp only [Option.some.injEq, Prod.mk.injEq] at same
  obtain ⟨_, rfl, rfl⟩ := same
  exact h _ ⟨x, rfl⟩ held get

end Names

variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

/-! ## One row -/

/-- A key set at an address in a binding of the running activation is in one
declared with a type that is not primitive. -/
theorem stored_of_address (d : RowInput C P Ty) {s : Store} {q : Place} {y : String}
    (root : q.root = .binding d.f.act y)
    (key : (RowEdit.addressTy d.R.tc s (d.R.rootTy d.st.frames s) q).any d.R.tc.keySet = true) :
    ∃ t, d.b.decl? y = some (t, .own) ∧ d.R.tc.primitive t = false := by
  cases address : RowEdit.addressTy d.R.tc s (d.R.rootTy d.st.frames s) q with
  | none =>
    rw [address] at key
    cases key
  | some w =>
    have set : d.R.tc.keySet w = true := by simpa [address] using key
    unfold RowEdit.addressTy at address
    obtain ⟨t, typed, path⟩ := Option.bind_eq_some_iff.mp address
    rw [root] at typed
    by_cases own : ∃ t', d.b.decl? y = some (t', .own)
    · obtain ⟨t', decl⟩ := own
      have same : t' = t :=
        Option.some.inj ((RowEditAccess.rootTy_own d s decl).symm.trans typed)
      rw [same] at decl
      refine ⟨t, decl, ?_⟩
      cases prim : d.R.tc.primitive t with
      | false => rfl
      | true =>
        exfalso
        cases steps : q.path with
        | nil =>
          rw [steps, RowEdit.route] at path
          rw [← Option.some.inj path, (RowEditAccess.lawful d).primitive_not_keySet _ prim] at set
          cases set
        | cons i rest =>
          rw [steps] at path
          simp [RowEdit.route, prim] at path
    · rw [RowEditAccess.rootTy_none d s fun t' decl => own ⟨t', decl⟩] at typed
      cases typed

/-- The key sets an event of a row gives a reference it binds are so. -/
theorem bound_stored (d : RowContext C P Ty) {pre post : List (Ev Ty)} {e : Ev Ty} {s : Store}
    {prior : List RowEvent} (split : d.node.evs = pre ++ e :: post) (cut : d.boundary pre s prior) {name : String}
    (bound : name ∈ e.boundRefs) :
    Stored d.R.tc d.b d.f.act
      (captureSelectors d.context (d.R.val d.m d.f) d.f.act (d.captures pre) (some s) e name) := by
  intro q hq y root
  have he : e ∈ d.node.evs := by rw [split]; simp
  obtain ⟨G, shared⟩ := d.shared
  have quiet : ∀ e' ∈ d.node.evs, ∀ n p guard, e' ≠ .atomicBegin n p guard := by
    rintro _ he' n p guard rfl
    have only := d.toRowRun.atomic_only he'
    rw [only] at he
    rw [List.mem_singleton.mp he] at bound
    cases bound
  obtain ⟨b, found⟩ := StateLanding.bound_found d.toRowRun (pre := pre ++ [e]) (name := name)
    (by rw [List.flatMap_append]; exact List.mem_append_right _ (by simpa using bound))
  have matched := StateLanding.capture_matched d.toRowRun (pre := pre ++ [e]) ⟨post, by rw [split]; simp⟩
    (List.mem_of_find?_eq_some found)
  rw [StateLanding.captures_snoc] at found
  rcases StateLanding.event_found _ _ _ _ _ e found with ⟨_, _, _, targets⟩ | ⟨absent, _⟩
  rotate_left
  · exact absurd bound absent
  cases look : (evStep d.context (d.captures pre).input e).1.holders.find? (·.name == name) with
  | none =>
    obtain ⟨t, mem⟩ := matched.1
    simp [targets, look] at mem
  | some g =>
    have nonempty : ∃ t, t ∈ g.targets := by simpa [targets, look] using matched.1
    have eq : g.name = name := by simpa using List.find?_some look
    have keyed := RowKeySets.boundaries_keyed d.toInput shared quiet pre s prior cut
    have witnesses := RowShares.boundaries_of (RowShares.begin_obligations d.toInput G) shared.1 pre s prior cut
    rcases RowKeySets.bound_depends (d := d.toInput) split cut witnesses keyed (List.mem_of_find?_eq_some look)
        (by rw [eq]; exact bound) nonempty (q := q) (by rw [eq]; exact hq) with entry | ⟨k, _, _, v, _, reads⟩
    · have out := (shared.2.2 q entry).1
      simp [outsideAct, root] at out
    · exact stored_of_address d.toInput root (KeySets.reads_iff.mp reads).key

/-- Every store a row passes has the fact at the roots the store it starts from
has it at. -/
theorem snapshots (d : RowContext C P Ty) {O : Root → Prop} (start : HeldIn d.R.tc d.b O d.m.store d.f.act) :
    ∀ (k : Nat) (s : Store), k ≤ (RowEvent.accesses d.events).length → d.snapshot k = some s →
      HeldIn d.R.tc d.b O s d.f.act := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
  intro s le snap
  cases k with
  | zero =>
    obtain ⟨s0, prior0, cut0⟩ := d.toRowRun.boundary_exists [] (List.nil_prefix)
    have here := (d.toRowRun.position_of_boundary _ _ _ cut0).2.2.2.1
    obtain ⟨rfl, _⟩ := RowShape.start_cut (d := d.toInput) cut0
    have none_ : (d.captures []).accesses = 0 := rfl
    rw [none_, snap] at here
    rw [Option.some.inj here]
    exact start
  | succ k =>
    obtain ⟨x, index⟩ := d.toRowRun.access_at k (by omega)
    have next := x.snapshot_after
    rw [index, snap] at next
    obtain rfl := Option.some.inj next
    have here : d.snapshot k = some x.before := by
      rw [← index]
      exact x.path.storeBefore
    intro r near held get q hq
    obtain ⟨ts, targets⟩ := StateLanding.targets_of_selector hq
    have claims : ∀ a value, RowEvent.access a value ∈ x.added → a.claim = true →
        (value.bind Held.targets).isNone = true := fun a value inside => d.claims a value (x.made inside)
    rcases x.advance.reference_origin claims get targets with before | record
    · exact ih k (Nat.lt_succ_self k) x.before (by omega) here r near held before q hq
    rcases (rowPrefixBindings C P Ty d).1.2 x _ _ _ record with
      atomic | ⟨pre, e, post, i, name, split, slot, _, source⟩
    · obtain ⟨_, _, support⟩ := RowOccupied.atomic_shape atomic
      have none_ : held.selectors = [] := congrArg RefSupport.selectors support
      rw [none_] at hq
      cases hq
    · unfold RowAccess.sourceAt at source
      obtain ⟨_, _, _, s', _, _, snap', _, _, keys⟩ := source
      obtain ⟨s0, prior0, cut0⟩ := d.toRowRun.boundary_exists pre ⟨e :: post, split.symm⟩
      have snap0 := (d.toRowRun.position_of_boundary _ _ _ cut0).2.2.2.1
      obtain rfl : s' = s0 := Option.some.inj (snap'.symm.trans snap0)
      have keys : held.selectors = _ := keys
      rw [keys] at hq
      exact bound_stored d split cut0 (List.mem_of_getElem? slot) q hq

/-- So does the store a row ends in. -/
theorem final (d : RowContext C P Ty) {O : Root → Prop} (start : HeldIn d.R.tc d.b O d.m.store d.f.act) :
    HeldIn d.R.tc d.b O d.store d.f.act := by
  have pos := d.toRowRun.position_of_boundary _ _ _ d.toRowRun.finalBoundary
  exact snapshots d start _ d.store (Nat.le_of_eq pos.2.1) pos.2.2.2.1

/-! ## Through a run -/

section Run
variable {R : SeqRun C P Ty} {m N : Machine P} {s : StrandId} {st : Strand P} {f : Frame P} {callers : List (Frame P)}
  {u : Store} {es : List RowEvent} {ctl : Control P}

theorem row_stored (reach : R.Reached m) (run : R.Running m s st f) (stack : st.frames = f :: callers)
    (res : R.result m st f = .ok u es ctl) {fn j : Nat} {b : Body Ty} (point : R.nodeOf f.point = some (fn, j))
    (body : R.prog[fn]? = some b) (before : HeldIn R.tc b (Own f.act) m.store f.act) :
    HeldIn R.tc b (Own f.act) u f.act := by
  obtain ⟨b', node, a, out, at'⟩ := SharesKept.at_of_node reach run res point
  obtain rfl : b = b' := Option.some.inj (body.symm.trans at'.body)
  let d := SharesKept.contextOf reach (allAgree_of_agreeing returnAgrees R m reach) run stack res at'
  exact final d.toRowContext before

/-- What the last records of a frame's activation say, at its point. -/
def RecordedAt (R : SeqRun C P Ty) (u : Store) (t : History) (g : Frame P) : Prop :=
  ∀ fn j b, R.nodeOf g.point = some (fn, j) → R.prog[fn]? = some b → RecordedIn R.tc b u t g.act

omit [Code C P] [DecidableEq Ty] in
/-- The references an activation begins with depend on no key set in it. -/
theorem entered {act : ActId} {args : List (String × Held)} {entry : P} {dests : List Place} {o : StrandId}
    (outside : StackOrder.ArgumentsOutside act args) (passed : FrameSteps.Passed N.trace act args) :
    RecordedAt R N.store N.trace { point := entry, act, dests, origin := o } := by
  intro fn j b _ _ x _ k ts support last
  obtain ⟨v, mem, targets, rfl⟩ := passed x k ts support last
  exact .outside (outside _ mem ts targets).2

/-- A call's arguments, and a self-tail transfer's, lie outside the activation it
begins. -/
theorem called (reach : R.Reached m) (run : R.Running m s st f) (stack : st.frames = f :: callers)
    (res : R.result m st f = .ok u es ctl) (source : ctl.suppliedRow = false) :
    StackOrder.Passed m.counts f.origin ctl := by
  obtain ⟨fn, j, b, node, a, out, at'⟩ := SharesKept.at_of_outside reach run res source
  let d := SharesKept.contextOf reach (allAgree_of_agreeing returnAgrees R m reach) run stack res at'
  exact StackOrder.arguments d.toRowWhole

/-- It holds of each frame through a run. -/
def tracking (R : SeqRun C P Ty) : FrameSteps.Tracking R R.SourceFacts where
  At u t _ g _ := RecordedAt R u t g
  Wait u t _ g _ := RecordedAt R u t g
  Closed _ := True
  keep hk k := fun fn j b pt hb => (k fn j b pt hb).keep (hk _ List.mem_cons_self)
  keepWait hk k := fun fn j b pt hb => (k fn j b pt hb).keep (hk _ List.mem_cons_self)
  children _ k := k
  childrenWait _ k := k
  move _ _ at_ here k := fun fn j b pt hb => k fn j b (at_.trans (here.symm.trans pt)) hb
  reheld _ _ _ k := k
  closed _ _ _ _ _ _ := trivial
  initial reach := by
    intro fn j b _ _ x _ k ts support last
    obtain ⟨y, v, _, arg, _, rfl⟩ := StartState.last_argument last
    intro q hq z root
    exact absurd root (StartState.outside R.code arg (.inr (List.mem_append_right _ hq)) z)
  landing {m s st f callers u es ctl} reach run stack res idle input := by
    rcases Hold.row_facts_cases reach run res with ⟨fn, j, b, node, rf⟩ | library
    rotate_left
    · refine FrameSteps.Lands.library (library.control res) fun n mem fn j b point => ?_
      change R.nodeOf n = some (fn, j) at point
      rw [(library.stays _ _ _ res n mem).1] at point
      cases point
    have kept : ∀ fn j b, R.nodeOf f.point = some (fn, j) → R.prog[fn]? = some b →
        RecordedIn R.tc b u (m.afterRow s u es).trace f.act := fun fn j b point body =>
      (row_stored reach run stack res point body ((input fn j b point body).held (recordedAt reach))).recorded
        (recordedAfter reach run res)
    have go : ∀ n, (∃ k, R.nodeOf n = some (fn, k)) →
        RecordedAt R u (m.afterRow s u es).trace { f with point := n } := by
      rintro n ⟨k, hk⟩ fn' j' b' pt hb
      obtain ⟨same, _⟩ := Prod.mk.inj (Option.some.inj (hk.symm.trans pt))
      subst same
      exact kept fn j b' rf.point hb
    have to : ∀ {n}, Strands.EdgeTo R.nodeOf fn node n →
        RecordedAt R u (m.afterRow s u es).trace { f with point := n } :=
      fun ⟨k, hk, _⟩ => go _ ⟨k, hk⟩
    have edge := rf.edge
    cases ctl
    case goto => exact to edge.2
    case tail => exact True.intro
    case scopeExit => exact to edge.2
    case call => exact to edge.2.2
    case ret => exact True.intro
    case create => exact to edge.2
    case close => exact to edge.2
    case start => exact to edge.2.2
    case join => exact ⟨to edge.2, kept⟩
    case joinOne => exact ⟨to edge.2, kept⟩
    case share => exact to edge.2
    case input => exact to edge.2
    case host => exact to edge.2
    case endExecution => exact True.intro
    case atomicBegin => exact ⟨to edge.1, kept⟩
    case atomicEnd => exact to edge.1
    all_goals exact edge.elim
  call reach run stack res _ _ _ passed _ := entered (called reach run stack res rfl) passed
  tail reach run stack res _ _ _ passed _ := entered (called reach run stack res rfl) passed
  start {m s st f callers u es entry n args dest walk N} reach run stack res _ _ _ passed := by
    intro fn j b _ _ x _ k ts support last
    obtain ⟨v, mem, targets, _⟩ := passed x k ts support last
    have owned := (StateHeld.row_leaves atomicStackHolds reach run stack res).starts entry args dest n walk rfl _ mem
    rw [show v.targets = none from owned] at targets
    cases targets

/-- As a frame's row begins, a reference held at any root it can reach depends
on no key set in the frame's activation but in a binding declared with a type
that is not primitive: one of another activation is older, and so is all it
depends on. -/
theorem held_at (reach : R.Reached m) (run : R.Running m s st f) {fn j : Nat} {b : Body Ty}
    (point : R.nodeOf f.point = some (fn, j)) (body : R.prog[fn]? = some b) :
    HeldIn R.tc b (ExitFacts.accessible R.order f.act) m.store f.act := by
  obtain ⟨_, live, found, _, mode, rest, frames⟩ := run
  obtain ⟨_, tracked⟩ := ((FrameSteps.ready (tracking R) reach live (List.mem_of_find?_eq_some found)).running mode).mem f
    (by rw [frames]; exact List.mem_cons_self)
  have own := RecordedIn.held (recordedAt reach) (tracked fn j b point body)
  intro r near held get q hq y root
  obtain ⟨ts, targets⟩ := StateLanding.targets_of_selector hq
  obtain ⟨a, x, rfl⟩ := StackOrder.refsAt reach get targets
  have key := (StackOrder.targetsAt reach get targets).2 q (List.mem_append_right _ hq)
  rw [root] at key
  rcases near.2 with same | older
  · rw [same] at get
    exact own _ ⟨x, rfl⟩ held get q hq y root
  · exact absurd (Nat.lt_of_lt_of_le older key.le) (Nat.lt_irrefl _)

end Run

/-- So it is at each boundary of the frame's row before an event. -/
theorem held_standing {d : RowPart C P Ty} {pre : List (Ev Ty)} (S : CutRow.Standing d pre) :
    HeldIn d.R.tc d.b (ExitFacts.accessible d.R.order d.f.act) d.store d.f.act :=
  final S.row (held_at d.reached d.running d.point d.body)

end Kernel.LocalKeySets
