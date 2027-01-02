module

public import Whitefoot.OwnProofs.MemberSource
public import Whitefoot.OwnProofs.RunStops

/-!
# The relation read in order gives the relation of the run

The relation reads a member as a statement of the activation that reached its
group (`RealizesProgram`). The check the simulation asks of a row
(`RowsAt`) follows from it, and with it that the run reads the execution
(`Ordered`). The parts of the relation then pass to the machines of the run.
-/

@[expose] public section


namespace Kernel.InOrder

open _root_.Kernel.InOrder.Numbering

variable {C P Ty : Type} [Code C P] [PointReading P] [DecidableEq Ty]

section
variable {tc : TypeCells Ty} {prog : OwnProgram Ty} {n : NodeMap P Ty} {pr : Nat → Nat → Query Ty → Bool}
  {val : Valuation} {fn j k : Nat} {s : StrandId} {st : Store} {before : Nat → Option Store} {f : Frame P}
  {rest : List (Frame P)} {res : RowResult P} {c : Ctx Ty} {a : AState Ty} {node : Node Ty}

omit [Code C P] in
/-- A row that realizes a node is at one. -/
theorem reads_node (ok : frameRealizes tc val prog n pr fn j st before f rest k res = true) :
    ∃ c a node, nodeAt? tc prog pr fn j = some (c, a, node) := by
  obtain ⟨⟨c, a, node⟩, at_, _⟩ := (Option.any_eq_true _ _).mp ok
  exact ⟨c, a, node, at_⟩

/-- The check of a row in the activation it is read in is the check the
simulation asks. -/
theorem checked_of_read (code : C) (stand : Standing n prog s (f :: rest))
    (inBody : nodeAt? tc prog pr fn j = some (c, a, node))
    (ok : frameRealizes tc val prog n pr fn j st before f rest k res = true) :
    checkedRow c fn prog n val a node st before f rest k res = true := by
  unfold frameRealizes frameRealizesAt at ok
  rw [inBody, Option.any_some] at ok
  obtain ⟨seen, saw, acts⟩ := (Option.any_eq_true _ _).mp ok
  cases res with
  | stuck why => rfl
  | ok store evs ctl =>
    change (MemberControl.read store c.body fn n f rest k node ctl).map _ = some seen at saw
    cases read : MemberControl.read store c.body fn n f rest k node ctl with
    | none =>
      rw [read] at saw
      cases saw
    | some ctl' =>
      rw [read] at saw
      obtain rfl := Option.some.inj saw
      have types : stackRootTy prog (nodes n) (stack n (f :: rest)) =
          stackRootTy prog n (readFrames n (f :: rest)) :=
        funext fun store =>
          (stackRootTy_keys (n := n) (n' := nodes n) prog store rfl (standing_keys code stand)).symm
      have same : (control f.point (saved n f rest) ctl).shape = ctl'.shape := by
        rw [control_shape, read_shape read]
      have leaves : stepLeaves c prog val st f.readAct before a node store evs (control f.point (saved n f rest) ctl) =
          stepLeaves c prog val st f.readAct before a node store evs ctl' := by
        rw [← stepLeaves_shape, same, stepLeaves_shape]
      have dests : (control f.point (saved n f rest) ctl).pendingDest = ctl'.pendingDest := by
        rw [← pendingDest_shape, same, pendingDest_shape]
      have matched : controlMatches c fn prog (nodes n) val a node.evs store f.readAct
          (control f.point (saved n f rest) ctl) =
            controlMatches c fn prog n val a node.evs store f.readAct ctl' := by
        by_cases eq : f.readAct = f.act
        · rw [show saved n f rest = none by simp [saved, eq]]
          exact starter_matches c fn prog val a node.evs store f.readAct eq read
        · rw [show saved n f rest = some (f.act, ((stack n rest).head?.map expand).getD []) by simp [saved, eq]]
          exact member_matches c fn prog val a node.evs store f.readAct eq read
      unfold checkedRow
      simp only [read, Option.isSome_some, Bool.true_and, result, stepRealizesAt, stepActs, types, dests, matched,
        leaves]
      exact acts

end

variable {R : Realized C P Ty}

omit [PointReading P] [DecidableEq Ty] in
/-- While no site has been taken, an execution whose rows are in no call of a
supplied window operation holds no window record. -/
theorem bare_of_read {last m : Machine P}
    (named : ∀ u, Reaches R.code R.env (Machine.start R.code) u → Reaches R.code R.env u last → NoneTaken u →
      ∀ s st f rest, RunningFrame R.code R.env u s st f → st.frames = f :: rest →
        appliesNoWindow R.code f rest = true)
    (reach : Reaches R.code R.env (Machine.start R.code) m) (finish : Reaches R.code R.env m last)
    (limit : NoneTaken m) : m.unrecorded = m := by
  refine reaches_invariant (c := R.code) (env := R.env)
    (fun m : Machine P => Reaches R.code R.env m last → NoneTaken m → m.unrecorded = m) ?_ ?_ reach finish limit
  · intro _ _
    exact Machine.start_unrecorded R.code
  · intro u v src path ih step finish limit
    have more : Reaches R.code R.env u last := .step _ _ _ _ step finish
    have before : NoneTaken u := limit.before path (.step _ _ _ _ step (.refl _))
    have bare := ih more before
    cases src with
    | strand s =>
      exact stepBy_holds_none bare (fun st live found pending mode f rest frames =>
        named u path more before s st f rest ⟨path, live, found, pending, mode, rest, frames⟩ frames) step
    | host s => exact stepAt_holds_none bare (fun _ same => by cases same) step
    | terminate => exact stepAt_holds_none bare (fun _ same => by cases same) step

/-- The member simulation needs a checked source statement, a handover
or the control facts of the executing definition. All three refer to the
same top frame and the same stack below it. No row is in a call of a
supplied window operation (`appliesNoWindow`): such a row records what it
changed, and the run in order has no point of the operation to record it at. -/
def TurnsAt (R : Realized C P Ty) (u : Machine P) : Prop :=
  ∀ s st f rest, RunningFrame R.code R.env u s st f → st.frames = f :: rest → appliesNoWindow R.code f rest = true ∧
      ((∃ fn j, R.nodeOf f.point = some (fn, j) ∧
        frameRealizes R.tc (R.val u f) R.prog R.nodeOf R.pr fn j u.store (rowStoreBefore R.code u st f)
          f rest (u.counts f.origin).started (R.result u st f) = true) ∨
      (∃ below tail, rest = below :: tail ∧
        MemberControl.ends R.nodeOf f below (Code.rowAt R.code f.point f.act) = true) ∨
      SuppliedTurn R u st f)

theorem rows_of_turns {u : Machine P} (bare : u.unrecorded = u) (stood : Stood R.nodeOf R.prog u)
    (turns : TurnsAt R u) : RowsAt R u := by
  intro s st f rest running frames
  refine ⟨⟨Machine.bare_members bare, Machine.bare_strand bare running.2.2.1,
    (turns s st f rest running frames).1⟩, ?_⟩
  rcases (turns s st f rest running frames).2 with ⟨fn, j, at_, ok⟩ | other
  · obtain ⟨c, a, node, inBody⟩ := reads_node ok
    have stand := (stood st (List.mem_of_find?_eq_some running.2.2.1)).1
    rw [frames] at stand
    exact .inl ⟨fn, j, c, a, node, at_, inBody, checked_of_read R.code stand inBody ok⟩
  · exact .inr other

theorem turns_of_read {u : Machine P}
    (rows : RowsRealize R.code R.env R.tc R.pr R.prog R.nodeOf R.val u) : TurnsAt R u := by
  intro s st f rest running frames
  refine ⟨(rows s st f rest running frames).1.2, ?_⟩
  rcases (rows s st f rest running frames).2 with ⟨fn, j, at_, ok, _⟩ | ends
  · exact .inl ⟨fn, j, at_, ok⟩
  · exact .inr (.inl ends)

theorem points_of_read {u : Machine P}
    (rows : RowsRealize R.code R.env R.tc R.pr R.prog R.nodeOf R.val u) : PointsRead R u := by
  intro s st f rest running frames store events ctl ran
  have stay := (rows s st f rest running frames).1.1
  rw [show execRow st.reach (Code.rowAt R.code f.point f.act) u.store [] = .ok store events ctl from ran] at stay
  exact stay

/-- Establish standing on each prefix before using it to read the next
turn. Private turns need no source-node witness in this induction. -/
theorem ordered_of_turns {sizes : Extra} {last : Machine P}
    (path : StepPath (Timed R.code R.env sizes) (Machine.start R.code) last) (limit : NoneTaken last)
    (entry : ∀ a, PointReading.act (Code.entry (P := P) R.code) a = a)
    (read : ∀ u, UpTo R.code R.env last u → NoneTaken u → TurnsAt R u ∧ PointsRead R u) :
    Ordered R sizes last := by
  have rows : ∀ u, Reaches R.code R.env (Machine.start R.code) u → Reaches R.code R.env u last →
      NoneTaken u → Stood R.nodeOf R.prog u → RowsAt R u :=
    fun u reach finish free stood => rows_of_turns
      (bare_of_read (fun u reach finish free s st f rest running frames =>
        ((read u (.of_path reach finish) free).1 s st f rest running frames).1) reach finish free)
      stood (read u (.of_path reach finish) free).1
  have points : ∀ u, Reaches R.code R.env (Machine.start R.code) u → Reaches R.code R.env u last →
      NoneTaken u → PointsRead R u :=
    fun u reach finish free => (read u (.of_path reach finish) free).2
  exact ⟨path, limit, entry, fun u reach finish free =>
    rows u reach finish free (stood_of entry rows points reach finish free), points⟩

/-- An execution whose rows realize the program is one a run of the induction
reads. -/
theorem ordered_of_read {sizes : Extra} {last : Machine P}
    (path : StepPath (Timed R.code R.env sizes) (Machine.start R.code) last) (limit : NoneTaken last)
    (entry : ∀ a, PointReading.act (Code.entry (P := P) R.code) a = a)
    (rows : ∀ u, UpTo R.code R.env last u → RowsRealizeAt R.code R.env R.tc R.pr R.prog R.nodeOf R.val u) :
    Ordered R sizes last := by
  apply ordered_of_turns path limit entry
  intro u passed free
  have realized := (rows u passed).1 free
  exact ⟨turns_of_read realized, points_of_read realized⟩

/-! ## The rows of the run -/

variable {sizes : Extra} {last : Machine P}

local notation "view" => project (ofExtra sizes) R.nodeOf
local notation "mapped" => strand Point.own (stack R.nodeOf) (boundary sizes)
local notation "startTo" => StepPath (Timed R.code R.env sizes) (Machine.start R.code)
local notation "S" => inOrder R sizes last

section
variable {u : Machine P} {s : StrandId} {t : Strand (Point P)} {g : Frame (Point P)} {gs : List (Frame (Point P))}
  {st : Strand P} {f : Frame P} {rest : List (Frame P)}

omit [DecidableEq Ty] in
/-- A join is of the frame's own activation, whose children both name. -/
theorem Faces.joins (k : Faces R sizes u s t g gs st f rest)
    (here : ∀ store evs next, R.result u st f = .ok store evs (.join next) → f.readAct = f.act)
    (ok : joinsTakeUnboundStarts u f (R.result u st f) = true) :
    joinsTakeUnboundStarts (view u) g ((S).result (view u) t g) = true := by
  rw [k.result_eq]
  cases res : R.result u st f with
  | stuck why => rfl
  | ok store evs ctl =>
    rw [res] at ok
    cases ctl with
    | join next =>
      rw [k.own_ (here _ _ _ res)]
      change (f.children.all fun i => ((u.strand? i).bind (·.resultTo)).isNone) = true at ok
      change (f.children.all fun i => (((view u).strand? i).bind (·.resultTo)).isNone) = true
      rw [← ok]
      refine congrArg (List.all f.children) (funext fun i => ?_)
      unfold project
      rw [lookup]
      cases u.strand? i <;> rfl
    | overlap ms cells next =>
      cases ms with
      | nil => rfl
      | cons x xs =>
        cases x
        rfl
    | _ => rfl

end

/-- A site-less executing frame in the projection comes from the same
private turn. A member handover cannot appear as a running row. -/
theorem Ordered.supplied_source (h : Ordered R sizes last)
    {v : Machine (Point P)} {s : StrandId} {t : Strand (Point P)} {g : Frame (Point P)}
    (running : (S).Running v s t g) (absent : (S).nodeOf g.point = none) :
    ∃ u st f rest gs, v = view u ∧ Passed R sizes last u ∧ Faces R sizes u s t g gs st f rest ∧
      SuppliedTurn R u st f ∧ g = own f ∧
      (S).nodeOf.supplied g.point = R.nodeOf.supplied f.point := by
  obtain ⟨u, st, f, rest, gs, rfl, p, k⟩ := h.source running
  rcases (h.rows u p.reach p.finish (h.untaken p) s st f rest k.running k.frames).2 with
    ⟨fn, j, _, _, _, at_, _⟩ | ⟨below, tail, eq, ends⟩ | turn
  · have no : R.nodeOf f.point = none := k.node.symm.trans absent
    rw [at_] at no
    cases no
  · subst eq
    exact (ends_silent k.top ends).elim
  · exact ⟨u, st, f, rest, gs, rfl, p, k, turn, k.own_ turn.own, k.supplied⟩

/-- Read a private turn before inspecting its outcome. In particular a
stuck row keeps its reason and its stores before individual accesses. -/
theorem Ordered.supplied_row (h : Ordered R sizes last)
    {v : Machine (Point P)} {s : StrandId} {t : Strand (Point P)} {g : Frame (Point P)}
    (running : (S).Running v s t g) (absent : (S).nodeOf g.point = none) :
    ∃ u st f a, v = view u ∧ Passed R sizes last u ∧
      OrderedFrame R.code R.env u s st f ∧ g = own f ∧ SuppliedTurn R u st f ∧
      (S).nodeOf.supplied g.point = some a ∧ R.nodeOf.supplied f.point = some a ∧
      (S).val v g = R.val u f ∧ rowStoreBefore (S).code v t g = rowStoreBefore R.code u st f ∧
      (S).result v t g = InOrder.result (control f.point none) (R.result u st f) ∧
      (joinsTakeUnboundStarts u f (R.result u st f) = true →
        joinsTakeUnboundStarts v g ((S).result v t g) = true) := by
  obtain ⟨u, st, f, rest, gs, rfl, p, k, turn, frame, same⟩ := h.supplied_source running absent
  obtain ⟨a, marked⟩ := turn.marked
  refine ⟨u, st, f, a, rfl, p, ⟨k.running, h.untaken p⟩, frame, turn, same.trans marked, marked,
    k.val_eq, k.before_eq, ?_, k.joins (fun _ _ _ _ => turn.own)⟩
  rw [k.result_eq, show saved R.nodeOf f rest = none by simp [saved, turn.own]]

/-- Recover the executed row with its exact event list and output store.
The ordinary activation has no saved member continuation. -/
theorem Ordered.supplied_result (h : Ordered R sizes last)
    {v : Machine (Point P)} {s : StrandId} {t : Strand (Point P)} {g : Frame (Point P)}
    {out : Store} {events : List RowEvent} {ctl : Control (Point P)}
    (running : (S).Running v s t g) (absent : (S).nodeOf g.point = none)
    (ran : (S).result v t g = .ok out events ctl) :
    ∃ u st f a originalCtl, v = view u ∧ Passed R sizes last u ∧
      RunningFrame R.code R.env u s st f ∧ g = own f ∧
      (S).nodeOf.supplied g.point = some a ∧ R.nodeOf.supplied f.point = some a ∧
      R.result u st f = .ok out events originalCtl ∧ ctl = control f.point none originalCtl ∧
      (ownedByNoKind originalCtl ∨ ∃ values, originalCtl = .ret values) ∧
      ∀ ms cells next, originalCtl ≠ .overlap ms cells next := by
  obtain ⟨u, st, f, a, eq, p, ordered, frame, turn, projected, marked, _, _, resultEq, _⟩ :=
    h.supplied_row running absent
  rw [resultEq] at ran
  cases row : R.result u st f with
  | stuck => rw [row] at ran; cases ran
  | ok store es originalCtl =>
    rw [row] at ran
    cases ran
    exact ⟨u, st, f, a, originalCtl, eq, p, ordered.1, frame, projected, marked,
      row, rfl, turn.ends row⟩

omit [PointReading P] [Code C P] in
private theorem carried_of_no_group {ctl : Control P} (pt : P) (resume : Option (ActId × List (Frame P)))
    (noGroup : ∀ ms cells next, ctl ≠ .overlap ms cells next) :
    (control pt resume ctl).carriedHandles = ctl.carriedHandles := by
  cases ctl with
  | overlap ms cells next => exact (noGroup ms cells next rfl).elim
  | _ => rfl

/-- Conservation for a supplied turn must be provided for the actual
row. Projecting that row changes neither the argument handles nor the
handles in a creation or return, even in the absence of a source node. -/
theorem Ordered.supplied_handles (h : Ordered R sizes last)
    {v : Machine (Point P)} {s : StrandId} {t : Strand (Point P)} {g : Frame (Point P)}
    {out : Store} {events : List RowEvent} {ctl : Control (Point P)}
    (running : (S).Running v s t g) (absent : (S).nodeOf g.point = none)
    (ran : (S).result v t g = .ok out events ctl)
    (keep : ∀ u st f a raw, Passed R sizes last u → OrderedFrame R.code R.env u s st f →
      R.nodeOf.supplied f.point = some a → R.result u st f = .ok out events raw →
      (storeHandles out ++ raw.carriedHandles).Perm (storeHandles u.store)) :
    (storeHandles out ++ ctl.carriedHandles).Perm (storeHandles v.store) := by
  obtain ⟨u, st, f, a, raw, rfl, p, run, _, _, marked, row, rfl, _, noGroup⟩ :=
    h.supplied_result running absent ran
  rw [carried_of_no_group f.point none noGroup]
  exact keep u st f a raw p ⟨run, h.untaken p⟩ marked row

/-- Transfer the check of one frame without requiring rows on other paths. -/
theorem Faces.realizes {u : Machine P} {s : StrandId} {t : Strand (Point P)} {g : Frame (Point P)}
    {gs : List (Frame (Point P))} {st : Strand P} {f : Frame P} {rest : List (Frame P)}
    (k : Faces R sizes u s t g gs st f rest)
    (limit : NoneTaken u) (rows : RowsRealizeAt R.code R.env R.tc R.pr R.prog R.nodeOf R.val u) :
    ∃ fn j, (S).nodeOf g.point = some (fn, j) ∧
      stepRealizes R.tc ((S).val (view u) g) R.prog (S).nodeOf R.pr fn j (view u).store g.act (rowStoreBefore (S).code (view u) t g)
        t.frames ((S).result (view u) t g) = true ∧
      joinsTakeUnboundStarts (view u) g ((S).result (view u) t g) = true ∧
      appliesNoWindow (S).code g t.frames.tail = true ∧
      ∀ p q, R.pr fn j (.apart p q) = true → ∃ b, R.prog[fn]? = some b ∧
        apartGround R.tc (R.pr fn j) b ((S).val (view u) g) (view u).store g.act p q = true := by
  rcases RowsRealizeAt.turn rows ⟨k.running, limit⟩ k.frames with
    ⟨fn, j, at_, ok, joins, grounds⟩ | ⟨below, tail, eq, ends⟩
  · obtain ⟨c, a, node, inBody⟩ := reads_node ok
    have check := checked_of_read R.code k.stand inBody ok
    refine ⟨fn, j, k.node.trans at_, ?_, k.joins ?_ joins, appliesNoWindow_free _ _ _, ?_⟩
    · obtain ⟨g', gs', shape, _, _, _, real⟩ :=
        projected_row (ofExtra sizes) R u st f rest fn j c a node k.frames k.top inBody check
      have reads := k.reads
      have same := k.same
      subst same
      obtain ⟨rfl, _⟩ := List.cons.inj (shape.symm.trans reads)
      exact real
    · intro store evs next ran
      rw [show execRow st.reach (Code.rowAt R.code f.point f.act) u.store [] = .ok store evs (.join next) from ran]
        at check
      obtain ⟨_, read, _⟩ := checked_control check
      apply Classical.byContradiction
      intro diff
      simp [MemberControl.read, beq_eq_false_iff_ne.mpr diff] at read
    · intro x y apart
      rw [k.val_eq, k.act]
      exact grounds x y apart
  · subst eq
    exact (ends_silent k.top ends).elim

/-- Each frame the run executes realizes its node. -/
theorem Ordered.rows_realize (h : Ordered R sizes last)
    (rows : ∀ u, UpTo R.code R.env last u → RowsRealizeAt R.code R.env R.tc R.pr R.prog R.nodeOf R.val u)
    {v : Machine (Point P)} {s : StrandId} {t : Strand (Point P)} {g : Frame (Point P)}
    (running : (S).Running v s t g) :
    ∃ fn j, (S).nodeOf g.point = some (fn, j) ∧
      stepRealizes R.tc ((S).val v g) R.prog (S).nodeOf R.pr fn j v.store g.act (rowStoreBefore (S).code v t g)
        t.frames ((S).result v t g) = true ∧
      joinsTakeUnboundStarts v g ((S).result v t g) = true ∧
      appliesNoWindow (S).code g t.frames.tail = true ∧
      ∀ p q, R.pr fn j (.apart p q) = true → ∃ b, R.prog[fn]? = some b ∧
        apartGround R.tc (R.pr fn j) b ((S).val v g) v.store g.act p q = true := by
  obtain ⟨u, st, f, rest, gs, rfl, p, k⟩ := h.source running
  exact k.realizes (last := last) (h.untaken p) (rows u p.upTo)

omit [PointReading P] in
/-- What the entry's caller gives does not depend on the points. -/
theorem entry_read (e : EntryRealized R.code R.tc R.prog R.nodeOf) :
    EntryRealized (Program.mk R.code) R.tc R.prog (nodes R.nodeOf) where
  stack := e.stack
  typed := e.typed
  caller := e.caller
  named := e.named
  objects := e.objects
  heldByCaller := e.heldByCaller
  heldByObjects := e.heldByObjects
  heldByArgs := e.heldByArgs
  args b body := by
    have args := e.args b body
    rw [stackRootTy_keys (n := R.nodeOf) (n' := nodes R.nodeOf) (fs := []) (gs := []) R.prog
      (Machine.start R.code : Machine P).store rfl rfl] at args
    exact args

omit [DecidableEq Ty] in
theorem projected_creations {goes : Machine (Point P) → StepSource → Machine (Point P) → Prop}
    {v : Machine (Point P)}
    (source : ∀ s t g, (run R (ofExtra sizes) (order last) goes).Running v s t g →
      ∃ u st f rest gs, v = view u ∧ NoneTaken u ∧ Faces R sizes u s t g gs st f rest ∧
        CreationsWalkAt R.code R.env R.tc R.prog R.nodeOf u) :
    (run R (ofExtra sizes) (order last) goes).creationsWalkAt v := by
  intro s t g store evs kind w x d q running ran
  obtain ⟨u, st, f, rest, gs, rfl, limit, k, walks⟩ := source s t g running
  obtain ⟨ctl, row, eq⟩ := k.ran (last := last) (store := store) (evs := evs) (ctl := .create kind w x d q) ran
  obtain ⟨q', rfl⟩ := control_create eq
  obtain ⟨ty, origin, facts⟩ :=
    walks s st f store evs kind w x d q' ⟨k.running, limit⟩ row
  exact ⟨ty, (k.creation_type kind).trans origin, facts⟩

theorem Ordered.creations (h : Ordered R sizes last)
    (walks : ∀ u, UpTo R.code R.env last u → CreationsWalkAt R.code R.env R.tc R.prog R.nodeOf u) (v : Machine (Point P)) :
    (S).creationsWalkAt v := by
  apply projected_creations (R := R) (sizes := sizes) (last := last)
    (goes := schedule R sizes last (Piece R sizes last))
  intro s t g running
  obtain ⟨u, st, f, rest, gs, eq, p, k⟩ := h.source running
  exact ⟨u, st, f, rest, gs, eq, h.untaken p, k, walks u p.upTo⟩

omit [DecidableEq Ty] in
/-- What the environment gives a step depends on the origin of its frame. -/
theorem controlValues_control (clock : Numbering) (env : Env) (c : Ctx Ty) (val : Valuation)
    (prog : OwnProgram Ty) (node : Node Ty) (store : Store) (n : NodeMap P Ty) (u : Machine P)
    {g : Frame (Point P)} {f : Frame P} (origin : g.origin = f.origin) (act : g.act = f.act) (pt : P)
    (x : Option (ActId × List (Frame P))) (ctl : Control P) :
    controlValuesFit (environment clock env) c val prog node store (project clock n u) g (control pt x ctl) =
      controlValuesFit env c val prog node store u f ctl := by
  cases ctl with
  | overlap ms =>
    cases ms with
    | nil => rfl
    | cons y ys => cases y; rfl
  | input =>
    change (match node.evs.getLast? with | some (.input _ t) => _ | _ => _) = _
    rw [origin]
    rfl
  | host =>
    simp only [control, controlValuesFit, origin, act]
    rfl
  | _ => rfl

omit [DecidableEq Ty] in
theorem projected_hosts {goes : Machine (Point P) → StepSource → Machine (Point P) → Prop}
    {v : Machine (Point P)}
    (source : ∀ s t g, (run R (ofExtra sizes) (order last) goes).Running v s t g →
      ∃ u st f rest gs, v = view u ∧ NoneTaken u ∧ Faces R sizes u s t g gs st f rest ∧
        HostValuesFitAt R.code R.env R.tc R.pr R.prog R.nodeOf R.val u) :
    (run R (ofExtra sizes) (order last) goes).hostValuesFitAt v := by
  intro s t g store evs ctl fn j b node running active ran at_ body atBody
  obtain ⟨u, st, f, rest, gs, rfl, limit, k, host⟩ := source s t g running
  obtain ⟨ctl, row, rfl⟩ := k.ran (last := last) (store := store) (evs := evs) (ctl := ctl) ran
  have val : (run R (ofExtra sizes) (order last) goes).val (view u) g = R.val u f := k.val_eq (last := last)
  rw [val]
  refine (controlValues_control (ofExtra sizes) R.env _ _ R.prog node store R.nodeOf u
    (f := { f with act := f.readAct }) k.origin_eq k.act f.point _ ctl).trans ?_
  refine host s st f store evs ctl fn j b node ⟨k.running, limit⟩ ?_ row (k.node.symm.trans at_) body atBody
  rw [k.same] at active
  exact active

theorem Ordered.hostValues (h : Ordered R sizes last)
    (host : ∀ u, UpTo R.code R.env last u → HostValuesFitAt R.code R.env R.tc R.pr R.prog R.nodeOf R.val u)
    (v : Machine (Point P)) : (S).hostValuesFitAt v := by
  apply projected_hosts (R := R) (sizes := sizes) (last := last)
    (goes := schedule R sizes last (Piece R sizes last))
  intro s t g running
  obtain ⟨u, st, f, rest, gs, eq, p, k⟩ := h.source running
  exact ⟨u, st, f, rest, gs, eq, h.untaken p, k, host u p.upTo⟩

theorem Ordered.answers (h : Ordered R sizes last)
    (holds : ∀ u, UpTo R.code R.env last u → NoneTaken u → ProvesHoldsAt R.code R.env R.tc R.pr R.nodeOf R.val u) : (S).provesHolds := by
  intro v s t g fn j running at_ w keys q yes
  obtain ⟨u, st, f, rest, gs, rfl, p, k⟩ := h.source running
  rw [k.val_eq] at keys
  rw [k.act]
  exact holds u p.upTo (h.untaken p) s st f fn j k.running (k.node.symm.trans at_) w keys q yes

/-- The relation of the run, given what its steps keep of the captured
symbols. -/
theorem Ordered.realizes (h : Ordered R sizes last)
    (real : RealizesOn (UpTo R.code R.env last) (Crossed R.code R.env last) R.code R.env R.tc R.pr R.prog R.nodeOf R.val) (kept : ∀ a b src, (S).capturesKeptOn a b src) :
    (S).realizes := by
  obtain ⟨a, b, c, d, e, f, g, i, k, ⟨entry, _⟩, start, rows, ⟨walks, host⟩, _, lawful⟩ := real
  exact ⟨a, b, c, d, e, f, g, i, k, entry, entry_read start, fun _ _ _ _ _ running => h.rows_realize rows running,
    ⟨fun v _ => h.creations walks v, fun v _ => h.hostValues host v⟩, fun a b src _ => kept a b src, lawful⟩

/-! ## The premises about rows -/

omit [PointReading P] [Code C P] in
/-- A row read with another control attempts what the row does. -/
theorem attemptsAll_row (k : Control P → Control (Point P)) (r : StrandReach)
    {check : Row P → Store → List RowEvent → Bool} {check' : Row (Point P) → Store → List RowEvent → Bool}
    (same : ∀ x s acc, check' (row k x) s acc = check x s acc) (x : Row P) (s : Store) (acc : List RowEvent) :
    (row k x).attemptsAll r check' s acc = x.attemptsAll r check s acc := by
  induction x generalizing s acc with
  | finish x => exact same (.finish x) s acc
  | outside x => exact same (.outside x) s acc
  | read p next ih =>
    have here := same (.read p next) s acc
    simp only [row] at here
    simp only [row, Row.attemptsAll, here]
    refine congrArg _ ?_
    repeat' split
    all_goals first | rfl | apply ih | simp_all
  | consume p next target ih =>
    have here := same (.consume p next target) s acc
    simp only [row] at here
    simp only [row, Row.attemptsAll, here]
    refine congrArg _ ?_
    repeat' split
    all_goals first | rfl | apply ih | simp_all
  | write p v next ih =>
    have here := same (.write p v next) s acc
    simp only [row] at here
    simp only [row, Row.attemptsAll, here]
    refine congrArg _ ?_
    repeat' split
    all_goals first | rfl | apply ih | simp_all
  | claim p update next ih =>
    have here := same (.claim p update next) s acc
    simp only [row] at here
    simp only [row, Row.attemptsAll, here]
    refine congrArg _ ?_
    repeat' split
    all_goals first | rfl | apply ih | simp_all

omit [PointReading P] in
theorem attempt_row (k : Control P → Control (Point P)) (r : StrandReach) (x : Row P) :
    (row k x).attempt r = x.attempt r := by cases x <;> rfl

omit [PointReading P] [Code C P] in
theorem claimed_row (k : Control P → Control (Point P)) (r : StrandReach) (s : Store) (x : Row P) :
    (row k x).claimed r s = x.claimed r s := by cases x <;> rfl

/-- A private access check observes the redirected attempt, the value
of a claim, the store then and the events already emitted. -/
def checkAttempts {Q : Type} (reach : StrandReach)
    (check : Attempt → Option Held → Store → List RowEvent → Bool) (r : Row Q) :=
  r.attemptsAll reach fun x now acc => check (x.attempt reach) (x.claimed reach now) now acc

omit [PointReading P] [Code C P] in
theorem checkAttempts_row (k : Control P → Control (Point P)) (reach : StrandReach)
    (check : Attempt → Option Held → Store → List RowEvent → Bool)
    (r : Row P) (store : Store) (acc : List RowEvent) :
    checkAttempts reach check (row k r) store acc = checkAttempts reach check r store acc := by
  unfold checkAttempts
  refine attemptsAll_row k reach (fun x now _ => ?_) r store acc
  rw [attempt_row, claimed_row]

/-- Preserve the checks at every access, including the one where
execution stops. The checker and the original row use the same prefix. -/
theorem Ordered.supplied_attempts (h : Ordered R sizes last)
    {v : Machine (Point P)} {s : StrandId} {t : Strand (Point P)} {g : Frame (Point P)}
    (running : (S).Running v s t g) (absent : (S).nodeOf g.point = none) :
    ∃ u st f, v = view u ∧ Passed R sizes last u ∧ OrderedFrame R.code R.env u s st f ∧
      SuppliedTurn R u st f ∧ g = own f ∧
      ∀ check, checkAttempts t.reach check (Code.rowAt (S).code g.point g.act) v.store [] =
        checkAttempts st.reach check (Code.rowAt R.code f.point f.act) u.store [] := by
  obtain ⟨u, st, f, rest, gs, rfl, p, k, turn, frame, _⟩ := h.supplied_source running absent
  refine ⟨u, st, f, rfl, p, ⟨k.running, h.untaken p⟩, turn, frame, fun check => ?_⟩
  change checkAttempts t.reach check (Code.rowAt (Program.mk R.code) g.point g.act) u.store [] = _
  rw [k.code, show t.reach = st.reach by rw [k.same]; rfl]
  exact checkAttempts_row _ _ _ _ _ _

theorem Ordered.attempts (h : Ordered R sizes last) (attempt : RowsAttemptTheirNode R) :
    (S).RowsAttemptTheirNode := by
  intro v s t g fn j c a node running at_ inBody
  obtain ⟨u, st, f, rest, gs, rfl, p, k⟩ := h.source running
  have ok := (attempt u s st f fn j c a node ⟨k.running, h.untaken p⟩ (k.node.symm.trans at_) inBody).1
  change (Code.rowAt (Program.mk R.code) g.point g.act).attemptsAll t.reach _ u.store [] = true
  rw [k.code, ← ok, show t.reach = st.reach by rw [k.same]; rfl]
  refine attemptsAll_row _ _ (fun x store acc => ?_) _ _ _
  have types : stackRootTy (S).prog (S).nodeOf t.frames =
      stackRootTy R.prog R.nodeOf (readFrames R.nodeOf st.frames) :=
    funext (fun store => k.types (last := last) store)
  unfold attemptRealizes
  rw [attempt_row, claimed_row, k.val_eq, k.act, k.before_eq, types]
  rfl

theorem Ordered.keepsHandles (h : Ordered R sizes last) (keep : RowsKeepHandles R) :
    (S).RowsKeepHandles := by
  intro v s t g store evs ctl running ran
  obtain ⟨u, st, f, rest, gs, rfl, p, k⟩ := h.source running
  obtain ⟨ctl, row, rfl⟩ := k.ran ran
  have both := keep u s st f store evs ctl ⟨k.running, h.untaken p⟩ row
  have same : (control f.point (saved R.nodeOf f rest) ctl).carriedHandles = ctl.carriedHandles := by
    rcases (h.rows u p.reach p.finish (h.untaken p) s st f rest k.running k.frames).2 with
      ⟨_, _, _, _, _, _, _, ok⟩ | ⟨below, tail, rfl, ends⟩ | lib
    · rw [row] at ok
      obtain ⟨_, read, _⟩ := checked_control ok
      cases ctl with
      | overlap ms cells next =>
        cases ms with
        | nil => rfl
        | cons first more =>
          obtain ⟨pt, args⟩ := first
          simp only [MemberControl.read] at read
          split at read
          · rename_i launch
            have chain := (Bool.and_eq_true_iff.mp launch).2
            have refs := chain_arguments R.nodeOf chain
            change [] = (((pt, args) :: more).flatMap fun e => e.2.map Prod.snd).flatMap Held.handleList ++ [] ++ []
            rw [List.append_nil, List.append_nil]
            apply Eq.symm
            apply List.flatMap_eq_nil_iff.mpr
            intro z hz
            obtain ⟨e, mem, arg⟩ := List.mem_flatMap.mp hz
            obtain ⟨a, ha, rfl⟩ := List.mem_map.mp arg
            have ref := ((MemberControl.bindings (refs e mem)).2 a ha).reference
            cases eq : a.2 <;> simp [eq, Held.targets, Held.handleList] at ref ⊢
          · contradiction
      | _ => rfl
    · exact (ends_silent k.top ends).elim
    · exact carried_of_no_group _ _ (lib.ends row).2
  rw [same, k.act]
  exact ⟨both.1, fun fn j at_ => both.2 fn j (k.node.symm.trans at_)⟩

theorem Ordered.keepsHandleTypes (h : Ordered R sizes last) (keep : RowsKeepHandleTypes R) :
    (S).RowsKeepHandleTypes := by
  intro v s t g fn j c a node store evs ctl running at_ inBody ran
  obtain ⟨u, st, f, rest, gs, rfl, p, k⟩ := h.source running
  obtain ⟨ctl, row, rfl⟩ := k.ran ran
  have both := keep u s st f fn j c a node store evs ctl ⟨k.running, h.untaken p⟩ (k.node.symm.trans at_) inBody row
  rw [← handleTypesKept_shape, control_shape, handleTypesKept_shape, k.val_eq, k.before_eq]
  exact both

theorem Ordered.quietHosts (h : Ordered R sizes last) (quiet : HostValuesHoldNoHandle R) :
    (S).HostValuesHoldNoHandle := by
  intro v s t g store evs ctl running ran
  obtain ⟨u, st, f, rest, gs, rfl, p, k⟩ := h.source running
  obtain ⟨ctl, row, rfl⟩ := k.ran ran
  have none_ := quiet u s st f store evs ctl ⟨k.running, h.untaken p⟩ row
  rw [← hostHandles_shape, control_shape, hostHandles_shape, k.origin_eq, ← none_]
  cases ctl <;> rfl

theorem Ordered.exits (h : Ordered R sizes last) (walks : ExitsWalkTheirType R) :
    (S).ExitsWalkTheirType := by
  intro v s t g fn j b node a store evs ctl rel running at_ body atBody state ran exits
  obtain ⟨u, st, f, rest, gs, rfl, p, k⟩ := h.source running
  obtain ⟨ctl, row, rfl⟩ := k.ran ran
  rw [← exitReleases_shape, control_shape, exitReleases_shape] at exits
  exact walks u s st f fn j b node a store evs ctl rel ⟨k.running, h.untaken p⟩ (k.node.symm.trans at_) body atBody
    state row exits

/-- A return the run executes is one of the frame's own activation: a member
at its end does not speak. -/
theorem Ordered.copies (h : Ordered R sizes last) (copies : ReturnedCopiesOwnNothing R) :
    (S).ReturnedCopiesOwnNothing := by
  intro v s t g fn j b store evs rs running at_ body ran x ty value decl held
  obtain ⟨u, st, f, rest, gs, rfl, p, k⟩ := h.source running
  obtain ⟨ctl, row, eq⟩ := k.ran ran
  obtain rfl := control_ret eq
  have at' := k.node.symm.trans at_
  have here : f.readAct = f.act := by
    rcases (h.rows u p.reach p.finish (h.untaken p) s st f rest k.running k.frames).2 with
      ⟨_, _, _, _, _, _, _, ok⟩ | ⟨below, tail, rfl, ends⟩ | lib
    · rw [row] at ok
      obtain ⟨_, read, _⟩ := checked_control ok
      apply Classical.byContradiction
      intro diff
      simp [MemberControl.read, beq_eq_false_iff_ne.mpr diff] at read
    · exact (ends_silent k.top ends).elim
    · exact lib.own
  rw [k.act, here] at held
  exact copies u s st f fn j b store evs rs ⟨k.running, h.untaken p⟩ at' body row x ty value decl held

theorem Ordered.starts (h : Ordered R sizes last) (starts : StartsWalkTheirType R) :
    (S).StartsWalkTheirType := by
  intro v s t g store evs ctl running ran
  obtain ⟨u, st, f, rest, gs, rfl, p, k⟩ := h.source running
  obtain ⟨ctl, row, rfl⟩ := k.ran ran
  have walk := starts u s st f store evs ctl ⟨k.running, h.untaken p⟩ row
  cases ctl with
  | start => exact walk
  | overlap ms =>
    cases ms with
    | nil => trivial
    | cons y ys => cases y; trivial
  | _ => trivial

end Kernel.InOrder
