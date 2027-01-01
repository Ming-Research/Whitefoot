module

public import Whitefoot.OwnProofs.MemberCaptures
public import Whitefoot.OwnProofs.MemberFacts
public import Whitefoot.OwnProofs.MemberRelation
public import Whitefoot.OwnProofs.MemberStops
public import Whitefoot.OwnProofs.WholeRuns
public import Whitefoot.OwnProofs.RowStops

/-!
# Chapter 7's conclusions of an execution read in order

A machine whose execution has taken no site is read as the last one of a run of
the induction. The premises of chapter 7 pass to that run (`Ordered.premises`),
and what the run concludes of a frame is what chapter 7 says of the frame of the
execution, read in the activation that reached its group. A strand of the
execution that is stuck is stuck in the run (`stopped`), so the exclusions of
the run's stops are exclusions of the execution's.
-/

@[expose] public section


namespace Kernel.InOrder

open _root_.Kernel.InOrder.Numbering

variable {C P Ty : Type} [Code C P] [PointReading P] [DecidableEq Ty] {R : Realized C P Ty} {sizes : Extra}
  {last m : Machine P} {s : StrandId} {st : Strand P} {f : Frame P} {fn j : Nat}

local notation "view" => project (ofExtra sizes) R.nodeOf
local notation "mapped" => strand Point.own (stack R.nodeOf) (boundary sizes)
local notation "S" => inOrder R sizes last

/-- What the relation says of an execution's entry, rows and captured symbols. -/
theorem relation_parts {on : Machine P → Prop} {over : Machine P → StepSource → Machine P → Prop}
    (real : RealizesOn on over R.code R.env R.tc R.pr R.prog R.nodeOf R.val) :
    (∀ a, PointReading.act (Code.entry (P := P) R.code) a = a) ∧
      (∀ u, on u → RowsRealizeAt R.code R.env R.tc R.pr R.prog R.nodeOf R.val u) ∧
      ∀ u w src, over u src w → CapturesKeptOn R.code R.env R.tc R.pr R.prog R.nodeOf R.val u w src := by
  obtain ⟨_, _, _, _, _, _, _, _, _, ⟨_, entry⟩, _, rows, _, kept, _⟩ := real
  exact ⟨entry, rows, kept⟩

/-- In the reverse direction a receiver needs its actual projected node.
The projected fit alone would also accept an absent node. -/
theorem Ordered.original_states (h : Ordered R sizes last)
    (fit : (S).StatesFitAt (view last)) (receivers : CountedRuns.ReceiversAt (S) (view last)) :
    StatesFit R.code R.env R.tc R.pr R.prog R.nodeOf last where
  guardFit live y mem := by
    have there : mapped y ∈ (view last).strands := List.mem_map.mpr ⟨y, mem, rfl⟩
    exact (guard_view (R := R) (sizes := sizes) (h.stood h.passed_last) mem).symm.trans
      (fit.guardFit live (Ordered.calm_view last) _ there)
  openFit s y f fn j running at_ := by
    obtain ⟨rest, frames⟩ := running.2.2.2.2.2
    obtain ⟨g, gs, runs, k⟩ := h.view_faces h.passed_last running frames
      (h.speaks_at h.passed_last running frames (by rw [at_]; simp))
    exact (k.stateFit (last := last) _).symm.trans (fit.openFit s _ g fn j runs (k.node.trans at_))
  closeFit live y mem := by
    have there : mapped y ∈ (view last).strands := List.mem_map.mpr ⟨y, mem, rfl⟩
    have given := fit.closeFit live (Ordered.calm_view last) _ there
    obtain ⟨H, typed⟩ := receivers live
    change deliveredStateFit R.tc R.prog (nodes R.nodeOf) (view last) (mapped y) = true at given
    unfold deliveredStateFit at given ⊢
    rw [show (mapped y).pending = y.pending from rfl, show (mapped y).frames = stack R.nodeOf y.frames from rfl] at given
    split
    · rename_i o a x more f rest due frames
      have first : Pending.endOfLife o (some ⟨.binding a x, []⟩) ∈ (mapped y).pending := by
        change _ ∈ y.pending
        rw [due]
        exact List.mem_cons_self
      obtain ⟨g, gs, _, fn, j, _, _, _, shape, _, point, _⟩ := typed _ there _ _ first
      change stack R.nodeOf y.frames = g :: gs at shape
      change nodes R.nodeOf g.point = some (fn, j) at point
      rw [frames] at shape
      have real := receiver_node (R := R) (h.stood h.passed_last) mem frames shape point
      rw [due, frames, shape] at given
      dsimp only at given ⊢
      rw [real]
      rw [point] at given
      exact given
    · rfl

/-- The premises of chapter 7 at the last machine of the run. -/
theorem Ordered.premises (h : Ordered R sizes last)
    (given : RunPremises R.code R.env R.tc R.pr R.prog R.nodeOf R.val last) :
    (S).premises (view last) := by
  obtain ⟨real, holds, _, record, race, constants, facts⟩ := given
  exact ⟨(h.realizes real (h.captures (relation_parts real).2.2)).mono (fun _ _ => trivial) (fun _ _ _ _ => trivial),
    fun v _ => h.answers holds v, h.here, record, race, constants,
    h.passedFacts facts _⟩

/-- A machine that meets the premises is the last one of a run. -/
theorem ordered_of_premises (given : RunPremises R.code R.env R.tc R.pr R.prog R.nodeOf R.val m) :
    ∃ sizes, Ordered R sizes m := by
  obtain ⟨real, _, ⟨reach, limit⟩, _⟩ := given
  obtain ⟨sizes, path⟩ := timedPath (.refl _) reach
  exact ⟨sizes, ordered_of_read path limit (relation_parts real).1 (relation_parts real).2.1⟩

/-- A frame that runs a node there is one the run executes. -/
theorem read_of_runs (runs : R.runs m st f fn j) :
    ∃ (sizes : Extra) (s : StrandId) (rest : List (Frame P)) (g : Frame (Point P)) (gs : List (Frame (Point P))),
      Ordered R sizes m ∧
      (inOrder R sizes m).runs (project (ofExtra sizes) R.nodeOf m)
        (strand Point.own (stack R.nodeOf) (boundary sizes) st) g fn j ∧
      Faces R sizes m s (strand Point.own (stack R.nodeOf) (boundary sizes) st) g gs st f rest := by
  obtain ⟨given, ⟨s, running⟩, at_⟩ := runs
  obtain ⟨sizes, h⟩ := ordered_of_premises given
  obtain ⟨rest, frames⟩ := running.2.2.2.2.2
  obtain ⟨g, gs, run, k⟩ := h.view_faces h.passed_last running frames
    (h.speaks_at h.passed_last running frames (by rw [at_]; simp))
  exact ⟨sizes, s, rest, g, gs, h, ⟨h.premises given, ⟨s, run⟩, k.node.trans at_⟩, k⟩

/-- A strand that is stuck there is stuck in a run, for the same reason and at a
site of the same group. -/
theorem stopped {why : String} {group : StopGroup}
    (given : RunPremises R.code R.env R.tc R.pr R.prog R.nodeOf R.val m)
    (stuck : StopsAt R.code R.env m s why group) :
    ∃ sizes, Ordered R sizes m ∧
      StopsAt (inOrder R sizes m).code (inOrder R sizes m).env (project (ofExtra sizes) R.nodeOf m) s why group := by
  obtain ⟨real, _, ⟨reach, limit⟩, _⟩ := id given
  obtain ⟨step, owned, site, here, same⟩ := stuck
  obtain ⟨live, st, found, _, _⟩ := Stops.stuck_at step
  obtain rfl : st.id = s := by simpa using List.find?_some found
  obtain ⟨sizes, path⟩ := timedPath (.refl _) reach
  have path := cleared (.refl _) path live found
  have h := ordered_of_read path limit (relation_parts real).1 (relation_parts real).2.1
  have over := h.premises given
  have both := h.stops (fun _ zero member => h.member_quiet over zero member) found (by simp) step
  exact ⟨_, h, both.1, owned, site, both.2.trans here, same⟩

/-! ## The handles the machine holds -/

omit [Code C P] [DecidableEq Ty] in
/-- The frames shown wait for the contexts the frames of the strand do. -/
theorem stack_children (n : NodeMap P Ty) (i : StrandId) (fs : List (Frame P)) :
    ((stack n fs).any fun g => g.children.contains i) = fs.any fun f => f.children.contains i := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    rw [List.any_cons, ← ih]
    change ((push n f (stack n fs)).any fun g => g.children.contains i) = _
    cases stack n fs with
    | nil => rfl
    | cons g rest =>
      simp only [push]
      split
      · rename_i paired
        simp only [Bool.and_eq_true, List.isEmpty_iff] at paired
        rw [paired.2]
        rfl
      · rfl

omit [Code C P] [DecidableEq Ty] in
/-- The run holds the handles the execution does. -/
theorem held_view (u : Machine P) (o : ObjId) : handlesHeld (view u) o = handlesHeld u o := by
  have joins : ∀ i, (view u).joinsLater i = u.joinsLater i := by
    intro i
    change (u.strands.map (strand Point.own (stack R.nodeOf) (ofExtra sizes).number)).any _ = _
    rw [List.any_map]
    refine congrArg (List.any u.strands) (funext fun x => ?_)
    have waits : (mode Point.own x.mode).joins i = x.mode.joins i := by cases x.mode <;> rfl
    change ((mode Point.own x.mode).joins i || (stack R.nodeOf x.frames).any fun g => g.children.contains i) =
      (x.mode.joins i || x.frames.any fun f => f.children.contains i)
    rw [waits, stack_children]
  have begun : ∀ x : Strand P, (mode Point.own x.mode).begun o = x.mode.begun o := by
    intro x
    cases x.mode <;> rfl
  have results : ((view u).strands.filter fun x => (view u).joinsLater x.id).flatMap (fun x =>
        x.result.toList.flatMap Held.handleList) =
      (u.strands.filter fun x => u.joinsLater x.id).flatMap fun x => x.result.toList.flatMap Held.handleList := by
    rw [show (fun x : Strand (Point P) => (view u).joinsLater x.id) = fun x => u.joinsLater x.id from
      funext fun x => joins x.id]
    change ((u.strands.map (strand Point.own (stack R.nodeOf) (ofExtra sizes).number)).filter _).flatMap _ = _
    rw [List.filter_map, List.flatMap_map]
    rfl
  have statements : ((view u).strands.filter fun x => x.holding.contains o || x.mode.begun o).length =
      (u.strands.filter fun x => x.holding.contains o || x.mode.begun o).length := by
    change ((u.strands.map (strand Point.own (stack R.nodeOf) (ofExtra sizes).number)).filter _).length = _
    rw [List.filter_map, List.length_map]
    refine congrArg (fun p => (List.filter p u.strands).length) (funext fun x => ?_)
    exact congrArg (or (x.holding.contains o)) (begun x)
  unfold handlesHeld
  rw [results, statements]
  rfl

end Kernel.InOrder

namespace Kernel.InOrder

open _root_.Kernel.InOrder.Numbering

variable {C P Ty : Type} [Code C P] [PointReading P] [DecidableEq Ty] {R : Realized C P Ty}
  {m : Machine P} {st : Strand P} {f : Frame P} {fn j : Nat}

/-! ## The statements about places and rows -/

/-- `Kernel.OverlapSound` of a frame read in the activation that reached its
group. -/
theorem overlapSound (runs : R.runs m st f fn j) (fit : heldWellFormed m.store f.readAct = true)
    (p q : RPlace Ty) (apart : judge R.tc (R.pr fn j) p q = .disjoint)
    (boundP : boundsHold R.tc (R.val m f) m.store f.readAct p = true)
    (boundQ : boundsHold R.tc (R.val m f) m.store f.readAct q = true)
    (shapeP : shapedAlong R.tc (R.val m f) m.store f.readAct p = true)
    (shapeQ : shapedAlong R.tc (R.val m f) m.store f.readAct q = true) :
    ∀ a ∈ selPlaces R.tc (R.val m f) m.store f.readAct p, ∀ b ∈ selPlaces R.tc (R.val m f) m.store f.readAct q,
      a.clashes b = false := by
  obtain ⟨sizes, s, rest, g, gs, _, there, k⟩ := read_of_runs runs
  have all : ∀ (val : Valuation) (act : ActId),
      (inOrder R sizes m).val (InOrder.project (ofExtra sizes) R.nodeOf m) g = val →
      g.act = act → heldWellFormed m.store act = true →
      boundsHold R.tc val m.store act p = true → boundsHold R.tc val m.store act q = true →
      shapedAlong R.tc val m.store act p = true → shapedAlong R.tc val m.store act q = true →
      ∀ a ∈ selPlaces R.tc val m.store act p, ∀ b ∈ selPlaces R.tc val m.store act q, a.clashes b = false := by
    rintro _ _ rfl rfl held
    exact SeqRun.overlapSound _ _ Ty (inOrder R sizes m) _ _ g fn j there held p q apart
  exact all _ _ (k.val_eq (last := m)) k.act fit boundP boundQ shapeP shapeQ

/-- `Kernel.SameOrDisjointSound` of a frame read so. -/
theorem sameOrDisjointSound (runs : R.runs m st f fn j) (fit : heldWellFormed m.store f.readAct = true)
    (p q : RPlace Ty) :
    (judge R.tc (R.pr fn j) p q = .same →
      selPlaces R.tc (R.val m f) m.store f.readAct p = selPlaces R.tc (R.val m f) m.store f.readAct q) ∧
    (judge R.tc (R.pr fn j) p q = .sameOrDisjoint →
      ∀ a ∈ selPlaces R.tc (R.val m f) m.store f.readAct p, ∀ b ∈ selPlaces R.tc (R.val m f) m.store f.readAct q,
        a = b ∨ a.overlaps b = false) ∧
    (equalOrDisjoint p q = true →
      ∀ a ∈ selPlaces R.tc (R.val m f) m.store f.readAct p, ∀ b ∈ selPlaces R.tc (R.val m f) m.store f.readAct q,
        a = b ∨ a.overlaps b = false) := by
  obtain ⟨sizes, s, rest, g, gs, _, there, k⟩ := read_of_runs runs
  have all : ∀ (val : Valuation) (act : ActId),
      (inOrder R sizes m).val (InOrder.project (ofExtra sizes) R.nodeOf m) g = val →
      g.act = act → heldWellFormed m.store act = true →
      (judge R.tc (R.pr fn j) p q = .same → selPlaces R.tc val m.store act p = selPlaces R.tc val m.store act q) ∧
      (judge R.tc (R.pr fn j) p q = .sameOrDisjoint →
        ∀ a ∈ selPlaces R.tc val m.store act p, ∀ b ∈ selPlaces R.tc val m.store act q, a = b ∨ a.overlaps b = false) ∧
      (equalOrDisjoint p q = true →
        ∀ a ∈ selPlaces R.tc val m.store act p, ∀ b ∈ selPlaces R.tc val m.store act q,
          a = b ∨ a.overlaps b = false) := by
    rintro _ _ rfl rfl held
    exact SeqRun.sameOrDisjointSound _ _ Ty (inOrder R sizes m) _ _ g fn j there held p q
  exact all _ _ (k.val_eq (last := m)) k.act fit

/-- `Kernel.EffectCover` of a frame read so. -/
theorem effectCover {b : Body Ty} (runs : R.runs m st f fn j) (body : R.prog[fn]? = some b)
    (store : Store) (evs : List RowEvent) (ctl : Control P) (ran : R.result m st f = .ok store evs ctl) :
    ∀ a ∈ RowEvent.accesses evs, a.writes = true → OutsideActivation f.readAct a.place →
      ∃ e ∈ b.row, e.cat = .writes ∧
        ∃ q ∈ selPlaces R.tc (R.val m f) m.store f.readAct e.path.place, q.covers a.place = true := by
  obtain ⟨sizes, s, rest, g, gs, _, there, k⟩ := read_of_runs runs
  have all : ∀ (val : Valuation) (act : ActId),
      (inOrder R sizes m).val (InOrder.project (ofExtra sizes) R.nodeOf m) g = val →
      g.act = act → ∀ a ∈ RowEvent.accesses evs, a.writes = true → OutsideActivation act a.place →
      ∃ e ∈ b.row, e.cat = .writes ∧
        ∃ q ∈ selPlaces R.tc val m.store act e.path.place, q.covers a.place = true := by
    rintro _ _ rfl rfl
    exact SeqRun.effectCover _ _ Ty (inOrder R sizes m) _ _ g fn j b there body store evs _
      (k.runs (last := m) ran)
  exact all _ _ (k.val_eq (last := m)) k.act

/-- `Kernel.RangeLenIsDifference` of a frame read so. -/
theorem rangeLenIsDifference {b : Body Ty} {node : Node Ty} (runs : R.runs m st f fn j)
    (body : R.prog[fn]? = some b) (atBody : b.nodes[j]? = some node)
    (store : Store) (evs : List RowEvent) (ctl : Control P) (ran : R.result m st f = .ok store evs ctl) :
    (∀ r base lo hi, node.evs.getLast? = some (.formRange r base lo hi) →
      ∃ q es ks, store.root? (.binding f.readAct r) = some (.range q es ks) ∧
        es.length = R.val m f hi - R.val m f lo) ∧
    (∀ r (base : RPlace Ty) t k, node.evs.getLast? = some (.formRef r (base.extend [.page t k])) →
      ∃ q es n ks, store.root? (.binding f.readAct r) = some (.range q es ks) ∧
        ((R.stateAt fn j).bind fun input =>
          pageBaseLen (ctxAt R.tc (R.pr fn) b j) (R.val m f) f.readAct
            (rowStoreBefore R.code m st f) input node.evs base) = some (q.toPlace, n) ∧
        es.length = min ((R.val m f k + 1) * R.tc.pageSize t) n - R.val m f k * R.tc.pageSize t) := by
  obtain ⟨sizes, s, rest, g, gs, _, there, k⟩ := read_of_runs runs
  have all : ∀ (val : Valuation) (act : ActId) (before : Nat → Option Store),
      (inOrder R sizes m).val (InOrder.project (ofExtra sizes) R.nodeOf m) g = val → g.act = act →
      rowStoreBefore (inOrder R sizes m).code (InOrder.project (ofExtra sizes) R.nodeOf m)
        (strand Point.own (stack R.nodeOf) (boundary sizes) st) g = before →
      (∀ r base lo hi, node.evs.getLast? = some (.formRange r base lo hi) →
        ∃ q es ks, store.root? (.binding act r) = some (.range q es ks) ∧ es.length = val hi - val lo) ∧
      (∀ r (base : RPlace Ty) t k, node.evs.getLast? = some (.formRef r (base.extend [.page t k])) →
        ∃ q es n ks, store.root? (.binding act r) = some (.range q es ks) ∧
          ((R.stateAt fn j).bind fun input =>
            pageBaseLen (ctxAt R.tc (R.pr fn) b j) val act before input node.evs base) = some (q.toPlace, n) ∧
          es.length = min ((val k + 1) * R.tc.pageSize t) n - val k * R.tc.pageSize t) := by
    rintro _ _ _ rfl rfl rfl
    exact SeqRun.rangeLenIsDifference _ _ Ty (inOrder R sizes m) _ _ g fn j there b node body atBody store evs _
      (k.runs (last := m) ran)
  exact all _ _ _ (k.val_eq (last := m)) k.act (k.before_eq (last := m))

/-- `Kernel.NoReferenceInValues` of a frame read so. -/
theorem noReferenceInValues (runs : R.runs m st f fn j)
    (store : Store) (evs : List RowEvent) (ctl : Control P) (ran : R.result m st f = .ok store evs ctl) :
    ∀ (r : Root) (ts : List Place) (base : RefSupport), RowEvent.refBind r ts base ∈ evs →
      ∃ x, r = .binding f.readAct x := by
  obtain ⟨sizes, s, rest, g, gs, _, there, k⟩ := read_of_runs runs
  intro r ts base mem
  obtain ⟨x, same⟩ := SeqRun.noReferenceInValues _ _ Ty (inOrder R sizes m) _ _ g fn j there store evs _
    (k.runs (last := m) ran) r ts base mem
  exact ⟨x, by rw [← k.act]; exact same⟩

/-- `Kernel.StaticValidityIsRefValid` of a frame read so. -/
theorem staticValidityIsRefValid (runs : R.runs m st f fn j) (an : Analysis Ty) (r : String)
    (analysis : R.analysis fn = some an) (valid : staticValid an j r = true) :
    refValid m.trace (.binding f.readAct r) = true := by
  obtain ⟨sizes, s, rest, g, gs, _, there, k⟩ := read_of_runs runs
  rw [← k.act]
  exact SeqRun.staticValidityIsRefValid _ _ Ty (inOrder R sizes m) _ _ g fn j there an r analysis valid

/-- `Kernel.NoHoleObserved` of a frame read so. -/
theorem noHoleObserved {b : Body Ty} {node : Node Ty} (runs : R.runs m st f fn j)
    (body : R.prog[fn]? = some b) (atBody : b.nodes[j]? = some node) {e : Ev Ty} (event : e ∈ node.evs.head?.toList)
    {p : RPlace Ty} (place : p ∈ e.places) {base : RPlace Ty} {t : Ty} {i : Sym} (slot : p = base.extend [.index t i])
    (bounded : boundedIn (R.pr fn j) p = true) (variants : variantsProved (R.pr fn j) p = true)
    (typed : stepsTyped R.tc b p = true) (parts : namesPart p = false) {sel : Sel}
    (select : resolvePlace R.tc b (R.val m f) m.store f.readAct p = some sel) :
    ∀ q ∈ sel.places, m.store.holds q = true := by
  obtain ⟨sizes, s, rest, g, gs, _, there, k⟩ := read_of_runs runs
  have all : ∀ (val : Valuation) (act : ActId),
      (inOrder R sizes m).val (InOrder.project (ofExtra sizes) R.nodeOf m) g = val →
      g.act = act → resolvePlace R.tc b val m.store act p = some sel → ∀ q ∈ sel.places, m.store.holds q = true := by
    rintro _ _ rfl rfl picked
    exact SeqRun.noHoleObserved _ _ Ty (inOrder R sizes m) _ _ g fn j there b node body atBody e event p place base t i
      slot bounded variants typed parts sel picked
  exact all _ _ (k.val_eq (last := m)) k.act select

/-- `Kernel.ReleaseWalkOrder` where no site was taken. -/
theorem releaseWalkOrder (given : RunPremises R.code R.env R.tc R.pr R.prog R.nodeOf R.val m) :
    (∀ o w, (o, w) ∈ m.walks → ∃ t, w = releaseWalk R.tc t) ∧
    ∀ (st : Strand P) (f : Frame P) (fn j : Nat), R.runs m st f fn j →
      ∀ (store : Store) (evs : List RowEvent) (ctl : Control P) (rel : List (Place × (Owned → List ObjId))),
        R.result m st f = .ok store evs ctl → ctl.exitReleases = some rel →
        ∀ (b : Body Ty) (node : Node Ty) (a : AState Ty), R.prog[fn]? = some b → b.nodes[j]? = some node →
          R.stateAt fn j = some a →
          ∀ (k : Nat) (q : Place) (w : Owned → List ObjId), rel[k]? = some (q, w) →
            ∃ l t, (nodeReleases (ctxAt R.tc (R.pr fn) b j) a node.evs).1[k]? = some (l, t) ∧
              ∀ v, store.get? q = some (.owned v) → w v = releaseWalk R.tc t v := by
  constructor
  · obtain ⟨sizes, h⟩ := ordered_of_premises given
    exact (SeqRun.releaseWalkOrder _ _ Ty (inOrder R sizes m) _ (h.premises given)).1
  · intro st f fn j runs store evs ctl rel ran exits b node a body atBody state
    obtain ⟨sizes, s, rest, g, gs, _, there, k⟩ := read_of_runs runs
    refine (SeqRun.releaseWalkOrder _ _ Ty (inOrder R sizes m) _ there.1).2 _ g fn j there store evs _ rel
      (k.runs (last := m) ran) ?_ b node a body atBody state
    rw [← exitReleases_shape, control_shape, exitReleases_shape]
    exact exits

/-! ## The machines such an execution reaches -/

/-- The shared states fit on every ordered execution, including executions
that enter and finish members in order. -/
theorem stateContentsFit_of_realizes
    (real : RealizesProgram R.code R.env R.tc R.pr R.prog R.nodeOf R.val)
    (holds : ProvesHolds R.code R.env R.tc R.pr R.nodeOf R.val)
    (constants : constantsHeld R.tc R.prog (Machine.start R.code : Machine P).store = true)
    (keeps : RowsKeepHandles R) (bare : HostValuesHoldNoHandle R)
    (exits : ExitsWalkTheirType R) (starts : StartsWalkTheirType R)
    (waiting : ∃ waits, WaitsFormed waits R.prog) (frozen : FrozenValuesFit R)
    (rows : RowsKeepHandleTypes R) (plain : literalsWithoutHandles R.prog = true) :
    StateContentsFit R := by
  rintro m ⟨reach, limit⟩
  obtain ⟨sizes, path⟩ := timedPath (.refl _) reach
  have h : Ordered R sizes m :=
    ordered_of_read path limit (relation_parts real).1 fun u _ => (relation_parts real).2.1 u trivial
  have localReal := real.mono (on' := UpTo R.code R.env m) (over' := Crossed R.code R.env m)
    (fun _ _ => trivial) (fun _ _ _ _ => trivial)
  have states := CountedRuns.states (R := inOrder R sizes m)
    (h.realizes localReal (h.captures (relation_parts localReal).2.2))
    (h.answers fun u _ => holds u) constants (h.keepsHandles keeps) (h.quietHosts bare)
    (h.exits exits) (h.starts starts) waiting (h.frozenContents frozen)
    (h.keepsHandleTypes rows) plain _ h.here
  exact h.original_states states.1 states.2

#print axioms stateContentsFit_of_realizes

/-- What the premises about whole runs give of the machine a run ends at. -/
private theorem reached_view {sizes : Extra} (h : Ordered R sizes m)
    (real : RealizesProgram R.code R.env R.tc R.pr R.prog R.nodeOf R.val)
    (holds : ProvesHolds R.code R.env R.tc R.pr R.nodeOf R.val)
    (constants : constantsHeld R.tc R.prog (Machine.start R.code : Machine P).store = true)
    (keeps : RowsKeepHandles R) (bare : HostValuesHoldNoHandle R)
    (exits : ExitsWalkTheirType R) (starts : StartsWalkTheirType R)
    (waiting : ∃ waits, WaitsFormed waits R.prog) (contents : StateContentsFit R) (frozen : FrozenValuesFit R)
    (rows : RowsKeepHandleTypes R) (plain : literalsWithoutHandles R.prog = true) :
    (inOrder R sizes m).Reached (InOrder.project (ofExtra sizes) R.nodeOf m) ∧
      (inOrder R sizes m).AgreedRun (InOrder.project (ofExtra sizes) R.nodeOf m) ∧
      HandlesCountedIn (InOrder.project (ofExtra sizes) R.nodeOf m) := by
  have real := real.mono (on' := UpTo R.code R.env m) (over' := Crossed R.code R.env m) (fun _ _ => trivial)
    (fun _ _ _ _ => trivial)
  have all := SeqRun.reached_of_realizes (R := inOrder R sizes m) (h.realizes real (h.captures (relation_parts real).2.2))
    (h.answers fun u _ => holds u) constants (h.keepsHandles keeps) (h.quietHosts bare) (h.exits exits) (h.starts starts) waiting
    (h.stateContents contents) (h.frozenContents frozen) (h.keepsHandleTypes rows) plain _ h.here
  exact ⟨all.1, all.2.2.1, all.2.2.2⟩

/-- The facts about the objects hold, and the handles are counted, at every
machine an execution of a realized program reaches before it takes a site. -/
theorem reached_of_realizes (real : RealizesProgram R.code R.env R.tc R.pr R.prog R.nodeOf R.val)
    (holds : ProvesHolds R.code R.env R.tc R.pr R.nodeOf R.val)
    (constants : constantsHeld R.tc R.prog (Machine.start R.code : Machine P).store = true)
    (keeps : RowsKeepHandles R) (bare : HostValuesHoldNoHandle R)
    (exits : ExitsWalkTheirType R) (starts : StartsWalkTheirType R)
    (waiting : ∃ waits, WaitsFormed waits R.prog) (contents : StateContentsFit R) (frozen : FrozenValuesFit R)
    (rows : RowsKeepHandleTypes R) (plain : literalsWithoutHandles R.prog = true)
    (reach : Reaches R.code R.env (Machine.start R.code) m) (limit : NoneTaken m) :
    m.record = true ∧ PassedFacts R.code R.env R.tc R.pr R.prog R.nodeOf m ∧ HandlesCountedIn m := by
  have made : ∀ {u : Machine P} {sizes : Extra}, NoneTaken u →
      StepPath (Timed R.code R.env sizes) (Machine.start R.code) u → Ordered R sizes u := fun limit path =>
    ordered_of_read path limit (relation_parts real).1 fun u _ => (relation_parts real).2.1 u trivial
  obtain ⟨sizes, path⟩ := timedPath (.refl _) reach
  obtain ⟨_, agreed, counted⟩ :=
    reached_view (made limit path) real holds constants keeps bare exits starts waiting contents frozen rows plain
  refine ⟨agreed.agree.1, fun u start finish => ?_, fun o ob look alive => ?_⟩
  · have before := limit.before start finish
    exact facts_of_runs (fun path => made before path) start before (contents u ⟨start, before⟩)
      (frozen u ⟨start, before⟩) fun sizes h =>
      (reached_view h real holds constants keeps bare exits starts waiting contents frozen rows plain).1.2.1.toMachineFacts
  · exact (counted o ob look alive).trans (held_view m o)

/-- The premises of the statements about runs, at a machine of such an execution
whose trace has no race. -/
theorem premises_of_realizes (real : RealizesProgram R.code R.env R.tc R.pr R.prog R.nodeOf R.val)
    (holds : ProvesHolds R.code R.env R.tc R.pr R.nodeOf R.val)
    (constants : constantsHeld R.tc R.prog (Machine.start R.code : Machine P).store = true)
    (keeps : RowsKeepHandles R) (bare : HostValuesHoldNoHandle R)
    (exits : ExitsWalkTheirType R) (starts : StartsWalkTheirType R)
    (waiting : ∃ waits, WaitsFormed waits R.prog) (contents : StateContentsFit R) (frozen : FrozenValuesFit R)
    (rows : RowsKeepHandleTypes R) (plain : literalsWithoutHandles R.prog = true)
    (reach : Reaches R.code R.env (Machine.start R.code) m) (limit : NoneTaken m) (clean : ¬ Race m.trace) :
    RunPremises R.code R.env R.tc R.pr R.prog R.nodeOf R.val m := by
  obtain ⟨record, facts, _⟩ :=
    reached_of_realizes real holds constants keeps bare exits starts waiting contents frozen rows plain reach limit
  exact .of_realizes real holds reach limit record clean constants facts

/-! ## The stops -/

variable {s : StrandId} {why : String}

theorem rowStopsExcluded (given : RunPremises R.code R.env R.tc R.pr R.prog R.nodeOf R.val m)
    (attempt : RowsAttemptTheirNode R) (headers : HeadersMatchTheirStatements R)
    (named : programPlacesNamed R.tc R.pr R.prog = true) (states : readOnlyStatesKept R.tc R.pr R.prog = true) :
    ¬ StopsAt R.code R.env m s why .rows := by
  intro stuck
  obtain ⟨sizes, h, stuck⟩ := stopped given stuck
  exact SeqRun.rowStopsExcluded _ _ Ty (inOrder R sizes m) _ s why (h.premises given) (h.attempts attempt)
    (h.headers headers) named states stuck

theorem handleStopsExcluded (given : RunPremises R.code R.env R.tc R.pr R.prog R.nodeOf R.val m)
    (keeps : RowsKeepHandles R) (bare : HostValuesHoldNoHandle R)
    (exits : ExitsWalkTheirType R) (starts : StartsWalkTheirType R) :
    ¬ StopsAt R.code R.env m s why .handles := by
  intro stuck
  obtain ⟨sizes, h, stuck⟩ := stopped given stuck
  exact SeqRun.handleStopsExcluded _ _ Ty (inOrder R sizes m) _ s why (h.premises given) (h.keepsHandles keeps)
    (h.quietHosts bare) (h.exits exits) (h.starts starts) stuck

theorem releaseStopsExcluded (given : RunPremises R.code R.env R.tc R.pr R.prog R.nodeOf R.val m)
    (attempt : RowsAttemptTheirNode R) (headers : HeadersMatchTheirStatements R)
    (states : readOnlyStatesKept R.tc R.pr R.prog = true) (results : resultsReceived R.tc R.prog = true)
    (keeps : RowsKeepHandles R) (bare : HostValuesHoldNoHandle R)
    (exits : ExitsWalkTheirType R) (starts : StartsWalkTheirType R) (edges : EdgeInputs R)
    (owners : programReleasesOwners R.tc R.pr R.prog = true) (copies : ReturnedCopiesOwnNothing R) :
    ¬ StopsAt R.code R.env m s why .releases := by
  intro stuck
  obtain ⟨sizes, h, stuck⟩ := stopped given stuck
  have edges := h.edges given.1 given.2.1 given.2.2.2.2.2.2 edges
  exact SeqRun.releaseStopsExcluded _ _ Ty (inOrder R sizes m) _ s why (h.premises given) (h.attempts attempt)
    (h.headers headers) states results (h.keepsHandles keeps) (h.quietHosts bare) (h.exits exits) (h.starts starts)
    edges owners (h.copies copies) stuck

theorem hostStopsExcluded (given : RunPremises R.code R.env R.tc R.pr R.prog R.nodeOf R.val m)
    (headers : HeadersMatchTheirStatements R) (states : readOnlyStatesKept R.tc R.pr R.prog = true) :
    (∀ why, ¬ StopsAt R.code R.env m s why .hosts) ∧
      ∀ (st : Strand P) (k : Nat) (dest : Place) (writes : List Place) (n : P),
        m.ended = none → m.strand? s = some st → st.mode = .host k dest writes n none →
        ∃ m', produce m s st.writes k (R.env.inputs.hostOutcome st.origin k)
          ((writes.map st.reached).zip (R.env.inputs.hostWrites st.origin k)) = .ok m' := by
  refine ⟨fun why stuck => ?_, fun st k dest writes n live found waits => ?_⟩
  · obtain ⟨sizes, h, stuck⟩ := stopped given stuck
    exact (SeqRun.hostStopsExcluded _ _ Ty (inOrder R sizes m) _ s (h.premises given) (h.headers headers) states).1
      why stuck
  · obtain ⟨sizes, h⟩ := ordered_of_premises given
    have look : (InOrder.project (ofExtra sizes) R.nodeOf m).strand? s =
        some (strand Point.own (stack R.nodeOf) (boundary sizes) st) := by
      unfold InOrder.project
      rw [InOrder.lookup, found]
      rfl
    have md : (strand Point.own (stack R.nodeOf) (boundary sizes) st).mode = .host k dest writes (.own n) none := by
      change mode Point.own st.mode = _
      rw [waits]
      rfl
    obtain ⟨m', made⟩ := (SeqRun.hostStopsExcluded _ _ Ty (inOrder R sizes m) _ s (h.premises given)
      (h.headers headers) states).2 _ k dest writes (.own n) live look md
    have origin : (strand Point.own (stack R.nodeOf) (boundary sizes) st).origin = st.origin :=
      strand_origin (ofExtra sizes) R.nodeOf st
    have made : produce (InOrder.project (ofExtra sizes) R.nodeOf m) s st.writes k
        (R.env.inputs.hostOutcome (strand Point.own (stack R.nodeOf) (boundary sizes) st).origin k)
        ((writes.map st.reached).zip
          (R.env.inputs.hostWrites (strand Point.own (stack R.nodeOf) (boundary sizes) st).origin k)) = .ok m' := made
    rw [origin, project_produce] at made
    cases ran : produce m s st.writes k (R.env.inputs.hostOutcome st.origin k)
        ((writes.map st.reached).zip (R.env.inputs.hostWrites st.origin k)) with
    | ok u => exact ⟨u, rfl⟩
    | error e =>
      rw [ran] at made
      cases made

theorem unadmittedStopsExcluded (given : RunPremises R.code R.env R.tc R.pr R.prog R.nodeOf R.val m) :
    ¬ StopsAt R.code R.env m s why .unadmitted := by
  intro stuck
  obtain ⟨sizes, h, stuck⟩ := stopped given stuck
  exact SeqRun.unadmittedStopsExcluded _ _ Ty (inOrder R sizes m) _ s why (h.premises given) stuck

/-- `Kernel.OwnershipStepsProgress` where a member is read as a statement of the
activation that reached its group. -/
theorem ownershipStepsProgress (real : RealizesProgram R.code R.env R.tc R.pr R.prog R.nodeOf R.val)
    (holds : ProvesHolds R.code R.env R.tc R.pr R.nodeOf R.val)
    (constants : constantsHeld R.tc R.prog (Machine.start R.code : Machine P).store = true)
    (free : ∀ u : Machine P, OrderedAt R.code R.env u → ¬ Race u.trace)
    (attempt : RowsAttemptTheirNode R) (headers : HeadersMatchTheirStatements R)
    (named : programPlacesNamed R.tc R.pr R.prog = true) (states : readOnlyStatesKept R.tc R.pr R.prog = true)
    (results : resultsReceived R.tc R.prog = true)
    (keeps : RowsKeepHandles R) (bare : HostValuesHoldNoHandle R)
    (exits : ExitsWalkTheirType R) (starts : StartsWalkTheirType R) (edges : EdgeInputs R)
    (owners : programReleasesOwners R.tc R.pr R.prog = true) (copies : ReturnedCopiesOwnNothing R)
    (waiting : ∃ waits, WaitsFormed waits R.prog) (contents : StateContentsFit R) (frozen : FrozenValuesFit R)
    (rows : RowsKeepHandleTypes R) (plain : literalsWithoutHandles R.prog = true) :
    OwnershipStopsIn R.code R.env NoneTaken := by
  intro m s why reach limit step owned
  have given := premises_of_realizes real holds constants keeps bare exits starts waiting contents frozen rows plain
    reach limit (free m ⟨reach, limit⟩)
  obtain ⟨site, here⟩ := Stops.site_of_stop step owned
  have stop : ∀ g, siteGroup site why = g → StopsAt R.code R.env m s why g := fun g same =>
    ⟨step, owned, site, here, same⟩
  cases group : siteGroup site why with
  | rows => exact rowStopsExcluded given attempt headers named states (stop _ group)
  | handles => exact handleStopsExcluded given keeps bare exits starts (stop _ group)
  | releases =>
    exact releaseStopsExcluded given attempt headers states results keeps bare exits starts edges owners copies
      (stop _ group)
  | hosts => exact (hostStopsExcluded given headers states).1 why (stop _ group)
  | machine => exact machineStopsExcluded C P R.code R.env m s why reach (stop _ group)
  | unadmitted => exact unadmittedStopsExcluded given (stop _ group)

end Kernel.InOrder

/-! ## The statements of chapter 7 -/

namespace Kernel

theorem overlapSound : OverlapSound :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ runs fit p q apart boundP boundQ shapeP shapeQ =>
    InOrder.overlapSound runs fit p q apart boundP boundQ shapeP shapeQ

theorem sameOrDisjointSound : SameOrDisjointSound :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ runs fit p q => InOrder.sameOrDisjointSound runs fit p q

theorem effectCover : EffectCover :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ runs body store evs ctl ran => InOrder.effectCover runs body store evs ctl ran

theorem rangeLenIsDifference : RangeLenIsDifference :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ runs _ _ body atBody store evs ctl ran =>
    InOrder.rangeLenIsDifference runs body atBody store evs ctl ran

theorem noReferenceInValues : NoReferenceInValues :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ runs store evs ctl ran => InOrder.noReferenceInValues runs store evs ctl ran

theorem staticValidityIsRefValid : StaticValidityIsRefValid :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ runs an r analysis valid => InOrder.staticValidityIsRefValid runs an r analysis valid

theorem noHoleObserved : NoHoleObserved :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ runs _ _ body atBody _ event _ place _ _ _ slot bounded variants typed parts _ select =>
    InOrder.noHoleObserved runs body atBody event place slot bounded variants typed parts select

theorem releaseWalkOrder : ReleaseWalkOrder :=
  fun _ _ _ _ _ _ _ _ premises => InOrder.releaseWalkOrder premises

section
variable {C P Ty : Type} [Code C P] [PointReading P] [DecidableEq Ty] {R : Realized C P Ty}
  (real : RealizesProgram R.code R.env R.tc R.pr R.prog R.nodeOf R.val)
  (holds : ProvesHolds R.code R.env R.tc R.pr R.nodeOf R.val)
  (constants : constantsHeld R.tc R.prog (Machine.start R.code : Machine P).store = true)
  (keeps : RowsKeepHandles R) (bare : HostValuesHoldNoHandle R)
  (exits : ExitsWalkTheirType R) (starts : StartsWalkTheirType R)
  (waiting : ∃ waits, WaitsFormed waits R.prog) (contents : StateContentsFit R) (frozen : FrozenValuesFit R)
  (rows : RowsKeepHandleTypes R) (plain : literalsWithoutHandles R.prog = true)
include real holds constants keeps bare exits starts waiting contents frozen rows plain

/-- The objects atomic statements hold or have begun on live at every machine of
such an execution up to the first taken launch. -/
theorem statementObjectsLive_of_realizes (m : Machine P) (here : OrderedAt R.code R.env m) : m.statementsLive :=
  ((InOrder.reached_of_realizes real holds constants keeps bare exits starts waiting contents frozen rows plain here.1
    here.2).2.1 m here.1 (.refl _)).statementsLive

/-- The premises of the statements about runs, at a machine of such an execution
up to the first taken launch whose trace has no race. -/
theorem premises_of_realizes (m : Machine P) (here : OrderedAt R.code R.env m) (clean : ¬ Race m.trace) :
    R.premises m :=
  InOrder.premises_of_realizes real holds constants keeps bare exits starts waiting contents frozen rows plain here.1 here.2
    clean

/-- The conclusion of `NoHoleObserved` at every machine of such an execution,
from the facts about the whole program alone. -/
theorem noHoleObserved_of_realizes (m : Machine P) (here : OrderedAt R.code R.env m) (clean : ¬ Race m.trace)
    {s : StrandId} {st : Strand P} {f : Frame P} {fn j : Nat} (running : RunningFrame R.code R.env m s st f)
    (point : R.nodeOf f.point = some (fn, j)) {b : Body Ty} {node : Node Ty} (body : R.prog[fn]? = some b)
    (atBody : b.nodes[j]? = some node) {e : Ev Ty} (event : e ∈ node.evs.head?.toList) {p : RPlace Ty}
    (place : p ∈ e.places) {base : RPlace Ty} {t : Ty} {i : Sym} (slot : p = base.extend [.index t i])
    (bounded : boundedIn (R.pr fn j) p = true) (variants : variantsProved (R.pr fn j) p = true)
    (typed : stepsTyped R.tc b p = true) (parts : namesPart p = false) {sel : Sel}
    (select : resolvePlace R.tc b (R.val m f) m.store f.readAct p = some sel) :
    ∀ q ∈ sel.places, m.store.holds q = true :=
  InOrder.noHoleObserved
    ⟨premises_of_realizes real holds constants keeps bare exits starts waiting contents frozen rows plain m here clean,
      ⟨s, running⟩, point⟩
    body atBody event place slot bounded variants typed parts select

end

/-! ## The stops of chapter 7 -/

theorem rowStopsExcluded : RowStopsExcluded :=
  fun _ _ _ _ _ _ _ _ _ _ premises attempt headers named states =>
    InOrder.rowStopsExcluded premises attempt headers named states

theorem handleStopsExcluded : HandleStopsExcluded :=
  fun _ _ _ _ _ _ _ _ _ _ premises keep quiet walks starts =>
    InOrder.handleStopsExcluded premises keep quiet walks starts

theorem releaseStopsExcluded : ReleaseStopsExcluded :=
  fun _ _ _ _ _ _ _ _ _ _ premises attempt headers states results keep quiet walks starts edges owners copies =>
    InOrder.releaseStopsExcluded premises attempt headers states results keep quiet walks starts edges owners copies

theorem hostStopsExcluded : HostStopsExcluded :=
  fun _ _ _ _ _ _ _ _ _ premises headers states => InOrder.hostStopsExcluded premises headers states

theorem unadmittedStopsExcluded : UnadmittedStopsExcluded :=
  fun _ _ _ _ _ _ _ _ _ _ premises => InOrder.unadmittedStopsExcluded premises

/-- No strand is stuck for an ownership reason through the first taken launch. -/
theorem ownershipStepsProgress : OwnershipStepsProgress :=
  fun _ _ _ _ _ _ _ real holds consts free attempt headers named states results keep quiet walks starts
      edges owners copies waiting contents frozen rows plain =>
    InOrder.ownershipStepsProgress real holds consts free attempt headers named states results keep quiet walks starts
      edges owners copies waiting contents frozen rows plain

end Kernel
