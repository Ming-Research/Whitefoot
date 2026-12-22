import Whitefoot.OwnProofs.StateHeld
import Whitefoot.OwnProofs.StatementBindingsTyped
import Whitefoot.OwnProofs.ReferenceNames

/-!
# The states statement bindings name are not the frame's own names (#1575)

A statement's binding keeps its reference to the object's state after the
statement ends. A later step of the frame can write through a state the
activation was passed, so an argument about that object's contents needs the
passed state apart from every object a statement binding of the activation
still names. No frame names, through its entry records or its saved
destinations, a state that one of its statement bindings selects
(`Apart`, `binder_unnamed`).

A begin writes the binding it opens, and the strand holds nothing there, while
it holds each object a frame names (`StateHeld.named_held`). Every other row
keeps each statement binding (`StatementBindings.row_root`) and gives its
frame no new name (`StateHeld.row_leaves`). A call or a start binds only names
of parameters in an activation no frame had, and no statement's binding is
one.
-/

namespace Kernel
namespace BinderStates

open ExitFacts ExitHistory FrameSteps StateHeld Strands Hold StatementBindings

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {R : Realized C P Ty} {m : Machine P}
  {s : StrandId} {st : Strand P} {f : Frame P} {callers : List (Frame P)} {u : Store}
  {es : List RowEvent} {ctl : Control P}

/-- No state a statement binding of frame `g` selects is one the frame names. -/
def Apart (R : Realized C P Ty) (u : Store) (t : History) (g : Frame P) : Prop :=
  ∀ fn j b, R.nodeOf g.point = some (fn, j) → R.prog[fn]? = some b → ∀ y ∈ b.atomicBinders, ∀ o,
    RootPoints u g.act y (.state o) → ¬ Names t g o

omit [Code C P] [DecidableEq Ty] in
/-- An edge a control takes stays in its frame's function. -/
theorem edge_stays {nodeOf : P → Option (Nat × Nat)} {fn : Nat} {node : Node Ty}
    (edge : ControlEdge nodeOf fn node ctl) : Strands.ControlStays nodeOf fn node ctl := by
  cases ctl
  case goto n =>
    rcases edge.2 with ⟨_, _, _, h⟩ | ⟨k, h, _⟩
    · exact ⟨0, h⟩
    · exact ⟨k, h⟩
  case scopeExit n =>
    obtain ⟨_, k, h, _⟩ := edge
    exact ⟨k, h⟩
  case call n =>
    obtain ⟨_, ⟨_, _, _, _, h0⟩, k, h, _⟩ := edge
    exact ⟨by rw [h0]; rfl, k, h⟩
  case ret => exact True.intro
  case create kind walk value dest n =>
    cases kind
    · obtain ⟨_, k, h, _⟩ := edge
      exact ⟨k, h⟩
    all_goals exact edge.elim
  case start n _ =>
    obtain ⟨_, _, k, h, _⟩ := edge
    exact ⟨k, h⟩
  case join n => exact edge.2
  case joinOne n => exact edge.2
  case share n =>
    obtain ⟨_, k, h, _⟩ := edge
    exact ⟨k, h⟩
  case atomicBegin n => exact edge
  case atomicEnd n =>
    obtain ⟨⟨k, h, _⟩, _⟩ := edge
    exact ⟨k, h⟩
  all_goals exact edge.elim

omit [Code C P] [DecidableEq Ty] in
/-- Only a control that begins a statement follows a begin. -/
theorem no_begin {nodeOf : P → Option (Nat × Nat)} {fn : Nat} {node : Node Ty}
    (edge : ControlEdge nodeOf fn node ctl) (no : ∀ o hd n, ctl ≠ .atomicBegin o hd n) :
    ∀ x h gd, node.evs.getLast? ≠ some (Ev.atomicBegin x h gd) := by
  cases ctl
  case atomicBegin o hd n => exact absurd rfl (no o hd n)
  case atomicEnd n =>
    obtain ⟨_, y, last⟩ := edge
    intro x h gd eq
    rw [last] at eq
    cases eq
  case create kind walk value dest n =>
    cases kind
    · exact edge.1.1
    all_goals exact edge.elim
  all_goals first | exact edge.1.1 | exact edge.elim

/-- A row keeps the fact of its frame, at each node of the frame's function. -/
theorem row_apart (reach : R.Reached m) (run : RunningFrame R.code R.env m s st f)
    (stack : st.frames = f :: callers) (res : R.result m st f = .ok u es ctl)
    (idle : ∀ o hd n, ctl = .atomicBegin o hd n → st.holding = []) (input : Apart R m.store m.trace f) :
    ∃ (fn : Nat) (b : Body Ty) (node : Node Ty), R.prog[fn]? = some b ∧
      Strands.ControlStays R.nodeOf fn node ctl ∧
      ∀ y ∈ b.atomicBinders, ∀ o, RootPoints u f.act y (.state o) →
        ¬ Names (m.afterRow s u es).trace f o := by
  obtain ⟨fn, j, b, node, rf⟩ := row_facts reach run res
  have top : f ∈ st.frames := by rw [stack]; exact List.mem_cons_self
  refine ⟨fn, b, node, rf.body, edge_stays rf.edge, fun y hy o pts named => ?_⟩
  have old := (row_leaves atomicStackHolds reach run stack res).names o named
  by_cases begins : ∃ o' hd n, ctl = .atomicBegin o' hd n
  · obtain ⟨o', hd, n, eq⟩ := begins
    have held := named_held atomicStackHolds reach run.2.1 run.2.2.1 f top o old
    rw [idle o' hd n eq] at held
    cases held
  · have last := no_begin rf.edge fun o' hd n eq => begins ⟨o', hd, n, eq⟩
    have binder : BinderSet.Binder R m f b y :=
      ⟨st, List.mem_of_find?_eq_some run.2.2.1, top, fn, j, rf.point, rf.body, hy⟩
    have same := row_root reach run res rf binder fun _ => last y
    obtain ⟨held, ts, get, ht, sel⟩ := pts
    rw [same] at get
    exact input fn j b rf.point rf.body y hy o ⟨held, ts, get, ht, sel⟩ old

/-- In the activation a call or a start begins no statement binding selects
anything. -/
theorem new_frame (reach : R.Reached m) (run : RunningFrame R.code R.env m s st f)
    (res : R.result m st f = .ok u es ctl) {args : List (String × Held)} {g : Frame P} (ne : g.act ≠ f.act)
    (fresh : ∀ name, m.store.root? (.binding g.act name) = none)
    (entry : ∃ fn, R.nodeOf g.point = some (fn, 0) ∧
      args.map (·.1) = ((R.prog[fn]?).map Body.boundNames).getD []) {t : History} :
    Apart R (bindArgs u g.act args) t g := by
  intro fn j b pt hb y hy o pts _
  obtain ⟨fn', at0, names⟩ := entry
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (at0.symm.trans pt))
  have bound : args.map Prod.fst = b.boundNames := by
    rw [hb] at names
    exact names
  exact StateRuns.unbound reach run res ne fresh
    (fun mem => binder_not_bound reach hb hy (by rw [← bound]; exact mem)) pts

/-- `Apart` as a fact of the induction over a run. -/
def tracking (R : Realized C P Ty) : FrameSteps.Tracking R where
  At u t _ g _ := Apart R u t g
  Wait _ _ _ _ _ := True
  Closed _ := True
  keep hk k := fun fn j b pt hb y hy o pts named =>
    k fn j b pt hb y hy o ((hk _ List.mem_cons_self).1 y _ pts) (named.earlier (hk _ List.mem_cons_self).2)
  keepWait _ _ := trivial
  children _ k := k
  childrenWait _ _ := trivial
  reheld _ _ _ k := k
  closed _ _ _ _ _ _ := trivial
  initial _ := by
    rintro fn j b pt hb y hy o ⟨held, ts, get, ht, _⟩
    obtain ⟨_, _, _, _, rfl⟩ := Machine.start_root?_some get
    cases ht
  landing reach run stack res idle input := by
    obtain ⟨_, _, _, body, stays, apart⟩ := row_apart reach run stack res idle input
    refine ReferenceNames.lands_same stays ?_
    rintro n ⟨k, hk⟩ _ fn' j' b' pt hb
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hk.symm.trans pt))
    obtain rfl := Option.some.inj (body.symm.trans hb)
    exact apart
  call {m s st f callers u es entry n args dests N} reach run _ res _ _ hN _ := by
    rw [hN]
    have top := StateRuns.top_frame reach run
    refine new_frame (g := { point := entry, act := (f.origin, (m.counts f.origin).acts), dests, origin := f.origin }) reach run res ?_ (StateRuns.fresh_call reach f.origin)
      ((entry_args reach run res).1 entry args dests n rfl)
    intro eq
    have eq : ((f.origin, (m.counts f.origin).acts) : ActId) = f.act := eq
    have lt := top.2.2
    rw [← eq] at lt
    exact Nat.lt_irrefl _ lt
  start {m s st f callers u es entry n args dest walk N} reach run _ res _ _ hN _ := by
    rw [hN]
    have top := StateRuns.top_frame reach run
    refine new_frame (g := { point := entry, act := (f.origin ++ [(m.counts f.origin).started], 0), origin := f.origin ++ [(m.counts f.origin).started] })
      reach run res ?_
      (StateRuns.fresh_child reach f.origin) ((entry_args reach run res).2 entry args dest n walk rfl)
    intro eq
    have eq : ((f.origin ++ [(m.counts f.origin).started], 0) : ActId) = f.act := eq
    have len := congrArg List.length ((congrArg Prod.fst eq).trans top.1)
    simp at len

/-- No state a statement binding of the running frame selects is one the
frame names. -/
theorem binder_unnamed (reach : R.Reached m) (run : RunningFrame R.code R.env m s st f) {fn j : Nat}
    {b : Body Ty} (pt : R.nodeOf f.point = some (fn, j)) (hb : R.prog[fn]? = some b) {y : String}
    (hy : y ∈ b.atomicBinders) {o : ObjId} (pts : RootPoints m.store f.act y (.state o)) :
    ¬ Names m.trace f o := by
  have ready := FrameSteps.ready (tracking R) reach run.2.1 (List.mem_of_find?_eq_some run.2.2.1)
  obtain ⟨rest, hfr⟩ := run.2.2.2.2.2
  obtain ⟨_, k⟩ := (ready.running run.2.2.2.2.1).mem f (by rw [hfr]; exact List.mem_cons_self)
  exact k fn j b pt hb y hy o pts

end BinderStates
end Kernel
