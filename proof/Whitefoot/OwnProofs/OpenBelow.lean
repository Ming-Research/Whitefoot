module

public import Whitefoot.OwnProofs.ReferenceNames
public import Whitefoot.OwnProofs.StateHeld
public import Whitefoot.OwnProofs.ExitHoldRow
public import Whitefoot.OwnProofs.StatesApart

/-!
# Below a frame that holds a statement's binding no statement is open

A write in the state of an object that comes from no entry of the running
function's row is made through the binding of an atomic statement of the
function (`WrittenRoots.lean`). That binding is bound by its statement's begin
alone, and a strand begins a statement only where it holds no object, so no
frame below has a statement open then, nor afterwards: a frame below does not
move while the frame above it is there. The binding keeps its reference after
its statement has ended, so the fact is one of the run, by the induction of
`FrameSteps.lean` (`belowTracking`).

So a state the function was passed is one no binding of its own statements
names (`entry_apart`), and a path below a parameter and one below a state the
function opens select storage apart (`parameterStateApart`).
-/

@[expose] public section


namespace Kernel
namespace OpenBelow

open ExitHistory StateRuns

variable {C P Ty : Type} [Code C P] [DecidableEq Ty]

/-- While the frame holds a reference in the binding of an atomic statement
of its function, no frame of `rest` has a statement open. -/
def Below (R : SeqRun C P Ty) (u : Store) (g : Frame P) (rest : List (Frame P)) : Prop :=
  ∀ fn j b, R.nodeOf g.point = some (fn, j) → R.prog[fn]? = some b → ∀ y ∈ b.atomicBinders,
    (∃ r, RootPoints u g.act y r) → ∀ x ∈ rest, StateRuns.Closed R x

variable {R : SeqRun C P Ty} {m : Machine P} {s : StrandId} {st : Strand P} {f : Frame P}
  {callers : List (Frame P)} {u : Store} {es : List RowEvent} {ctl : Control P}

/-- What a row leaves in the bindings of its function's statements: a
reference it held before, or that of a statement it begins, where the strand
holds nothing. -/
private theorem row_below {K : Machine P → Prop} (reach : R.ReachedWith K m) (run : R.Running m s st f)
    (stack : st.frames = f :: callers) (res : R.result m st f = .ok u es ctl)
    (idle : ∀ o hd n, ctl = .atomicBegin o hd n → st.holding = []) (input : Below R m.store f callers)
    {fn j : Nat} {b : Body Ty} {node : Node Ty} (rf : Hold.RowFacts R f u ctl fn j b node) :
    ∀ y ∈ b.atomicBinders, (∃ r, RootPoints u f.act y r) → ∀ x ∈ callers, StateRuns.Closed R x := by
  have mem : st ∈ m.strands := List.mem_of_find?_eq_some run.2.2.1
  have here : f ∈ st.frames := by rw [stack]; exact List.mem_cons_self
  have old : Strands.LastPlain node → ∀ y ∈ b.atomicBinders, (∃ r, RootPoints u f.act y r) →
      ∀ x ∈ callers, StateRuns.Closed R x := by
    rintro plain y hy ⟨r, held, ts, get, ht, sel⟩
    have untyped : ∀ s', R.rootTy st.frames s' (.binding f.act y) = none := fun s' =>
      BinderSet.rootTy_none reach ⟨f, b, y, ⟨st, mem, here, fn, j, rf.point, rf.body, hy⟩, rfl⟩ mem s'
    have same : u.root? (.binding f.act y) = m.store.root? (.binding f.act y) :=
      BinderSet.row_keeps reach run res rf.point rf.body rf.hn untyped (fun _ eq => nomatch eq)
        (fun z eq => (Root.binding.inj eq).2 ▸ hy)
        (fun z _ e he begun => by
          obtain ⟨x, p, g, _, eq, _⟩ := Ev.begin_of_begun begun
          exact (rf.plain plain).1 e he x p g eq)
    exact input fn j b rf.point rf.body y hy ⟨r, held, ts, same ▸ get, ht, sel⟩
  have edge := rf.edge
  cases ctl
  case atomicBegin o hd n =>
    intro y _ _ x hx
    have holding := (atomicStackHolds C P Ty R m s st reach run.2.1 run.2.2.1).1
    rw [idle o hd n rfl] at holding
    exact closed_stack st.frames holding x (by rw [stack]; exact List.mem_cons_of_mem _ hx)
  case atomicEnd n =>
    intro y _ _ x hx
    exact (StateHeld.row_leaves atomicStackHolds reach run stack res).ends n rfl x hx
  case create kind walk value dest n => exact old edge.1
  case endExecution => exact old edge
  case tail entry args rel => exact old (rf.tail entry args rel rfl).1
  all_goals first
    | exact old edge.1
    | exact edge.elim

/-- A new activation holds no reference in the binding of a statement of its
function: its references are its parameters' and their entry copies'. -/
private theorem entered_below {K : Machine P → Prop} (reach : R.ReachedWith K m)
    (run : R.Running m s st f) (res : R.result m st f = .ok u es ctl) {entry : P}
    {args : List (String × Held)} {dests : List Place} {rest : List (Frame P)}
    (refs : ∃ callee cb, R.prog[callee]? = some cb ∧ R.nodeOf entry = some (callee, 0) ∧
      (args.map Prod.fst).Nodup ∧ cb.boundNames.Nodup ∧
      ∀ x h, (x, h) ∈ args → h.targets.isSome = true →
        (∃ t, (x, t, BindMode.ref) ∈ cb.params) ∨ ∃ p ∈ cb.params, x = entryName p.1) :
    Below R (bindArgs u (f.origin, (m.counts f.origin).acts) args)
      { point := entry, act := (f.origin, (m.counts f.origin).acts), dests, origin := f.origin } rest := by
  rintro fn j b pt hb y hy ⟨r, point⟩
  exfalso
  obtain ⟨callee, cb, hcb, hentry, nodup, _, refs⟩ := refs
  change R.nodeOf entry = some (fn, j) at pt
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hentry.symm.trans pt))
  obtain rfl : cb = b := Option.some.inj (hcb.symm.trans hb)
  by_cases hx : y ∈ args.map Prod.fst
  · obtain ⟨⟨z, w⟩, hw, hz⟩ := List.mem_map.mp hx
    change z = y at hz
    subst hz
    obtain ⟨held, ts, get, ht, _⟩ := point
    change (bindArgs u (f.origin, (m.counts f.origin).acts) args).root?
      (.binding (f.origin, (m.counts f.origin).acts) z) = some held at get
    rw [Kernel.bindArgs_root nodup hw] at get
    cases get
    rcases refs z w hw (by rw [ht]; rfl) with ⟨t, par⟩ | ⟨x, _, eq⟩
    · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp par
      exact Guards.binder_not_param (Guards.atomicsFormed_of_form reach.1.2.1 hcb) hy i t .ref hi
    · have user := Guards.binder_not_machine reach.1.2.2.2.2.2.2.2.2.1 hcb hy
      rw [eq, Creation.entry_machine] at user
      cases user
  · have top := top_frame reach run
    have ne : ((f.origin, (m.counts f.origin).acts) : ActId) ≠ f.act := by
      intro eq
      have lt := top.2.1
      rw [← eq] at lt
      exact Nat.lt_irrefl _ lt
    exact unbound reach run res ne (fresh_call reach f.origin) hx point

/-- The fact as one of the induction over a run. It reads the store, and the
points of the frames. -/
def belowTracking {K : Machine P → Prop} (R : SeqRun C P Ty) : FrameSteps.Tracking R K where
  At u _ _ g rest := Below R u g rest
  Wait _ _ _ _ _ := True
  Closed _ := True
  keep hk k := fun fn j b pt hb y hy ⟨r, p⟩ => k fn j b pt hb y hy ⟨r, (hk _ List.mem_cons_self).1 y r p⟩
  keepWait _ _ := trivial
  children _ k := k
  childrenWait _ _ := trivial
  move _ _ at_ here k := fun fn' j' b' pt hb => k fn' j' b' (at_.trans (here.symm.trans pt)) hb
  reheld _ _ _ k := k
  closed _ _ _ _ _ _ := trivial
  initial _ := fun _ _ _ _ _ _ _ _ _ hx => absurd hx List.not_mem_nil
  landing {m s st f callers u es ctl} reach run stack res idle input := by
    rcases Hold.row_facts_cases reach run res with ⟨fn, j, b, node, rf⟩ | library
    rotate_left
    · refine FrameSteps.Lands.library (library.control res) fun n mem fn j b point => ?_
      change R.nodeOf n = some (fn, j) at point
      rw [(library.stays _ _ _ res n mem).1] at point
      cases point
    have kept := row_below reach run stack res idle input rf
    have go : ∀ n, (∃ k, R.nodeOf n = some (fn, k)) → Below R u { f with point := n } callers := by
      rintro n ⟨k, hk⟩ fn' j' b' pt hb
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hk.symm.trans pt))
      obtain rfl : b = b' := Option.some.inj (rf.body.symm.trans hb)
      exact kept
    have to : ∀ {n}, Strands.EdgeTo R.nodeOf fn node n → Below R u { f with point := n } callers :=
      fun ⟨k, hk, _⟩ => go _ ⟨k, hk⟩
    have edge := rf.edge
    cases ctl
    case goto => exact to edge.2
    case scopeExit => exact to edge.2
    case call => exact to edge.2.2
    case ret => exact True.intro
    case tail => exact True.intro
    case create kind walk value dest n => exact to edge.2
    case start => exact to edge.2.2
    case join => exact ⟨to edge.2, trivial⟩
    case joinOne => exact ⟨to edge.2, trivial⟩
    case share => exact to edge.2
    case close => exact to edge.2
    case atomicBegin => exact ⟨to edge.1, trivial⟩
    case atomicEnd => exact to edge.1
    case input => exact to edge.2
    case host => exact to edge.2
    case endExecution => exact True.intro
    all_goals exact edge.elim
  call {m s st f callers u es entry n args dests N} reach run _ res _ _ hN _ _ := by
    rw [hN]
    exact entered_below reach run res (ReferenceNames.call_refs reach run res)
  tail {m s st f callers u es entry args rel N} reach run _ res _ _ hN _ _ := by
    rw [hN]
    exact entered_below reach run res (ReferenceNames.tail_refs reach run res)
  start _ _ _ _ _ _ _ _ := fun _ _ _ _ _ _ _ _ _ hx => absurd hx List.not_mem_nil

/-- While a running frame holds a reference in the binding of an atomic
statement of its function, no caller has a statement open. -/
theorem callers_closed {K : Machine P → Prop} (reach : R.ReachedWith K m) (run : R.Running m s st f)
    (stack : st.frames = f :: callers) {fn j : Nat} {b : Body Ty} (point : R.nodeOf f.point = some (fn, j))
    (body : R.prog[fn]? = some b) {y : String} (hy : y ∈ b.atomicBinders) {r : Root}
    (sel : RootPoints m.store f.act y r) : ∀ x ∈ callers, ¬ StateHeld.Opened R x := by
  intro x hx
  have ready := FrameSteps.ready (belowTracking R) reach run.2.1 (List.mem_of_find?_eq_some run.2.2.1)
  have all := ready.running run.2.2.2.2.1
  rw [stack] at all
  simp only [FrameSteps.Stack] at all
  exact StateHeld.closed_opened
    ((show Below R m.store f callers from all.1.2.2) fn j b point body y hy ⟨r, sel⟩ x hx)

/-- No state a statement binding of the running frame selects is one the
frame names: a frame below one that names a state has a statement open
(`StateHeld.NamesHeld`). -/
theorem binder_unnamed {K : Machine P → Prop} (reach : R.ReachedWith K m) (run : R.Running m s st f) {fn j : Nat} {b : Body Ty}
    (point : R.nodeOf f.point = some (fn, j)) (body : R.prog[fn]? = some b) {y : String} (hy : y ∈ b.atomicBinders)
    {o : ObjId} (sel : RootPoints m.store f.act y (.state o)) : ¬ StateHeld.Names m.trace f o := by
  intro named
  obtain ⟨rest, stack⟩ := run.2.2.2.2.2
  have ready := FrameSteps.ready (StateHeld.heldTracking atomicStackHolds R) reach run.2.1
    (List.mem_of_find?_eq_some run.2.2.1)
  have all := ready.running run.2.2.2.2.1
  rw [stack] at all
  simp only [FrameSteps.Stack] at all
  obtain ⟨_, x, hx, opened⟩ := (show StateHeld.NamesHeld R m.trace st.holding f rest from all.1.2.2) o named
  exact callers_closed reach run stack point body hy sel x hx opened

/-- A state the running frame's entry bindings name is one no statement binding
of the frame names. -/
theorem entry_apart {K : Machine P → Prop} (reach : R.ReachedWith K m) (run : R.Running m s st f)
    {fn j : Nat} {b : Body Ty} (point : R.nodeOf f.point = some (fn, j)) (body : R.prog[fn]? = some b)
    {x : String} {v : Held} {q : Place} {o : ObjId} (saved : m.store.root? (.binding f.act (entryName x)) = some v)
    (uses : (q ∈ v.targets.getD [] ∨ v.basePlace = some q) ∨ q ∈ v.selectors) (root : q.root = .state o) :
    b.stateApart f.act m.store o = true := by
  obtain ⟨ts, targets⟩ : ∃ ts, v.targets = some ts := by
    cases v with
    | owned w => simp [Held.targets, Held.basePlace, Held.base, Held.selectors] at uses
    | ref p ks => exact ⟨_, rfl⟩
    | range b es ks => exact ⟨_, rfl⟩
  have used : ExitFacts.UsesState ts v.support o := by
    rw [targets, Option.getD_some] at uses
    rcases uses with (mem | base) | key
    · exact .inl (.inl ⟨q, mem, root⟩)
    · obtain ⟨b, held, rfl⟩ := Option.map_eq_some_iff.mp base
      exact .inl (.inr ⟨b, held, root⟩)
    · exact .inr ⟨q, key, root⟩
  obtain ⟨k, _, last, _⟩ := ExitHistory.recordedAt reach _ v ts saved targets
  have named : StateHeld.Names m.trace f o := .inl ⟨x, k, ts, v.support, last, used⟩
  unfold Body.stateApart
  refine List.all_eq_true.mpr fun y binder => ?_
  split
  · rename_i o' ks held
    refine bne_iff_ne.mpr fun eq => ?_
    subst eq
    exact binder_unnamed reach run point body binder
      ⟨_, _, held, rfl, .inl (.inl ⟨_, List.mem_singleton.mpr rfl, rfl⟩)⟩ named
  · rfl

/-- Two paths are answered apart where whatever they select lies apart. -/
private theorem query_of_selections {Ty : Type} [DecidableEq Ty] {tc : TypeCells Ty} {val : Valuation}
    {s : Store} {act : ActId} {p q : RPlace Ty}
    (h : ∀ x y, concretize tc val s act p = some x → concretize tc val s act q = some y →
      x.Apart y) :
    (Query.apart p q).holds tc val s act = true := by
  cases hp : concretize tc val s act p with
  | none => simp [Query.holds, hp]
  | some x =>
    cases hq : concretize tc val s act q with
    | none => simp [Query.holds, hp, hq]
    | some y => exact RowComparison.query_of_apart hp hq (h x y hp hq)

end OpenBelow

open OpenBelow StatesApart RowComparison in
theorem parameterStateApart : ParameterStateApart := by
  intro C P Ty _ _ d name t binder p q param bound hp hq np nq
  have isParam : d.b.isRefParam name = true := by
    unfold Body.isRefParam
    exact List.any_eq_true.mpr ⟨_, param, by simp⟩
  have isBinder : d.b.atomicBinders.contains binder = true := by simpa using bound
  have opened : ParametersOpened d.b d.m.store d.m.store d.f.act := by
    intro name t binder o ks v z param hb here saved target root
    have apart := OpenBelow.entry_apart d.runs d.running d.point d.body saved (.inl target) root
    unfold Body.stateApart at apart
    have no := List.all_eq_true.mp apart binder hb
    simp [here] at no
  have roots := StatesApart.rootsBeside opened isParam isBinder
  have restored : ∀ r : SRoot, rootSel (formationStore d.m.store d.m.store d.f.act r) d.f.act r =
      rootSel d.m.store d.f.act r := by
    intro r
    cases r with
    | refParam n => simp only [formationStore, rootSel, Store.root?_setRoot_self]
    | _ => rfl
  have apart : ∀ x y, concretize d.R.tc (d.R.val d.m d.f) d.m.store d.f.act p = some x →
      concretize d.R.tc (d.R.val d.m d.f) d.m.store d.f.act q = some y → x.Apart y := by
    intro x y hx hy
    obtain ⟨u, hu, ux⟩ := under_root np hx
    obtain ⟨v, hv, vy⟩ := under_root nq hy
    rw [hp] at hu
    rw [hq] at hv
    exact apart_under (apart_of_roots fun a ha b hb _ _ => roots u v ((restored _).trans hu) ((restored _).trans hv) a ha b hb)
      ux vy
  exact ⟨query_of_selections apart, query_of_selections fun y x hy hx => (apart x y hx hy).swap⟩

end Kernel
