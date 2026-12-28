import Whitefoot.CallProof.MemberOrigins

/-! # Reading a row through live callers before excluding earlier writes -/

namespace Kernel.CallProof

open Joins RowComparison StrandLocal

variable {T K C P : Type} [DecidableEq T] [TypeSys T] [ContractReads K] [Code C P]
  {prog : Prog T K} {c : C} {env : Env} {r : Realization T P} {ms : Nat → Machine P}
  {p t : Nat} {d : Place}

/-- The last selection as well as the cuts used to climb the row.
A summary can have steps beyond its anchor. -/
def FullNode (prog : Prog T K) (r : Realization T P) (m : Machine P) (fr : Frame P)
    (S : Store) (fn : String) (i : Nat) (b : BodyView T) (write : Bool) (d : Place) : Prop :=
  i < b.nodes.length ∧ ∃ X ∈ nodeContributes prog b i, (∃ z, X.path.root = .refParam z) ∧
    (write = true → X.write = true) ∧
    (r.states fn i).CoversDuring (r.val m fr) S fr.act (r.targets m fr) write
      (X.path.upTo (anchorSteps X.path.steps).length) d ∧
    ∃ l ∈ (r.states fn i).reached write X.path,
      Hit (r.states fn i).tc (r.val m fr) S fr.act (r.targets m fr) write d l.duringCall

section

variable {m : Machine P} {fr : Frame P} {S : Store} {fn : String} {i : Nat}
  {b : BodyView T} {write : Bool}

omit [TypeSys T] [ContractReads K] [Code C P] in
theorem FullNode.anchor (h : FullNode prog r m fr S fn i b write d) :
    NodePath prog r m fr S fn i b write d := by
  obtain ⟨bound, X, mem, root, wr, cov, _⟩ := h
  exact ⟨bound, X, mem, root, wr, cov⟩

omit [TypeSys T] [ContractReads K] [Code C P] in
theorem FullNode.of_covers (bound : i < b.nodes.length) {X : PathAccess}
    (mem : X ∈ nodeContributes prog b i) (root : ∃ z, X.path.root = .refParam z)
    (wr : write = true → X.write = true)
    (cov : (r.states fn i).CoversDuring (r.val m fr) S fr.act (r.targets m fr) write X.path d) :
    FullNode prog r m fr S fn i b write d := by
  refine ⟨bound, X, mem, root, wr, covers_cut cov _, ?_⟩
  have last := cov X.path.steps.length (Nat.le_refl _)
  rw [show X.path.upTo X.path.steps.length = X.path by simp [CodePath.upTo]] at last
  exact last

omit [TypeSys T] [ContractReads K] [Code C P] in
theorem FullNode.route (h : FullNode prog r m fr S fn i b write d) :
    ∃ X ∈ nodeContributes prog b i, (∃ z, X.path.root = .refParam z) ∧
      (write = true → X.write = true) ∧
      ∃ whole l, (r.states fn i).resolve X.path = some whole ∧
        (l = whole ∨ write = false ∧ l ∈ whole.positionReads (r.states fn i).tc) ∧
        Hit (r.states fn i).tc (r.val m fr) S fr.act (r.targets m fr) write d l.duringCall := by
  obtain ⟨_, X, mem, root, wr, _, l, found, hit⟩ := h
  obtain ⟨whole, res⟩ := reached_resolves found
  refine ⟨X, mem, root, wr, whole, l, res, ?_, hit⟩
  cases write <;> simp [OverlapAt.reached, res] at found ⊢ <;> exact found

end

/-- All frames read the store of turn t. Each recalls just its own references.
This intermediate result makes no assertion about an earlier store. -/
def CurrentEntry (prog : Prog T K) (c : C) (env : Env) (r : Realization T P)
    (ms : Nat → Machine P) (t : Nat) (A : ActId) (d : Place) : Prop :=
  ∃ q s st fr fn i f b, q ≤ t ∧ RunningFrame c env (ms q) s st fr ∧ fr.act = A ∧
    AtNode prog r fr.point fn i f b ∧ ∃ en ∈ f.boundary.row,
      (r.states fn i).CoversDuring (r.val (ms q) fr) ((ms q).store.recall (ms t).store A) A
        (r.targets (ms q) fr) false ⟨.refParam en.root, en.steps⟩ d

theorem RowPremises.current_entry (R : RowPremises prog c r env ms p) {q : Nat}
    {s : StrandId} {st : Strand P} {fr : Frame P} {fn : String} {i : Nat} {f : Fn T K} {b : BodyView T}
    (le : q ≤ t) (run : RunningFrame c env (ms q) s st fr) (at_ : AtNode prog r fr.point fn i f b)
    (hit : NodePath prog r (ms q) fr ((ms q).store.recall (ms t).store fr.act) fn i b false d) :
    CurrentEntry prog c env r ms t fr.act d := by
  obtain ⟨bound, X, mem, ⟨_, root⟩, _, cov⟩ := hit
  obtain ⟨en, he, _, cuts⟩ := entry_named R.laid.accepted (R.unnamed _ (ViewsProof.fn_name at_.fn).1)
    at_ bound mem root
  refine ⟨q, s, st, fr, fn, i, f, b, le, run, rfl, at_, en, he, ?_⟩
  intro m lem
  obtain ⟨leA, leX, eq⟩ := cuts m lem
  have here := cov m (by
    show m ≤ (X.path.steps.take _).length
    rw [List.length_take]
    omega)
  rw [up_to_cut _ leA, ← eq] at here
  exact here

/-- Follow a row to the member's own contributing node. Only the
activations on this chain need to retain their arguments. A launch
inside a callee transfers the entry without adding a call. -/
theorem RowPremises.current_node (R : RowPremises prog c r env ms p) (tp : t ≤ p) {A B : ActId}
    (passed : PassedTo c env r ms p A t d)
    (keeps : ∀ act, BegunFrom c env ms p A act → InUse c env ms t act →
      ActivationKeepsArguments c env prog r ms t act)
    (calls : ∀ j s st g next fn i f b, j < t → BeginsAt c env (ms j) s st g (ms (j + 1)) next →
      g.act = A → AtNode prog r g.point fn i f b → (b.node i).callSite? ≠ none)
    (above : BegunFrom c env ms p A B) :
    InUse c env ms t B → B ≠ A → CurrentEntry prog c env r ms t B d →
    ∃ q s st g gn k gf gb, q < t ∧ RunningFrame c env (ms q) s st g ∧ g.act = A ∧
      AtNode prog r g.point gn k gf gb ∧
      FullNode prog r (ms q) g ((ms q).store.recall (ms t).store g.act) gn k gb false d := by
  induction above with
  | self => exact fun _ no => absurd rfl no
  | @step j s₀ st₀ g next before begins lt ih =>
    intro used _
    rintro ⟨q, s, st, fr, fn, i, f, b, le, run, rfl, at', en, he, cov⟩
    have qp := Nat.le_trans le tp
    have after := begun_later R.run begins lt .self qp (running_allocated run)
    have jt := Nat.lt_of_lt_of_le after le
    have jp := Nat.le_of_lt lt
    have usedg := InUse.before used begins jt
    have kept := keeps fr.act (.step before begins lt) used
    obtain ⟨began, reached⟩ := R.known qp run at'
    obtain ⟨ts, k₀, E⟩ := R.entry qp run at' he
    obtain ⟨u, hu, ur⟩ := entry_root E cov
    rcases began.how with first | ⟨_, _, st₁, _, gn, k, gf, gb, site, begins₁, at₀, rk, node, lt', rfl⟩ |
        ⟨_, _, st₁, _, k, gf, gb, begins₁, at₀, rk, node, lt'⟩
    · exact absurd first (begun_not_first R.run begins lt)
    · obtain ⟨rfl, rfl, rfl⟩ := begins_once R.run begins lt begins₁ (Nat.lt_of_lt_of_le lt' qp)
      obtain ⟨_, ch, linked⟩ := linked_at (R.run.before tp) R.paths begins₁ at₀ rk node lt' le
        (R.positions q qp) kept run at' reached
      have ok : ParamKept (ms t) f.boundary en.root := .inl ⟨en, he, rfl⟩
      obtain ⟨⟨ps, arg⟩, hit⟩ := linked.readAt R.paths R.parts (R.unnamed _ (ViewsProof.fn_name at'.fn).1)
        at₀ rk node at' reached he ok cov
      obtain ⟨_, _, selects⟩ := linked.passed _ _ en.root u (row_cover he) rfl hu
      obtain ⟨_, _, res, held, target, sel, pre⟩ := selects ok
      obtain ⟨v, hv, vr⟩ := select_roots held target sel
      rw [R.paths.rooted gn k _ _ res, rootSel_recall] at hv
      have chm := linked.chosen en.root ps arg
      obtain ⟨y, root⟩ := R.passed_root jp (Nat.le_of_lt jt) begins₁.running at₀ node (argument_mem arg)
        chm hv (fun ok hv => ur ok (prefix_roots pre (vr ok hv))) (passed.under before)
      obtain ⟨X, mem, eq⟩ := row_access he arg chm
      have path : FullNode prog r (ms j) g ((ms j).store.recall (ms t).store g.act) gn k gb false d := by
        refine FullNode.of_covers (call_bound node) (call_contributes node (boundary_of at'.fn) mem) ?_ (fun h => nomatch h) ?_
        · rw [eq]; exact ⟨y, root⟩
        rw [eq]
        exact hit
      by_cases own : g.act = A
      · exact ⟨j, s₀, st₁, g, gn, k, gf, gb, jt, begins₁.running, own, at₀, path⟩
      · exact ih usedg own (R.current_entry (Nat.le_of_lt jt) begins₁.running at₀ path.anchor)
    · obtain ⟨rfl, rfl, rfl⟩ := begins_once R.run begins lt begins₁ (Nat.lt_of_lt_of_le lt' qp)
      obtain rfl : gf = f := Option.some.inj (at₀.fn.symm.trans at'.fn)
      obtain rfl : gb = b := Option.some.inj (at₀.body.symm.trans at'.body)
      have no : g.act ≠ A := fun own => calls j s₀ st₁ g fr.act fn k gf gb jt begins₁ own at₀ node
      obtain ⟨us, k₁, E₁⟩ := R.entry jp begins₁.running at₀ he
      obtain ⟨us', res', shapes⟩ := covers_alike R.paths at₀.fn at₀.body reached rk (row_cover he) rfl E.whole
      obtain rfl : us = us' := congrArg RPlace.steps (Loc.path.inj (Option.some.inj (E₁.whole.symm.trans res')))
      have vals := (R.positions q qp s st fr fn i gf gb run at').2.1 (ms j) s₀ st₁ g (ms (j + 1)) k _ _ en.root ts us
        begins₁ (R.run.reaches lt' qp) at₀ node (row_cover he) E.whole E₁.whole
      obtain ⟨there, roots⟩ := same_referents
        ((kept q s st fr fn i gf gb le run rfl at').2.1 j s₀ st₁ g k begins₁ lt' at₀ node)
        _ _ en.root u (row_cover he) rfl hu
      have len := congrArg List.length (shapes : ts.map StepR.shape = us.map StepR.shape)
      rw [List.length_map, List.length_map, E.length, E₁.length] at len
      obtain rfl : k₀ = k₁ := by omega
      refine ih usedg no ⟨j, s₀, st₁, g, fn, k, gf, gb, Nat.le_of_lt jt, begins₁.running, rfl, at₀, en, he, ?_⟩
      exact covers_alike_at (R.paths.cells _ _ _ _) hu there roots shapes vals E.plain E.cuts E₁.cuts cov

/-- An ordinary access at a running frame gives the member's node in
the current store, unless the access is to a result destination. The
latter is named by the frame that supplied that destination. -/
theorem RowPremises.running_node (R : RowPremises prog c r env ms p) (tp : t < p) {A : ActId}
    {j n : Nat} {s₀ s : StrandId} {st₀ st : Strand P} {g fr : Frame P}
    {fn : String} {i : Nat} {f : Fn T K} {b : BodyView T} {a : Access}
    (passed : PassedTo c env r ms p A t a.place)
    (keeps : ∀ act, BegunFrom c env ms p A act → InUse c env ms t act →
      ActivationKeepsArguments c env prog r ms t act)
    (calls : ∀ j s st g next fn i f b, j < t → BeginsAt c env (ms j) s st g (ms (j + 1)) next →
      g.act = A → AtNode prog r g.point fn i f b → (b.node i).callSite? ≠ none)
    (above : BegunFrom c env ms p A fr.act)
    (begins : BeginsAt c env (ms j) s₀ st₀ g (ms (j + 1)) fr.act) (lt : j < p)
    (run : RunningFrame c env (ms t) s st fr) (mine : stepBy c env (ms t) s = some (ms (t + 1)))
    (at_ : AtNode prog r fr.point fn i f b) (made : MadeAt ms t n s fr.act a) :
    InResult (ms (j + 1)) fr.act a.place ∨
    ∃ q s' st' g' gn k gf gb, q ≤ t ∧ RunningFrame c env (ms q) s' st' g' ∧ g'.act = A ∧
      AtNode prog r g'.point gn k gf gb ∧
      NodePath prog r (ms q) g' ((ms q).store.recall (ms t).store g'.act) gn k gb false a.place := by
  rcases R.node_here tp run mine at_ begins lt n s fr.act a made (passed.under above) with dest | hit
  · exact .inl dest
  right
  obtain ⟨bound, X, mem, root, wr, cov⟩ := hit.less (w := false) (fun h => nomatch h) (ov_covers_refl _)
  have path : NodePath prog r (ms t) fr ((ms t).store.recall (ms t).store fr.act) fn i b false a.place :=
    ⟨bound, X, mem, root, wr, covers_same (fun r => (recall_self r).symm) cov⟩
  by_cases own : fr.act = A
  · exact ⟨t, s, st, fr, fn, i, f, b, Nat.le_refl _, run, own, at_, path⟩
  have used : InUse c env ms t fr.act := by
    obtain ⟨_, _, look, _, _, _, frames⟩ := id run
    exact ⟨st, List.mem_of_find?_eq_some look, fr, by rw [frames]; exact List.mem_cons_self, .self⟩
  obtain ⟨q, s', st', g', gn, k, gf, gb, early, run', first, at', full⟩ :=
    R.current_node (Nat.le_of_lt tp) passed keeps calls above used own
      (R.current_entry (Nat.le_refl _) run at_ path)
  exact ⟨q, s', st', g', gn, k, gf, gb, Nat.le_of_lt early, run', first, at', full.anchor⟩

end Kernel.CallProof
