module

public import Whitefoot.CallProof.RowPaths
public import Whitefoot.StateProof.ComparedCalls
public import Whitefoot.CallProof.Covers
public import Whitefoot.CallProof.Points
public import Whitefoot.CallProof.RangeElements
public import Whitefoot.ComparedCalls

/-!
# A call's arguments do not interfere [EFF-5]

`argumentsDoNotInterfere` applies the judgment of a call to the store of the
machine that makes it, where the answers of the state and of the function's
row are true. `argumentsApart` gives `ArgumentsApart` from it, with the
integers the call passes by value (`ValueArgsRealized`). What a compared range
holds below the length, which that judgment is silent of where the range's end
is past it, `rangesDoNotInterfere` gives, with the row's judgment of such
ranges (`RowRangesApartHoldsAt`).
-/

@[expose] public section


namespace Kernel
namespace CallProof

open RowComparison

theorem compared_mem {es fs ks : List CallEffect} {a b : CallEffect} (h : (a, b) ∈ comparedPairs es fs ks) :
    a ∈ es ++ fs ++ ks ∧ b ∈ es ++ fs ++ ks := by
  have first {x : CallEffect} (h : x ∈ es) : x ∈ es ++ fs ++ ks :=
    List.mem_append_left _ (List.mem_append_left _ h)
  unfold comparedPairs at h
  dsimp only at h
  rcases List.mem_append.mp h with h | h
  · rcases List.mem_append.mp h with h | h
    · obtain ⟨i, _, h⟩ := List.mem_flatMap.mp h
      obtain ⟨j, _, h⟩ := List.mem_filterMap.mp h
      have both : a ∈ es ∧ b ∈ es := by
        split at h
        · rename_i x y hx hy
          have eq : (x, y) = (a, b) := by
            split at h
            · split at h
              · exact Option.some.inj h
              · split at h
                · split at h
                  · cases h
                  · exact Option.some.inj h
                · cases h
            · cases h
          cases eq
          exact ⟨List.mem_of_getElem? hx, List.mem_of_getElem? hy⟩
        · cases h
      exact ⟨first both.1, first both.2⟩
    · obtain ⟨f, hf, h⟩ := List.mem_flatMap.mp h
      obtain ⟨e, he, eq⟩ := List.mem_map.mp h
      cases eq
      exact ⟨List.mem_append_left _ (List.mem_append_right _ hf), first (List.mem_filter.mp he).1⟩
  · obtain ⟨f, hf, h⟩ := List.mem_flatMap.mp h
    obtain ⟨e, he, eq⟩ := List.mem_map.mp h
    cases eq
    exact ⟨List.mem_append_right _ hf, first he⟩

section Writes

variable {T K P : Type} {s : Store} {act : ActId} {targets : Nat × String → Option Sel}
  {tc : TypeCells T} {v : Valuation} {l c : Loc T} {X : Sel}

def OrdinaryRoots (x : Sel) := x.RootsIn fun R => R.isFrozen = false

theorem OrdinaryRoots.storage (h : OrdinaryRoots X) : X.storage.root.isFrozen = false := by
  cases X with
  | one p => exact h.1 p List.mem_cons_self
  | elems b es => exact h.2 b rfl

/-- The input of a writable walk is ordinary, including the base of an
empty selection. Measures need no special treatment here. -/
def OrdinaryWalk (start : Option Sel) (ss : List (StepR T)) : Prop :=
  (∀ x, start = some x → OrdinaryRoots x) ∧ .deref ∉ ss ∧ .content ∉ ss

theorem OrdinaryWalk.take {start : Option Sel} {ss ts : List (StepR T)}
    (h : OrdinaryWalk start ss) (pre : ts <+: ss) : OrdinaryWalk start ts :=
  ⟨h.1, fun mem => h.2.1 (pre.subset mem), fun mem => h.2.2 (pre.subset mem)⟩

theorem OrdinaryWalk.selected {start : Option Sel} {ss : List (StepR T)}
    (h : OrdinaryWalk start ss) (sel : ss.foldl (ovStep tc v s) start = some X) : OrdinaryRoots X := by
  cases start with
  | none => rw [walk_sees.foldl_none] at sel; cases sel
  | some x => exact fold_roots (h.1 x rfl) h.2.1 sel fun mem => (h.2.2 mem).elim

/-- Keep both starts. A cut can end on the anchor even when no suffix
of the mapped target can be selected. -/
def WriteStarts (s : Store) (act : ActId) (targets : Nat × String → Option Sel) : Loc T → Prop
  | .path p => OrdinaryWalk (rootSel s act p.root) p.steps
  | .cover a t ss _ => OrdinaryWalk (rootSel s act a.root) a.steps ∧ OrdinaryWalk (targets t) ss

theorem WriteStarts.cut (h : WriteStarts s act targets l) (pre : c.CutOf l) :
    WriteStarts s act targets c := by
  cases c with
  | path p =>
    cases l with
    | path a =>
      simp only [Loc.CutOf] at pre
      obtain ⟨root, steps⟩ := pre
      simp only [WriteStarts]
      rw [root]
      exact OrdinaryWalk.take h steps
    | cover a t ss crossed =>
      simp only [Loc.CutOf] at pre
      obtain ⟨root, steps⟩ := pre
      simp only [WriteStarts]
      rw [root]
      exact OrdinaryWalk.take h.1 steps
  | cover a t ss crossed =>
    cases l with
    | path => cases pre
    | cover b u ts other =>
      simp only [Loc.CutOf] at pre
      obtain ⟨rfl, rfl, steps⟩ := pre
      exact ⟨h.1, OrdinaryWalk.take h.2 steps⟩

theorem OrdinaryRoots.clip {z : Sel} {t : T} {lo hi : Nat} (h : OrdinaryRoots z)
    (clip : z.rangeBelow tc s t lo hi = some X) : OrdinaryRoots X := by
  cases z with
  | one q =>
    simp only [Sel.rangeBelow] at clip
    obtain ⟨⟨n, d, cap⟩, _, clip⟩ := Option.bind_eq_some_iff.mp clip
    dsimp only at clip
    split at clip
    · obtain rfl := Option.some.inj clip
      have nf := h.1 q List.mem_cons_self
      refine ⟨?_, ?_⟩
      · intro p hp
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hp
        exact nf
      · intro b hb
        obtain rfl := Option.some.inj hb
        exact nf
    · cases clip
  | elems b es =>
    simp only [Sel.rangeBelow] at clip
    split at clip
    · cases clip
    · obtain rfl := Option.some.inj clip
      exact ⟨fun p hp => h.1 p (List.mem_of_mem_drop (List.mem_of_mem_take hp)), fun b' hb => by
        obtain rfl := Option.some.inj hb
        exact h.2 b rfl⟩

variable [DecidableEq T]

theorem WriteStarts.selected (h : WriteStarts s act targets l)
    (sel : l.select tc v s act targets = some X) : OrdinaryRoots X := by
  cases l with
  | path p => exact OrdinaryWalk.selected (tc := tc) (s := s) (v := v) h sel
  | cover a t ss m => exact OrdinaryWalk.selected (tc := tc) (s := s) (v := v) h.2 sel

theorem WriteStarts.below (h : WriteStarts s act targets l)
    (sel : l.belowLength tc v s act targets = some X) : OrdinaryRoots X := by
  obtain ⟨_, _, _, _, _, stands, clip⟩ := below_parts sel
  have pre : l.front.CutOf l := by
    cases l with
    | path p => exact ⟨rfl, List.dropLast_prefix _⟩
    | cover => exact ⟨rfl, rfl, List.dropLast_prefix _⟩
  exact ((h.cut pre).selected stands.select).clip clip

/-- The writing contributions include by-value moves. The contract and
key sets supply reads only. A written path is read in the activation the
call's statement belongs to (`Frame.readAct`). -/
def CallWrites [PointReading P] (r : Realization T P) (m : Machine P) (fr : Frame P) (fn : String) (i : Nat)
    (site : CallSite) (callee : Boundary T K) : Prop :=
  ∀ e ∈ callAccesses callee site.args, e.access.write = true → ∀ l,
    (r.states fn i).resolve e.access.path = some l →
    l.throughContent = false ∧ WriteStarts m.store fr.readAct (r.targets m fr) l

variable [TypeSys T] [ContractReads K] [PointReading P] {r : Realization T P} {m : Machine P} {fr : Frame P}
  {fn : String} {i : Nat} {site : CallSite} {callee : Boundary T K} {e : CallEffect}

omit [DecidableEq T] in
theorem CallWrites.of_mem (h : CallWrites r m fr fn i site callee)
    (mem : e ∈ callAccesses callee site.args ++ footprint callee site.args ++ keySetReads site)
    (w : e.access.write = true) (res : (r.states fn i).resolve e.access.path = some l) :
    WriteStarts m.store fr.readAct (r.targets m fr) l := by
  rcases List.mem_append.mp mem with mem | key
  · rcases List.mem_append.mp mem with own | contract
    · exact (h e own w l res).2
    · rw [StateProof.ComparedCalls.footprint_reads contract] at w
      cases w
  · obtain ⟨⟨_, _⟩, _, rfl⟩ := List.mem_map.mp key
    cases w

theorem CallWrites.at_selection (h : CallWrites r m fr fn i site callee)
    (mem : e ∈ callAccesses callee site.args ++ footprint callee site.args ++ keySetReads site)
    (w : e.access.write = true) (sel : r.selectedAt m fr fn i e.access.path = some X) : OrdinaryRoots X := by
  unfold Realization.selectedAt OverlapAt.selected at sel
  obtain ⟨l, res, sel⟩ := Option.bind_eq_some_iff.mp sel
  exact (h.of_mem mem w res).selected sel

omit [DecidableEq T] [TypeSys T] [ContractReads K] in
/-- Where a call's statement belongs to its frame's own activation, what is
written in the reading of that activation is written in any other. -/
theorem CallWrites.read (own : fr.readAct = fr.act)
    (h : letI := PointReading.own P; CallWrites r m fr fn i site callee) : CallWrites r m fr fn i site callee := by
  intro e mem w l res
  rw [own]
  exact h e mem w l res

end Writes

section Authority

variable {T K C P : Type} [DecidableEq T] {s : Store} {act : ActId}
  {targets : Nat × String → Option Sel} {l : Loc T}

/-- An ordinary anchor without a hidden crossing has an ordinary mapped
target. The test includes the base when there are no selected elements. -/
def mappedOrdinary (targets : Nat × String → Option Sel) : Loc T → Bool
  | .path _ => true
  | .cover _ t _ _ => (targets t).all fun x =>
      x.places.all (fun p => !p.root.isFrozen) && x.base?.all (fun b => !b.root.isFrozen)

theorem starts_of_route (route : writeRoute l = true) (mapped : mappedOrdinary targets l = true)
    (root : ∀ x, rootSel s act l.known.root = some x → OrdinaryRoots x) :
    WriteStarts s act targets l := by
  simp only [writeRoute, Bool.and_eq_true, Bool.not_eq_true'] at route
  have nd : StepR.deref ∉ l.allSteps := fun mem => by
    have := List.contains_iff_mem.mpr mem
    exact Bool.eq_false_iff.mp route.2 this
  have nc : StepR.content ∉ l.allSteps := by
    intro mem
    have yes : l.allSteps.any StepR.isContent = true := List.any_eq_true.mpr ⟨_, mem, rfl⟩
    apply Bool.eq_false_iff.mp route.1
    cases l with
    | path => exact yes
    | cover => exact Bool.or_eq_true_iff.mpr (.inr yes)
  cases l with
  | path p => exact ⟨root, nd, nc⟩
  | cover a t ss flag =>
    refine ⟨⟨root, fun h => nd (List.mem_append_left _ h), fun h => nc (List.mem_append_left _ h)⟩,
      ?_, fun h => nd (List.mem_append_right _ h), fun h => nc (List.mem_append_right _ h)⟩
    intro x hx
    simp only [mappedOrdinary, hx, Option.all_some, Bool.and_eq_true] at mapped
    constructor
    · intro p hp
      simpa using List.all_eq_true.mp mapped.1 p hp
    · intro b hb
      have base := mapped.2
      simpa [show x.base? = some b from hb] using base

def WrittenParameters (b : Boundary T K) (s : Store) (act : ActId) : Prop :=
  ∀ e ∈ b.row, e.cat = .writes → ∀ x, rootSel s act (.refParam e.root) = some x → OrdinaryRoots x

omit [DecidableEq T] in
theorem contribution_root {prog : Prog T K} {self : Boundary T K} {b : BodyView T} {i : Nat}
    {a : PathAccess} (eff : eff2Check prog self b = none) (bound : i < b.nodes.length)
    (mem : a ∈ nodeContributes prog b i) (write : a.write = true)
    (params : WrittenParameters self s act) :
    ∀ x, rootSel s act a.path.root = some x → OrdinaryRoots x := by
  intro x hx
  cases root : a.path.root with
  | binding y | constant y =>
    rw [root] at hx
    cases hx
    exact one_root rfl
  | state y =>
    rw [root] at hx
    obtain ⟨_, rfl⟩ := state_root hx
    exact one_root rfl
  | refParam y =>
    obtain ⟨e, he, name, _, writes⟩ := stated_by_row eff bound mem root
    rw [root, ← name] at hx
    exact params e he (writes write) x hx

/-- Separate the program check from the current interpretation of covers. -/
def callRoutes (view : OverlapAt T) (targets : Nat × String → Option Sel)
    (site : CallSite) (callee : Boundary T K) : Bool :=
  writtenCallChecks view writeRoute site callee &&
    writtenCallChecks view (mappedOrdinary targets) site callee

theorem static_routes {prog : Prog T K} {states : String → Nat → OverlapAt T}
    {fn : String} {f : Fn T K} {b : BodyView T} {i : Nat} {site : CallSite} {callee : Boundary T K}
    (routes : writtenRoutesAgree prog states = true) (hf : prog.fn? fn = some f) (hb : f.body = some b)
    (call : (b.node i).callSite? = some site) (resolved : boundaryOf prog site.callee = some callee) :
    writtenCallChecks (states fn i) writeRoute site callee = true := by
  have mem : f ∈ prog := List.mem_of_find?_eq_some hf
  have h := List.all_eq_true.mp routes f mem
  simp only [hb, Option.all_some, fn_name hf] at h
  have node := List.all_eq_true.mp h i (List.mem_range.mpr (call_bound call))
  have checks := (Bool.and_eq_true_iff.mp node).2
  simpa only [call, resolved, Option.all_some] using checks

variable [TypeSys T] [ContractReads K] {prog : Prog T K} {r : Realization T P}

theorem writes_of_routes [PointReading P] {m : Machine P} {fr : Frame P} {fn : String} {i : Nat}
    {f : Fn T K} {b : BodyView T} {site : CallSite} {callee : Boundary T K}
    (accepted : Accepted prog r.states) (paths : PathsResolveByStep prog r)
    (hf : prog.fn? fn = some f) (hb : f.body = some b)
    (call : (b.node i).callSite? = some site) (resolved : boundaryOf prog site.callee = some callee)
    (params : WrittenParameters f.boundary m.store fr.readAct)
    (routes : callRoutes (r.states fn i) (r.targets m fr) site callee = true) :
    CallWrites r m fr fn i site callee := by
  intro e mem w l res
  have effect : ∀ test, writtenCallChecks (r.states fn i) test site callee = true → test l = true := by
    intro test h
    have checked := List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).1 e mem
    simpa only [w, Bool.not_true, Bool.false_or, res, Option.all_some] using checked
  obtain ⟨static, mapped⟩ := Bool.and_eq_true_iff.mp routes
  have route := effect _ static
  refine ⟨(Bool.not_eq_true' _).mp (Bool.and_eq_true_iff.mp route).1,
    starts_of_route route (effect _ mapped) ?_⟩
  rw [paths.rooted _ _ _ _ res]
  exact contribution_root (accepted_row accepted hf hb) (call_bound call)
    (call_contributes call resolved mem) w params


omit [TypeSys T] [ContractReads K] in
theorem argument_route {view : OverlapAt T} {site : CallSite} {callee : Boundary T K}
    {e : Entry} {args : List CodePath} {a : CodePath}
    (routes : callRoutes view targets site callee = true) (he : e ∈ callee.row)
    (w : e.cat = .writes) (arg : callee.argument site.args e.root = some (.ref args))
    (chosen : a ∈ args) (res : view.resolve a = some l) :
    writeRoute l = true ∧ mappedOrdinary targets l = true := by
  have actual : ∀ test, writtenCallChecks view test site callee = true → test l = true := by
    intro test h
    have checked := List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 e he
    simp only [w, bne_self_eq_false, Bool.false_or, arg] at checked
    simpa [res] using List.all_eq_true.mp checked a chosen
  obtain ⟨static, mapped⟩ := Bool.and_eq_true_iff.mp routes
  exact ⟨actual _ static, actual _ mapped⟩

theorem entry_parameters {e : EntryCall T} {callee : Boundary T K} {o : OverlapAt T} {v : Valuation}
    (made : e.Made callee o v s act) (routes : callRoutes e.state (fun _ => none) e.site callee = true) :
    WrittenParameters callee s act := by
  intro ent he w x hx
  obtain ⟨⟨args, arg⟩, _, still⟩ := made.selects.2 _ _ _ _ (row_cover he) rfl hx
  obtain ⟨l, z, res, _, _, sel, pre⟩ := still trivial
  obtain ⟨route, mapped⟩ := argument_route routes he w arg (made.chosen _ _ arg) res
  refine prefix_roots pre (WriteStarts.selected (starts_of_route route mapped ?_) sel)
  rw [rootSel_recall, made.rooted _ _ res]
  rcases made.owned ent.root with ⟨y, hy⟩ | ⟨_, no⟩
  · rw [hy]
    intro u hu
    cases hu
    exact one_root rfl
  · exact (no ent he rfl w).elim

variable [Code C P] {c : C} {env : Env} {ms : Nat → Machine P} {p : Nat} {e : EntryCall T}

/-- The checked routes at the start and at the individual calls of
the prefix. Neither condition compares a pair of arguments. -/
structure CheckedRoutes (prog : Prog T K) (c : C) (r : Realization T P) (env : Env)
    (e : EntryCall T) (ms : Nat → Machine P) (p : Nat) : Prop where
  entry : ∀ fn (f : Fn T K) (b : BodyView T) {j : Nat}, AtNode prog r (Code.entry c : P) fn j f b →
    callRoutes e.state (fun _ => none) e.site f.boundary = true
  call : ∀ j, j ≤ p → ∀ s st g gn k gf gb site callee, RunningFrame c env (ms j) s st g →
    AtNode prog r g.point gn k gf gb → (gb.node k).callSite? = some site →
    boundaryOf prog site.callee = some callee →
    callRoutes (r.states gn k) (r.targets (ms j) g) site callee = true

/-- The program supplies every step check. The remaining checks concern
the external entry and the target map at each running frame. -/
theorem CheckedRoutes.of_views {tc : TypeCells T} {pr : Nat → Nat → Query T → Bool}
    {bodies : OwnProgram T} {vm : ViewMap}
    (views : ViewsAgree tc pr bodies prog r.states vm)
    (entry : ∀ fn (f : Fn T K) (b : BodyView T) {j : Nat}, AtNode prog r (Code.entry c : P) fn j f b →
      callRoutes e.state (fun _ => none) e.site f.boundary = true)
    (mapped : ∀ j, j ≤ p → ∀ s st g gn k gf gb site callee, RunningFrame c env (ms j) s st g →
      AtNode prog r g.point gn k gf gb → (gb.node k).callSite? = some site →
      boundaryOf prog site.callee = some callee →
      writtenCallChecks (r.states gn k) (mappedOrdinary (r.targets (ms j) g)) site callee = true) :
    CheckedRoutes prog c r env e ms p where
  entry := entry
  call := by
    intro j le s st g gn k gf gb site callee run at_ node resolved
    exact Bool.and_eq_true_iff.mpr
      ⟨static_routes (Bool.and_eq_true_iff.mp views.program).2 at_.fn at_.body node resolved,
       mapped j le s st g gn k gf gb site callee run at_ node resolved⟩

/-- Induct over the actual activation history. Recalling the caller
changes no parameter root. A member copies the starter's referents. -/
theorem Setting.writtenParameters (H : Setting prog c r env e ms p)
    (checked : CheckedRoutes prog c r env e ms p) {q : Nat} {a : ActId} {fn : String}
    (began : Began prog r c env ms q a fn) : q ≤ p → InUse c env ms p a →
    ∀ (s : StrandId) (st : Strand P) (fr : Frame P) (i : Nat) (f : Fn T K) (b : BodyView T),
      RunningFrame c env (ms q) s st fr → fr.act = a → AtNode prog r fr.point fn i f b → i ∈ reachableVertices b →
      WrittenParameters f.boundary (ms q).store a := by
  induction began with
  | @start n fn f b j at₀ _ =>
    intro path used s st fr i f' b' run same at' reached
    obtain rfl := Option.some.inj (at₀.fn.symm.trans at'.fn)
    obtain rfl := Option.some.inj (at₀.body.symm.trans at'.body)
    have here : InUse c env ms p fr.act := same.symm ▸ used
    have refs := (H.passed.called _ here n s st fr fn i f b path run rfl at').2.2 same
    rw [same] at refs
    intro ent he w x hx
    exact entry_parameters (H.made fn f b at₀) (checked.entry fn f b at₀) ent he w x
      (refs _ _ _ _ (row_cover he) rfl hx).1
  | @call j n s₀ st₀ g act gn k gf gb site before begins at₀ reached₀ node after ih =>
    intro path used s st fr i f b run same at' reached
    subst same
    have lt := Nat.lt_of_lt_of_le after path
    have params := ih (Nat.le_of_lt lt) (InUse.before used begins lt) s₀ st₀ g k gf gb begins.running rfl at₀ reached₀
    obtain ⟨_, ch, linked⟩ := H.linked begins at₀ reached₀ node after path used run at' reached
    have resolved : boundaryOf prog site.callee = some f.boundary := by
      unfold boundaryOf
      rw [at'.fn]
      rfl
    have routes := checked.call j (Nat.le_of_lt lt) _ _ _ _ _ _ _ _ _ begins.running at₀ node resolved
    intro ent he w x hx
    rw [Frame.rooted_plain (g := g) fun _ => rfl, Store.renamed_id] at linked
    obtain ⟨⟨args, arg⟩, _, still⟩ := linked.passed _ _ _ x (row_cover he) rfl ((rootSel_recall _ _ _ _).trans hx)
    obtain ⟨l, u, res, _, _, sel, pre⟩ := still (.inl ⟨ent, he, rfl⟩)
    have chosen := linked.chosen _ _ arg
    obtain ⟨route, mapped⟩ := argument_route routes he w arg chosen res
    refine prefix_roots pre (WriteStarts.selected (starts_of_route route mapped fun y hy => ?_) sel)
    have hy : rootSel (ms j).store g.act l.known.root = some y := (rootSel_recall _ _ _ _).symm.trans hy
    rw [H.paths.rooted _ _ _ _ res] at hy
    obtain ⟨effect, mem, eq⟩ := row_access he arg chosen
    have root := contribution_root (accepted_row H.laid.accepted at₀.fn at₀.body)
      (call_bound node) (call_contributes node resolved mem) (by simp [eq, w]) params
    rw [eq] at root
    exact root y hy
  | @member j n s₀ st₀ g act gn k gf gb before begins at₀ reached₀ node after ih =>
    intro path used s st fr i f b run same at' reached
    subst same
    obtain rfl := Option.some.inj (at₀.fn.symm.trans at'.fn)
    obtain rfl := Option.some.inj (at₀.body.symm.trans at'.body)
    have lt := Nat.lt_of_lt_of_le after path
    have params := ih (Nat.le_of_lt lt) (InUse.before used begins lt) s₀ st₀ g k gf gb begins.running rfl at₀ reached₀
    have refs := (H.passed.called _ used n s st fr gn i gf gb path run rfl at').2.1 j s₀ st₀ g k begins after at₀ node
    intro ent he w x hx
    exact params ent he w x (refs _ _ _ _ (row_cover he) rfl hx).1

theorem Setting.callWrites (H : Setting prog c r env e ms p)
    (checked : CheckedRoutes prog c r env e ms p)
    {s : StrandId} {st : Strand P} {fr : Frame P} {fn : String} {i : Nat} {f : Fn T K} {b : BodyView T}
    {site : CallSite} {callee : Boundary T K} (run : RunningFrame c env (ms p) s st fr)
    (at_ : AtNode prog r fr.point fn i f b) (call : (b.node i).callSite? = some site)
    (resolved : boundaryOf prog site.callee = some callee) :
    letI := PointReading.own P
    CallWrites r (ms p) fr fn i site callee := by
  letI := PointReading.own P
  obtain ⟨began, f', b', found, reached⟩ := H.laid.began H.paths.selfTail H.run run at_.site
  obtain rfl := Option.some.inj (at_.fn.symm.trans found.fn)
  obtain rfl := Option.some.inj (at_.body.symm.trans found.body)
  have used : InUse c env ms p fr.act := ⟨st, (running_mem run).1, fr, (running_mem run).2, .self⟩
  exact writes_of_routes H.laid.accepted H.paths at_.fn at_.body call resolved
    (H.writtenParameters checked began (Nat.le_refl _) used s st fr i f b run rfl at_ reached)
    (checked.call p (Nat.le_refl _) _ _ _ _ _ _ _ _ _ run at_ call resolved)

end Authority

/-- The locations of a pair an accepted call compares, which the state's
answers and the row's separate in one order or the other. -/
theorem compared_locations {T K : Type} [DecidableEq T] [TypeSys T] [ContractReads K] {self callee : Boundary T K}
    {o : OverlapAt T} {site : CallSite} {x y : CallEffect} (none_ : (eff5Check (o.withRow self) callee site).isNone = true)
    (pair : (x, y) ∈ comparedPairs (callAccesses callee site.args) (footprint callee site.args) (keySetReads site) ∨
      (y, x) ∈ comparedPairs (callAccesses callee site.args) (footprint callee site.args) (keySetReads site))
    (writes : (x.access.write || y.access.write) = true) :
    ∃ lx ly, o.resolve x.access.path = some lx ∧ o.resolve y.access.path = some ly ∧
      (judgeLoc o.tc (o.withRow self).pr lx ly = .disjoint ∨ judgeLoc o.tc (o.withRow self).pr ly lx = .disjoint) := by
  rcases pair with h | h
  · obtain ⟨l, l', hl, hl', j⟩ := disjoint_locations (ViewsProof.compared_apart none_ h writes)
    exact ⟨l, l', hl, hl', .inl j⟩
  · obtain ⟨l', l, hl', hl, j⟩ :=
      disjoint_locations (ViewsProof.compared_apart none_ h (by rw [Bool.or_comm]; exact writes))
    exact ⟨l, l', hl, hl', .inr j⟩

/-- What a range one compared effect names holds below the present length is
apart from what the other effect selects, a range below the length too, and
covers no storage a part of the other's path ends at. -/
theorem rangesDoNotInterfere {T K C P : Type} [DecidableEq T] [TypeSys T] [ContractReads K] [Code C P] [PointReading P]
    {prog : Prog T K} {c : C} {r : Realization T P} {env : Env} {m : Machine P} (accepted : Accepted prog r.states)
    (paths : PathsResolveByStep prog r) (cells : ∀ fn i, LawfulCells (r.states fn i).tc)
    (written : ∀ f ∈ prog, f.boundary.NamesNoSummary) (answers : AnswersHoldAt c env r m)
    (held : ReferencesHeldAt c env m) (targets : CoverTargetsHeldAt c env prog r m)
    (rows : RowApartHoldsAt c env prog r m) (ranges : RowRangesApartHoldsAt c env prog r m) {s : StrandId}
    {st : Strand P} {fr : Frame P} {fn : String} {i : Nat} {f : Fn T K} {b : BodyView T} {site : CallSite}
    {callee : Boundary T K} (run : RunningFrame c env m s st fr) (at_ : r.site fr.point = some (fn, i))
    (hf : prog.fn? fn = some f) (hb : f.body = some b) (call : (b.node i).callSite? = some site)
    (resolved : boundaryOf prog site.callee = some callee)
    (authority : CallWrites r m fr fn i site callee) (x y : CallEffect)
    (pair : (x, y) ∈ comparedPairs (callAccesses callee site.args) (footprint callee site.args) (keySetReads site) ∨
      (y, x) ∈ comparedPairs (callAccesses callee site.args) (footprint callee site.args) (keySetReads site))
    (writes : (x.access.write || y.access.write) = true) (X : Sel) (below : r.belowAt m fr fn i x.access.path = some X)
    (p : Place) (mem : p ∈ X.places) :
    (∀ Y, ((r.standsAt m fr fn i y.access.path = true ∧ r.selectedAt m fr fn i y.access.path = some Y) ∨
      r.belowAt m fr fn i y.access.path = some Y) → ∀ q ∈ Y.places, p.overlaps q = false) ∧
    ∀ n z, r.standsAt m fr fn i (y.access.path.upTo n) = true →
      r.selectedAt m fr fn i (y.access.path.upTo n) = some z → p.covers z.storage = false := by
  have passes := (accepted_body accepted hf hb).2 i
  rw [fn_name hf] at passes
  obtain ⟨callee', resolved', judged⟩ := accepted_call passes call
  obtain rfl := Option.some.inj (resolved'.symm.trans resolved)
  have noSummary : callee'.NamesNoSummary := by
    unfold boundaryOf at resolved
    obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.mp resolved
    exact written g (List.mem_of_find?_eq_some hg)
  obtain ⟨lx, ly, hx, hy, j⟩ := compared_locations (o := r.states fn i) (self := f.boundary)
    (by rw [judged]; rfl) pair writes
  have memX : x ∈ callAccesses callee' site.args ++ footprint callee' site.args ++ keySetReads site := by
    rcases pair with h | h
    · exact (compared_mem h).1
    · exact (compared_mem h).2
  have memY : y ∈ callAccesses callee' site.args ++ footprint callee' site.args ++ keySetReads site := by
    rcases pair with h | h
    · exact (compared_mem h).2
    · exact (compared_mem h).1
  have says : RowSays (r.states fn i).tc ((r.states fn i).withRow f.boundary).pr (r.val m fr) m.store fr.readAct :=
    ⟨fun p q y h hq => rows s st fr fn i f run at_ hf p q p.steps q.steps y
        (fun _ _ _ _ => ⟨trivial, trivial⟩) h (.inl rfl) (.inl rfl) hq,
      fun p q x h hp => ranges s st fr fn i f run at_ hf p q p.steps q.steps x h (.inl rfl) (.inl rfl) hp⟩
  have here : ∀ {a : CodePath} {l : Loc T} {X : Sel}, (r.states fn i).resolve a = some l →
      r.standsAt m fr fn i a = true → r.selectedAt m fr fn i a = some X →
      LocStands (r.states fn i).tc (r.val m fr) m.store fr.readAct (r.targets m fr) l X := by
    intro a l X res sa ha
    unfold Realization.standsAt at sa
    unfold Realization.selectedAt OverlapAt.selected at ha
    rw [res] at sa ha
    exact ⟨(Bool.and_eq_true_iff.mp sa).1, (Bool.and_eq_true_iff.mp sa).2, ha⟩
  have short : ∀ {a : CodePath} {l : Loc T} {X : Sel}, (r.states fn i).resolve a = some l →
      r.belowAt m fr fn i a = some X →
      l.belowLength (r.states fn i).tc (r.val m fr) m.store fr.readAct (r.targets m fr) = some X := by
    intro a l X res ha
    unfold Realization.belowAt at ha
    rw [res] at ha
    exact ha
  obtain ⟨others, parts⟩ := below_apart (entry := m.store) (cells fn i) (held s st fr run)
    (fun q no yes => answers s st fr fn i q run at_ (own_answer no yes)) says j (short hx below) mem
  have left : x.access.write = true → p.root.isFrozen = false :=
    fun wx => ((authority.of_mem memX wx hx).below (short hx below)).1 p mem
  refine ⟨fun Y hY q hq => ?_, fun n z sz hz => ?_⟩
  · have clear := others Y (hY.imp (fun h => here hy h.1 h.2) (short hy)) q hq
    rcases Bool.or_eq_true_iff.mp writes with wx | wy
    · exact ov_unfrozen (left wx) clear
    have right : OrdinaryRoots Y := by
      rcases hY with full | clipped
      · exact authority.at_selection memY wy full.2
      · exact (authority.of_mem memY wy hy).below (short hy clipped)
    exact ov_unfrozen_right (right.1 q hq) clear
  cases res : (r.states fn i).resolve (y.access.path.upTo n) with
  | none =>
    unfold Realization.standsAt at sz
    rw [res] at sz
    cases sz
  | some lz =>
    obtain ⟨_, res', cut⟩ := paths.cut fn i y.access.path n ly hy
    obtain rfl := Option.some.inj (res.symm.trans res')
    have clear := parts lz z cut (paths.resolved _ _ _ _ hy)
      (ViewsProof.comparedTargetsHeld targets paths run at_ hf hb call noSummary memY hy) (here res sz hz)
    rcases Bool.or_eq_true_iff.mp writes with wx | wy
    · exact ov_unfrozen (left wx) clear
    have right := ((authority.of_mem memY wy hy).cut cut).selected (here res sz hz).select
    apply Bool.eq_false_iff.mpr
    intro cov
    exact Bool.eq_false_iff.mp (ov_unfrozen ((ov_frozen_covers cov).symm.trans right.storage) clear) cov

theorem argumentsDoNotInterfere : ArgumentsDoNotInterfere := by
  intro T K C P _ _ _ _ _ prog c r env m s st fr fn i f b site callee x y accepted paths cells written answers held
    targets rows run at_ hf hb call resolved pair writes sy Y hY
  have passes := (accepted_body accepted hf hb).2 i
  rw [fn_name hf] at passes
  obtain ⟨callee', resolved', judged⟩ := accepted_call passes call
  obtain rfl := Option.some.inj (resolved'.symm.trans resolved)
  obtain ⟨facts, clears⟩ := rowFacts (entry := m.store) (ans := ((r.states fn i).withRow f.boundary).pr) (cells fn i)
    (held s st fr run) (fun q no yes => answers s st fr fn i q run at_ (own_answer no yes))
    (fun _ _ yes => ⟨yes, fun _ _ _ _ => ⟨trivial, trivial⟩⟩) (rows s st fr fn i f run at_ hf)
  have noSummary : callee'.NamesNoSummary := by
    unfold boundaryOf at resolved
    obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.mp resolved
    exact written g (List.mem_of_find?_eq_some hg)
  have isNone : (eff5Check ((r.states fn i).withRow f.boundary) callee' site).isNone = true := by
    rw [judged]
    rfl
  obtain ⟨lx, ly, hx, hy, j⟩ := compared_locations isNone pair writes
  have mem : x ∈ callAccesses callee' site.args ++ footprint callee' site.args ++ keySetReads site := by
    rcases pair with h | h
    · exact (compared_mem h).1
    · exact (compared_mem h).2
  have stands : ∀ {a : CodePath} {l : Loc T}, (r.states fn i).resolve a = some l → r.standsAt m fr fn i a = true →
      l.heldAt (r.states fn i).tc (r.val m fr) m.store fr.readAct (r.targets m fr) = true ∧
        l.targetHeld (r.states fn i).tc (r.val m fr) m.store fr.readAct (r.targets m fr) = true := by
    intro a l res h
    unfold Realization.standsAt at h
    rw [res] at h
    exact Bool.and_eq_true_iff.mp h
  have selects : ∀ {a : CodePath} {l : Loc T} {X : Sel}, (r.states fn i).resolve a = some l →
      r.selectedAt m fr fn i a = some X →
      l.select (r.states fn i).tc (r.val m fr) m.store fr.readAct (r.targets m fr) = some X := by
    intro a l X res h
    unfold Realization.selectedAt OverlapAt.selected at h
    rw [res] at h
    exact h
  obtain ⟨hly, tly⟩ := stands hy sy
  have sY := selects hy hY
  refine ⟨fun X sx hX => ?_, fun n Z sz hZ => ?_⟩
  · obtain ⟨hlx, tlx⟩ := stands hx sx
    have sX := selects hx hX
    rcases j with j | j
    · exact ViewsProof.locationsApart facts j hlx hly tlx tly sX sY
    · exact (ViewsProof.locationsApart facts j hly hlx tly tlx sY sX).swap
  · cases res : (r.states fn i).resolve (x.access.path.upTo n) with
    | none =>
      unfold Realization.standsAt at sz
      rw [res] at sz
      cases sz
    | some lz =>
      obtain ⟨hlz, tlz⟩ := stands res sz
      obtain ⟨_, res', cut⟩ := paths.cut fn i x.access.path n lx hx
      obtain rfl := Option.some.inj (res.symm.trans res')
      exact ViewsProof.cutClears facts clears j cut
        (paths.resolved _ _ _ _ hx)
        (ViewsProof.comparedTargetsHeld targets paths run at_ hf hb call noSummary mem hx) hlz tlz hly tly
        (selects res hZ) sY

/-- The paths compared at a call are separated in the calling store.
This part of EFF-5 needs no activation or parameter bindings. -/
theorem comparedPathsApartAt {T K C P : Type} [DecidableEq T] [TypeSys T] [ContractReads K] [Code C P] [PointReading P] {prog : Prog T K}
    {c : C} {r : Realization T P} {env : Env} {m : Machine P} (accepted : Accepted prog r.states)
    (paths : PathsResolveByStep prog r)
    (cells : ∀ fn i, LawfulCells (r.states fn i).tc) (written : ∀ f ∈ prog, f.boundary.NamesNoSummary)
    (answers : AnswersHoldAt c env r m) (held : ReferencesHeldAt c env m) (targets : CoverTargetsHeldAt c env prog r m)
    (rows : RowApartHoldsAt c env prog r m) (ranges : RowRangesApartHoldsAt c env prog r m) {s : StrandId}
    {st : Strand P} {fr : Frame P} {fn : String} {i : Nat}
    {f : Fn T K} {b : BodyView T} {site : CallSite} {callee : Boundary T K}
    (run : RunningFrame c env m s st fr)
    (at_ : r.site fr.point = some (fn, i)) (hf : prog.fn? fn = some f) (hb : f.body = some b)
    (call : (b.node i).callSite? = some site) (resolved : boundaryOf prog site.callee = some callee)
    (authority : CallWrites r m fr fn i site callee) :
    ComparedPathsApart r m fr fn i site callee := by
  have both := fun x y => argumentsDoNotInterfere T K C P prog c r env m s st fr fn i f b site callee x y accepted paths
    cells written answers held targets rows run at_ hf hb call resolved
  refine ⟨fun x y pair writes sx sy p hp q hq => ?_, fun x y pair wy sy n z sz hz q hq => ?_,
    fun x y pair writes X hX p hp => rangesDoNotInterfere accepted paths cells written answers held targets rows ranges run
      at_ hf hb call resolved authority x y pair writes X hX p hp⟩
  · obtain ⟨X, hX, memX⟩ := ViewsProof.mem_places hp
    obtain ⟨Y, hY, memY⟩ := ViewsProof.mem_places hq
    have clear := ((both x y (.inl pair) writes sy Y hY).1 X sx hX).beside.1 p memX q memY
    rcases Bool.or_eq_true_iff.mp writes with wx | wy
    · exact ov_unfrozen ((authority.at_selection (compared_mem pair).1 wx hX).1 p memX) clear
    · exact ov_unfrozen_right ((authority.at_selection (compared_mem pair).2 wy hY).1 q memY) clear
  · obtain ⟨Y, hY, memY⟩ := ViewsProof.mem_places hq
    have mem : y ∈ callAccesses callee site.args ++ footprint callee site.args ++ keySetReads site := by
      rcases pair with h | h
      · exact (compared_mem h).2
      · exact (compared_mem h).1
    apply ov_unfrozen ((authority.at_selection mem wy hY).1 q memY)
    exact clears_places ((both x y pair (by rw [wy, Bool.or_true]) sy Y hY).2 n z sz hz) q memY

/-- EFF-5's judgment of an accepted call in the store of the machine that
makes it, and the integers it passes by value. -/
theorem argumentsApartAt {T K C P : Type} [DecidableEq T] [TypeSys T] [ContractReads K] [Code C P] [PointReading P] {prog : Prog T K}
    {c : C} {r : Realization T P} {env : Env} {m : Machine P} (accepted : Accepted prog r.states)
    (values : ValueArgsRealizedAt c env prog r m) (paths : PathsResolveByStep prog r)
    (cells : ∀ fn i, LawfulCells (r.states fn i).tc) (written : ∀ f ∈ prog, f.boundary.NamesNoSummary)
    (answers : AnswersHoldAt c env r m) (held : ReferencesHeldAt c env m) (targets : CoverTargetsHeldAt c env prog r m)
    (rows : RowApartHoldsAt c env prog r m) (ranges : RowRangesApartHoldsAt c env prog r m) {s : StrandId}
    {st : Strand P} {fr : Frame P} {fn : String} {i : Nat}
    {f : Fn T K} {b : BodyView T} {site : CallSite} {callee : Boundary T K} {store : Store} {evs : List RowEvent}
    {ctl : Control P} {args : List (String × Held)} (run : RunningFrame c env m s st fr)
    (at_ : r.site fr.point = some (fn, i)) (hf : prog.fn? fn = some f) (hb : f.body = some b)
    (call : (b.node i).callSite? = some site) (resolved : boundaryOf prog site.callee = some callee)
    (ran : execRow st.reach (Code.rowAt c fr.point fr.act) m.store [] = .ok store evs ctl)
    (passed : ctl.passed = some args) (authority : CallWrites r m fr fn i site callee) :
    ArgumentsApart r m fr fn i site callee args := by
  refine ⟨comparedPathsApartAt accepted paths cells written answers held targets rows ranges run at_ hf hb call
    resolved authority, ?_⟩
  intro k move place offsets v bits signed z arg value e _ n q l t last res end_
  exact values s st fr fn i f b site store evs ctl args run at_ hf hb call ran passed k move place offsets v
    bits signed z arg value _ q l t last res end_

theorem argumentsApart {T K C P : Type} [DecidableEq T] [TypeSys T] [ContractReads K] [Code C P] [PointReading P] {prog : Prog T K}
    {c : C} {r : Realization T P} {env : Env} {m : Machine P} (accepted : Accepted prog r.states)
    (realized : RealizesCalls c env prog r) (paths : PathsResolveByStep prog r)
    (cells : ∀ fn i, LawfulCells (r.states fn i).tc) (written : ∀ f ∈ prog, f.boundary.NamesNoSummary)
    (answers : AnswersHoldAt c env r m) (held : ReferencesHeldAt c env m) (targets : CoverTargetsHeldAt c env prog r m)
    (rows : RowApartHoldsAt c env prog r m) (ranges : RowRangesApartHoldsAt c env prog r m) {s : StrandId}
    {st : Strand P} {fr : Frame P} {fn : String} {i : Nat}
    {f : Fn T K} {b : BodyView T} {site : CallSite} {callee : Boundary T K} {store : Store} {evs : List RowEvent}
    {ctl : Control P} {args : List (String × Held)} (run : RunningFrame c env m s st fr)
    (at_ : r.site fr.point = some (fn, i)) (hf : prog.fn? fn = some f) (hb : f.body = some b)
    (call : (b.node i).callSite? = some site) (resolved : boundaryOf prog site.callee = some callee)
    (ran : execRow st.reach (Code.rowAt c fr.point fr.act) m.store [] = .ok store evs ctl)
    (passed : ctl.passed = some args) (authority : CallWrites r m fr fn i site callee) :
    ArgumentsApart r m fr fn i site callee args :=
  argumentsApartAt accepted (realized.2.2 m) paths cells written answers held targets rows ranges run
    at_ hf hb call resolved ran passed authority

end CallProof
end Kernel
