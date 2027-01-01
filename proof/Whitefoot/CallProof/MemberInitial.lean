module

public import Whitefoot.CallProof.MemberClimb
public import Whitefoot.CallProof.MemberWalk
public import Whitefoot.CallProof.MemberStart

/-! # Parameter selections across the installation of a member [PAR-1] -/

@[expose] public section


namespace Kernel.CallProof

attribute [local instance] PointReading.own
set_option allowUnsafeReducibility true
attribute [local reducible] Frame.readAct

open Joins RowComparison

variable {T K : Type} [DecidableEq T] [TypeSys T] [ContractReads K]
  {prog : Prog T K} {c : Started SiteCode} {env : Env} {r : Realization T SourcePt}
  {ms : Nat → Machine SourcePt} {p t j : Nat} {st : Strand SourcePt} {g : Frame SourcePt}
  {members : List (SourcePt × List (String × Held))} {cells : List Cell} {next : SourcePt}
  {y : StrandId} {k : MemberKey}

/-- No binding of a member or its descendants has an activation
already allocated when the group starts. -/
theorem MemberLaunch.not_old (L : MemberLaunch c env ms p j st g members cells next y k)
    {d : ActId} (old : FrameStep.Allocated (ms j) d) (name : String) :
    ¬ OwnRoot y (.binding d name) := by
  intro own
  have pre := List.isPrefixOf_iff_prefix.mp (show y.isPrefixOf d.1 = true from own)
  rw [L.id] at pre
  have := old.2 _ _ pre
  omega

/-- The launch row leaves every old binding and every non-binding
root alone. This includes all bindings a parameter can refer to. -/
theorem MemberLaunch.initial (L : MemberLaunch c env ms p j st g members cells next y k)
    {R : Root} (old : ∀ d name, R = .binding d name → FrameStep.Allocated (ms j) d) :
    (ms j).store.root? R = (ms (j + 1)).store.root? R := by
  let w : Place := ⟨R, []⟩
  have same := L.installed.agrees w (by
    intro i _ name eq
    have used := (old _ name eq).2
    have := used g.origin (((ms j).counts g.origin).started + i) (List.prefix_refl _)
    omega)
  have get := same.2 w (ov_covers_refl w)
  simpa only [Store.get?, w] using get

/-- The argument is read in the starter's activation. The installation
may introduce copies, but no referent is one of their bindings. -/
theorem RowPremises.initial_argument (R : RowPremises prog c r env ms p)
    (rows : RowsStayLocalIn c env (ms p))
    (L : MemberLaunch c env ms p j st g members cells next y k)
    {x : String} {u : Sel} (hu : rootSel (ms (j + 1)).store (y, 0) (.refParam x) = some u) :
    rootSel (ms j).store g.act (.refParam x) = some u ∧
      u.RootsIn (fun w => ∀ d name, w = .binding d name → FrameStep.Allocated (ms j) d) := by
  obtain ⟨_, _, _, _, at_, _, node⟩ := L.node R.laid R.paths R.run
  have start := R.refs.members _ _ _ _ _ _ _ _ _ x u L.begins.begins L.begins.lt at_ node hu
  obtain ⟨reach, _, look, _, _, _, frames⟩ := L.begins.begins.running
  exact ⟨start, start_old reach
    (MemberRestriction.localRows (R.run.reaches (Nat.le_of_lt L.begins.lt) (Nat.le_refl _)) rows)
    (List.mem_of_find?_eq_some look) (head_framed frames) start⟩

/-- A current read witness already identifies the parameter for the
sibling comparison, before any claim about the first store's contents. -/
theorem RowPremises.current_refers (R : RowPremises prog c r env ms p)
    (L : MemberLaunch c env ms p j st g members cells next y k)
    (tp : t ≤ p) {d : Place} (nf : d.root.isFrozen = false) (hit : CurrentEntry prog c env r ms t (y, 0) d) :
    RefersTo (ms (j + 1)).store (y, 0) d.root := by
  obtain ⟨q, _, _, fr, _, _, _, _, qt, run, first, at_, en, he, cov⟩ := hit
  have qp := Nat.le_trans qt tp
  obtain ⟨_, _, E⟩ := R.entry qp run at_ he
  obtain ⟨u, hu, roots⟩ := entry_root E nf cov
  rw [rootSel_recall] at hu
  exact R.refers_same qp L.begins.lt (first ▸ running_has run) L.begins.begins.begun ⟨en.root, u, hu, roots⟩

/-- Run the node's steps with its own offsets and captured target, in
the store just before launch. The root binding itself belongs to the
starter. A summary's suffix uses the target, never a new lookup of its
offsets. -/
theorem RowPremises.initial_walk (R : RowPremises prog c r env ms p)
    (rows : RowsStayLocalIn c env (ms p))
    (L : MemberLaunch c env ms p j st g members cells next y k)
    {q : Nat} {s : StrandId} {z : Strand SourcePt} {fr : Frame SourcePt}
    {fn : String} {i : Nat} {f : Fn T K} {b : BodyView T}
    (qp : q ≤ p) (run : RunningFrame c env (ms q) s z fr)
    (first : fr.act = (y, 0)) (at_ : AtNode prog r fr.point fn i f b)
    {a : CodePath} {whole l : Loc T} (named : NamedPath prog f b i a) {x : String}
    (root : a.root = .refParam x) (res : (r.states fn i).resolve a = some whole)
    (route : Route (r.states fn i).tc whole l)
    (held : whole.heldAt (r.states fn i).tc (r.val (ms q) fr) (ms q).store fr.act (r.targets (ms q) fr) = true)
    (target : whole.targetHeld (r.states fn i).tc (r.val (ms q) fr) (ms q).store fr.act (r.targets (ms q) fr) = true)
    {sel : Sel} (selected : l.duringCall.select (r.states fn i).tc (r.val (ms q) fr) (ms (j + 1)).store
      fr.act (r.targets (ms q) fr) = some sel) :
    l.duringCall.select (r.states fn i).tc (r.val (ms q) fr) (ms j).store g.act (r.targets (ms q) fr) = some sel := by
  have known := route.root.trans ((R.paths.rooted fn i a whole res).trans root)
  have plain := route.plain (R.parts fn f b i a whole at_.fn at_.body named res).1
  have live : (ms (j + 1)).hasFrame fr.act := first.symm ▸ L.begins.begins.begun
  have same := referent_congr (R.same_entry qp L.begins.lt (running_has run) live x)
  have frozen : ∀ o, (ms (j + 1)).store.root? (.frozen o) = (ms j).store.root? (.frozen o) :=
    fun _ => (L.initial (fun _ _ eq => by cases eq)).symm
  have init : ∀ u, rootSel (ms (j + 1)).store fr.act (.refParam x) = some u →
      rootSel (ms j).store g.act (.refParam x) = some u ∧
      u.RootsIn (fun w => (ms (j + 1)).store.root? w = (ms j).store.root? w) := by
    intro u hu
    rw [first] at hu
    obtain ⟨start, old⟩ := R.initial_argument rows L hu
    exact ⟨start, roots_imp old fun _ h => (L.initial h).symm⟩
  cases l with
  | path path =>
    change path.root = _ at known
    let steps := stepsDuringCall path.steps
    let walk := fun S => steps.foldl (ovStep (r.states fn i).tc (r.val (ms q) fr) S)
    change walk (ms (j + 1)).store (rootSel (ms (j + 1)).store fr.act path.root) = some sel at selected
    change walk (ms j).store (rootSel (ms j).store g.act path.root) = some sel
    rw [known] at selected ⊢
    cases hu : rootSel (ms (j + 1)).store fr.act (.refParam x) with
    | none =>
      rw [hu] at selected
      unfold walk at selected
      rw [walk_sees.foldl_none] at selected
      cases selected
    | some u =>
      rw [(init u hu).1, ← hu]
      exact (walk_roots_same (ss := steps) (start := rootSel (ms (j + 1)).store fr.act (.refParam x))
        (tc := (r.states fn i).tc) (val := r.val (ms q) fr) (S := (ms (j + 1)).store) (E := (ms j).store)
        (deref_during plain) frozen (fun v hv => (init v hv).2)).symm.trans selected
  | cover anchor key suffix m =>
    change anchor.root = _ at known
    refine (walk_roots_same (ss := stepsDuringCall suffix) (start := r.targets (ms q) fr key)
      (tc := (r.states fn i).tc) (val := r.val (ms q) fr) (S := (ms (j + 1)).store) (E := (ms j).store)
      (deref_during (fun h => plain (List.mem_append_right _ h))) frozen ?_).symm.trans selected
    intro u hu
    obtain ⟨v, hv, below⟩ := route.captured held target hu
    change rootSel _ _ anchor.root = _ at hv
    rw [known] at hv
    refine roots_imp (below _ (init v (same.trans hv)).2) ?_
    intro R imp
    cases R with
    | frozen o => exact frozen o
    | _ => exact imp rfl

end Kernel.CallProof
