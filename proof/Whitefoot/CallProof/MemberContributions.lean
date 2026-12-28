import Whitefoot.CallProof.MemberWindow

/-! # Reading the contributing paths of a single member node -/

namespace Kernel.CallProof

variable {T K Q : Type} [DecidableEq T] [TypeSys T] [ContractReads K]
  {prog : Prog T K} {c : Started SiteCode} {env : Env} {r : Realization T SourcePt}
  {J : Judges Q} {view : LaunchReading SourcePt Q T}
  {ms : Nat → Machine SourcePt} {p t j q : Nat} {st : Strand SourcePt} {g fr : Frame SourcePt}
  {members : List (SourcePt × List (String × Held))} {cells : List Cell} {next : SourcePt}
  {y : StrandId} {k : MemberKey} {a : Access} {fn : String} {i : Nat} {b : BodyView T}
  {whole l : Loc T} {arg : String} {X : PathAccess}

/-- Local information for a resolved reference contribution. It refers
to no trace event. Keep offsets and targets of the contributing node,
even when the frame waits while a nested call runs. -/
structure ContributionAt (prog : Prog T K) (r : Realization T SourcePt)
    (view : LaunchReading SourcePt Q T) (ms : Nat → Machine SourcePt) (j q : Nat)
    (g fr : Frame SourcePt) (index : Nat) (fn : String) (i : Nat) (b : BodyView T)
    (X : PathAccess) (arg : String) (whole : Loc T) : Prop where
  mem : X ∈ nodeContributes prog b i
  root : X.path.root = .refParam arg
  resolved : (r.states fn i).resolve X.path = some whole
  held : whole.heldAt (r.states fn i).tc (r.val (ms q) fr) (ms q).store fr.act (r.targets (ms q) fr) = true
  target : whole.targetHeld (r.states fn i).tc (r.val (ms q) fr) (ms q).store fr.act (r.targets (ms q) fr) = true
  reading : ContributionReading view (ms j) g index (r.states fn i).tc (r.val (ms q) fr) (r.targets (ms q) fr)
    whole X.write

omit [TypeSys T] in
theorem ContributionAt.named (C : ContributionAt prog r view ms j q g fr k.index fn i b X arg whole)
    (f : Fn T K) : NamedPath prog f b i X.path :=
  .inr ⟨X, C.mem, ⟨arg, C.root⟩, X.path.steps.length, by simp [CodePath.upTo]⟩

/-- The bases for a path and its words use one successful selection
at member entry. The companion is another contribution of the same
node and is needed only for the two length-dependent steps. -/
theorem MemberInputs.cutGrounds (I : MemberInputs c env r J view ms p)
    (R : RowPremises prog c r env ms p) (L : MemberLaunch c env ms p j st g members cells next y k)
    {s : StrandId} {z : Strand SourcePt} {f : Fn T K}
    (tp : t ≤ p) (passed : PassedTo c env r ms p (y, 0) t a.place)
    (entry : CurrentEntry prog c env r ms t (y, 0) a.place)
    (qp : q ≤ p) (run : RunningFrame c env (ms q) s z fr) (first : fr.act = (y, 0))
    (at_ : AtNode prog r fr.point fn i f b)
    (C : ContributionAt prog r view ms j q g fr k.index fn i b X arg whole)
    (route : Route (r.states fn i).tc whole l)
    (held : whole.duringCall.heldAt (r.states fn i).tc (r.val (ms q) fr) (ms (j + 1)).store fr.act
      (r.targets (ms q) fr) = true)
    (target : whole.duringCall.targetHeld (r.states fn i).tc (r.val (ms q) fr) (ms (j + 1)).store fr.act
      (r.targets (ms q) fr) = true)
    {actual : Sel}
    (selected : whole.duringCall.select (r.states fn i).tc (r.val (ms q) fr) (ms (j + 1)).store fr.act
      (r.targets (ms q) fr) = some actual)
    (lengths : ∀ h step, (walkSteps l)[h]? = some step →
      ((∃ ty off, step = .page ty off) ∨ (∃ ty part, step = .part ty part)) →
      PlainSteps (walkCut l h).allSteps ∧ .deref ∉ (walkCut l h).allSteps ∧
      (walkCut l h).targetHeld (r.states fn i).tc (r.val (ms q) fr) (ms (j + 1)).store fr.act
        (r.targets (ms q) fr) = true ∧
      ∃ Y other, ContributionAt prog r view ms j q g fr k.index fn i b Y arg other ∧
        NamesBoundary (walkCut l h) other) :
    CutGrounds view ms p j g y k a.place (r.states fn i).tc (r.val (ms q) fr)
      (walkBase (ms q).store fr.act (r.targets (ms q) fr) l) (walkSteps l) := by
  have live : (ms (j + 1)).hasFrame fr.act := first.symm ▸ L.begins.begins.begun
  have same : walkBase (ms (j + 1)).store fr.act (r.targets (ms q) fr) l =
      walkBase (ms q).store fr.act (r.targets (ms q) fr) l := by
    have root := route.root.trans ((R.paths.rooted fn i _ _ C.resolved).trans C.root)
    cases l with
    | cover => rfl
    | path path =>
      change path.root = _ at root
      simp only [walkBase, root]
      exact referent_congr (R.same_entry qp L.begins.lt (running_has run) live arg)
  rw [← same]
  intro h step w here covers cut
  constructor
  · obtain ⟨_, _, _, _, _, listed, _, _, together⟩ := C.reading
    have before := R.initial_walk I.rows L qp run first at_ (C.named f) C.root C.resolved
      (.inl rfl) C.held C.target selected
    exact listed.base together route held target selected before here cut
  · intro needs
    obtain ⟨plain, nd, valid, _, _, D, names⟩ := lengths h step here needs
    have root := (ov_covers_iff.mp covers).1
    refine D.reading.length (S := (ms (j + 1)).store) (act := fr.act) ?_ ?_ cut names plain nd valid ?_
    · rw [← root]
      exact I.external R L passed (R.current_refers L tp entry)
    · rw [← root]
      rcases passed.kind with ⟨_, _, eq⟩ | ⟨_, eq⟩ <;> rw [eq] <;> rfl
    · intro x chosen
      exact R.initial_walk I.rows L qp run first at_ (D.named f) D.root D.resolved
        (.inl rfl) D.held D.target chosen

end Kernel.CallProof
