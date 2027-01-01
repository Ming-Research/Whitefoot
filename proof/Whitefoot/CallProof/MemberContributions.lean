module

public import Whitefoot.CallProof.MemberWindow
public import Whitefoot.CallProof.MemberCuts
public import Whitefoot.CallProof.MemberHit

/-! # Reading the contributing paths of a single member node -/

@[expose] public section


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

/-- Bounds, shapes, target and length names of this route at entry.
The selection may have no elements. -/
structure RouteAtStart (prog : Prog T K) (r : Realization T SourcePt)
    (view : LaunchReading SourcePt Q T) (ms : Nat → Machine SourcePt) (j q : Nat)
    (g fr : Frame SourcePt) (index : Nat) (fn : String) (i : Nat) (b : BodyView T)
    (arg : String) (whole l : Loc T) : Prop where
  held : whole.duringCall.heldAt (r.states fn i).tc (r.val (ms q) fr) (ms (j + 1)).store fr.act
      (r.targets (ms q) fr) = true
  target : whole.duringCall.targetHeld (r.states fn i).tc (r.val (ms q) fr) (ms (j + 1)).store fr.act
      (r.targets (ms q) fr) = true
  selected : ∃ actual, whole.duringCall.select (r.states fn i).tc (r.val (ms q) fr) (ms (j + 1)).store fr.act
      (r.targets (ms q) fr) = some actual
  lengths : ∀ h step, (walkSteps l)[h]? = some step →
      ((∃ ty off, step = .page ty off) ∨ (∃ ty part, step = .part ty part)) →
      PlainSteps (walkCut l h).allSteps ∧ .deref ∉ (walkCut l h).allSteps ∧
      (walkCut l h).targetHeld (r.states fn i).tc (r.val (ms q) fr) (ms (j + 1)).store fr.act
        (r.targets (ms q) fr) = true ∧
      ∃ Y other, ContributionAt prog r view ms j q g fr index fn i b Y arg other ∧
        NamesBoundary (walkCut l h) other

/-- The bases for a path and its words use one successful selection
at member entry. The companion is another contribution of the same
node and is needed only for the two length-dependent steps. -/
theorem MemberInputs.cutGrounds (I : MemberInputs c env r J view ms p)
    (R : RowPremises prog c r env ms p) (L : MemberLaunch c env ms p j st g members cells next y k)
    {s : StrandId} {z : Strand SourcePt} {f : Fn T K}
    (passed : PassedTo c env r ms p (y, 0) t a.place)
    (refers : RefersTo (ms (j + 1)).store (y, 0) a.place.root)
    (qp : q ≤ p) (run : RunningFrame c env (ms q) s z fr) (first : fr.act = (y, 0))
    (at_ : AtNode prog r fr.point fn i f b)
    (C : ContributionAt prog r view ms j q g fr k.index fn i b X arg whole)
    (route : Route (r.states fn i).tc whole l)
    (start : RouteAtStart prog r view ms j q g fr k.index fn i b arg whole l)
    {later : Store} {write : Bool}
    (hit : Hit (r.states fn i).tc (r.val (ms q) fr) ((ms q).store.recall later fr.act)
      fr.act (r.targets (ms q) fr) write a.place l.duringCall) :
    CutGrounds view ms p j g y k a.place (r.states fn i).tc (r.val (ms q) fr)
      (walkBase (ms q).store fr.act (r.targets (ms q) fr) l) (walkSteps l) := by
  obtain ⟨held, target, ⟨actual, selected⟩, lengths⟩ := start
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
    obtain ⟨lastSel, lastHit, over⟩ := hit
    have nd : .deref ∉ walkSteps l := by
      have plain := route.plain (R.parts fn f b i X.path whole at_.fn at_.body (C.named f) C.resolved).1
      cases l with
      | path => exact deref_during plain
      | cover => exact deref_during (fun h => plain (List.mem_append_right _ h))
    have laterWalk : (walkSteps l).foldl (ovStep (r.states fn i).tc (r.val (ms q) fr)
        ((ms q).store.recall later fr.act))
        (walkBase (ms (j + 1)).store fr.act (r.targets (ms q) fr) l) = some lastSel := by
      rw [same]
      cases l with
      | cover => exact lastHit
      | path path =>
        simp only [walkBase]
        rw [← rootSel_recall (ms q).store later fr.act path.root]
        exact lastHit
    have nc := no_cross passed.unfrozen nd laterWalk (over_accessed over)
    have nf := (ov_frozen_covers covers).symm.trans passed.unfrozen
    rcases route with rfl | word
    · exact listed.base together (.inl rfl) held target selected before
        (cut_ordinary (actual := actual) nd nc nf cut (walk_selected selected)) here cut
    · obtain ⟨p, early⟩ := Route.word_start word held target selected nd laterWalk
      have launchWord := R.initial_walk I.rows L qp run first at_ (C.named f) C.root C.resolved
        (.inr word) C.held C.target early
      obtain ⟨wl, mem, ws, seen, agree⟩ := together.words l word _ launchWord
      obtain ⟨z, hz, eq⟩ := agree.point (write := false) (z := p) (List.mem_singleton.mpr rfl)
      have coversWord := cut_storage (sel := .one p) nd cut (walk_selected early)
        (cut_ordinary (actual := .one p) nd nc nf cut (walk_selected early))
      exact ⟨_, listed.mem, listed.external, _, _, _, _, listed.resolved, listed.named,
        listed.value, listed.stands, listed.selected,
        .inr ⟨p, (listed.word mem ⟨ws, seen, z, hz, eq.symm⟩).1, coversWord⟩⟩
  · intro needs
    obtain ⟨plain, nd, valid, _, _, D, names⟩ := lengths h step here needs
    have root := (ov_covers_iff.mp covers).1
    refine D.reading.length (S := (ms (j + 1)).store) (act := fr.act) ?_ ?_ cut names plain nd valid ?_
    · rw [← root]
      exact I.external R L passed refers
    · rw [← root]
      rcases passed.kind with ⟨_, _, eq⟩ | ⟨_, eq⟩ <;> rw [eq] <;> rfl
    · intro x chosen
      exact R.initial_walk I.rows L qp run first at_ (D.named f) D.root D.resolved
        (.inl rfl) D.held D.target chosen

/-- Use the current read on the way up, then the actual mode once
the row proof returns. Only the physical event drives the history. -/
theorem MemberInputs.listed_contribution (I : MemberInputs c env r J view ms p)
    (R : RowPremises prog c r env ms p) {before last} (cut : TraceCut (ms p) before last)
    {s : StrandId} {n : Nat} {x : ActId}
    (lt : t < p) (made : MadeAt ms t n s x a) (named : ¬ OwnRelease (ms t) s a)
    (history : EarlierWrites prog c r env ms p t n (Layers c env view ms p))
    (L : MemberLaunch c env ms p j st g members cells next y k) (ys : y <+: s)
    (fresh : FreshIn ms j t n y a) (outer : OuterReads c env view ms p t y a)
    (from_ : BegunFrom c env ms p (y, 0) x) (passed : PassedTo c env r ms p (y, 0) t a.place)
    (refers : RefersTo (ms (j + 1)).store (y, 0) a.place.root)
    (free : ¬ Race (ms j).trace)
    {s' : StrandId} {z : Strand SourcePt} {f : Fn T K}
    {u : Nat} (qu : q ≤ u) (ut : u ≤ t) (run : RunningFrame c env (ms q) s' z fr) (live : (ms u).hasFrame fr.act)
    (first : fr.act = (y, 0)) (at_ : AtNode prog r fr.point fn i f b)
    (C : ContributionAt prog r view ms j q g fr k.index fn i b X arg whole)
    (start : RouteAtStart prog r view ms j q g fr k.index fn i b arg whole l)
    {d : Access} (same : d.place = a.place) (mode : d.writes = true → X.write = true)
    (route : l = whole ∨ d.writes = false ∧ l ∈ whole.positionReads (r.states fn i).tc)
    (hit : Hit (r.states fn i).tc (r.val (ms q) fr) ((ms q).store.recall (ms u).store fr.act)
      fr.act (r.targets (ms q) fr) d.writes a.place l.duringCall) :
    ListedAt view.views (launchDenotes view) (ms p) (ms j) g y k d := by
  have path : Route (r.states fn i).tc whole l := route.imp_right And.right
  have tp := Nat.le_of_lt lt
  have grounds := I.cutGrounds (a := a) R L passed refers (Nat.le_trans qu (Nat.le_trans ut tp)) run first at_ C path start hit
  have found := I.member_hit R cut lt made named history L ys fresh outer from_ passed refers free
    qu ut run live first at_ (C.named f) C.root C.resolved path C.held C.target grounds hit
  obtain ⟨_, _, _, _, _, listed, ordinary, writes, together⟩ := C.reading
  refine listed.of_hit together ?_ ordinary ?_ (fun w => writes (mode w)) route ?_
  · rw [same]
    exact I.external R L passed refers
  · rw [same]
    rcases passed.kind with ⟨_, _, eq⟩ | ⟨_, eq⟩ <;> rw [eq] <;> rfl
  · rw [same]
    exact found

end Kernel.CallProof
