module

public import Whitefoot.CallProof.MemberInitial
public import Whitefoot.CallProof.MemberLengths
public import Whitefoot.CallProof.MemberReleases

/-! # Declared accesses of calls in mixed launches [PAR-1, OWN-7] -/

@[expose] public section


namespace Kernel.CallProof

attribute [local instance] PointReading.own
attribute [-instance] instPointReadingSourcePt
set_option allowUnsafeReducibility true
attribute [local reducible] Frame.readAct

open Joins RowComparison

variable {T K Q : Type}

private theorem renamed_steps {v u : Valuation} {side : Sym → Sym} {ts : List (StepR T)}
    (same : ∀ i ∈ ts.flatMap StepR.syms, u (side i) = v i) :
    SameShapes ts (ts.map (StepR.mapSyms side)) ∧ SamePositions v u ts (ts.map (StepR.mapSyms side)) := by
  induction ts with
  | nil => exact ⟨rfl, rfl⟩
  | cons t ts ih =>
    have here : ∀ i ∈ t.syms, u (side i) = v i := fun i h =>
      same i (by rw [List.flatMap_cons]; exact List.mem_append_left _ h)
    obtain ⟨shape, positions⟩ := ih fun i h =>
      same i (by rw [List.flatMap_cons]; exact List.mem_append_right _ h)
    have one : (t.mapSyms side).shape = t.shape := by cases t <;> rfl
    have syms : (t.mapSyms side).syms = t.syms.map side := by cases t <;> rfl
    have values : (t.mapSyms side).syms.map u = t.syms.map v := by
      rw [syms, List.map_map]
      exact List.map_congr_left here
    unfold SameShapes at shape
    unfold SamePositions at positions
    constructor
    · simp only [SameShapes, List.map_cons, one, shape]
    · simp only [SamePositions, List.map_cons, values, positions]

private theorem renamed_location {v u : Valuation} {side : Sym → Sym} {l : Loc T}
    (tg : Nat × String → Option Sel) (same : ∀ i ∈ l.syms, u (side i) = v i) :
    l.ReadsAs v u tg tg (l.mapSyms side) := by
  cases l with
  | path p => exact ⟨rfl, renamed_steps (ts := p.steps) same⟩
  | cover a t ss m =>
    exact ⟨⟨rfl, renamed_steps (ts := a.steps) (side := side) fun i h =>
      same i (List.mem_append_left _ h)⟩, rfl,
      renamed_steps (ts := ss) (side := side) fun i h => same i (List.mem_append_right _ h)⟩

variable [DecidableEq T] [TypeSys T] [ContractReads K]
  {prog : Prog T K} {c : Started SiteCode} {env : Env} {r : Realization T SourcePt}
  {J : Judges Q} {view : LaunchReading SourcePt Q T} {e : EntryCall T}
  {ms : Nat → Machine SourcePt} {p n j : Nat} {st : Strand SourcePt} {g : Frame SourcePt}
  {members : List (SourcePt × List (String × Held))} {cells : List Cell} {next : SourcePt}
  {y z : StrandId} {k l : MemberKey} {w : Place}

/-- The source reader relates a node occurrence to its own member's
entry, even when evaluating the entry would select no element. -/
def ContributionsAt (prog : Prog T K) (c : Started SiteCode) (env : Env) (r : Realization T SourcePt)
    (view : LaunchReading SourcePt Q T) (ms : Nat → Machine SourcePt) (n : Nat) : Prop :=
  ∀ j st g members cells next y k, MemberLaunch c env ms n j st g members cells next y k →
    ∀ t s actor fr fn i f b x name loc, j < t → t ≤ n → RunningFrame c env (ms t) s actor fr →
    LaunchOnly prog r c env ms n (y, 0) fr.act → AtNode prog r fr.point fn i f b →
    x ∈ nodeContributes prog b i → x.path.root = .refParam name → (r.states fn i).resolve x.path = some loc →
    ∃ a ∈ ((view.views g.point).member k.index).accesses, ∃ q loc' v, a.own = false ∧ a.use.cell? = none ∧
      (x.write = true → a.use.writes = true) ∧ a.place = some q ∧ view.loc g.point q = some loc' ∧
      view.value (ms j) g k.index q v ∧ loc.ReadsAs (r.val (ms t) fr) v (r.targets (ms t) fr) (view.targets (ms j) g) loc'

/-- A site answers for the two paths it compares. Discard every
other apart answer before interpreting the comparison in the row. -/
def onlyPair (ans : Query T → Bool) (ps : RPlace T × RPlace T) : Query T → Bool
  | .apart x y => decide ((x, y) = ps) && ans (.apart x y)
  | x => ans x

omit [TypeSys T] in
private theorem judge_pair {tc : TypeCells T} {ans : Query T → Bool} (a d : Loc T) :
    judgeLoc tc (onlyPair ans (comparedPaths a d)) a d = judgeLoc tc ans a d := by
  have steps : ∀ ps base as bs same, judgeSteps tc (onlyPair ans ps) base as bs same =
      judgeSteps tc ans base as bs same := by
    intro ps base as bs same
    have eq : noApart (onlyPair ans ps) = noApart ans := by funext x; cases x <;> rfl
    rw [← noApart_steps, eq, noApart_steps]
  have check : ∀ x y, judge tc (onlyPair ans (x, y)) x y = judge tc ans x y := by
    intro x y
    unfold judge
    rw [steps]
    simp [onlyPair]
  have before : ∀ x y : RPlace T, separatedBefore tc (onlyPair ans
      (x.take (min x.steps.length y.steps.length), y.take (min x.steps.length y.steps.length))) x y =
        separatedBefore tc ans x y := by
    intro x y
    simp only [separatedBefore, check]
  match a, d with
  | .path x, .path y => exact check x y
  | .path x, .cover y _ _ _ | .cover y _ _ _, .path x =>
    exact congrArg (fun yes : Bool => if yes = true then PathVerdict.disjoint else .overlap) (before y x)
  | .cover x t ss m, .cover y u ts m' =>
    have one := steps (comparedPaths (.cover x t ss m) (.cover y u ts m')) x ss ts true
    have two := before x y
    show (if (t == u) = true then
        judgeSteps tc (onlyPair ans (comparedPaths (.cover x t ss m) (.cover y u ts m'))) x ss ts true
      else if separatedBefore tc (onlyPair ans (x.take (min x.steps.length y.steps.length),
          y.take (min x.steps.length y.steps.length))) x y = true then PathVerdict.disjoint else .overlap) =
      (if (t == u) = true then judgeSteps tc ans x ss ts true
        else if separatedBefore tc ans x y = true then PathVerdict.disjoint else .overlap)
    rw [one, two]

/-- The joining valuation preserves positions used by the enclosing
row. Only its reference comparisons come from the row. The other
answers are read at the launch, with the two members' own offsets. -/
def ComparisonAt (prog : Prog T K) (r : Realization T SourcePt) (J : Judges Q)
    (view : LaunchReading SourcePt Q T) (m : Machine SourcePt) (g : Frame SourcePt) : Prop :=
  ∀ fn i f b, AtNode prog r g.point fn i f b → ∀ p q ask a d v v',
    view.Compared J m g p q ask a d v v' →
    let val := view.joined p q v v'
    let o := r.states fn i
    let ans := view.answers g.point ask p q
    view.cells g.point = o.tc ∧
    (∀ x : Query T, x.isApart = false → ans x = true → view.Holds m g val x → x.holds o.tc val m.store g.act = true) ∧
    (let ps := comparedPaths (a.mapSyms (view.side p q false)) (d.mapSyms (view.side p q true))
     ans (.apart ps.1 ps.2) = true → rowApart f.boundary o ps.1 ps.2 = true) ∧
    ∀ mode cv name ts, (mode, cv) ∈ comparedCovers f.boundary → cv.root = .refParam name →
      o.resolve cv = some (.path ⟨.refParam name, ts⟩) → SamePositions val (r.val m g) ts ts

/-- A reference contribution retains the base even with no selected slot. -/
structure DeclaredTouch (view : LaunchReading SourcePt Q T) (m : Machine SourcePt) (g : Frame SourcePt)
    (k : MemberKey) (mode : Bool) (tc : TypeCells T) (now : Store) (b : Boundary T K) (w : Place)
    (a : FootAccess Q) (q : Q) (loc : Loc T) (v : Valuation) : Prop where
  listed : a ∈ ((view.views g.point).member k.index).accesses
  external : a.own = false
  ordinary : a.use.cell? = none
  writes : mode = true → a.use.writes = true
  place : a.place = some q
  resolved : view.loc g.point q = some loc
  value : view.value m g k.index q v
  named : ∀ x, loc.known.root = .refParam x → b.RowNames x
  touches : LocTouches mode tc v now g.act (view.targets m g) loc w

theorem Setting.pending (H : Setting prog c r env e ms n)
    (rows : RowsStayLocalIn c env (ms n)) (listed : ContributionsAt prog c env r view ms n)
    (L : MemberLaunch c env ms n j st g members cells next y k)
    {gn h gf gb} (at₀ : AtNode prog r g.point gn h gf gb) (node : (gb.node h).callSite? = none)
    {mode t s actor fr fn i f b x name}
    (A : MemberAccess mode prog r c env ms n y w t s actor fr fn i f b x name) :
    (∀ d id, w.root = .binding d id → FrameStep.Allocated (ms j) d) ∧
    ∃ a q loc v, DeclaredTouch view (ms j) g k mode (r.states gn h).tc
      ((ms j).store.recall (ms n).store g.act) gf.boundary w a q loc v := by
  obtain ⟨le, run, chain, used, at', bound, mem, write, root, touches⟩ := A
  have after := begun_later H.run L.begins.begins L.begins.lt chain.begun le (running_allocated run)
  obtain ⟨rfl, same⟩ := chain.referents H L.begins at₀ node used t s actor fr fn i f b le run rfl at'
  obtain rfl : gf = f := Option.some.inj (at₀.fn.symm.trans at'.fn)
  obtain rfl : gb = b := Option.some.inj (at₀.body.symm.trans at'.body)
  obtain ⟨en, he, named, _⟩ := stated_by_row (accepted_row H.laid.accepted at₀.fn at₀.body) bound mem root
  have refs := fun v => same_referents same _ _ name v (row_cover he) (congrArg SRoot.refParam named)
  obtain ⟨v, hv, roots⟩ := touch_root (H.paths.rooted gn i x.path) touches
  rw [root] at hv
  have first := (refs v hv).1
  rw [rootSel_recall] at first
  obtain ⟨reach, _, look, _, _, _, frames⟩ := L.begins.begins.running
  refine ⟨roots _ (start_old reach (MemberRestriction.localRows
    (H.run.reaches (Nat.le_of_lt L.begins.lt) (Nat.le_refl _)) rows)
    (List.mem_of_find?_eq_some look) (head_framed frames) first), ?_⟩
  obtain ⟨loc, res, touch⟩ := touches
  obtain ⟨a, ha, q, loc', val, external, ordinary, writes, place, resolved, value, reads⟩ :=
    listed _ _ _ _ _ _ _ _ L t s actor fr gn i gf gb x name loc after le run chain at' mem root res
  have src := (H.paths.rooted _ _ _ _ res).trans root
  have dst := (reads_root reads).symm.trans src
  refine ⟨a, q, loc', val, ha, external, ordinary, fun yes => writes (write yes), place, resolved, value,
    ?_, ?_⟩
  · intro x hx
    obtain rfl := SRoot.refParam.inj (dst.symm.trans hx)
    exact ⟨en, he, named⟩
  rw [← H.paths.cells gn i gn h]
  exact touch.alike reads (by rw [src, dst]; exact refs)

omit [TypeSys T] [ContractReads K] in
private theorem renamed_touch {mode : Bool} {tc : TypeCells T} {v u : Valuation} {side : Sym → Sym}
    {S : Store} {act : ActId} {tg : Nat × String → Option Sel} {loc : Loc T}
    (touch : LocTouches mode tc v S act tg loc w)
    (same : ∀ i ∈ loc.syms, u (side i) = v i) :
    LocTouches mode tc u S act tg (loc.mapSyms side) w := by
  have reads := renamed_location tg same
  refine touch.alike reads ?_
  intro x hx
  rw [← reads_root reads]
  exact ⟨hx, fun _ _ => rfl, fun _ _ => rfl⟩

/-- Use the order chosen by the certificate. Both locations may have only
a prefix that selects. No standing hypothesis for the suffix is used. -/
private theorem compared_touches (H : Setting prog c r env e ms n)
    (L : MemberLaunch c env ms n j st g members cells next y k)
    {fn i f b} (at_ : AtNode prog r g.point fn i f b) (reached : i ∈ reachableVertices b)
    (used : InUse c env ms n (y, 0))
    (held : heldWellFormed ((ms j).store.recall (ms n).store g.act) g.act = true)
    (facts : LaunchFactsHoldAt J view (ms j) g) (sep : SeparatesAt J view g.point)
    (align : ComparisonAt prog r J view (ms j) g)
    {a d q q' loc loc' v v' mode mode' ask}
    (A : DeclaredTouch view (ms j) g k mode (r.states fn i).tc
      ((ms j).store.recall (ms n).store g.act) f.boundary w a q loc v)
    (B : DeclaredTouch view (ms j) g l mode' (r.states fn i).tc
      ((ms j).store.recall (ms n).store g.act) f.boundary w d q' loc' v')
    (ne : k.index ≠ l.index) (asked : view.Asked J g.point k.index l.index q q' ask)
    (modes : (mode = true ∧ mode' = false) ∨ (mode = false ∧ mode' = true)) : False := by
  have pair : view.Pair J g.point k.index l.index q q' ask loc loc' :=
    ⟨ne, ⟨a, A.listed, A.place⟩, ⟨d, B.listed, B.place⟩, asked, A.resolved, B.resolved⟩
  have comp : view.Compared J (ms j) g q q' ask loc loc' v v' := ⟨_, _, pair, A.value, B.value⟩
  obtain ⟨left, right⟩ := facts.joins _ _ _ _ _ _ _ comp
  obtain ⟨cellsEq, answers, rows, offsets⟩ := align _ _ _ _ at_ _ _ _ _ _ _ _ comp
  have judged := (sep _ _ _ _ _ _ _ pair).resolve_left (Bool.eq_false_iff.mp (facts.made _ _ _ _ _ _ _ comp))
  rw [cellsEq, ← judge_pair] at judged
  have lt := L.begins.lt
  have le := Nat.le_of_lt lt
  have running := L.begins.begins.running
  have apart := H.apart (H.known le running at_).1 le (InUse.before used L.begins.begins lt)
    st.id st g i f b running rfl at_ reached
  let val := view.joined q q' v v'
  let now := (ms j).store.recall (ms n).store g.act
  have transferred : CoversApart (ParamKept (ms n) f.boundary) f.boundary (r.states fn i) val now g.act :=
    covers_transfer apart rfl (fun m cv name ts mem root res => ⟨ts, res, rfl, offsets m cv name ts mem root res⟩)
      (fun _ _ _ _ _ _ found => ⟨found, fun _ _ => rfl, fun _ _ => rfl⟩)
  have proof : Grounded (r.states fn i) val (ms j).store now g.act
      (loc.mapSyms (view.side q q' false)) (loc'.mapSyms (view.side q q' true)) := by
    refine grounded_answers transferred (fun _ _ _ _ _ root res => (H.paths.rooted _ _ _ _ res).trans root)
      ?_ ?_ (H.cells fn i) held ?_ ?_ judged ?_
    · intro x a u v param opened hu hv
      unfold now at hu hv
      rw [rootSel_recall] at hu hv
      exact (H.kept _ le).2.1 st.id st g fn i f x a u v running at_.site at_.fn param opened hu hv
    · intro a t a' t' u v one two diff hu hv
      unfold now at hu hv
      rw [rootSel_recall] at hu hv
      exact (H.kept _ le).2.2 st.id st g fn i a a' t t' u v running at_.site one two diff hu hv
    · intro x no yes
      have original : view.answers g.point ask q q' x = true := by
        cases x <;> first | exact yes | cases no
      exact answers x no original (facts.answers _ _ _ _ _ _ _ comp x no original)
    · intro x y yes
      obtain ⟨eq, given⟩ := Bool.and_eq_true_iff.mp yes
      have same := of_decide_eq_true eq
      have hx := congrArg Prod.fst same
      have hy := congrArg Prod.snd same
      change x = _ at hx
      change y = _ at hy
      subst x y
      exact rows given
    · intro b b' e₁ e₂
      rw [← reads_root (renamed_location (view.targets (ms j) g) left)] at e₁
      rw [← reads_root (renamed_location (view.targets (ms j) g) right)] at e₂
      exact ⟨.inl (A.named b e₁), .inl (B.named b' e₂)⟩
  have one := renamed_touch A.touches left
  have two := renamed_touch B.touches right
  rcases modes with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact touches_apart one two proof
  · exact touches_apart two one proof.swap

/-- Local inputs for the prefix proof, independent of any access
history or argument preservation conclusion. -/
structure MixedInputs (prog : Prog T K) (c : Started SiteCode) (env : Env)
    (r : Realization T SourcePt) (J : Judges Q) (view : LaunchReading SourcePt Q T)
    (ms : Nat → Machine SourcePt) (p : Nat) : Prop where
  entry : ∃ e, EntryCallMade c prog r e ∧ ∀ q, q < p → StorageChangesNamedAt c env prog r e ms q
  consts : ConstArgsUnwritten prog
  cells : ∀ fn i, LawfulCells (r.states fn i).tc
  formed : ∀ q, q ≤ p → FramesHoldReferencesAt (ms q)
  nodes : ∀ n, n ≤ p →
    PositionsOn c env prog r ms n ∧ ParametersMissOpenedStatesAt c env prog r (ms n) ∧ OpenedStatesApartAt c env r (ms n)
  answers : ∀ n, n < p → CallsJudgedTrulyAt c env prog r (ms n)
  passes : ∀ n, n < p → MembersPassNoStateAt c env prog r ms n
  shut : ∀ n, n < p → DescendantStatesAt c env prog r ms n
  listed : ∀ n, n < p → ContributionsAt prog c env r view ms n
  align : ∀ j st g members cells next y k, MemberLaunch c env ms p j st g members cells next y k →
    ¬ Race (ms j).trace → ComparisonAt prog r J view (ms j) g

/-- The cut and endpoint are fixed throughout the prefix induction.
Only a changing turn needs the comparison at its common launch. -/
theorem MemberInputs.mixed (I : MemberInputs c env r J view ms p)
    (R : RowPremises prog c r env ms p) {before last} (cut : TraceCut (ms p) before last)
    (end_ : MemberEndpoint c env J view (ms p))
    (facts : LaunchFactsHold c env J view) (own7 : SeparatesAsOwn7 c.code J view)
    (M : MixedInputs prog c env r J view ms p) :
    ∀ u, u ≤ p → ∀ act, InUse c env ms u act → ActivationKeepsArguments c env prog r ms u act := by
  obtain ⟨entry, made, changes⟩ := M.entry
  have G : ArgumentPrefix prog c r env entry ms p :=
    ⟨R.laid, M.consts, R.paths, M.cells, R.unnamed, I.values, made, R.run, I.rows, R.refs,
      passedOn R.run R.passed, I.states, changes, M.formed, M.nodes, M.answers⟩
  suffices steps : ∀ n, n < p → SiblingStep prog c r env entry ms n from
    fun _ le => (G.select_at steps le).called
  intro n np
  have prefixFacts := G.before (Nat.le_of_lt np)
  apply prefixFacts.beside (M.shut n np) (M.passes n np)
  intro H j st g members cells next y z k l L B ne held used other w tc src actor look under step changed writes reads
  obtain ⟨fn, i, f, b, at_, reached, node⟩ := L.node R.laid R.paths H.run
  have later := Nat.lt_trans L.begins.lt np
  have left := L.within later
  have right := B.within later
  rcases reads with ⟨d, id, root, from_⟩ | ⟨_, _, _, _, _, _, _, _, _, _, read⟩
  · rcases writes with ⟨d', id', root', from'⟩ | ⟨_, _, _, _, _, _, _, _, _, _, write⟩
    · obtain ⟨rfl, _⟩ := Root.binding.inj (root.symm.trans root')
      exact members_part H.run L.begins B.begins ne from' from_
    · have old := (H.pending prefixFacts.rows (M.listed n np) L at_ node write).1 d id root
      exact begun_after H.run B.begins.begins B.begins.lt from_ old
  obtain ⟨old, d, q', loc', v', D⟩ := H.pending prefixFacts.rows (M.listed n np) B at_ node read
  rcases writes with ⟨act, id, root, from_⟩ | ⟨_, _, _, _, _, _, _, _, _, _, write⟩
  · exact begun_after H.run L.begins.begins L.begins.lt from_ (old act id root)
  obtain ⟨_, a, q, loc, v, A⟩ := H.pending prefixFacts.rows (M.listed n np) L at_ node write
  rcases left.changed_storage R.run cut np step look under changed with
    ⟨act, id, root, below⟩ | ⟨free, index, x, access, _, event, _, _, _⟩
  · exact L.not_old (old act id root) id (List.isPrefixOf_iff_prefix.mpr below)
  have launch : LaunchingAt c env (ms j) g := ⟨L.begins.begins.running.1, free, _, _, _, _, L.site⟩
  have F := facts _ _ launch
  have sep := own7_at_launch (c := c) own7 _ _ launch
  have align := M.align _ _ _ _ _ _ _ _ left free
  obtain ⟨_, _, turn, kind, strand⟩ := turn_of_made event
  have W := end_.writer I.redirects R.run left free (turn.endpoint R.run np) kind (by rw [strand]; exact under)
  have distinct : k.index ≠ l.index := fun eq => ne (by rw [L.id, B.id, eq])
  obtain ⟨judge, valid, forward, backward⟩ :=
    Ordinary.permittedPairs _ W.fits W.permits L.index B.index distinct
  have ordinary : accumulatingPair ((view.views g.point).acc J) a.use d.use = false := by
    simp [accumulatingPair, A.ordinary]
  have forth : judge q q' = .proved := by
    simpa [pairOk, A.external, D.external, A.writes rfl, ordinary, A.place, D.place] using
      forward a A.listed d D.listed
  have back := proved_of_pairOk A.external D.external (by rw [A.writes rfl, Bool.true_or])
    ordinary A.place D.place (backward a A.listed d D.listed)
  rcases valid with rfl | ⟨loop, proof, rels, certified, checked, rfl⟩
  · exact compared_touches H L at_ reached used held F sep align A D distinct (ask := none) forth (.inl ⟨rfl, rfl⟩)
  rcases Nat.lt_or_gt_of_ne distinct with lt | gt
  · exact compared_touches H L at_ reached used held F sep align A D distinct (ask := some rels)
      ⟨lt, loop, proof, certified, checked, forth⟩ (.inl ⟨rfl, rfl⟩)
  · exact compared_touches H B at_ reached other held F sep align D A distinct.symm (ask := some rels)
      ⟨gt, loop, proof, certified, checked, back⟩ (.inr ⟨rfl, rfl⟩)

#print axioms MemberInputs.mixed

end Kernel.CallProof
