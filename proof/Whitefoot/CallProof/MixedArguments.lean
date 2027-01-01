module

public import Whitefoot.CallProof.MemberInitial
public import Whitefoot.CallProof.MemberLengths
public import Whitefoot.CallProof.MemberReleases

/-!
# Declared accesses of calls in mixed launches [PAR-1, OWN-7]

`MixedInputs.keeps` proves that the calls in use keep their arguments in an
execution that overlaps calls with assignments or loop iterations. The step
that changes a storage was made, and has an access in the trace. The access of
the argument it would take the storage from may not have been made yet, so it
is read from the declaration (`DeclaredTouch`), and the two are compared where
the run that holds both was launched.

An access of a member under a name the member inherited is compared like one
under a parameter: the name stands for one binding at the launch and below it
(`external_touch`). The function's row says nothing of it, so only a location
that starts at a parameter has a row name (`DeclaredTouch.named`).
-/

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

/-- Readings of the targets that agree wherever two others do read two locations
as those do. -/
theorem reads_targets {v u : Valuation} {tg tg' tg₁ tg₁' : Nat × String → Option Sel} {l l' : Loc T}
    (reads : l.ReadsAs v u tg tg' l') (same : ∀ t t', tg t = tg' t' → tg₁ t = tg₁' t') :
    l.ReadsAs v u tg₁ tg₁' l' := by
  cases l with
  | path p =>
    cases l' with
    | path q => exact reads
    | cover => cases reads
  | cover a t s m =>
    cases l' with
    | path => cases reads
    | cover a' t' s' m' => exact ⟨reads.1, same t t' reads.2.1, reads.2.2⟩

variable [DecidableEq T] [TypeSys T] [ContractReads K] [FrameNaming SourcePt]
  {prog : Prog T K} {c : Started SiteCode} {env : Env} {r : Realization T SourcePt}
  {J : Judges Q} {view : LaunchReading SourcePt Q T} {e : EntryCall T}
  {ms : Nat → Machine SourcePt} {p n j : Nat} {st : Strand SourcePt} {g : Frame SourcePt}
  {members : List (SourcePt × List (String × Held))} {cells : List Cell} {next : SourcePt}
  {y z : StrandId} {k l : MemberKey} {w : Place}

section
variable {self : Boundary T K} {fr h : Frame SourcePt} {now later before : Store} {mode : Bool} {tc : TypeCells T}
  {v u : Valuation} {tg tg' : Nat × String → Option Sel} {loc loc' : Loc T} {name : String}

omit [DecidableEq T] [TypeSys T] [ContractReads K] in
/-- One target, under the names of a frame and then exchanged for another's. -/
private theorem target_back (a b : Frame SourcePt) (tg : Nat × String → Option Sel) (t : Nat × String) :
    (a.seenTargets tg t).map (MemberSelections.renamed (b.rooted ∘ a.rooted)) = b.seenTargets tg t := by
  rw [a.targets_eq, b.targets_eq]
  cases tg t with
  | none => rfl
  | some u =>
    show some (MemberSelections.renamed (b.rooted ∘ a.rooted) (MemberSelections.renamed a.rooted u)) = _
    rw [renamed_comp, a.naming.sel]
    rfl

/-- A location under a parameter touches a storage in the launching frame as it
does in the member's, each under its own names. -/
theorem argument_touch (same : SameArguments self now later fr before h) {k : Bool} {cv : CodePath}
    (cover : (k, cv) ∈ comparedCovers self) (start : cv.root = .refParam name)
    (src : loc.known.root = .refParam name) (reads : loc.ReadsAs v u tg tg' loc')
    (touch : LocTouches mode tc v (fr.recalled later now) fr.act (fr.seenTargets tg) loc (w.renamed fr.rooted)) :
    LocTouches mode tc u (h.recalled before now) h.act (h.seenTargets tg') loc' (w.renamed h.rooted) := by
  have dst := (reads_root reads).symm.trans src
  have N := h.naming.after fr.naming
  obtain ⟨b, entry, refs⟩ := arguments_meet same
  have one := touch.alike (u := (h.recalled before now).renamed (fr.rooted ∘ h.rooted)) (b := b)
    (reads_targets (tg₁' := fun t => (h.seenTargets tg' t).map (MemberSelections.renamed (fr.rooted ∘ h.rooted)))
      reads fun t t' eq => by
        show _ = (h.seenTargets tg' t').map _
        rw [target_back, fr.targets_eq, fr.targets_eq, eq])
    (by
      rw [src, dst]
      exact fun z hz => refs k cv name z cover start hz)
    frozen_meet
  have two := N.symm.locTouches (b := h.act) (tg' := h.seenTargets tg')
    (by
      rw [dst]
      exact N.symm.param name (by rw [← entry name]; exact N.left _))
    (fun t => by
      show _ = ((h.seenTargets tg' t).map _).map _
      cases h.seenTargets tg' t with
      | none => rfl
      | some u => exact congrArg some (N.sel u).symm) one
  rwa [N.store, place_back] at two

omit [TypeSys T] [ContractReads K] in
/-- A location under a name that stands for one binding in both frames touches
a storage in the one as it does in the other. The binding holds no reference,
so both read it as it is now. -/
theorem external_touch (home : h.home name = fr.home name)
    (free : ∀ s : Store, s = now ∨ s = later ∨ s = before → s.holdsReference (.binding (h.home name) name) = false)
    (src : loc.known.root = .binding name) (reads : loc.ReadsAs v u tg tg' loc')
    (touch : LocTouches mode tc v (fr.recalled later now) fr.act (fr.seenTargets tg) loc (w.renamed fr.rooted)) :
    LocTouches mode tc u (h.recalled before now) h.act (h.seenTargets tg') loc' (w.renamed h.rooted) := by
  have dst := (reads_root reads).symm.trans src
  have N := fr.naming.after h.naming
  have here : fr.rooted (.binding (h.home name) name) = .binding fr.act name := by
    rw [home]
    exact fr.rooted_home name
  have there : h.rooted (.binding (h.home name) name) = .binding h.act name := h.rooted_home name
  have step : (h.rooted ∘ fr.rooted) (.binding fr.act name) = .binding h.act name := by
    show h.rooted (fr.rooted _) = _
    rw [← here, fr.naming.left, there]
  have one := N.locTouches (b := h.act)
    (tg' := fun t => (fr.seenTargets tg t).map (MemberSelections.renamed (h.rooted ∘ fr.rooted)))
    (by
      rw [src]
      exact congrArg (fun R => some (Sel.one ⟨R, []⟩)) step.symm)
    (fun _ => rfl) touch
  rw [place_back] at one
  refine one.alike (reads_targets reads fun t t' eq => ?_) ?_ fun o =>
    (frozen_meet (fr := h) (g := fr) (later := before) (before := later) o).symm
  · show (fr.seenTargets tg t).map _ = _
    rw [target_back, h.targets_eq, h.targets_eq, eq]
  rw [src, dst]
  intro z hz
  obtain rfl : Sel.one (Place.binding h.act name) = z := Option.some.inj hz
  refine ⟨rfl, fun q hq => ?_, fun b hb => by cases hb⟩
  obtain rfl := List.mem_singleton.mp hq
  show ((fr.recalled later now).renamed (h.rooted ∘ fr.rooted)).root? (.binding h.act name) =
    (h.recalled before now).root? (.binding h.act name)
  have left := (fr.recalled later now).root?_renamed N.inj (.binding fr.act name)
  rw [step] at left
  have first : (fr.recalled later now).root? (.binding fr.act name) =
      (now.root? (.binding (h.home name) name)).map (Held.renamed fr.rooted) := by
    rw [← here]
    exact (recall_other (fr.recalls_none (free _ (.inr (.inl rfl))) (free _ (.inl rfl)))).trans (fr.view_root now _)
  have second : (h.recalled before now).root? (.binding h.act name) =
      (now.root? (.binding (h.home name) name)).map (Held.renamed h.rooted) := by
    rw [← there]
    exact (recall_other (h.recalls_none (free _ (.inr (.inr rfl))) (free _ (.inl rfl)))).trans (h.view_root now _)
  rw [left, first, second]
  cases now.root? (.binding (h.home name) name) with
  | none => rfl
  | some held =>
    rw [Option.map_some, Option.map_some, Option.map_some,
      ← Held.renamed_comp h.rooted fr.rooted (held.renamed fr.rooted), fr.naming.held]

end

/-- The source reader relates a node occurrence to its own member's
entry, even when evaluating the entry would select no element. The occurrence
starts at a parameter, or at a name of a binding the member did not begin. -/
def ContributionsAt (prog : Prog T K) (c : Started SiteCode) (env : Env) (r : Realization T SourcePt)
    (view : LaunchReading SourcePt Q T) (ms : Nat → Machine SourcePt) (n : Nat) : Prop :=
  ∀ j st g members cells next y k, MemberLaunch c env ms n j st g members cells next y k →
    ∀ t s actor fr fn i f b x name loc, j < t → t ≤ n → RunningFrame c env (ms t) s actor fr →
    LaunchOnly prog r c env ms n (y, 0) fr.act → AtNode prog r fr.point fn i f b →
    x ∈ nodeContributes prog b i →
    (x.path.root = .refParam name ∨ x.path.root = .binding name ∧ ¬ BegunFrom c env ms n (y, 0) (fr.home name)) →
    (r.states fn i).resolve x.path = some loc →
    ∃ a ∈ ((view.views g.point).member k.index).accesses, ∃ q loc' v, a.own = false ∧ a.use.cell? = none ∧
      (x.write = true → a.use.writes = true) ∧ a.place = some q ∧ view.loc g.point q = some loc' ∧
      view.value (ms j) g k.index q v ∧ loc.ReadsAs (r.val (ms t) fr) v (r.targets (ms t) fr) (view.targets (ms j) g) loc'

/-- A site answers for the two paths it compares. Discard every
other apart answer before interpreting the comparison in the row. -/
def onlyPair (ans : Query T → Bool) (ps : RPlace T × RPlace T) : Query T → Bool
  | .apart x y => decide ((x, y) = ps) && ans (.apart x y)
  | x => ans x

omit [TypeSys T] [FrameNaming SourcePt] in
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
answers are read at the launch, with the two members' own offsets. The
site's cells and the function's need not be one table: they may differ in
what no place reads, such as which types have copy. What the site's separate
under those answers, the function's do. -/
def ComparisonAt (prog : Prog T K) (r : Realization T SourcePt) (J : Judges Q)
    (view : LaunchReading SourcePt Q T) (m : Machine SourcePt) (g : Frame SourcePt) : Prop :=
  ∀ fn i f b, AtNode prog r g.point fn i f b → ∀ p q ask a d v v',
    view.Compared J m g p q ask a d v v' →
    let val := view.joined p q v v'
    let o := r.states fn i
    let ans := view.answers g.point ask p q
    let a' := a.mapSyms (view.side p q false)
    let d' := d.mapSyms (view.side p q true)
    (judgeLoc (view.cells g.point) ans a' d' = .disjoint → judgeLoc o.tc ans a' d' = .disjoint) ∧
    (∀ x : Query T, x.isApart = false → ans x = true → view.Holds m g val x → x.holds o.tc val (g.view m.store) g.act = true) ∧
    (let ps := comparedPaths a' d'
     ans (.apart ps.1 ps.2) = true → rowApart f.boundary o ps.1 ps.2 = true) ∧
    ∀ mode cv name ts, (mode, cv) ∈ comparedCovers f.boundary → cv.root = .refParam name →
      o.resolve cv = some (.path ⟨.refParam name, ts⟩) → SamePositions val (r.val m g) ts ts

/-- A contribution retains the base even with no selected slot. The row names
the parameter it starts at, where it starts at one. The storage and the store
are under the names of the launching frame. -/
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
  touches : LocTouches mode tc v now g.act (g.seenTargets (view.targets m g)) loc (w.renamed g.rooted)

/-- An access of a member that is external to it is one its view declares at the
launch, and touches the same storage there. The storage was there before the
launch. -/
theorem Setting.pending (H : Setting prog c r env e ms n) (refs : ReferencesKept c env prog r ms n)
    (rows : RowsStayLocalIn c env (ms n)) (listed : ContributionsAt prog c env r view ms n)
    (free : ∀ q, q ≤ n → (ms q).store.holdsReference w.root = false) (plain : w.root.isFrozen = false)
    (L : MemberLaunch c env ms n j st g members cells next y k)
    {gn h gf gb} (at₀ : AtNode prog r g.point gn h gf gb) (node : (gb.node h).callSite? = none)
    {mode t s actor fr fn i f b x name}
    (A : MemberAccess mode prog r c env ms n y w t s actor fr fn i f b x name) :
    (∀ d id, w.root = .binding d id → FrameStep.Allocated (ms j) d) ∧
    ∃ a q loc v, DeclaredTouch view (ms j) g k mode (r.states gn h).tc
      (g.recalled (ms j).store (ms n).store) gf.boundary w a q loc v := by
  obtain ⟨le, run, chain, used, at', bound, mem, write, root, touches⟩ := A
  have lt := L.begins.lt
  have after := begun_later H.run L.begins.begins lt chain.begun le (running_allocated run)
  obtain ⟨rfl, same⟩ := chain.referents H L.begins at₀ node used t s actor fr fn i f b le run rfl at'
  obtain rfl : gf = f := Option.some.inj (at₀.fn.symm.trans at'.fn)
  obtain rfl : gb = b := Option.some.inj (at₀.body.symm.trans at'.body)
  obtain ⟨v, hv, roots⟩ :=
    touch_root ((fr.rooted_isFrozen w.root).trans plain) (H.paths.rooted gn i x.path) touches
  obtain ⟨loc, res, touch⟩ := touches
  obtain ⟨a, ha, q, loc', val, external, ordinary, writes, place, resolved, value, reads⟩ :=
    listed _ _ _ _ _ _ _ _ L t s actor fr gn i gf gb x name loc after le run chain at' mem root res
  have start := H.paths.rooted _ _ _ _ res
  rw [← H.paths.cells gn i gn h]
  rcases root with root | ⟨root, away⟩
  · have src := start.trans root
    obtain ⟨en, he, named, _⟩ := stated_by_row (accepted_row H.laid.accepted at₀.fn at₀.body) bound mem root
    refine ⟨?_, a, q, loc', val, ha, external, ordinary, fun yes => writes (write yes), place, resolved, value,
      fun x hx => ?_, argument_touch same (row_cover he) (congrArg SRoot.refParam named) src reads touch⟩
    · rw [root, rootSel_recall, fr.view_param] at hv
      obtain ⟨u, was, rfl⟩ := Option.map_eq_some_iff.mp hv
      have first := (same _ _ name u (row_cover he) (congrArg SRoot.refParam named) was).1
      have seen : rootSel (g.view (ms j).store) g.act (.refParam name) = some (g.seen u) := by
        rw [g.view_param, first]
        rfl
      have old := roots_renamed (g := g.rooted) (B := fun R => ∀ d id, R = .binding d id → FrameStep.Allocated (ms j) d)
        (H.names.view_old H.run refs rows (Nat.le_of_lt lt) L.begins.begins.running seen) fun _ h => h
      rw [g.seen_eq, g.naming.sel] at old
      have there : (fr.seen u).RootsIn fun R => ∀ d id, fr.rooted R = .binding d id → FrameStep.Allocated (ms j) d := by
        rw [fr.seen_eq]
        refine roots_renamed old fun R h d id eq => h d id ?_
        rwa [fr.naming.left] at eq
      exact fun d id eq => roots _ there d id ((fr.naming.left w.root).trans eq)
    · obtain rfl := SRoot.refParam.inj (((reads_root reads).symm.trans src).symm.trans hx)
      exact ⟨en, he, named⟩
  · have src := start.trans root
    rw [root] at hv
    obtain rfl : Sel.one (Place.binding fr.act name) = v := Option.some.inj hv
    have own := roots (fun R => R = .binding fr.act name)
      ⟨fun q hq => congrArg Place.root (List.mem_singleton.mp hq), fun b hb => by cases hb⟩
    have named : w.root = .binding (fr.home name) name := (Frame.rooted_back own).trans (fr.rooted_act name)
    obtain ⟨_, home, old⟩ := (((H.names.homes t le actor (running_mem run).1 fr (running_mem run).2 name).mono le).classify
      H.run L.begins.begins lt chain.begun).resolve_left away
    refine ⟨fun d id eq => ?_, a, q, loc', val, ha, external, ordinary, fun yes => writes (write yes), place, resolved,
      value, fun x hx => ?_, external_touch home ?_ src reads touch⟩
    · obtain ⟨rfl, _⟩ := Root.binding.inj (named.symm.trans eq)
      exact old
    · cases ((reads_root reads).symm.trans src).symm.trans hx
    · rw [home, ← named]
      rintro _ (rfl | rfl | rfl)
      · exact free n (Nat.le_refl _)
      · exact free t le
      · exact free j (Nat.le_of_lt lt)

omit [TypeSys T] [ContractReads K] [FrameNaming SourcePt] in
private theorem renamed_touch {mode : Bool} {tc : TypeCells T} {v u : Valuation} {side : Sym → Sym}
    {S : Store} {act : ActId} {tg : Nat × String → Option Sel} {loc : Loc T}
    (touch : LocTouches mode tc v S act tg loc w)
    (same : ∀ i ∈ loc.syms, u (side i) = v i) :
    LocTouches mode tc u S act tg (loc.mapSyms side) w := by
  have reads := renamed_location tg same
  refine touch.alike reads ?_ fun _ => rfl
  intro x hx
  rw [← reads_root reads]
  exact ⟨hx, fun _ _ => rfl, fun _ _ => rfl⟩

/-- Use the order chosen by the certificate. Both locations may have only
a prefix that selects. No standing hypothesis for the suffix is used. -/
private theorem compared_touches (H : Setting prog c r env e ms n)
    (L : MemberLaunch c env ms n j st g members cells next y k)
    {fn i f b} (at_ : AtNode prog r g.point fn i f b) (reached : i ∈ reachableVertices b)
    (used : InUse c env ms n (y, 0)) (plain : w.root.isFrozen = false)
    (held : heldWellFormed (g.recalled (ms j).store (ms n).store) g.act = true)
    (facts : LaunchFactsHoldAt J view (ms j) g) (sep : SeparatesAt J view g.point)
    (align : ComparisonAt prog r J view (ms j) g)
    {a d q q' loc loc' v v' mode mode' ask}
    (A : DeclaredTouch view (ms j) g k mode (r.states fn i).tc
      (g.recalled (ms j).store (ms n).store) f.boundary w a q loc v)
    (B : DeclaredTouch view (ms j) g l mode' (r.states fn i).tc
      (g.recalled (ms j).store (ms n).store) f.boundary w d q' loc' v')
    (ne : k.index ≠ l.index) (asked : view.Asked J g.point k.index l.index q q' ask)
    (modes : (mode = true ∧ mode' = false) ∨ (mode = false ∧ mode' = true)) : False := by
  have pair : view.Pair J g.point k.index l.index q q' ask loc loc' :=
    ⟨ne, ⟨a, A.listed, A.place⟩, ⟨d, B.listed, B.place⟩, asked, A.resolved, B.resolved⟩
  have comp : view.Compared J (ms j) g q q' ask loc loc' v v' := ⟨_, _, pair, A.value, B.value⟩
  obtain ⟨left, right⟩ := facts.joins _ _ _ _ _ _ _ comp
  obtain ⟨carried, answers, rows, offsets⟩ := align _ _ _ _ at_ _ _ _ _ _ _ _ comp
  have judged := carried ((sep _ _ _ _ _ _ _ pair).resolve_left (Bool.eq_false_iff.mp (facts.made _ _ _ _ _ _ _ comp)))
  rw [← judge_pair] at judged
  have lt := L.begins.lt
  have le := Nat.le_of_lt lt
  have running := L.begins.begins.running
  have apart := H.apart (H.known le running at_).1 le (InUse.before used L.begins.begins lt)
    st.id st g i f b running rfl at_ reached
  let val := view.joined q q' v v'
  let now := g.recalled (ms j).store (ms n).store
  have transferred : CoversApart (ParamKept (ms n) f.boundary) f.boundary (r.states fn i) val now g.act :=
    covers_transfer apart rfl (fun m cv name ts mem root res => ⟨ts, res, rfl, offsets m cv name ts mem root res⟩)
      (fun _ _ _ _ _ _ found => ⟨found, fun _ _ => rfl, fun _ _ => rfl⟩) (closed_of_frozen fun _ => rfl)
  have proof : Grounded (r.states fn i) val (g.view (ms j).store) now g.act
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
  have ordinary := (g.rooted_isFrozen w.root).trans plain
  rcases modes with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact touches_apart ordinary one two proof
  · exact touches_apart ordinary two one proof.swap

/-- What the prefix proof takes of an execution up to turn `p` and of its
reading, under the names of each frame's code. None speaks of an access that
was made, of a conclusion about arguments, or of the coverage of a member.

- `run`, `laid`, `paths`, `cells`, `consts`, `written`, `values`, `rows`,
  `entry`: the execution, the realization of its accepted program, and the call
  that starts it.
- `names`: the owner of each name led to the frame that uses it.
- `refs`, `passed`, `states`, `formed`, `nodes`, `answers`: what the references
  of its activations are, what each call passed, and the judgments of its nodes.
- `passes`, `shut`: what a member leaves to its starter's states.
- `listed`: a member's contributions are entries of its view (`ContributionsAt`).
- `align`: the comparison of a race-free launch reads the enclosing row as the
  launching frame does (`ComparisonAt`). -/
structure MixedInputs (prog : Prog T K) (c : Started SiteCode) (env : Env)
    (r : Realization T SourcePt) (J : Judges Q) (view : LaunchReading SourcePt Q T)
    (ms : Nat → Machine SourcePt) (p : Nat) : Prop where
  run : RunTo c env ms p
  laid : Laid prog c r
  paths : PathsResolveByStep prog r
  written : ∀ f ∈ prog, f.boundary.NamesNoSummary
  values : StartArgsAreValues (P := SourcePt) c
  rows : RowsStayLocalIn c env (ms p)
  names : NamesAlong prog r c env ms p
  refs : ReferencesKept c env prog r ms p
  passed : PassedPathsStandAt c env prog r (ms p)
  states : ∀ q, q ≤ p → PassedStatesHeldAt c env r ms q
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

/-- What `MixedInputs` asks of one execution that neither the program, its
realization nor the row inputs (`RowInputsAt`) give. The table of inputs in
`S5-PREMISES/2307.md` names who owes each. -/
structure MixedReads (prog : Prog T K) (c : Started SiteCode) (env : Env)
    (r : Realization T SourcePt) (J : Judges Q) (view : LaunchReading SourcePt Q T) (e : EntryCall T)
    (ms : Nat → Machine SourcePt) (p : Nat) : Prop where
  changes : ∀ q, q < p → StorageChangesNamedAt c env prog r e ms q
  formed : ∀ q, q ≤ p → FramesHoldReferencesAt (ms q)
  missed : ∀ q, q ≤ p → ParametersMissOpenedStatesAt c env prog r (ms q)
  opened : ∀ q, q ≤ p → OpenedStatesApartAt c env r (ms q)
  answers : ∀ n, n < p → CallsJudgedTrulyAt c env prog r (ms n)
  passes : ∀ n, n < p → MembersPassNoStateAt c env prog r ms n
  shut : ∀ n, n < p → DescendantStatesAt c env prog r ms n
  listed : ∀ n, n < p → ContributionsAt prog c env r view ms n
  align : ∀ j st g members cells next y k, MemberLaunch c env ms p j st g members cells next y k →
    ¬ Race (ms j).trace → ComparisonAt prog r J view (ms j) g

theorem MixedReads.inputs (reads : MixedReads prog c env r J view e ms p) (run : RunTo c env ms p)
    (laid : Laid prog c r) (paths : PathsResolveByStep prog r) (written : ∀ f ∈ prog, f.boundary.NamesNoSummary)
    (values : StartArgsAreValues (P := SourcePt) c) (rows : RowsStayLocalIn c env (ms p))
    (names : NamesAlong prog r c env ms p) (refs : ReferencesKept c env prog r ms p)
    (passed : PassedPathsStandAt c env prog r (ms p)) (states : ∀ q, q ≤ p → PassedStatesHeldAt c env r ms q)
    (made : EntryCallMade c prog r e) (consts : ConstArgsUnwritten prog)
    (cells : ∀ fn i, LawfulCells (r.states fn i).tc)
    (positions : ∀ q, q ≤ p → CoverPositionsKeptAt c env prog r (ms q)) :
    MixedInputs prog c env r J view ms p :=
  ⟨run, laid, paths, written, values, rows, names, refs, passed, states, ⟨e, made, reads.changes⟩, consts, cells,
    reads.formed, fun n le => ⟨positionsOn run le (positions n le), reads.missed n le, reads.opened n le⟩,
    reads.answers, reads.passes, reads.shut, reads.listed, reads.align⟩

/-- What the launches of one execution before machine `p` supply: the cells
they name, and the facts of their views. No other execution is asked. -/
structure RunLaunchFacts (c : Started SiteCode) (env : Env) (J : Judges Q)
    (view : LaunchReading SourcePt Q T) (ms : Nat → Machine SourcePt) (p : Nat) : Prop where
  cells : ∀ j, j < p → ¬ Race (ms j).trace → CellsNamedAt c env view (ms j)
  facts : ∀ j g, j < p → LaunchingAt c env (ms j) g → LaunchFactsHoldAt J view (ms j) g

omit [TypeSys T] [FrameNaming SourcePt] in
theorem _root_.Kernel.RunTo.launchFacts (run : RunTo c env ms p) (cells : CellsAtLaunch c env view)
    (facts : LaunchFactsHold c env J view) : RunLaunchFacts c env J view ms p :=
  ⟨fun _ lt free => cells _ (run.started (Nat.le_of_lt lt)) free, fun _ _ _ launch => facts _ _ launch⟩

/-- While a call is in use, the arguments its row names keep their places. The
cut and the endpoint are fixed throughout the prefix induction. Only a changing
turn needs the comparison at its common launch. -/
theorem MixedInputs.keeps (M : MixedInputs prog c env r J view ms p)
    {before last} (cut : TraceCut (ms p) before last) (end_ : MemberRows c env J view (ms p))
    (launches : RunLaunchFacts c env J view ms p) (own7 : SeparatesAsOwn7 c.code J view) :
    ∀ u, u ≤ p → ∀ act, InUse c env ms u act → ActivationKeepsArguments c env prog r ms u act := by
  obtain ⟨entry, made, changes⟩ := M.entry
  have G : ArgumentPrefix prog c r env entry ms p :=
    ⟨M.laid, M.consts, M.paths, M.cells, M.written, M.values, made, M.run, M.rows, M.refs,
      passedOn M.run M.passed, M.states, changes, M.formed, M.nodes, M.answers, M.names⟩
  suffices steps : ∀ n, n < p → SiblingStep prog c r env entry ms n from
    fun _ le => (G.select_at steps le).called
  intro n np
  have prefixFacts := G.before (Nat.le_of_lt np)
  apply prefixFacts.beside (M.shut n np) (M.passes n np)
  intro H j st g members cells next y z k l L B ne held used other w tc src actor unheld plain look under step changed writes reads
  obtain ⟨fn, i, f, b, at_, reached, node⟩ := L.node M.laid M.paths H.run
  have later := Nat.lt_trans L.begins.lt np
  have left := L.within later
  have right := B.within later
  rcases reads with ⟨d, id, root, from_⟩ | ⟨_, _, _, _, _, _, _, _, _, _, read⟩
  · rcases writes with ⟨d', id', root', from'⟩ | ⟨_, _, _, _, _, _, _, _, _, _, write⟩
    · obtain ⟨rfl, _⟩ := Root.binding.inj (root.symm.trans root')
      exact members_part H.run L.begins B.begins ne from' from_
    · have old := (H.pending prefixFacts.refs prefixFacts.rows (M.listed n np) unheld plain L at_ node write).1 d id root
      exact begun_after H.run B.begins.begins B.begins.lt from_ old
  obtain ⟨old, d, q', loc', v', D⟩ := H.pending prefixFacts.refs prefixFacts.rows (M.listed n np) unheld plain B at_ node read
  rcases writes with ⟨act, id, root, from_⟩ | ⟨_, _, _, _, _, _, _, _, _, _, write⟩
  · exact begun_after H.run L.begins.begins L.begins.lt from_ (old act id root)
  obtain ⟨_, a, q, loc, v, A⟩ := H.pending prefixFacts.refs prefixFacts.rows (M.listed n np) unheld plain L at_ node write
  rcases left.changed_storage M.run cut np step look under changed with
    ⟨act, id, root, below⟩ | ⟨free, index, x, access, _, event, _, _, _⟩
  · exact L.not_old (old act id root) id (List.isPrefixOf_iff_prefix.mpr below)
  have launch : LaunchingAt c env (ms j) g := ⟨L.begins.begins.running.1, free, _, _, _, _, L.site⟩
  have F := launches.facts _ _ (Nat.lt_trans L.begins.lt np) launch
  have sep := own7_at_launch (c := c) own7 _ _ launch
  have align := M.align _ _ _ _ _ _ _ _ left free
  obtain ⟨_, _, turn, kind, strand⟩ := turn_of_made event
  have W := end_.writer (launches.cells _ (Nat.lt_trans L.begins.lt np) free) M.run left (turn.endpoint M.run np) kind (by rw [strand]; exact under)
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
  · exact compared_touches H L at_ reached used plain held F sep align A D distinct (ask := none) forth (.inl ⟨rfl, rfl⟩)
  rcases Nat.lt_or_gt_of_ne distinct with lt | gt
  · exact compared_touches H L at_ reached used plain held F sep align A D distinct (ask := some rels)
      ⟨lt, loop, proof, certified, checked, forth⟩ (.inl ⟨rfl, rfl⟩)
  · exact compared_touches H B at_ reached other plain held F sep align D A distinct.symm (ask := some rels)
      ⟨gt, loop, proof, certified, checked, back⟩ (.inr ⟨rfl, rfl⟩)

#print axioms MixedInputs.keeps

end Kernel.CallProof
