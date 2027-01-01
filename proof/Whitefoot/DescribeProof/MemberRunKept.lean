module

public import Whitefoot.ConcurrencyProof.JoinFrozen
public import Whitefoot.DescribeProof.Formed
public import Whitefoot.DescribeProof.MemberPreparation
public import Whitefoot.DescribeProof.MemberRunAtomic
public import Whitefoot.DescribeProof.MemberRunHomes
public import Whitefoot.DescribeProof.MemberRunRebound
public import Whitefoot.DescribeProof.MemberRunRecord
public import Whitefoot.DescribeProof.MemberRunSelf
public import Whitefoot.DescribeProof.ReferenceTypes
public import Whitefoot.DescribeProof.Runs
public import Whitefoot.DescribeProof.SlotsEmpty

/-!
# What a run's launch keeps of the roots its statement reads (part L8, #2350)

The state at a run's first statement reads a binding at its own place, at the
place a parameter was given on entry, or at an object's state (`FromRecord`).
Each is in the scope the launch compares names by (`runScope`). For a binding
at its own place this takes three facts of the machine before the step: a
member may bind it only if the run reads it first (`rebound_used`); it then
holds a reference, since the state there covers the store
(`holds_reference`); and its targets are bindings declared outside each
statement of the run (`declaredTargets`). A state opened by an atomic
statement is an object's, and no slot has its key (`openedState`,
`slotsEmpty`).

So at each step of a launch, the one that reads the references and the one
that installs the members, the roots read hold what they held, and their
activations are there as they were (`launchReading`). These are the first two
fields of `Reader.NamesKept`. The premises speak of the source, of the actual
execution before the step, and of the description of the machine the step
leaves. One more, `StepStaysCovered`, is what says that the state covers the
store: both results are conditional on it. `holds_reference` uses of it only
that a binding's value has the type of its version in the state.
-/

@[expose] public section


namespace Kernel.DescribeProof.MemberStacks

open Others ViewedArrivals ReadyArrivalsProof SourceJoins RunRegions RowTargets RowReasons

variable {R : Reader} {src : SourceProgram} {start : EntryStart} {received : start.Formed} {env : Env}
  {ms : Nat → Machine SourcePt} {j : Nat} {s : StrandId} {f g : Frame SourcePt} {ty : SourceTyping}

private theorem viewedSlot {c : SiteCode} {m : Machine SourcePt} {y : Strand SourcePt} {fs : Frames} {n : String}
    {v : Held} (sites : c.sites.isEmpty = false) (here : Located c m) (hy : y ∈ m.strands) (head : y.frames = g :: fs)
    (get : m.store.root? (.binding (homeIn g.point.inside g.act n) n) = some v) :
    (m.asStatements c).store.root? (.binding (reaching g.point.inside g.act) n) =
      some (v.renamed (viewNames m.running)) := by
  simp only [Machine.asStatements, sites, Bool.false_eq_true, ↓reduceIte]
  change (m.store.renamed (viewNames m.running)).root? _ = _
  rw [← here.topHome hy head n, Store.root?_renamed (viewNames_injective _), get]
  rfl

/-- Every binding the first statement's state reads is in the scope the launch
compares names by. -/
theorem runScope (accepts : R.Accepts src) (reads : R.Reads src) (laws : StateLaws (R.setting src))
    (sound : DerivesSound (R.setting src) (R.derives src)) (covered : StepStaysCovered)
    (typed : sourceRejections (R.code src).base.params (R.code src).base.source ty = [])
    (formed : SitesFormed (R.code src)) (texts : ReaderTexts (R.code src).base.params (R.code src).base.source)
    (once : ty.SettlesAsRows (R.code src).base.params (R.code src).base.source)
    (names : ReaderNames (R.code src).base.params (R.code src).base.source)
    (store : BorrowsStorage (R.code src).base.source (R.code src).base.params)
    (entry : (Code.entryStart (P := SourcePt) (R.started src start received)).Formed)
    (caller : (Code.entryStart (P := SourcePt) (R.started src start received)).CallerPlain)
    (args : ∀ a ∈ (Code.entryStart (P := SourcePt) (R.started src start received)).args, namesOpened a.1 = false)
    (rows : RowsStayLocalIn (R.started src start received) env (ms j))
    (path : RunTo (R.started src start received) env ms j) (ordered : NoneTaken (ms j))
    (ready : Ready ((ms j).asStatements (R.code src)) s f)
    (described : R.StrandDescribed src ((ms j).asStatements (R.code src))
      ((PrefixInduction.prior ms j).map (Machine.asStatements (R.code src))) s f)
    (view : f = g.asStatement (viewNames (ms j).running)) (raw : Ready (ms j) s g)
    {site : SourceSite} (at_ : (R.code src).siteAt g.point = some site) (form : site.form = .run)
    {fn : SourceFn} (body : (R.code src).base.source.fn? site.fn = some fn) (yes : site.ready fn g.point = true)
    {p : SPos} (hp : p ∈ site.positions) {pi : PosInfo} (info : posInfo fn p = some pi) {a : ActId} {n : String}
    (read : R.ReadsRoot src ((ms j).asStatements (R.code src))
      ((PrefixInduction.prior ms j).map (Machine.asStatements (R.code src))) s f (.binding a n)) :
    InScope (ms j) g fn p pi a n := by
  have hf : fn ∈ (R.source src).fns := List.mem_of_find?_eq_some body
  have name : fn.name = site.fn := by simpa using List.find?_some body
  have hs : site ∈ (R.code src).sites := List.mem_of_find?_eq_some at_
  have sites : (R.code src).sites.isEmpty = false := by
    cases h : (R.code src).sites with
    | nil => rw [h] at hs; cases hs
    | cons => rfl
  have reach := path.started (Nat.le_refl j)
  have live := raw.1
  have here := located (b := R.started src start received) typed formed texts once reach ordered
  have viewed : (R.code src).siteAt f.point = some site := by
    rw [view]
    exact (siteAt_viewed _ g.point).trans at_
  obtain ⟨atFn, atPos, zero, _, uncalled⟩ := RunLaunches.site_point at_ form
  have same : f.readAct = g.readAct := by rw [view, frame_reads]
  have act : f.readAct = reaching g.point.inside g.act := by
    rw [same]
    change g.point.callAct?.getD (reaching g.point.inside g.act) = _
    rw [uncalled]
    rfl
  obtain ⟨r, record, origin⟩ := runRecord (received := received) accepts reads laws (PrefixInduction.actual path)
    ready viewed form body read
  obtain ⟨_, y, look, _, _, mode, fs, head⟩ := id raw
  have hy : y ∈ (ms j).strands := List.mem_of_find?_eq_some look
  have top : g ∈ y.frames := by rw [head]; exact List.mem_cons_self
  obtain ⟨good, stay⟩ := (SourceStops.settled
    (rowsStay (b := R.started src start received) typed formed texts once) reach y hy).1 g top
  have found : (R.code src).base.source.fn? g.point.fn = some fn := by rw [atFn]; exact body
  have runs : fnOf (R.code src) g.point = some fn :=
    (fnOf_here good uncalled (by rw [zero]; decide)).trans found
  have nest := nested (b := R.started src start received) typed formed texts once reach ordered hy
  rcases origin with ⟨rfl, plain, root, kept, st, ver, state, has⟩ | ⟨x, _, q, points, target⟩ |
      ⟨b, key, origin, _, opened⟩
  · -- A binding at its own place.
    rw [act]
    have copies := (copiesAndTargets (b := R.started src start received) typed formed texts once entry rows path
      ordered live).1
    refine InScope.binding (b := R.started src start received) reads names caller rows reach
      (recorded typed formed texts once reach ordered) copies raw at_ form body yes root fun v get => ?_
    obtain ⟨b, i, whole, led, _⟩ := launched stay good at_ form found
    obtain ⟨t, stands, _⟩ := led.runs
    have even : b.length % 2 = 0 := by
      have odd := Formed.stmtAt_length _ _ _ stands
      rw [List.length_append, List.length_singleton] at odd
      omega
    have first : site.first = b ++ [i] := atPos.symm.trans whole
    have before : n ∈ rootsBefore fn (b ++ [i]) := by
      unfold ScopeRoots.Kept at kept
      rw [ite_eq_left (.inl rfl), first] at kept
      exact (ScopeRoots.first_before reads hf stands kept).1
    refine ⟨firstOutside formed hs form body hp info (by rw [first]; exact ScopeRoots.before_point before),
      fun binds => ?_, fun d name' mem hit => ?_⟩
    · obtain ⟨_, _, _, shape⟩ := formed site hs
      simp only [form] at shape
      obtain ⟨rest, positions⟩ := SiteEdges.positions_cons shape.1 shape.2.1
      rw [first] at positions
      obtain ⟨k, _, rfl⟩ := mem_run led.found hp
      refine ⟨rebound_used reads hf even positions hp before binds, ?_⟩
      have is : isReference fn ((fnPositions fn).length + 1) n = true := by
        unfold boundRefs at binds
        exact (Bool.and_eq_true_iff.mp (List.mem_filter.mp binds).2).2
      obtain ⟨inputs, walked, _, _, _⟩ := described
      obtain ⟨st', val, state', _, covers, _⟩ := covered (R.setting src) (R.symbolic src) (R.derives src) _ _
        inputs laws sound accepts.headers (acceptedCodeFormed R src accepts reads) (traced_run walked.traced)
      let pt : SourcePt := { fn := site.fn, pos := site.first }
      have point : SPt.of f.point = SPt.of pt := by
        obtain ⟨eq, pos, _, phase, call⟩ := RunLaunches.site_point viewed form
        rw [SPt.of_plain (pt := pt) rfl]
        simp [SPt.of, eq, pos, phase, call, pt]
      rw [point] at state'
      cases state.symm.trans state'
      have place : (R.reading src ((ms j).asStatements (R.code src))
          ((PrefixInduction.prior ms j).map (Machine.asStatements (R.code src))) s f).place n =
            some (Place.binding f.readAct n) := by
        rw [(Arrivals.reading_record record).2.1]
        unfold placesAt
        rw [plain]
      have holds := KnownReferents.holds_reference accepts reads laws hf (pt := pt) name.symm rfl state covers is root
        has place (h := v.renamed (viewNames (ms j).running)) (by
          rw [act]
          exact (JoinFrozen.get_nil _ _).trans (viewedSlot sites here hy head get))
      cases v with
      | owned => cases holds
      | ref => rfl
      | range => rfl
    · obtain ⟨q, hq, is⟩ := MemberInputs.namedPlace mem
      have only := (declaredTargets (b := R.started src start received) typed formed texts once names store reads
        entry caller rows path ordered live _ v get (fun a' n' eq => by
          cases eq
          exact ⟨.inr (bindingNotInput reads hf root), root_unopened reads hf root⟩) q hq d name' is).2
      have reachable : ∃ h ∈ y.frames, h.act = d ∧ Encloses (R.code src) h g := by
        rcases hit with rfl | rfl
        · exact base_frame nest top uncalled
        · exact home_frame name' nest top uncalled
      obtain ⟨h, hh, own, rel⟩ := reachable
      exact target_outside hy mode hh good stay at_ form found hp info runs rel (by rw [own]; exact only)
  · -- What a parameter was given on entry.
    rw [same] at record points
    exact parameterScope ⟨ty, typed, texts, once⟩ formed sites (PrefixInduction.actual path) rows ordered raw uncalled
      record points target fn p pi
  · rcases opened with ⟨_, rfl, eq⟩ | ⟨q, hit, target⟩
    · -- The key of a state no arrival has recorded.
      obtain ⟨t, x, target, stands, kind, mem, id_⟩ := origin
      have id_ : n = referentName (binderName x (b ++ [0])) := eq.trans id_
      obtain ⟨h, hh, own, rel⟩ := home_frame n nest top uncalled
      have empty : (ms j).store.root? (.binding (homeIn g.point.inside g.act n) n) = none := by
        rw [← own]
        exact slotsEmpty (b := R.started src start received) typed formed texts once names store reads entry caller
          args rows path ordered live hy mode hh (rel.runs.trans runs) (by rw [id_]; exact stateOpened _ _)
      refine .inl ⟨act, .inr (.inr ⟨fun z => ?_, empty⟩), fun v get => ?_⟩
      · rw [id_]
        exact stateNotInput reads hf stands kind mem z
      · cases empty.symm.trans get
    · -- An opened state is an object's.
      obtain ⟨i, is⟩ := openedState (received := received) typed formed texts once reads sites
        (PrefixInduction.actual path) rows ordered record hit
      cases is.symm.trans target

/-- Each step of a run's launch leaves the roots its first statement reads as
they were, and their activations in the store or out of it as they were. -/
theorem launchReading {u : Machine SourcePt} {from_ : StepSource}
    (accepts : R.Accepts src) (reads : R.Reads src) (laws : StateLaws (R.setting src))
    (sound : DerivesSound (R.setting src) (R.derives src)) (covered : StepStaysCovered)
    (typed : sourceRejections (R.code src).base.params (R.code src).base.source ty = [])
    (formed : SitesFormed (R.code src)) (texts : ReaderTexts (R.code src).base.params (R.code src).base.source)
    (once : ty.SettlesAsRows (R.code src).base.params (R.code src).base.source)
    (names : ReaderNames (R.code src).base.params (R.code src).base.source)
    (store : BorrowsStorage (R.code src).base.source (R.code src).base.params)
    (entry : (Code.entryStart (P := SourcePt) (R.started src start received)).Formed)
    (caller : (Code.entryStart (P := SourcePt) (R.started src start received)).CallerPlain)
    (args : ∀ a ∈ (Code.entryStart (P := SourcePt) (R.started src start received)).args, namesOpened a.1 = false)
    (rows : RowsStayLocalIn (R.started src start received) env (ms j))
    (path : RunTo (R.started src start received) env ms j)
    (described : R.StrandDescribed src ((ms j).asStatements (R.code src))
      ((PrefixInduction.prior ms j).map (Machine.asStatements (R.code src))) s f)
    (step : stepAt (R.started src start received) env (ms j) from_ = some u) (ordered : NoneTaken u)
    (ready : Ready ((ms j).asStatements (R.code src)) s f) (run : (R.code src).launchesRun f.point = true)
    (changed : u.strand? s ≠ (ms j).strand? s) :
    (∀ r, R.ReadsRoot src ((ms j).asStatements (R.code src))
        ((PrefixInduction.prior ms j).map (Machine.asStatements (R.code src))) s f r →
      (u.asStatements (R.code src)).store.root? r = ((ms j).asStatements (R.code src)).store.root? r) ∧
    (∀ a n, R.ReadsRoot src ((ms j).asStatements (R.code src))
        ((PrefixInduction.prior ms j).map (Machine.asStatements (R.code src))) s f (.binding a n) →
      (a ∈ (u.asStatements (R.code src)).store.acts ↔ a ∈ ((ms j).asStatements (R.code src)).store.acts)) :=
  have before := ordered.before (path.started (Nat.le_refl j)) (.step _ _ _ from_ step (.refl _))
  runReadingAt (b := R.started src start received) typed formed texts once entry rows path step ordered ready run
    changed fun _ view raw _ at_ form _ body yes _ hp _ info _ _ read =>
      runScope accepts reads laws sound covered typed formed texts once names store entry caller args rows path before
        ready described view raw at_ form body yes hp info read

#print axioms runScope
#print axioms launchReading

end Kernel.DescribeProof.MemberStacks
