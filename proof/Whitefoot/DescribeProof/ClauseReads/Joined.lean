module

public import Whitefoot.DescribeProof.Forms.Points
public import Whitefoot.RowReasons.Sites
public import Whitefoot.SourceRowsProof

/-!
# The join of a started call passes no reference (part L8)

A started call takes no reference [WAIT-3], so `startCall` gives a call only
where it passes none. Each continuation in a source's symbolic code is the call
of one of its edges (`continuation_edge`), a row joins one context only at the
phase that binds a started call's result (`joinOne_phase`), and an edge from
such a point has a call that `startCall` gives. So the call that a row joins
passes no reference (`joined_passes_none`).
-/

@[expose] public section


namespace Kernel

namespace ClauseReads

open DescribeProof.Formed

variable {σ : StateSetting}

/-! ## The points at which a row joins one context -/

/-- A row of a code joins one context only at a statement's phase 5. -/
theorem joinOne_phase (c : SiteCode) (pt : SourcePt) (act : ActId) :
    RowFinishes (fun ctl => match ctl with
      | .joinOne _ _ => pt.phase = 5
      | _ => True) (Code.rowAt c pt act) := by
  let joins := fun (ph : Nat) (ctl : Control SourcePt) => match ctl with
    | .joinOne _ _ => ph = 5
    | _ => True
  have source : ∀ (c : SiteCode) (q : SourcePt), RowFinishes (joins q.phase)
      (sourceRowOf c.base.params c.base.source posInfo q act) := by
    intro c q
    refine (sourceRowWith_joins (fun q _ => q) c.base.params c.base.source posInfo q act).mono fun ctl h => ?_
    cases ctl with
    | joinOne _ _ =>
      obtain ⟨_, _, _, _, phase, _⟩ := h
      exact phase
    | _ => exact True.intro
  have plain : ∀ (c : SiteCode) (q : SourcePt), RowFinishes (joins q.phase) (c.plainRow q act) := fun c q =>
    c.plainRow_finishes q act (source c q) (fun _ => True.intro) fun _ _ _ _ => True.intro
  refine c.rowAt_cases pt act (K := RowFinishes (joins pt.phase)) (fun _ site => ?_)
    (source c pt) (fun _ => plain c pt) (.finish _ True.intro)
    (fun w => w.handBack_finishes act True.intro)
    (fun _ _ _ _ => memberCallRow_finishes _ _ _ _ fun _ _ _ _ _ => True.intro)
    fun w _ _ => w.row_finishes act (fun ctl h => ?_) (plain c.marking { pt with caller := none })
  · refine (RowReasons.siteRow_controls site act).mono fun ctl h => ?_
    rcases h with ⟨_, _, _, rfl⟩ | ⟨_, rfl, _⟩ <;> exact True.intro
  · cases ctl <;> exact h

/-! ## The edges that join -/

/-- No edge's call passes a reference. -/
def PassNone (es : List (SymEdge σ)) : Prop := ∀ e ∈ es, ∀ c, e.call = some c → c.info.refs = []

private theorem none_nil : PassNone ([] : List (SymEdge σ)) := fun _ h => by cases h

private theorem none_mk {f : SourceFn} {pt : SourcePt} {established : List String} {k : Nat} {q : Option Arrival}
    {acts : List (Act σ)} {call : Option (SymCall σ)} {owns : List (String × String)}
    (h : ∀ c, call = some c → c.info.refs = []) : PassNone (mkEdge f pt established k q acts call owns) := by
  intro e he c called
  unfold mkEdge at he
  obtain ⟨⟨⟨pos, phase⟩, passed⟩, _, rfl⟩ := List.mem_map.1 he
  cases call with
  | none => cases called
  | some c0 =>
    cases called
    exact h c0 rfl

theorem startCall_refs {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {rd : ActReads σ} {fuel : Nat}
    {caller : String} {e : Tree} {launch : String → String} {result site : String} {acts : List (Act σ)} {info : CallInfo σ}
    (h : startCall prm sp src caller rd fuel e launch result site = some (acts, info)) : info.refs = [] := by
  unfold startCall at h
  obtain ⟨⟨g, args⟩, _, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨decl, _, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨⟨acts', info'⟩, _, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨u, passed, h⟩ := Option.bind_eq_some_iff.1 h
  have h : some (acts', info') = some (acts, info) := h
  cases h
  unfold guard at passed
  split at passed
  · rename_i none_
    exact List.isEmpty_iff.1 none_
  · exact absurd (show (none : Option Unit) = some u from passed) (by simp)

private theorem stmtEdges_join (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (f : SourceFn)
    {pt : SourcePt} (s : Tree) (rd : ActReads σ) (fuel : Nat) (phase : pt.phase = 5) :
    PassNone (stmtEdges prm sp src f pt s rd fuel) := by
  unfold stmtEdges
  extract_lets nm nm0 next resume edge again expr? callEdgeWith callEdge taken onEdge branches
    armPattern armSteps held armEdges returned outcome outcomeArms succeeded resultTy failure failed
    exitValue ending returning returningCall objectEdge startEdge names list listed b site discarding alone
    form i moved fields apart values
  have hEdge : ∀ (k : Nat) q acts owns, PassNone (edge k q acts none owns) :=
    fun _ _ _ _ => none_mk fun _ h => by cases h
  have hJoin : ∀ (k : Nat) q acts (c : SymCall σ) owns, c.info.refs = [] → PassNone (edge k q acts (some c) owns) :=
    fun _ _ _ _ _ h => none_mk fun _ eq => by cases eq; exact h
  clear_value callEdgeWith callEdge onEdge branches armEdges ending returning returningCall objectEdge
    startEdge edge apart site listed discarding alone
  have early : ¬ leavePhase 0 ≤ pt.phase := by
    rw [phase]
    decide
  rw [ite_eq_right early]
  clear early
  generalize (testKind? s).getD s.prod = d
  generalize pt.phase = at_ at phase ⊢
  split
  all_goals first
    | exact none_nil
    | (exfalso; omega)
    | skip
  all_goals
    repeat' first
      | exact none_nil
      | exact hJoin _ _ _ _ _ (startCall_refs (by assumption))
      | split
      | (dsimp only)

/-- An edge from a point at which a row joins one context has a call that
passes no reference, where it has one. -/
theorem symEdges_join (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (f : SourceFn) {pt : SourcePt}
    (phase : pt.phase = 5) : PassNone (symEdgesOf prm sp src f pt) := by
  unfold symEdgesOf
  split
  · exact none_nil
  · rename_i s0 _
    dsimp only
    have listed : listStage? prm src f.name s0.stmt pt.phase = none := by simp [listStage?, phase]
    split
    · rename_i found
      rw [listed] at found
      cases found
    · split
      · exact stmtEdges_join _ _ _ _ _ _ _ phase
      · split
        · rename_i first
          rw [phase] at first
          exact absurd first (by decide)
        · split
          · rename_i second
            rw [phase] at second
            exact absurd second (by decide)
          · exact stmtEdges_join _ _ _ _ _ _ _ phase

/-! ## The continuations of a code -/

/-- A walk's points are the ones it was given and those of the invariant
statements it passes. -/
private theorem passChain_points (f : SourceFn) (inv : SPos → Option LocalInvariant) (base : SPt) (label : String) :
    ∀ (passed : List Passed) (start : SPt × List (Act σ)) (j : Nat) (pts : List (SPt × Into σ SPt)),
      ∀ x ∈ (passChain f inv base label start passed j pts).1,
        x ∈ pts ∨ ∃ p acts i site, x.2 = .invariant p acts i site := by
  intro passed
  induction passed with
  | nil => intro start j pts x hx; exact .inl (by simpa [passChain] using hx)
  | cons p rest ih =>
    intro start j pts x hx
    cases p with
    | header q => exact .inl (by simpa [passChain] using hx)
    | invariant ipos =>
      cases found : inv ipos with
      | none =>
        have step : passChain f inv base label start (.invariant ipos :: rest) j pts =
            passChain f inv base label start rest (j + 1) pts := by
          simp only [passChain, found]
        rw [step] at hx
        exact ih start (j + 1) pts x hx
      | some i =>
        obtain ⟨keep, step⟩ : ∃ keep : Act σ → Bool,
            passChain f inv base label start (.invariant ipos :: rest) j pts =
              passChain f inv base label
                ({ base with tag := s!"{label} invariant {j}" }, (start.2.partition keep).1) rest (j + 1)
                (pts ++ [({ base with tag := s!"{label} invariant {j}" },
                  .invariant start.1 (start.2.partition keep).2 i s!"invariant {ipos}")]) := by
          refine ⟨fun | .leave r => (rootsBefore f ipos).contains r | _ => false, ?_⟩
          rw [passChain]
          simp only [found]
          rfl
        rw [step] at hx
        rcases ih _ _ _ x hx with mem | made
        · rcases List.mem_append.1 mem with mem | mem
          · exact .inl mem
          · refine .inr ⟨start.1, (start.2.partition keep).2, i, s!"invariant {ipos}", ?_⟩
            rw [List.mem_singleton.1 mem]
        · exact .inr made

private theorem walk_none {f : SourceFn} {inv : SPos → Option LocalInvariant} {base : SPt} {label : String}
    {passed : List Passed} {start : SPt × List (Act σ)} {j : Nat} {q p : SPt} {before after : List (Act σ)}
    {info : CallInfo σ} (h : (q, Into.continuation p before info after) ∈ (passChain f inv base label start passed j []).1) :
    False := by
  rcases passChain_points f inv base label passed start j [] _ h with h | ⟨_, _, _, _, eq⟩
  · cases h
  · cases eq

/-- A continuation in a function's code is the call of one of its edges. -/
theorem table_continuation (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (f : SourceFn)
    (settled : List (SPt × HeaderInfo)) {sig : EntrySig σ} (entry : sp.entry f = some sig) {q p : SPt}
    {before after : List (Act σ)} {info : CallInfo σ}
    (h : (q, Into.continuation p before info after) ∈ (buildFn prm sp src f settled).table) :
    ∃ e c, e ∈ symEdgesOf prm sp src f e.src ∧ e.call = some c ∧ c.info = info ∧ SPt.of e.src = p := by
  have own : ∀ e, e ∈ liveEdges prm sp src f ∨ e ∈ exitEdges prm sp src f → e ∈ symEdgesOf prm sp src f e.src := by
    intro e he
    rcases he with he | he
    · have mem := (List.mem_filter.1 he).1
      rw [fnEdges_eq] at mem
      exact (edge_at prm sp src f (List.mem_filter.1 mem).1).1
    · have mem := (List.mem_filter.1 he).1
      rw [fnEdges_eq] at mem
      exact (edge_at prm sp src f (List.mem_filter.1 mem).1).1
  rw [buildFn_table prm sp src f settled entry] at h
  rcases List.mem_append.1 h with h | h
  · rcases List.mem_append.1 h with h | h
    · rcases List.mem_append.1 h with h | h
      · rcases List.mem_append.1 h with h | h
        · -- The entry's points.
          exfalso
          rcases List.mem_append.1 h with h | h
          · rcases List.mem_cons.1 h with h | h
            · cases (Prod.mk.inj h).2
            · unfold entryChain at h
              exact walk_none h
          · cases (Prod.mk.inj (List.mem_singleton.1 h)).2
        · -- The points of the chains.
          obtain ⟨c, hc, h⟩ := List.mem_flatMap.1 h
          obtain ⟨e, he, rfl⟩ := List.mem_map.1 hc
          have h : (q, Into.continuation p before info after) ∈ (chainOf f (sp.localInvariant f) e).2.1 := h
          cases called : e.call with
          | none =>
            exfalso
            have shape : chainOf f (sp.localInvariant f) e =
                (e, passChain f (sp.localInvariant f) (SPt.of e.src) s!"edge {e.k}" (SPt.of e.src, e.acts)
                  e.passed 0 []) := by
              unfold chainOf
              rw [called]
            rw [shape] at h
            exact walk_none h
          | some c =>
            obtain ⟨leaves, after', shape⟩ : ∃ leaves after', chainOf f (sp.localInvariant f) e =
                (e, passChain f (sp.localInvariant f) (SPt.of e.src) s!"edge {e.k}" (e.callPoint, leaves) e.passed 0
                  [(e.callPoint, .continuation (SPt.of e.src) e.acts c.info after')]) :=
              ⟨_, _, by unfold chainOf; rw [called]⟩
            rw [shape] at h
            rcases passChain_points f _ _ _ _ _ _ _ _ h with h | ⟨_, _, _, _, eq⟩
            · have eq := (Prod.mk.inj (List.mem_singleton.1 h)).2
              injection eq with at_ _ call _
              exact ⟨e, c, own e (.inl he), called, call.symm, at_.symm⟩
            · cases eq
      · -- A header's points.
        exfalso
        obtain ⟨part, hp, h⟩ := List.mem_flatMap.1 h
        obtain ⟨q', _, found⟩ := List.mem_filterMap.1 hp
        obtain ⟨e, _, _, rest, header, shape⟩ := headerPart_facts prm sp src f settled found
        rw [shape] at h
        rcases List.mem_append.1 h with h | h
        · rcases List.mem_cons.1 h with h | h
          · cases (Prod.mk.inj h).2
          · exact walk_none h
        · cases (Prod.mk.inj (List.mem_singleton.1 h)).2
    · -- A point that is no header's.
      exfalso
      obtain ⟨r, hr, eq⟩ := List.mem_map.1 h
      obtain ⟨t, _, is⟩ := List.mem_filterMap.1 hr
      unfold joinedOf at is
      dsimp only at is
      split at is
      · cases is
      · cases is
        cases (Prod.mk.inj eq).2
      · split at is
        · cases is
          cases (Prod.mk.inj eq).2
        · cases is
  · -- The ends of the activations.
    obtain ⟨r, hr, h⟩ := List.mem_flatMap.1 h
    obtain ⟨e, he, found⟩ := List.mem_filterMap.1 hr
    unfold SymEdge.exitPoints at found
    cases ex : e.exit with
    | none => simp [ex] at found
    | some v =>
      simp only [ex, Option.map_some, Option.some.injEq] at found
      subst found
      cases called : e.call with
      | none =>
        simp only [called, List.mem_singleton, Prod.mk.injEq] at h
        cases h.2
      | some c =>
        simp only [called, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
        rcases h with h | h
        · injection h.2 with at_ _ call _
          exact ⟨e, c, own e (.inr he), called, call.symm, at_.symm⟩
        · cases h.2

private theorem walk_entry {f : SourceFn} {inv : SPos → Option LocalInvariant} {base : SPt} {label : String}
    {passed : List Passed} {start : SPt × List (Act σ)} {j : Nat} {q : SPt} {sig : EntrySig σ}
    (h : (q, Into.entry sig) ∈ (passChain f inv base label start passed j []).1) : False := by
  rcases passChain_points f inv base label passed start j [] _ h with h | ⟨_, _, _, _, eq⟩
  · cases h
  · cases eq

/-- A function's code is entered by the function's signature alone. -/
theorem table_entry (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (f : SourceFn)
    (settled : List (SPt × HeaderInfo)) {sig sig' : EntrySig σ} (entry : sp.entry f = some sig) {q : SPt}
    (h : (q, Into.entry sig') ∈ (buildFn prm sp src f settled).table) : sig' = sig := by
  rw [buildFn_table prm sp src f settled entry] at h
  rcases List.mem_append.1 h with h | h
  · rcases List.mem_append.1 h with h | h
    · rcases List.mem_append.1 h with h | h
      · rcases List.mem_append.1 h with h | h
        · -- The entry's points.
          rcases List.mem_append.1 h with h | h
          · rcases List.mem_cons.1 h with h | h
            · injection (Prod.mk.inj h).2
            · unfold entryChain at h
              exact (walk_entry h).elim
          · cases (Prod.mk.inj (List.mem_singleton.1 h)).2
        · -- The points of the chains.
          exfalso
          obtain ⟨c, hc, h⟩ := List.mem_flatMap.1 h
          obtain ⟨e, he, rfl⟩ := List.mem_map.1 hc
          have h : (q, Into.entry sig') ∈ (chainOf f (sp.localInvariant f) e).2.1 := h
          cases called : e.call with
          | none =>
            have shape : chainOf f (sp.localInvariant f) e =
                (e, passChain f (sp.localInvariant f) (SPt.of e.src) s!"edge {e.k}" (SPt.of e.src, e.acts)
                  e.passed 0 []) := by
              unfold chainOf
              rw [called]
            rw [shape] at h
            exact walk_entry h
          | some c =>
            obtain ⟨leaves, after', shape⟩ : ∃ leaves after', chainOf f (sp.localInvariant f) e =
                (e, passChain f (sp.localInvariant f) (SPt.of e.src) s!"edge {e.k}" (e.callPoint, leaves) e.passed 0
                  [(e.callPoint, .continuation (SPt.of e.src) e.acts c.info after')]) :=
              ⟨_, _, by unfold chainOf; rw [called]⟩
            rw [shape] at h
            rcases passChain_points f _ _ _ _ _ _ _ _ h with h | ⟨_, _, _, _, eq⟩
            · cases (Prod.mk.inj (List.mem_singleton.1 h)).2
            · cases eq
      · -- A header's points.
        exfalso
        obtain ⟨part, hp, h⟩ := List.mem_flatMap.1 h
        obtain ⟨q', _, found⟩ := List.mem_filterMap.1 hp
        obtain ⟨e, _, _, rest, header, shape⟩ := headerPart_facts prm sp src f settled found
        rw [shape] at h
        rcases List.mem_append.1 h with h | h
        · rcases List.mem_cons.1 h with h | h
          · cases (Prod.mk.inj h).2
          · exact walk_entry h
        · cases (Prod.mk.inj (List.mem_singleton.1 h)).2
    · -- A point that is no header's.
      exfalso
      obtain ⟨r, hr, eq⟩ := List.mem_map.1 h
      obtain ⟨t, _, is⟩ := List.mem_filterMap.1 hr
      unfold joinedOf at is
      dsimp only at is
      split at is
      · cases is
      · cases is
        cases (Prod.mk.inj eq).2
      · split at is
        · cases is
          cases (Prod.mk.inj eq).2
        · cases is
  · -- The ends of the activations.
    exfalso
    obtain ⟨r, hr, h⟩ := List.mem_flatMap.1 h
    obtain ⟨e, he, found⟩ := List.mem_filterMap.1 hr
    unfold SymEdge.exitPoints at found
    cases ex : e.exit with
    | none => simp [ex] at found
    | some v =>
      simp only [ex, Option.map_some, Option.some.injEq] at found
      subst found
      cases called : e.call with
      | none =>
        simp only [called, List.mem_singleton, Prod.mk.injEq] at h
        cases h.2
      | some c =>
        simp only [called, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
        rcases h with h | h
        · cases h.2
        · cases h.2

variable {R : Reader} {src : SourceProgram}

/-- What enters a point of a source's code is listed with it, but for a point
the code has not. -/
theorem into_listed {q : SPt} {i : Into (R.setting src) SPt} (into : SymCode.into (R.symbolic src) q = i)
    (other : i ≠ .step q []) : (q, i) ∈ (R.symbolic src).table := by
  have into : (((R.symbolic src).table.find? (·.1 == q)).map (·.2)).getD (.step q []) = i := into
  cases found : (R.symbolic src).table.find? (·.1 == q) with
  | none =>
    rw [found] at into
    exact absurd into.symm other
  | some x =>
    rw [found] at into
    have mem := List.mem_of_find?_eq_some found
    have key := List.find?_some found
    obtain ⟨q', i'⟩ := x
    have key : q' = q := by simpa using key
    have into : i' = i := into
    rw [← key, ← into]
    exact mem

/-- A signature the code enters a function by is the one the source gives the
function of that name. -/
theorem entry_declared (reads : R.Reads src) {q : SPt} {sig : EntrySig (R.setting src)}
    (into : SymCode.into (R.symbolic src) q = .entry sig) :
    ∃ f ∈ (R.source src).fns, q.fn = f.name ∧ (R.stateParams src).entry f = some sig := by
  have mem := into_listed into (fun eq => by cases eq)
  rw [symbolic_table] at mem
  obtain ⟨f, hf, mem⟩ := List.mem_flatMap.1 mem
  have named := part_named R src reads hf _ mem
  obtain ⟨settled, sig', entry, table, _⟩ := part_built R src reads f hf
  rw [table] at mem
  rw [table_entry _ _ _ f settled entry mem]
  exact ⟨f, hf, named, entry⟩

/-- A continuation of a source's code is the call of an edge of one of its
functions, from the point it continues. -/
theorem continuation_edge (reads : R.Reads src) {q p : SPt} {before after : List (Act (R.setting src))}
    {info : CallInfo (R.setting src)}
    (into : SymCode.into (R.symbolic src) q = .continuation p before info after) :
    ∃ f ∈ (R.source src).fns, ∃ e c,
      e ∈ symEdgesOf (R.params src) (R.stateParams src) (R.source src) f e.src ∧ e.call = some c ∧ c.info = info ∧
        SPt.of e.src = p := by
  have into : (((R.symbolic src).table.find? (·.1 == q)).map (·.2)).getD (.step q []) =
      .continuation p before info after := into
  cases found : (R.symbolic src).table.find? (·.1 == q) with
  | none =>
    rw [found] at into
    cases into
  | some x =>
    rw [found] at into
    have mem := List.mem_of_find?_eq_some found
    obtain ⟨q', i⟩ := x
    have eq : i = .continuation p before info after := into
    subst eq
    rw [symbolic_table] at mem
    obtain ⟨f, hf, mem⟩ := List.mem_flatMap.1 mem
    obtain ⟨settled, sig, entry, table, _⟩ := part_built R src reads f hf
    rw [table] at mem
    obtain ⟨e, c, here, called, same, at_⟩ := table_continuation _ _ _ f settled entry mem
    exact ⟨f, hf, e, c, here, called, same, at_⟩

/-- A call the code lists at a point where a row joins one context passes no
reference. -/
theorem five_passes_none (reads : R.Reads src) {q : SPt} {pt : SourcePt} {before after : List (Act (R.setting src))}
    {info : CallInfo (R.setting src)}
    (source : pt.sourcePhase = pt.phase)
    (into : SymCode.into (R.symbolic src) q = .continuation (SPt.of pt) before info after)
    (phase : pt.phase = 5) : info.refs = [] := by
  obtain ⟨f, _, e, c, here, called, rfl, at_⟩ := continuation_edge reads into
  have joined : (SPt.of pt).phase = 5 := by
    simp [SPt.of, memberReturnPhase, source, phase]
  have same : e.src.phase = 5 := by
    have read := (congrArg SPt.phase at_).trans joined
    simp only [SPt.of, SourcePt.sourcePhase] at read
    split at read
    · contradiction
    · split at read
      · contradiction
      · exact read
  exact symEdges_join _ _ _ f same e here c called

/-- A call that a row joins passes no reference, so each parameter of its return
holds a value. -/
theorem joined_passes_none (reads : R.Reads src) {q : SPt} {g : Frame SourcePt} {before after : List (Act (R.setting src))}
    {info : CallInfo (R.setting src)}
    (source : g.point.sourcePhase = g.point.phase)
    (into : SymCode.into (R.symbolic src) q = .continuation (SPt.of g.point) before info after)
    {r : StrandReach} {s store : Store} {prior events : List RowEvent} {dest : Place} {next : SourcePt}
    (row : execRow r (Code.rowAt (R.code src) g.point g.act) s prior = .ok store events (.joinOne dest next)) :
    info.refs = [] :=
  five_passes_none reads source into (own_execRow_finishes r (joinOne_phase (R.code src) g.point g.act) row)

end ClauseReads
end Kernel
