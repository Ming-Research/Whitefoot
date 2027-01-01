module

public import Whitefoot.DescribeProof.Formed.Keys
public import Whitefoot.StateAcceptance
public import Whitefoot.StateProof.Extend
public import Whitefoot.StateProof.Measures
public import Whitefoot.DescribeStatements.Formed

/-!
# The symbolic code of an accepted program is formed (#1910)

`srcCode` lists no point twice and orders every point of its table
(`ordered`), so with acceptance's own check of each transfer the code is
formed (`acceptedCodeFormed`), and every state it computes is well formed
(`accepted_states`).
-/

@[expose] public section


namespace Kernel.DescribeProof.Formed

variable {σ : StateSetting}

/-- Each point whose entry takes states only from points of `order` is one of
them. -/
def Maximal (order : List SPt) (table : List (SPt × Into σ SPt)) : Prop :=
  ∀ x ∈ table, (∀ d ∈ x.2.deps, d ∈ order) → x.1 ∈ order

/-! ## The invariant points a walk passes -/

theorem passChain_facts (f : SourceFn) (inv : SPos → Option LocalInvariant) (base : SPt) (label : String) :
    ∀ (passed : List Passed) (start : SPt × List (Act σ)) (j : Nat) (pts : List (SPt × Into σ SPt)),
      ∃ new, (passChain f inv base label start passed j pts).1 = pts ++ new ∧
        (∀ x ∈ new, ∃ i, j ≤ i ∧ x.1 = { base with tag := s!"{label} invariant {i}" }) ∧
        (new.map (·.1)).Nodup ∧
        (passChain f inv base label start passed j pts).2.2.map (·.1) = headerOf passed ∧
        ∀ (order : List SPt) (table : List (SPt × Into σ SPt)), Maximal order table →
          (∀ x ∈ new, x ∈ table) → start.1 ∈ order →
          (∀ x ∈ new, ∀ d ∈ x.2.deps, d ∈ order) ∧
            (passChain f inv base label start passed j pts).2.1.1 ∈ order := by
  intro passed
  induction passed with
  | nil =>
    intro start j pts
    exact ⟨[], by simp [passChain], by simp, by simp, by simp [passChain, headerOf],
      fun _ _ _ _ h => ⟨by simp, by simpa [passChain] using h⟩⟩
  | cons p rest ih =>
    intro start j pts
    cases p with
    | header q =>
      exact ⟨[], by simp [passChain], by simp, by simp, by simp [passChain, headerOf],
        fun _ _ _ _ h => ⟨by simp, by simpa [passChain] using h⟩⟩
    | invariant ipos =>
      have header : headerOf (Passed.invariant ipos :: rest) = headerOf rest := by
        simp [headerOf]
      cases found : inv ipos with
      | none =>
        have step : passChain f inv base label start (.invariant ipos :: rest) j pts =
            passChain f inv base label start rest (j + 1) pts := by
          simp only [passChain, found]
        obtain ⟨new, list, keys, nodup, head, fed⟩ := ih start (j + 1) pts
        rw [step, header]
        refine ⟨new, list, fun x hx => ?_, nodup, head, fed⟩
        obtain ⟨i, le, eq⟩ := keys x hx
        exact ⟨i, by omega, eq⟩
      | some i =>
        obtain ⟨later, now, step⟩ : ∃ later now, passChain f inv base label start (.invariant ipos :: rest) j pts =
            passChain f inv base label ({ base with tag := s!"{label} invariant {j}" }, later) rest (j + 1)
              (pts ++ [({ base with tag := s!"{label} invariant {j}" },
                .invariant start.1 now i s!"invariant {ipos}")]) :=
          ⟨_, _, by rw [passChain]; simp only [found]; rfl⟩
        obtain ⟨new, list, keys, nodup, head, fed⟩ :=
          ih ({ base with tag := s!"{label} invariant {j}" }, later) (j + 1)
            (pts ++ [({ base with tag := s!"{label} invariant {j}" },
              .invariant start.1 now i s!"invariant {ipos}")])
        rw [step, header]
        refine ⟨({ base with tag := s!"{label} invariant {j}" },
          .invariant start.1 now i s!"invariant {ipos}") :: new, by rw [list]; simp, ?_, ?_, head, ?_⟩
        · intro x hx
          rcases List.mem_cons.1 hx with rfl | hx
          · exact ⟨j, Nat.le_refl _, rfl⟩
          · obtain ⟨i, le, eq⟩ := keys x hx
            exact ⟨i, by omega, eq⟩
        · rw [List.map_cons, List.nodup_cons]
          refine ⟨fun mem => ?_, nodup⟩
          obtain ⟨x, hx, same⟩ := List.mem_map.1 mem
          obtain ⟨i', le, eq⟩ := keys x hx
          rw [eq] at same
          have := invariant_tag label _ _ (congrArg SPt.tag same)
          omega
        · intro order table maximal sub first
          have here : ({ base with tag := s!"{label} invariant {j}" } : SPt) ∈ order :=
            maximal _ (sub _ List.mem_cons_self) (by simpa [Into.deps] using first)
          obtain ⟨deps, last⟩ := fed order table maximal (fun x hx => sub x (List.mem_cons_of_mem _ hx)) here
          refine ⟨fun x hx => ?_, last⟩
          rcases List.mem_cons.1 hx with rfl | hx
          · simpa [Into.deps] using first
          · exact deps x hx

/-! ## An edge's chain -/

theorem chainOf_edge (f : SourceFn) (inv : SPos → Option LocalInvariant) (e : SymEdge σ) :
    (chainOf f inv e).1 = e := by
  unfold chainOf
  cases e.call <;> rfl

/-- The tags of the points of the chain of the edge numbered `k`. -/
def ChainTag (k : Nat) (t : String) : Prop :=
  t = s!"call {k}" ∨ ∃ i : Nat, t = s!"{s!"edge {k}"} invariant {i}"

theorem chainTag_same {k k' : Nat} {t : String} (h : ChainTag k t) (h' : ChainTag k' t) : k = k' := by
  rcases h with rfl | ⟨i, rfl⟩
  · rcases h' with h' | ⟨i', h'⟩
    · exact call_tag h'
    · have := congrArg tagClass h'
      rw [tagClass_call, tagClass_edgeInvariant] at this
      cases this
  · rcases h' with h' | ⟨i', h'⟩
    · have := congrArg tagClass h'
      rw [tagClass_edgeInvariant, tagClass_call] at this
      cases this
    · exact edge_tag h'

theorem chainTag_class {k : Nat} {t : String} (h : ChainTag k t) : tagClass t = 2 ∨ tagClass t = 3 := by
  rcases h with rfl | ⟨i, rfl⟩
  · exact .inl (tagClass_call k)
  · exact .inr (tagClass_edgeInvariant k i)

theorem chain_facts (f : SourceFn) (inv : SPos → Option LocalInvariant) (e : SymEdge σ) :
    (∀ x ∈ (chainOf f inv e).2.1, ∃ t, x.1 = { SPt.of e.src with tag := t } ∧ ChainTag e.k t) ∧
    ((chainOf f inv e).2.1.map (·.1)).Nodup ∧
    (chainOf f inv e).2.2.2.map (·.1) = headerOf e.passed ∧
    ∀ (order : List SPt) (table : List (SPt × Into σ SPt)), Maximal order table →
      (∀ x ∈ (chainOf f inv e).2.1, x ∈ table) → SPt.of e.src ∈ order →
      (∀ x ∈ (chainOf f inv e).2.1, ∀ d ∈ x.2.deps, d ∈ order) ∧ (chainOf f inv e).2.2.1.1 ∈ order := by
  cases called : e.call with
  | none =>
    have shape : chainOf f inv e =
        (e, passChain f inv (SPt.of e.src) s!"edge {e.k}" (SPt.of e.src, e.acts) e.passed 0 []) := by
      unfold chainOf
      rw [called]
    obtain ⟨new, list, keys, nodup, head, fed⟩ :=
      passChain_facts f inv (SPt.of e.src) s!"edge {e.k}" e.passed (SPt.of e.src, e.acts) 0 []
    rw [shape]
    simp only [List.nil_append] at list
    rw [list]
    refine ⟨fun x hx => ?_, nodup, head, fed⟩
    obtain ⟨i, _, eq⟩ := keys x hx
    exact ⟨_, eq, Or.inr ⟨i, rfl⟩⟩
  | some c =>
    obtain ⟨leaves, after, shape⟩ : ∃ leaves after, chainOf f inv e =
        (e, passChain f inv (SPt.of e.src) s!"edge {e.k}" (e.callPoint, leaves) e.passed 0
          [(e.callPoint, .continuation (SPt.of e.src) e.acts c.info after)]) :=
      ⟨_, _, by unfold chainOf; rw [called]⟩
    obtain ⟨new, list, keys, nodup, head, fed⟩ :=
      passChain_facts f inv (SPt.of e.src) s!"edge {e.k}" e.passed (e.callPoint, leaves) 0
        [(e.callPoint, .continuation (SPt.of e.src) e.acts c.info after)]
    rw [shape]
    rw [list]
    refine ⟨fun x hx => ?_, ?_, head, fun order table maximal sub first => ?_⟩
    · rcases List.mem_append.1 hx with hx | hx
      · rw [List.mem_singleton] at hx
        subst hx
        exact ⟨_, rfl, Or.inl rfl⟩
      · obtain ⟨i, _, eq⟩ := keys x hx
        exact ⟨_, eq, Or.inr ⟨i, rfl⟩⟩
    · rw [List.map_append, List.nodup_append]
      refine ⟨by simp, nodup, fun a ha b hb same => ?_⟩
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at ha
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hb
      obtain ⟨i, _, eq⟩ := keys x hx
      rw [ha, eq] at same
      have := congrArg (fun p : SPt => tagClass p.tag) same
      simp only [SymEdge.callPoint, tagClass_call, tagClass_edgeInvariant] at this
      cases this
    · have here : e.callPoint ∈ order :=
        maximal _ (sub _ (List.mem_append_left _ List.mem_cons_self)) (by simpa [Into.deps] using first)
      obtain ⟨deps, last⟩ := fed order table maximal (fun x hx => sub x (List.mem_append_right _ hx)) here
      refine ⟨fun x hx => ?_, last⟩
      rcases List.mem_append.1 hx with hx | hx
      · rw [List.mem_singleton] at hx
        subst hx
        simpa [Into.deps] using first
      · exact deps x hx

/-! ## The first point -/

theorem no_later_runnable {body : List Tree} (none' : firstRunnable body 0 = none) (i : Nat) :
    firstRunnable (body.drop i) i = none := by
  cases h : firstRunnable (body.drop i) i with
  | none => rfl
  | some j =>
    obtain ⟨le, s, at', runs⟩ := first_some _ _ _ h
    rw [List.getElem?_drop, show i + (j - i) = j by omega] at at'
    obtain ⟨_, found, _⟩ := first_before body 0 j s at' runs
    rw [none'] at found
    cases found

theorem entry_phase (g : SourceFn) : (entryOf g).phase = 0 := by
  unfold entryOf entryWith
  split <;> rfl

theorem entry_cases (f : SourceFn) :
    Runnable f.body (entryOf f).pos ∨ (firstRunnable f.body 0 = none ∧ (entryOf f).pos = [0]) := by
  unfold entryOf entryWith
  cases found : resumeAtWith f.body 8 [] 0 with
  | some a =>
    have good := resume_good f.body 8 true [] 0 a (by simp) (fun _ _ => .inl rfl) found
    exact .inl good.2
  | none =>
    refine .inr ⟨?_, rfl⟩
    cases first : firstRunnable f.body 0 with
    | none => rfl
    | some j =>
      unfold resumeAtWith at found
      rw [resumeCore] at found
      simp only [blockAt, List.getLast?_nil, List.drop_zero, first] at found
      split at found
      · split at found <;> cases found
      · cases found

/-- A function's first point has an edge only if a statement runs there. -/
theorem entry_dead (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (f : SourceFn)
    (none' : firstRunnable f.body 0 = none) (at0 : (entryOf f).pos = [0]) :
    symEdgesOf prm sp src f (entryOf f) = [] := by
  have shape : entryOf f = { fn := f.name, pos := [0] } := by
    unfold entryOf entryWith at at0 ⊢
    split
    · rename_i pos _ _ eq
      rw [eq] at at0
      rw [show pos = [0] from at0]
    · rfl
  have next : followingWith f.body [0] = none := by
    unfold followingWith resumeAtWith
    rw [resumeCore]
    have joins : joinsAt f.body [] f.body none = [] := by
      cases h : joinsAt f.body [] f.body none with
      | nil => rfl
      | cons s rest =>
        obtain ⟨t, x, ck, at', spawn, _⟩ := mem_joinsAt (s := s) (by rw [h]; exact List.mem_cons_self)
        obtain ⟨_, found, _⟩ := first_before f.body 0 s t at' (by rw [spawnBinding_prod spawn]; decide)
        rw [none'] at found
        cases found
    have later : firstRunnable f.body.tail 1 = none := by
      simpa [List.drop_one] using no_later_runnable none' 1
    simp [blockAt, later, joins]
  rw [shape]
  unfold symEdgesOf
  simp only
  cases at' : stmtAt f.body [0] with
  | none => rfl
  | some s0 =>
    have inv : s0.stmt.prod = "invariant_stmt" := by
      by_cases h : s0.stmt.prod = "invariant_stmt"
      · exact h
      · have : f.body[0]? = some s0 := by simpa [stmtAt] using at'
        obtain ⟨_, found, _⟩ := first_before f.body 0 0 s0 this h
        rw [none'] at found
        cases found
    have listed : listStage? prm src f.name s0.stmt 0 = none := by simp [listStage?, inv]
    have moved : partMove? (scopeAt f [0]) s0.stmt = none := by
      simp [partMove?, endedOwners, rowExprs, inv]
    have kind : testKind? s0.stmt = none := by simp [testKind?, valueForm?, inv]
    simp only [listed, moved]
    simp [stmtEdges, leavePhase, kind, inv, next, mkEdge]

/-! ## A function's edges -/

/-- The edges of a function that no activation ends on, from a point it
reaches. -/
def liveEdges (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (f : SourceFn) : List (SymEdge σ) :=
  (fnEdges prm sp src f).2.filter fun e => (reachable (entryOf f) (fnEdges prm sp src f).2).contains e.src

/-- The edges that end an activation, from a point the function reaches. -/
def exitEdges (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (f : SourceFn) : List (SymEdge σ) :=
  (fnEdges prm sp src f).1.filter fun e => (reachable (entryOf f) (fnEdges prm sp src f).2).contains e.src

theorem fnEdges_eq (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (f : SourceFn) :
    fnEdges prm sp src f =
      (((fnPoints f).flatMap (symEdgesOf prm sp src f)).filter (·.exit.isSome),
        ((fnPoints f).flatMap (symEdgesOf prm sp src f)).filter fun e => !e.exit.isSome) := by
  unfold fnEdges fnPoints
  rw [List.partition_eq_filter_filter]
  rfl

theorem edge_at (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (f : SourceFn) {e : SymEdge σ}
    (h : e ∈ (fnPoints f).flatMap (symEdgesOf prm sp src f)) :
    e ∈ symEdgesOf prm sp src f e.src ∧ e.src.fn = f.name ∧ e.src.caller = none ∧
      Leaves f e.src e := by
  obtain ⟨pt, mem, he⟩ := List.mem_flatMap.1 h
  have leaves := (symEdges_fine (f := f) (pt := pt) prm sp src).2.1 e he
  have same : e.src = pt := leaves.1
  rw [← same] at he leaves
  obtain ⟨pos, _, at'⟩ := List.mem_flatMap.1 mem
  obtain ⟨phase, _, at'⟩ := List.mem_map.1 at'
  rw [← same] at at'
  exact ⟨he, by rw [← at'], by rw [← at'], leaves⟩

theorem edges_apart (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (f : SourceFn) :
    (((fnPoints f).flatMap (symEdgesOf prm sp src f)).map fun e => (e.src, e.k)).Nodup := by
  rw [List.map_flatMap]
  refine nodup_flatMap id _ _ (by rw [List.map_id]; exact fnPoints_nodup f) (fun pt _ => ?_)
    (fun a _ b _ x ha hb => ?_)
  · have fine := symEdges_fine (f := f) (pt := pt) prm sp src
    exact nodup_map_of fine.1 fun _ _ same => (Prod.mk.inj same).2
  · obtain ⟨e, he, rfl⟩ := List.mem_map.1 ha
    obtain ⟨e', he', same⟩ := List.mem_map.1 hb
    have one := ((symEdges_fine (f := f) (pt := a) prm sp src).2.1 e he).1
    have two := ((symEdges_fine (f := f) (pt := b) prm sp src).2.1 e' he').1
    have := (Prod.mk.inj same).1
    rw [one, two] at this
    exact this.symm

/-- Each edge from a reached point starts at a statement that runs. -/
theorem live_runs (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (f : SourceFn) :
    ∀ e ∈ liveEdges prm sp src f, Runnable f.body e.src.pos := by
  have rest : ∀ e ∈ (fnEdges prm sp src f).2,
      e ∈ symEdgesOf prm sp src f e.src ∧ (Runnable f.body e.src.pos → Runnable f.body e.dst.pos) := by
    intro e h
    rw [fnEdges_eq] at h
    obtain ⟨mem, noExit⟩ := List.mem_filter.1 h
    obtain ⟨here, _, _, leaves⟩ := edge_at prm sp src f mem
    have none' : e.exit = none := by simpa using noExit
    exact ⟨here, fun run => (leaves.2 run none').1.2⟩
  have dead : ∀ e ∈ (fnEdges prm sp src f).2, e.src = entryOf f → Runnable f.body e.src.pos := by
    intro e h same
    rcases entry_cases f with run | ⟨none', at0⟩
    · rw [same]; exact run
    · have here := (rest e h).1
      rw [same, entry_dead prm sp src f none' at0] at here
      cases here
  have reached : ∀ x ∈ reachable (entryOf f) (fnEdges prm sp src f).2,
      x = entryOf f ∨ Runnable f.body x.pos := by
    refine reachable_keeps _ _ (fun p hp from' => ?_) _ _ (fun x hx => .inl (by simpa using hx))
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hp
    have run : Runnable f.body e.src.pos := by
      rcases from' with h | h
      · exact dead e he h
      · exact h
    exact .inr ((rest e he).2 run)
  intro e h
  obtain ⟨mem, live⟩ := List.mem_filter.1 h
  rcases reached e.src (List.contains_iff_mem.1 live) with h | h
  · exact dead e mem h
  · exact h

theorem live_leaves (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (f : SourceFn) {e : SymEdge σ}
    (h : e ∈ liveEdges prm sp src f) :
    Good f.body ((e.dst.pos, e.dst.phase), e.passed) ∧ e.dst.fn = f.name ∧ e.dst.caller = none ∧
      Later f.body ((e.dst.pos, e.dst.phase), e.passed) ∧
      Enters f.body e.src.pos e.src.phase e.dst.pos e.dst.phase := by
  have run := live_runs prm sp src f e h
  have h := (List.mem_filter.1 h).1
  rw [fnEdges_eq] at h
  obtain ⟨mem, noExit⟩ := List.mem_filter.1 h
  obtain ⟨_, fn, caller, leaves⟩ := edge_at prm sp src f mem
  obtain ⟨good, dfn, dcaller, rest⟩ := leaves.2 run (by simpa using noExit)
  exact ⟨good, dfn.trans fn, dcaller caller, rest⟩

/-- Each edge from a reached point arrives at a statement that runs, passing
the header its point has, and not at the function's first point. -/
theorem live_arrives (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (f : SourceFn) :
    ∀ e ∈ liveEdges prm sp src f, Good f.body ((e.dst.pos, e.dst.phase), e.passed) ∧
      e.dst.fn = f.name ∧ e.dst.caller = none ∧ Later f.body ((e.dst.pos, e.dst.phase), e.passed) := by
  intro e h
  obtain ⟨good, fn, caller, later, _⟩ := live_leaves prm sp src f h
  exact ⟨good, fn, caller, later⟩

/-- An edge from a reached point gets past no statement without a block that
it does not start at. -/
theorem live_enters (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (f : SourceFn) {e : SymEdge σ}
    (h : e ∈ liveEdges prm sp src f) : Enters f.body e.src.pos e.src.phase e.dst.pos e.dst.phase :=
  (live_leaves prm sp src f h).2.2.2.2

/-! ## The parts of a function's table -/

/-- The points with the invariant statements before a function's first
point. -/
def entryChain (inv : SPos → Option LocalInvariant) (f : SourceFn) :
    List (SPt × Into σ SPt) × (SPt × List (Act σ)) × Option (SPos × List Passed) :=
  passChain f inv { fn := f.name, pos := [], tag := "entry" } "entry"
    ({ fn := f.name, pos := [], tag := "entry" }, []) (entryWith f).2 0 []

def fnChains (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (f : SourceFn) : List (EdgeChain σ) :=
  (liveEdges prm sp src f).map (chainOf f (sp.localInvariant f))

def fnLoops (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (f : SourceFn) : List SPos :=
  ((fnChains prm sp src f).filterMap fun (_, _, _, hdr) => hdr.map (·.1)).eraseDups

def fnHeaderPart (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (f : SourceFn)
    (settled : List (SPt × HeaderInfo)) (q : SPos) : Option (HeaderPart σ) :=
  headerPartOf prm sp src f settled (liveEdges prm sp src f) (fnChains prm sp src f) q

def fnReads (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (f : SourceFn) :=
  (fnChains prm sp src f).flatMap (EdgeLayout.occurrences (sp.localInvariant f))

def fnStages (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (f : SourceFn) :=
  let reads := fnReads prm sp src f
  (reads.map (·.key)).eraseDups.filterMap (EdgeLayout.stage prm src f reads)

def fnDistinct (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (f : SourceFn) :=
  EdgeLayout.distinctChains ((fnChains prm sp src f).map (EdgeLayout.finish (fnReads prm sp src f)))

def fnPointsOnEdges (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (f : SourceFn) :=
  EdgeLayout.chainPoints (fnChains prm sp src f) (fnStages prm sp src f)

def fnJoined (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (f : SourceFn) :=
  (joinTargets (entryOf f) (fnChains prm sp src f)).filterMap (joinedOf prm src f (fnDistinct prm sp src f))

theorem buildFn_table (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (f : SourceFn)
    (settled : List (SPt × HeaderInfo)) {sig : EntrySig σ} (entry : sp.entry f = some sig) :
    (buildFn prm sp src f settled).table =
      (({ fn := f.name, pos := [], tag := "entry" }, .entry sig) :: (entryChain (sp.localInvariant f) f).1 ++
          [(SPt.of (entryOf f), .step (entryChain (σ := σ) (sp.localInvariant f) f).2.1.1
            ((entryChain (σ := σ) (sp.localInvariant f) f).2.1.2 ++ bodyConstants σ prm src f))]) ++
        fnPointsOnEdges prm sp src f ++
        ((fnLoops prm sp src f).filterMap (fnHeaderPart prm sp src f settled)).flatMap (·.1) ++
        (fnJoined prm sp src f).map (·.1) ++
        ((exitEdges prm sp src f).filterMap SymEdge.exitPoints).flatMap (·.1) := by
  unfold buildFn
  rw [entry]
  rfl

theorem buildFn_arrivals (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (f : SourceFn)
    (settled : List (SPt × HeaderInfo)) {sig : EntrySig σ} (entry : sp.entry f = some sig) :
    ∀ e ∈ liveEdges prm sp src f, ∃ a ∈ (buildFn prm sp src f settled).arrivals, a.1 = (e.src, e.dst) := by
  intro e he
  unfold buildFn
  rw [entry]
  obtain ⟨vs, last, hdr, shape⟩ : ∃ vs last hdr, chainOf f (sp.localInvariant f) e = (e, vs, last, hdr) := by
    have := chainOf_edge f (sp.localInvariant f) e
    exact ⟨_, _, _, Prod.ext this rfl⟩
  refine ⟨_, List.mem_map.2 ⟨(e.src, e.dst), List.mem_eraseDups.2 (List.mem_map.2 ?_), rfl⟩, rfl⟩
  refine ⟨_, List.mem_map.2 ⟨_, List.mem_map.2 ⟨(e, vs, last, hdr), List.mem_map.2 ⟨e, he, shape⟩, rfl⟩, rfl⟩, rfl⟩

theorem headerPart_facts (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (f : SourceFn)
    (settled : List (SPt × HeaderInfo)) {q : SPos} {part : HeaderPart σ}
    (h : fnHeaderPart prm sp src f settled q = some part) :
    ∃ e ∈ liveEdges prm sp src f, headerOf e.passed = some q ∧
      ∃ (rest : List Passed) (info : HeaderInfo),
        part.1 = ({ fn := f.name, pos := q, tag := "header" },
            .header (chainOf f (sp.localInvariant f) e).2.2.1.1 (chainOf f (sp.localInvariant f) e).2.2.1.2 info) ::
          (passChain (σ := σ) f (sp.localInvariant f) { fn := f.name, pos := q, tag := "header" } "header"
            ({ fn := f.name, pos := q, tag := "header" }, []) rest 0 []).1 ++
          [(SPt.of e.dst, .step
            (passChain (σ := σ) f (sp.localInvariant f) { fn := f.name, pos := q, tag := "header" } "header"
              ({ fn := f.name, pos := q, tag := "header" }, []) rest 0 []).2.1.1
            (passChain (σ := σ) f (sp.localInvariant f) { fn := f.name, pos := q, tag := "header" } "header"
              ({ fn := f.name, pos := q, tag := "header" }, []) rest 0 []).2.1.2)] := by
  unfold fnHeaderPart headerPartOf at h
  dsimp only at h
  split at h
  · rename_i e0 vs0 entering header0 rest found
    have mem := List.mem_of_find?_eq_some found
    have is := List.find?_some found
    obtain ⟨e, he, shape⟩ := List.mem_map.1 mem
    have edge : e0 = e := by
      have := chainOf_edge f (sp.localInvariant f) e
      rw [shape] at this
      exact this
    subst edge
    have headed := (chain_facts f (sp.localInvariant f) e0).2.2.1
    rw [shape] at headed
    simp only [Bool.and_eq_true, beq_iff_eq] at is
    refine ⟨e0, he, by rw [← headed]; exact is.2, rest, ?_⟩
    cases o : Kernel.headerOf prm sp src f q e0.dst (liveEdges prm sp src f) with
    | none => rw [o] at h; cases h
    | some opened =>
      rw [o] at h
      simp only [Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at h
      subst h
      rw [shape]
      exact ⟨_, rfl⟩
  · cases h

theorem joined_key (prm : RowParams) (src : Source) (f : SourceFn) (chains : List (EdgeChain σ))
    {q : SourcePt} {r} (h : joinedOf prm src f chains q = some r) : r.1.1 = SPt.of q := by
  unfold joinedOf at h
  dsimp only at h
  split at h
  · cases h
  · cases h; rfl
  · split at h
    · cases h; rfl
    · cases h

theorem target_facts (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (f : SourceFn) {q : SourcePt}
    (h : q ∈ joinTargets (entryOf f) (fnChains prm sp src f)) :
    q ≠ entryOf f ∧ ∃ e ∈ liveEdges prm sp src f, e.dst = q ∧ headerOf e.passed = none := by
  unfold joinTargets at h
  rw [List.mem_eraseDups, List.mem_filterMap] at h
  obtain ⟨c, mem, is⟩ := h
  obtain ⟨e, he, shape⟩ := List.mem_map.1 mem
  obtain ⟨e', vs, last, hdr⟩ := c
  have edge : e' = e := by
    have := chainOf_edge f (sp.localInvariant f) e
    rw [shape] at this
    exact this
  subst edge
  have headed := (chain_facts f (sp.localInvariant f) e').2.2.1
  rw [shape] at headed
  dsimp only at is headed
  split at is
  · rename_i both
    cases is
    rw [Bool.and_eq_true] at both
    have none' : hdr = none := by simpa using both.1
    refine ⟨by simpa using both.2, e', he, rfl, ?_⟩
    rw [← headed, none']
    rfl
  · cases is

theorem entry_point (f : SourceFn) : (entryOf f).fn = f.name ∧ (entryOf f).caller = none ∧
    entryLoop f.body (entryOf f).pos (entryOf f).phase = none := by
  have shape : ∃ j, entryOf f = { fn := f.name, pos := [j] } := by
    unfold entryOf entryWith
    split
    · rename_i pos phase passed found
      have len : ∀ (body : List Tree) (a : Arrival), resumeAtWith body 8 [] 0 = some a → a.1.1.length = 1 := by
        intro body a h
        unfold resumeAtWith at h
        rw [resumeCore] at h
        simp only [blockAt, List.getLast?_nil, List.nil_append] at h
        split at h
        · split at h
          · split at h
            · cases h; rfl
            · cases h; rfl
          · cases h; rfl
        · split at h
          · split at h
            · cases h; rfl
            · cases h
          · cases h
      have := len _ _ found
      obtain ⟨j, rfl⟩ := List.length_eq_one_iff.1 this
      exact ⟨j, rfl⟩
    · exact ⟨0, rfl⟩
  obtain ⟨j, eq⟩ := shape
  rw [eq]
  refine ⟨rfl, rfl, ?_⟩
  simp [entryLoop, emptyBodyPhase, isLoopBody]
  split <;> rfl

theorem of_inj {a b : SourcePt} (ha : a.caller = none) (hb : b.caller = none) (fn : a.fn = b.fn)
    (h : SPt.of a = SPt.of b) : a = b := by
  simp only [SPt.of_plain ha, SPt.of_plain hb, SPt.mk.injEq] at h
  obtain ⟨_, ap, aph, ac⟩ := a
  obtain ⟨_, bp, bph, bc⟩ := b
  simp_all

/-! ## No point is listed twice -/

theorem filterMap_then {α β γ : Type} (g : α → Option β) (h : β → List γ) : ∀ l : List α,
    (l.filterMap g).flatMap h = l.flatMap fun a => (g a).toList.flatMap h
  | [] => rfl
  | a :: rest => by
    cases found : g a <;> simp [found, filterMap_then g h rest]

theorem assigned_keys (points slots : List (SPt × Into σ SPt)) :
    ((slots.filterMap (EdgeLayout.assign points)).map (·.1)).Sublist (slots.map (·.1)) := by
  induction slots with
  | nil => exact .slnil
  | cons x xs ih =>
    rw [List.map_cons]
    cases h : EdgeLayout.assign points x with
    | none =>
      rw [List.filterMap_cons_none h]
      exact ih.cons _
    | some y =>
      have same : y.1 = x.1 := by
        unfold EdgeLayout.assign at h
        split at h
        · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h
          rfl
        · cases h
          rfl
      rw [List.filterMap_cons_some h, List.map_cons, same]
      exact ih.cons_cons _

theorem fn_tables (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (f : SourceFn)
    (settled : List (SPt × HeaderInfo)) {sig : EntrySig σ} (entry : sp.entry f = some sig) :
    (((fnChains prm sp src f).flatMap (·.2.1)).map (·.1)).Nodup ∧
    ((buildFn prm sp src f settled).table.map (·.1)).Nodup ∧
      ∀ x ∈ (buildFn prm sp src f settled).table, x.1.fn = f.name := by
  obtain ⟨e0fn, e0caller, e0loop⟩ := entry_point f
  have arrives := live_arrives prm sp src f
  have apart := edges_apart prm sp src f
  have liveSub : (liveEdges prm sp src f).Sublist ((fnPoints f).flatMap (symEdgesOf prm sp src f)) := by
    unfold liveEdges
    rw [fnEdges_eq]
    exact List.filter_sublist.trans List.filter_sublist
  have exitSub : (exitEdges prm sp src f).Sublist ((fnPoints f).flatMap (symEdgesOf prm sp src f)) := by
    unfold exitEdges
    rw [fnEdges_eq]
    exact List.filter_sublist.trans List.filter_sublist
  have liveKeys : ((liveEdges prm sp src f).map fun e => (e.src, e.k)).Nodup :=
    (liveSub.map _).nodup apart
  have exitKeys : ((exitEdges prm sp src f).map fun e => (e.src, e.k)).Nodup :=
    (exitSub.map _).nodup apart
  have liveAt : ∀ e ∈ liveEdges prm sp src f, e.src.fn = f.name ∧ e.src.caller = none ∧ e.exit = none := by
    intro e h
    have at' := edge_at prm sp src f (liveSub.subset h)
    refine ⟨at'.2.1, at'.2.2.1, ?_⟩
    have := (List.mem_filter.1 h).1
    rw [fnEdges_eq] at this
    simpa using (List.mem_filter.1 this).2
  have exitAt : ∀ e ∈ exitEdges prm sp src f, e.src.fn = f.name ∧ e.src.caller = none ∧ e.exit.isSome := by
    intro e h
    have at' := edge_at prm sp src f (exitSub.subset h)
    refine ⟨at'.2.1, at'.2.2.1, ?_⟩
    have := (List.mem_filter.1 h).1
    rw [fnEdges_eq] at this
    exact (List.mem_filter.1 this).2
  -- What each part's keys are.
  let K1 : List SPt := (({ fn := f.name, pos := [], tag := "entry" } : SPt) ::
    (entryChain (σ := σ) (sp.localInvariant f) f).1.map (·.1)) ++ [SPt.of (entryOf f)]
  let K2 : List SPt := (liveEdges prm sp src f).flatMap fun e =>
    (chainOf f (sp.localInvariant f) e).2.1.map (·.1)
  let K3 : List SPt := (fnLoops prm sp src f).flatMap fun q =>
    (fnHeaderPart prm sp src f settled q).toList.flatMap fun part => part.1.map (·.1)
  let K4 : List SPt := (fnJoined prm sp src f).map (·.1.1)
  let K5 : List SPt := (exitEdges prm sp src f).flatMap fun e =>
    e.exitPoints.toList.flatMap fun r => r.1.map (·.1)
  have keys : ((buildFn prm sp src f settled).table.map (·.1)).Sublist (K1 ++ K2 ++ K3 ++ K4 ++ K5) := by
    have chains : ((fnChains prm sp src f).flatMap fun (_, vs, _, _) => vs).map (·.1) = K2 := by
      unfold fnChains
      rw [List.flatMap_map, List.map_flatMap]
    have heads : (((fnLoops prm sp src f).filterMap (fnHeaderPart prm sp src f settled)).flatMap (·.1)).map (·.1)
        = K3 := by
      rw [List.map_flatMap, filterMap_then]
    have joins : ((fnJoined prm sp src f).map (·.1)).map (·.1) = K4 := by
      rw [List.map_map]
      rfl
    have exits : (((exitEdges prm sp src f).filterMap SymEdge.exitPoints).flatMap (·.1)).map (·.1) = K5 := by
      rw [List.map_flatMap, filterMap_then]
    rw [buildFn_table prm sp src f settled entry]
    rw [List.map_append, List.map_append, List.map_append, List.map_append, heads, joins, exits]
    have sub : ((fnPointsOnEdges prm sp src f).map (·.1)).Sublist K2 := by
      rw [← chains]
      exact assigned_keys _ _
    simp only [K1, List.map_append, List.map_cons, List.map_nil]
    exact ((((List.Sublist.refl _).append sub).append (List.Sublist.refl _)).append
      (List.Sublist.refl _)).append (List.Sublist.refl _)
  obtain ⟨entryNew, entryList, entryKeys, entryNodup, _, _⟩ :=
    passChain_facts (σ := σ) f (sp.localInvariant f) { fn := f.name, pos := [], tag := "entry" } "entry"
      (entryWith f).2 ({ fn := f.name, pos := [], tag := "entry" }, []) 0 []
  have entryEq : (entryChain (σ := σ) (sp.localInvariant f) f).1 = entryNew := by
    unfold entryChain
    rw [entryList, List.nil_append]
  have m1 : ∀ x ∈ K1, x.fn = f.name ∧ (tagClass x.tag = 1 ∨ x = SPt.of (entryOf f)) := by
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨rfl, .inl tagClass_entry⟩
      · rw [entryEq] at hx
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
        obtain ⟨i, _, eq⟩ := entryKeys y hy
        rw [eq]
        exact ⟨rfl, .inl (tagClass_entryInvariant i)⟩
    · rw [List.mem_singleton] at hx
      subst hx
      exact ⟨e0fn, .inr rfl⟩
  have m2of : ∀ e ∈ liveEdges prm sp src f, ∀ x ∈ (chainOf f (sp.localInvariant f) e).2.1.map (·.1),
      ∃ t, x = { SPt.of e.src with tag := t } ∧ ChainTag e.k t := by
    intro e _ x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact (chain_facts f (sp.localInvariant f) e).1 y hy
  have m2 : ∀ x ∈ K2, x.fn = f.name ∧ (tagClass x.tag = 2 ∨ tagClass x.tag = 3) := by
    intro x hx
    obtain ⟨e, he, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨t, rfl, tag⟩ := m2of e he x hx
    exact ⟨(liveAt e he).1, chainTag_class tag⟩
  have m3of : ∀ q, ∀ x ∈ (fnHeaderPart prm sp src f settled q).toList.flatMap (fun part => part.1.map (·.1)),
      x.fn = f.name ∧ ((x.pos = q ∧ tagClass x.tag = 4) ∨
        ∃ t, x = SPt.of t ∧ t.fn = f.name ∧ t.caller = none ∧ entryLoop f.body t.pos t.phase = some q) := by
    intro q x hx
    obtain ⟨part, hp, hx⟩ := List.mem_flatMap.1 hx
    have found : fnHeaderPart prm sp src f settled q = some part := by simpa using hp
    obtain ⟨e, he, headed, rest, info, shape⟩ := headerPart_facts prm sp src f settled found
    obtain ⟨new, list, newKeys, _, _, _⟩ :=
      passChain_facts (σ := σ) f (sp.localInvariant f) { fn := f.name, pos := q, tag := "header" } "header"
        rest ({ fn := f.name, pos := q, tag := "header" }, []) 0 []
    rw [shape, list, List.nil_append] at hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    rcases List.mem_append.1 hy with hy | hy
    · rcases List.mem_cons.1 hy with rfl | hy
      · exact ⟨rfl, .inl ⟨rfl, tagClass_header⟩⟩
      · obtain ⟨i, _, eq⟩ := newKeys y hy
        rw [eq]
        exact ⟨rfl, .inl ⟨rfl, tagClass_headerInvariant i⟩⟩
    · rw [List.mem_singleton] at hy
      subst hy
      obtain ⟨good, dfn, dcaller, _⟩ := arrives e he
      exact ⟨dfn, .inr ⟨e.dst, rfl, dfn, dcaller, by rw [← good.1]; exact headed⟩⟩
  have m3 : ∀ x ∈ K3, x.fn = f.name ∧ (tagClass x.tag = 4 ∨
      ∃ t q, x = SPt.of t ∧ t.fn = f.name ∧ t.caller = none ∧ entryLoop f.body t.pos t.phase = some q) := by
    intro x hx
    obtain ⟨q, _, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨fn, h⟩ := m3of q x hx
    refine ⟨fn, ?_⟩
    rcases h with ⟨_, c⟩ | ⟨t, h⟩
    · exact .inl c
    · exact .inr ⟨t, q, h⟩
  have m4 : ∀ x ∈ K4, ∃ t, x = SPt.of t ∧ t.fn = f.name ∧ t.caller = none ∧
      entryLoop f.body t.pos t.phase = none ∧ t ≠ entryOf f := by
    intro x hx
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
    obtain ⟨t, ht, is⟩ := List.mem_filterMap.1 hr
    obtain ⟨ne, e, he, rfl, headed⟩ := target_facts prm sp src f ht
    obtain ⟨good, dfn, dcaller, _⟩ := arrives e he
    exact ⟨e.dst, joined_key prm src f _ is, dfn, dcaller, by rw [← good.1]; exact headed, ne⟩
  have m5of : ∀ e ∈ exitEdges prm sp src f, ∀ x ∈ e.exitPoints.toList.flatMap (fun r => r.1.map (·.1)),
      ∃ t, x = { SPt.of e.src with tag := t } ∧ (t = s!"call {e.k}" ∨ t = s!"exit {e.k}") := by
    intro e _ x hx
    obtain ⟨r, hr, hx⟩ := List.mem_flatMap.1 hx
    have found : e.exitPoints = some r := by simpa using hr
    unfold SymEdge.exitPoints at found
    cases ex : e.exit with
    | none => simp [ex] at found
    | some v =>
      simp only [ex, Option.map_some, Option.some.injEq] at found
      subst found
      cases called : e.call with
      | none =>
        simp only [called, List.map_cons, List.map_nil, List.mem_singleton] at hx
        exact ⟨_, hx, .inr rfl⟩
      | some c =>
        simp only [called, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with hx | hx
        · exact ⟨_, hx, .inl rfl⟩
        · exact ⟨_, hx, .inr rfl⟩
  have m5 : ∀ x ∈ K5, x.fn = f.name ∧ (tagClass x.tag = 2 ∨ tagClass x.tag = 5) := by
    intro x hx
    obtain ⟨e, he, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨t, rfl, tag⟩ := m5of e he x hx
    refine ⟨(exitAt e he).1, ?_⟩
    rcases tag with rfl | rfl
    · exact .inl (tagClass_call _)
    · exact .inr (tagClass_exit _)
  -- Each part lists no point twice.
  have n1 : K1.Nodup := by
    rw [show K1 = _ from rfl, List.nodup_append, List.nodup_cons]
    refine ⟨⟨fun mem => ?_, by rw [entryEq]; exact entryNodup⟩, by simp, fun a ha b hb same => ?_⟩
    · rw [entryEq] at mem
      obtain ⟨y, hy, same⟩ := List.mem_map.1 mem
      obtain ⟨i, _, eq⟩ := entryKeys y hy
      rw [eq] at same
      have tags := congrArg SPt.tag same
      have entryLen : ("entry" ++ " invariant " ++ i.repr).length ≠ "entry".length := by
        rw [String.length_append, String.length_append, show " invariant ".length = 11 by decide]
        omega
      exact entryLen (congrArg String.length tags)
    · rw [List.mem_singleton] at hb
      subst hb
      have tagged : tagClass a.tag = 1 := by
        rcases List.mem_cons.1 ha with rfl | ha
        · exact tagClass_entry
        · rw [entryEq] at ha
          obtain ⟨y, hy, rfl⟩ := List.mem_map.1 ha
          obtain ⟨i, _, eq⟩ := entryKeys y hy
          rw [eq]
          exact tagClass_entryInvariant i
      rw [same] at tagged
      simp [SPt.of_plain e0caller, tagClass_empty] at tagged
  have n2 : K2.Nodup := by
    refine nodup_flatMap (fun e => (e.src, e.k)) _ _ liveKeys
      (fun e _ => (chain_facts f (sp.localInvariant f) e).2.1) (fun a ha b hb x hxa hxb => ?_)
    obtain ⟨t, eq, tag⟩ := m2of a ha x hxa
    obtain ⟨t', eq', tag'⟩ := m2of b hb x hxb
    rw [eq] at eq'
    have src' : SPt.of a.src = SPt.of b.src := by
      simp only [SPt.of_plain (liveAt a ha).2.1, SPt.of_plain (liveAt b hb).2.1, SPt.mk.injEq] at eq' ⊢
      exact ⟨eq'.1, eq'.2.1, eq'.2.2.1, trivial⟩
    have same : t = t' := congrArg SPt.tag eq'
    subst same
    rw [of_inj (liveAt a ha).2.1 (liveAt b hb).2.1 ((liveAt a ha).1.trans (liveAt b hb).1.symm) src',
      chainTag_same tag tag']
  have n3 : K3.Nodup := by
    refine nodup_flatMap id _ _ (by rw [List.map_id]; exact nodup_erased _ _ (Nat.le_refl _))
      (fun q _ => ?_) (fun a _ b _ x hxa hxb => ?_)
    · cases found : fnHeaderPart prm sp src f settled q with
      | none => simp
      | some part =>
        simp only [Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        obtain ⟨e, he, headed, rest, info, shape⟩ := headerPart_facts prm sp src f settled found
        obtain ⟨new, list, newKeys, newNodup, _, _⟩ :=
          passChain_facts (σ := σ) f (sp.localInvariant f) { fn := f.name, pos := q, tag := "header" } "header"
            rest ({ fn := f.name, pos := q, tag := "header" }, []) 0 []
        rw [shape, list, List.nil_append, List.map_append, List.map_cons, List.nodup_append, List.nodup_cons]
        refine ⟨⟨fun mem => ?_, newNodup⟩, by simp, fun x hx y hy same => ?_⟩
        · obtain ⟨y, hy, same⟩ := List.mem_map.1 mem
          obtain ⟨i, _, eq⟩ := newKeys y hy
          rw [eq] at same
          have tags := congrArg SPt.tag same
          have len : ("header" ++ " invariant " ++ i.repr).length ≠ "header".length := by
            rw [String.length_append, String.length_append, show " invariant ".length = 11 by decide]
            omega
          exact len (congrArg String.length tags)
        · simp only [List.map_cons, List.map_nil, List.mem_singleton] at hy
          have tagged : tagClass x.tag = 4 := by
            rcases List.mem_cons.1 hx with rfl | hx
            · exact tagClass_header
            · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hx
              obtain ⟨i, _, eq⟩ := newKeys z hz
              rw [eq]
              exact tagClass_headerInvariant i
          rw [same, hy] at tagged
          simp [SPt.of_plain (arrives e he).2.2.1, tagClass_empty] at tagged
    · obtain ⟨_, ha⟩ := m3of a x hxa
      obtain ⟨_, hb⟩ := m3of b x hxb
      rcases ha with ⟨pa, ca⟩ | ⟨t, eq, fn, caller, loop⟩
      · rcases hb with ⟨pb, _⟩ | ⟨t', eq', _, caller', _⟩
        · exact pa.symm.trans pb
        · rw [eq'] at ca
          simp [SPt.of_plain caller', tagClass_empty] at ca
      · rcases hb with ⟨_, cb⟩ | ⟨t', eq', fn', caller', loop'⟩
        · rw [eq] at cb
          simp [SPt.of_plain caller, tagClass_empty] at cb
        · have := of_inj caller caller' (fn.trans fn'.symm) (eq.symm.trans eq')
          subst this
          rw [loop] at loop'
          exact Option.some.inj loop'
  have n4 : K4.Nodup := by
    have sub : K4.Sublist ((joinTargets (entryOf f) (fnChains prm sp src f)).map SPt.of) := by
      simp only [K4, fnJoined]
      generalize joinTargets (entryOf f) (fnChains prm sp src f) = targets
      induction targets with
      | nil => exact .slnil
      | cons t rest ih =>
        cases found : joinedOf prm src f (fnDistinct prm sp src f) t with
        | none =>
          rw [List.filterMap_cons_none found, List.map_cons]
          exact ih.cons _
        | some r =>
          rw [List.filterMap_cons_some found, List.map_cons, List.map_cons, joined_key prm src f _ found]
          exact ih.cons_cons _
    refine sub.nodup ?_
    have targets : (joinTargets (entryOf f) (fnChains prm sp src f)).Nodup := nodup_erased _ _ (Nat.le_refl _)
    rw [List.Nodup, List.pairwise_map]
    refine List.Pairwise.imp_of_mem (fun {a b} ha hb ne same => ne ?_) targets
    obtain ⟨_, e, he, rfl, _⟩ := target_facts prm sp src f ha
    obtain ⟨_, e', he', rfl, _⟩ := target_facts prm sp src f hb
    exact of_inj (arrives e he).2.2.1 (arrives e' he').2.2.1 ((arrives e he).2.1.trans (arrives e' he').2.1.symm) same
  have n5 : K5.Nodup := by
    refine nodup_flatMap (fun e => (e.src, e.k)) _ _ exitKeys (fun e _ => ?_) (fun a ha b hb x hxa hxb => ?_)
    · cases found : e.exitPoints with
      | none => simp
      | some r =>
        simp only [Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        unfold SymEdge.exitPoints at found
        cases ex : e.exit with
        | none => simp [ex] at found
        | some v =>
          simp only [ex, Option.map_some, Option.some.injEq] at found
          subst found
          cases e.call with
          | none => simp
          | some c =>
            simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_singleton, List.not_mem_nil,
              not_false_eq_true, List.nodup_nil, and_self, and_true]
            intro same
            have := congrArg (fun p : SPt => tagClass p.tag) same
            simp only [SymEdge.callPoint, tagClass_call, tagClass_exit] at this
            cases this
    · obtain ⟨t, eq, tag⟩ := m5of a ha x hxa
      obtain ⟨t', eq', tag'⟩ := m5of b hb x hxb
      rw [eq] at eq'
      have src' : SPt.of a.src = SPt.of b.src := by
        simp only [SPt.of_plain (exitAt a ha).2.1, SPt.of_plain (exitAt b hb).2.1, SPt.mk.injEq] at eq' ⊢
        exact ⟨eq'.1, eq'.2.1, eq'.2.2.1, trivial⟩
      have same : t = t' := congrArg SPt.tag eq'
      subst same
      have k : a.k = b.k := by
        rcases tag with h | h <;> rcases tag' with h' | h'
        · exact call_tag (h.symm.trans h')
        · have := congrArg tagClass (h.symm.trans h')
          rw [tagClass_call, tagClass_exit] at this
          cases this
        · have := congrArg tagClass (h.symm.trans h')
          rw [tagClass_call, tagClass_exit] at this
          cases this
        · exact exit_tag (h.symm.trans h')
      rw [of_inj (exitAt a ha).2.1 (exitAt b hb).2.1 ((exitAt a ha).1.trans (exitAt b hb).1.symm) src', k]
  -- No point is in two parts.
  have zero : ∀ {t : SourcePt}, t.caller = none → tagClass (SPt.of t).tag = 0 := fun h =>
    (congrArg (fun p : SPt => tagClass p.tag) (SPt.of_plain h)).trans tagClass_empty
  have d12 : ∀ x ∈ K1, ∀ y ∈ K2, x ≠ y := by
    intro x hx y hy same
    subst same
    have h2 := (m2 x hy).2
    rcases (m1 x hx).2 with h | h
    · omega
    · rw [h, zero e0caller] at h2
      omega
  have d13 : ∀ x ∈ K1, ∀ y ∈ K3, x ≠ y := by
    intro x hx y hy same
    subst same
    rcases (m3 x hy).2 with h | ⟨t, q, eq, fn, caller, loop⟩
    · rcases (m1 x hx).2 with h' | h'
      · omega
      · rw [h', zero e0caller] at h
        omega
    · rcases (m1 x hx).2 with h' | h'
      · rw [eq, zero caller] at h'
        omega
      · have := of_inj caller e0caller (fn.trans e0fn.symm) (eq.symm.trans h')
        rw [this, e0loop] at loop
        cases loop
  have d14 : ∀ x ∈ K1, ∀ y ∈ K4, x ≠ y := by
    intro x hx y hy same
    subst same
    obtain ⟨t, eq, fn, caller, _, ne⟩ := m4 x hy
    rcases (m1 x hx).2 with h | h
    · rw [eq, zero caller] at h
      omega
    · exact ne (of_inj caller e0caller (fn.trans e0fn.symm) (eq.symm.trans h))
  have d15 : ∀ x ∈ K1, ∀ y ∈ K5, x ≠ y := by
    intro x hx y hy same
    subst same
    have h5 := (m5 x hy).2
    rcases (m1 x hx).2 with h | h
    · omega
    · rw [h, zero e0caller] at h5
      omega
  have d23 : ∀ x ∈ K2, ∀ y ∈ K3, x ≠ y := by
    intro x hx y hy same
    subst same
    have h2 := (m2 x hx).2
    rcases (m3 x hy).2 with h | ⟨t, q, eq, _, caller, _⟩
    · omega
    · rw [eq, zero caller] at h2
      omega
  have d24 : ∀ x ∈ K2, ∀ y ∈ K4, x ≠ y := by
    intro x hx y hy same
    subst same
    have h2 := (m2 x hx).2
    obtain ⟨t, eq, _, caller, _⟩ := m4 x hy
    rw [eq, zero caller] at h2
    omega
  have d25 : ∀ x ∈ K2, ∀ y ∈ K5, x ≠ y := by
    intro x hx y hy same
    subst same
    obtain ⟨a, ha, hxa⟩ := List.mem_flatMap.1 hx
    obtain ⟨b, hb, hxb⟩ := List.mem_flatMap.1 hy
    obtain ⟨t, eq, tag⟩ := m2of a ha x hxa
    obtain ⟨t', eq', tag'⟩ := m5of b hb x hxb
    rw [eq] at eq'
    have src' : SPt.of a.src = SPt.of b.src := by
      simp only [SPt.of_plain (liveAt a ha).2.1, SPt.of_plain (exitAt b hb).2.1, SPt.mk.injEq] at eq' ⊢
      exact ⟨eq'.1, eq'.2.1, eq'.2.2.1, trivial⟩
    have same : t = t' := congrArg SPt.tag eq'
    subst same
    have k : a.k = b.k := by
      rcases tag' with h | h
      · exact chainTag_same tag (.inl h)
      · have := chainTag_class tag
        rw [h, tagClass_exit] at this
        omega
    have srcs := of_inj (liveAt a ha).2.1 (exitAt b hb).2.1 ((liveAt a ha).1.trans (exitAt b hb).1.symm) src'
    have : a = b := same_of_nodup_map apart a (liveSub.subset ha) b (exitSub.subset hb) (by rw [srcs, k])
    have none' := (liveAt a ha).2.2
    have some' := (exitAt b hb).2.2
    rw [← this, none'] at some'
    cases some'
  have d34 : ∀ x ∈ K3, ∀ y ∈ K4, x ≠ y := by
    intro x hx y hy same
    subst same
    obtain ⟨t', eq', fn', caller', loop', _⟩ := m4 x hy
    rcases (m3 x hx).2 with h | ⟨t, q, eq, fn, caller, loop⟩
    · rw [eq', zero caller'] at h
      omega
    · have := of_inj caller caller' (fn.trans fn'.symm) (eq.symm.trans eq')
      rw [this, loop'] at loop
      cases loop
  have d35 : ∀ x ∈ K3, ∀ y ∈ K5, x ≠ y := by
    intro x hx y hy same
    subst same
    have h5 := (m5 x hy).2
    rcases (m3 x hx).2 with h | ⟨t, q, eq, _, caller, _⟩
    · omega
    · rw [eq, zero caller] at h5
      omega
  have d45 : ∀ x ∈ K4, ∀ y ∈ K5, x ≠ y := by
    intro x hx y hy same
    subst same
    have h5 := (m5 x hy).2
    obtain ⟨t, eq, _, caller, _⟩ := m4 x hx
    rw [eq, zero caller] at h5
    omega
  refine ⟨?_, ?_, fun x hx => ?_⟩
  · unfold fnChains
    rw [List.flatMap_map, List.map_flatMap]
    exact n2
  · apply keys.nodup
    rw [List.nodup_append, List.nodup_append, List.nodup_append, List.nodup_append]
    refine ⟨⟨⟨⟨n1, n2, d12⟩, n3, fun x hx y hy => ?_⟩, n4, fun x hx y hy => ?_⟩, n5, fun x hx y hy => ?_⟩
    · rcases List.mem_append.1 hx with hx | hx
      · exact d13 x hx y hy
      · exact d23 x hx y hy
    · rcases List.mem_append.1 hx with hx | hx
      · rcases List.mem_append.1 hx with hx | hx
        · exact d14 x hx y hy
        · exact d24 x hx y hy
      · exact d34 x hx y hy
    · rcases List.mem_append.1 hx with hx | hx
      · rcases List.mem_append.1 hx with hx | hx
        · rcases List.mem_append.1 hx with hx | hx
          · exact d15 x hx y hy
          · exact d25 x hx y hy
        · exact d35 x hx y hy
      · exact d45 x hx y hy
  · have mem : x.1 ∈ K1 ++ K2 ++ K3 ++ K4 ++ K5 := keys.subset (List.mem_map.2 ⟨x, hx, rfl⟩)
    simp only [List.mem_append] at mem
    rcases mem with (((h | h) | h) | h) | h
    · exact (m1 _ h).1
    · exact (m2 _ h).1
    · exact (m3 _ h).1
    · obtain ⟨t, eq, fn, _⟩ := m4 _ h
      rw [eq]
      exact fn
    · exact (m5 _ h).1

theorem fn_nodup (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (f : SourceFn)
    (settled : List (SPt × HeaderInfo)) {sig : EntrySig σ} (entry : sp.entry f = some sig) :
    ((buildFn prm sp src f settled).table.map (·.1)).Nodup ∧
      ∀ x ∈ (buildFn prm sp src f settled).table, x.1.fn = f.name :=
  (fn_tables prm sp src f settled entry).2

/-! ## Each intermediate join supplies a read on the same edge -/

open EdgeLayout

private theorem zip_keys {α β γ : Type} (g : α → β → γ) (k : γ → SPt) (l : β → SPt)
    (same : ∀ a b, k (g a b) = l b) : ∀ as bs,
    ((List.zipWith g as bs).map k).Sublist (bs.map l)
  | [], _ => by simp
  | _ :: _, [] => by simp
  | a :: as, b :: bs => by
    rw [List.zipWith, List.map_cons, List.map_cons, same]
    exact (zip_keys g k l same as bs).cons_cons _

theorem read_keys (slots : List (SPt × Into σ SPt)) :
    ((slots.filterMap readSlot).map (·.1)).Sublist (slots.map (·.1)) := by
  induction slots with
  | nil => exact .slnil
  | cons x xs ih =>
    rw [List.map_cons]
    cases h : readSlot x with
    | none =>
      rw [List.filterMap_cons_none h]
      exact ih.cons _
    | some y =>
      have eq : y.1 = x.1 := by
        unfold readSlot at h
        split at h <;> cases h
        rfl
      rw [List.filterMap_cons_some h, List.map_cons, eq]
      exact ih.cons_cons _

theorem occurrence_keys (inv : SPos → Option LocalInvariant) (walks : List (EdgeChain σ)) :
    ((walks.flatMap (occurrences inv)).map (·.point)).Sublist
      (((walks.flatMap (·.2.1)).filterMap readSlot).map (·.1)) := by
  induction walks with
  | nil => exact .slnil
  | cons c cs ih =>
    rw [List.flatMap_cons, List.flatMap_cons, List.filterMap_append, List.map_append, List.map_append]
    refine List.Sublist.append ?_ ih
    unfold occurrences
    dsimp only
    refine zip_keys _ _ _ ?_ _ _
    rintro pos ⟨point, input, i, site⟩
    rfl

theorem stage_shape (prm : RowParams) (src : Source) (f : SourceFn) (reads : List (EdgeLayout.Occurrence σ))
    (unique : (reads.map (·.point)).Nodup) {pos : ReadKey} {s : EdgeLayout.Stage σ} (found : stage prm src f reads pos = some s) :
    ∃ r ∈ reads, r.key = pos ∧
      ((∃ p acts, s.points = [(r.point, .invariant p acts r.inv r.site)]) ∨
       ∃ b ∈ reads, b.key = pos ∧ r.point ≠ b.point ∧
         ∃ j fork inputs, s.points = [(b.point, .join j fork inputs),
           (r.point, .invariant b.point [] r.inv r.site)]) := by
  unfold stage at found
  cases group : reads.filter (·.key == pos) with
  | nil => simp [group] at found
  | cons r rest =>
    have first := List.mem_filter.mp (show r ∈ reads.filter (·.key == pos) by rw [group]; exact List.mem_cons_self)
    refine ⟨r, first.1, beq_iff_eq.mp first.2, ?_⟩
    simp only [group, List.head?_cons, Option.bind_eq_bind, Option.bind_some] at found
    split at found
    · cases found
    · cases found
      exact .inl ⟨_, _, rfl⟩
    · cases fork : forkOf prm src f ((r :: rest).map (·.source)) with
      | none => rw [fork] at found; cases found
      | some p =>
        rw [fork, Option.bind_some] at found
        cases rest with
        | nil => cases found
        | cons b bs =>
          simp only [Option.bind_some, List.getElem?_cons_succ, List.getElem?_cons_zero] at found
          cases found
          have second := List.mem_filter.mp (show b ∈ reads.filter (·.key == pos) by rw [group]; simp)
          refine .inr ⟨b, second.1, beq_iff_eq.mp second.2, ?_, _, _, _, rfl⟩
          have sub : (reads.filter (·.key == pos)).Sublist reads := List.filter_sublist
          have nd := sub.map EdgeLayout.Occurrence.point
          rw [group] at nd
          have unique := nd.nodup unique
          rw [List.map_cons, List.nodup_cons, List.map_cons] at unique
          exact fun eq => unique.1 (List.mem_cons.mpr (.inl eq))

theorem stage_keys (prm : RowParams) (src : Source) (f : SourceFn) (reads : List (EdgeLayout.Occurrence σ))
    (unique : (reads.map (·.point)).Nodup) :
    let stages := (reads.map (·.key)).eraseDups.filterMap (stage prm src f reads)
    ((stages.flatMap (·.points)).map (·.1)).Nodup ∧
      ∀ x ∈ stages.flatMap (·.points), x.1 ∈ reads.map (·.point) := by
  let atPos := fun pos => (stage prm src f reads pos).toList.flatMap (·.points)
  have each : ∀ pos, ((atPos pos).map (·.1)).Nodup ∧
      ∀ k ∈ (atPos pos).map (·.1), ∃ r ∈ reads, r.point = k ∧ r.key = pos := by
    intro pos
    unfold atPos
    cases found : stage prm src f reads pos with
    | none => simp
    | some s =>
      simp only [Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      obtain ⟨r, hr, eq, ⟨p, acts, shape⟩ | ⟨b, hb, eb, diff, j, fork, inputs, shape⟩⟩ :=
        stage_shape prm src f reads unique found
      · rw [shape]
        refine ⟨by simp, fun k hk => ⟨r, hr, ?_, eq⟩⟩
        exact (show k = r.point by simpa using hk).symm
      · rw [shape]
        have ne := diff
        refine ⟨by simp [Ne.symm ne], fun k hk => ?_⟩
        simp at hk
        rcases hk with rfl | rfl
        · exact ⟨b, hb, rfl, eb⟩
        · exact ⟨r, hr, rfl, eq⟩
  dsimp only
  rw [filterMap_then, List.map_flatMap]
  constructor
  · refine nodup_flatMap id _ _ (by rw [List.map_id]; exact nodup_erased _ _ (Nat.le_refl _))
      (fun q _ => (each q).1) (fun a _ b _ k ha hb => ?_)
    obtain ⟨r, hr, er, ea⟩ := (each a).2 k ha
    obtain ⟨t, ht, et, eb⟩ := (each b).2 k hb
    have same := same_of_nodup_map unique r hr t ht (er.trans et.symm)
    subst t
    exact ea.symm.trans eb
  · intro x hx
    obtain ⟨pos, _, mem⟩ := List.mem_flatMap.mp hx
    obtain ⟨r, hr, eq, _⟩ := (each pos).2 x.1 (List.mem_map.mpr ⟨x, mem, rfl⟩)
    exact List.mem_map.mpr ⟨r, hr, eq⟩

private theorem slot_lookup {p : SPt} {i : Into σ SPt} :
    ∀ {l : List (SPt × Into σ SPt)}, (l.map (·.1)).Nodup → (p, i) ∈ l → l.lookup p = some i
  | [], _, h => nomatch h
  | (q, _) :: l, nd, h => by
    rw [List.map_cons, List.nodup_cons] at nd
    rw [List.lookup_cons]
    rcases List.mem_cons.mp h with h | h
    · cases h
      rw [beq_self_eq_true]
    · have ne : (p == q) = false :=
        beq_eq_false_iff_ne.mpr fun eq => nd.1 (List.mem_map.mpr ⟨(p, i), h, eq⟩)
      rw [ne]
      exact slot_lookup nd.2 h

theorem stage_listed (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (f : SourceFn)
    (raw : (((fnChains prm sp src f).flatMap (·.2.1)).map (·.1)).Nodup) :
    ∀ x ∈ (fnStages prm sp src f).flatMap (·.points), x ∈ fnPointsOnEdges prm sp src f := by
  have sub := occurrence_keys (sp.localInvariant f) (fnChains prm sp src f)
  have nd := sub.nodup ((read_keys _).nodup raw)
  obtain ⟨unique, fromRead⟩ := stage_keys prm src f (fnReads prm sp src f) nd
  rintro ⟨p, i⟩ hx
  obtain ⟨slot, mem, eq⟩ := List.mem_map.mp (sub.subset (fromRead _ hx))
  obtain ⟨⟨q, into⟩, hq, atSlot⟩ := List.mem_filterMap.mp mem
  unfold readSlot at atSlot
  split at atSlot
  · rename_i prev acts inv site shape
    cases atSlot
    change q = p at eq
    subst q
    change into = _ at shape
    subst into
    refine List.mem_filterMap.mpr ⟨_, hq, ?_⟩
    change (List.lookup p ((fnStages prm sp src f).flatMap (·.points))).map (p, ·) = some (p, i)
    exact congrArg (Option.map (p, ·)) (slot_lookup unique hx)
  · cases atSlot

theorem chain_kinds (f : SourceFn) (inv : SPos → Option LocalInvariant) (base : SPt) (label : String) :
    ∀ (passed : List Passed) (start : SPt × List (Act σ)) (j : Nat) (pts : List (SPt × Into σ SPt)) x,
      x ∈ (passChain f inv base label start passed j pts).1 → x ∈ pts ∨ ∃ p acts i site, x.2 = .invariant p acts i site
  | [], _, _, _, x, h => .inl (by simpa [passChain] using h)
  | .header _ :: _, _, _, _, x, h => .inl (by simpa [passChain] using h)
  | .invariant ipos :: rest, start, j, pts, x, h => by
    unfold passChain at h
    cases at' : inv ipos with
    | none =>
      rw [at'] at h
      exact chain_kinds f inv base label rest start (j + 1) pts x h
    | some i =>
      rw [at'] at h
      rcases chain_kinds f inv base label rest _ (j + 1) _ x h with h | h
      · rcases List.mem_append.1 h with h | h
        · exact .inl h
        · cases List.mem_singleton.1 h
          exact .inr ⟨_, _, _, _, rfl⟩
      · exact .inr h

theorem raw_slot (f : SourceFn) (inv : SPos → Option LocalInvariant) (e : SymEdge σ)
    (x : SPt × Into σ SPt) (hx : x ∈ (chainOf f inv e).2.1) :
    (∃ before info after, x.2 = .continuation (SPt.of e.src) before info after) ∨
      ∃ p acts i site, x.2 = .invariant p acts i site := by
  unfold chainOf at hx
  cases called : e.call with
  | none =>
    rw [called] at hx
    rcases chain_kinds f inv _ _ _ _ _ _ x hx with h | h
    · cases h
    · exact .inr h
  | some c =>
    rw [called] at hx
    rcases chain_kinds f inv _ _ _ _ _ _ x hx with h | h
    · cases List.mem_singleton.mp h
      exact .inl ⟨_, _, _, rfl⟩
    · exact .inr h

/-- Assignment preserves calls. Every other edge slot belongs to a read
stage, which may introduce its own join. -/
theorem edge_row {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {f : SourceFn}
    {sig : EntrySig σ} (entry : sp.entry f = some sig) {x : SPt × Into σ SPt}
    (mem : x ∈ fnPointsOnEdges prm sp src f) :
    (∃ e ∈ liveEdges prm sp src f, x ∈ (chainOf f (sp.localInvariant f) e).2.1 ∧
      ∃ before info after, x.2 = .continuation (SPt.of e.src) before info after) ∨
    (∃ p acts inv site, x.2 = .invariant p acts inv site) ∨
    (∃ j fork inputs, x.2 = .join j fork inputs) := by
  obtain ⟨slot, hs, assigned⟩ := List.mem_filterMap.mp mem
  obtain ⟨c, hc, hs⟩ := List.mem_flatMap.mp hs
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
  rcases raw_slot f (sp.localInvariant f) e slot hs with dep | ⟨p, acts, inv, site, kind⟩
  · obtain ⟨before, info, after, kind⟩ := dep
    simp only [assign, kind, Option.some.injEq] at assigned
    subst x
    exact .inl ⟨e, he, hs, before, info, after, kind⟩
  · simp only [assign, kind, Option.map_eq_some_iff] at assigned
    obtain ⟨i, found, rfl⟩ := assigned
    obtain ⟨s, hs, member⟩ := List.mem_flatMap.mp (mem_of_lookup _ _ _ found)
    obtain ⟨pos, _, formed⟩ := List.mem_filterMap.mp hs
    have nd := (occurrence_keys (sp.localInvariant f) (fnChains prm sp src f)).nodup
      ((read_keys _).nodup (fn_tables prm sp src f [] entry).1)
    obtain ⟨r, _, _, ⟨u, as', shape⟩ | ⟨b, _, _, _, j, fork, inputs, shape⟩⟩ :=
      stage_shape prm src f (fnReads prm sp src f) nd formed
    · rw [shape] at member
      rw [List.mem_singleton.mp member]
      exact .inr (.inl ⟨_, _, _, _, rfl⟩)
    · rw [shape] at member
      rcases List.mem_cons.mp member with eq | eq
      · rw [eq]
        exact .inr (.inr ⟨_, _, _, rfl⟩)
      · rw [List.mem_singleton.mp eq]
        exact .inr (.inl ⟨_, _, _, _, rfl⟩)

theorem continuation_origin {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {f : SourceFn}
    {sig : EntrySig σ} (entry : sp.entry f = some sig) {x : SPt × Into σ SPt}
    (mem : x ∈ fnPointsOnEdges prm sp src f) {p before info after}
    (is : x.2 = .continuation p before info after) :
    ∃ e ∈ liveEdges prm sp src f, x ∈ (chainOf f (sp.localInvariant f) e).2.1 := by
  rcases edge_row entry mem with ⟨e, he, h, _⟩ | ⟨_, _, _, _, eq⟩ | ⟨_, _, _, eq⟩
  · exact ⟨e, he, h⟩
  · rw [is] at eq
    cases eq
  · rw [is] at eq
    cases eq

/-- Either a walk ends at its start, or its first local read takes that
point as input. In particular this applies just after a header. -/
theorem first_input (f : SourceFn) (inv : SPos → Option LocalInvariant) (base : SPt) (label : String) :
    ∀ (passed : List Passed) (start : SPt × List (Act σ)) (j : Nat) (pts : List (SPt × Into σ SPt)),
    (passChain f inv base label start passed j pts).2.1.1 = start.1 ∨
      ∃ v acts i site, (v, Into.invariant start.1 acts i site) ∈
        (passChain f inv base label start passed j pts).1
  | [], _, _, _ => .inl rfl
  | .header _ :: _, _, _, _ => .inl rfl
  | .invariant pos :: rest, start, j, pts => by
    rw [passChain]
    cases h : inv pos with
    | none => exact first_input f inv base label rest start (j + 1) pts
    | some i =>
      dsimp only
      right
      let parts := start.2.partition fun
        | .leave r => (rootsBefore f pos).contains r
        | _ => false
      let later := parts.1
      let now := parts.2
      obtain ⟨_, eq, _⟩ := passChain_facts f inv base label rest
        ({base with tag := s!"{label} invariant {j}"}, later) (j + 1)
        (pts ++ [({base with tag := s!"{label} invariant {j}"}, .invariant start.1 now i s!"invariant {pos}")])
      exact ⟨_, _, _, _, eq.symm ▸ List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)⟩

/-! ## Every entry takes states only from points of the order -/

theorem fn_fed (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (f : SourceFn)
    (settled : List (SPt × HeaderInfo)) {sig : EntrySig σ} (entry : sp.entry f = some sig)
    (order : List SPt) (maximal : Maximal order (buildFn prm sp src f settled).table)
    (read : ∀ q p acts inv site, (q, Into.invariant p acts inv site) ∈ (buildFn prm sp src f settled).table →
      p ∈ order ∧ ∀ i, (p, i) ∈ (buildFn prm sp src f settled).table → ∀ d ∈ i.deps, d ∈ order)
    (machine : ∀ m, (m = entryOf f ∨ ∃ a ∈ (buildFn prm sp src f settled).arrivals, a.1.2 = m) →
      SPt.of m ∈ order ∧ ∀ i, (SPt.of m, i) ∈ (buildFn prm sp src f settled).table → ∀ d ∈ i.deps,
        d ∈ order ∧ ∀ j, (d, j) ∈ (buildFn prm sp src f settled).table → ∀ u ∈ j.deps, u ∈ order) :
    ∀ x ∈ (buildFn prm sp src f settled).table, ∀ d ∈ x.2.deps, d ∈ order := by
  have table := buildFn_table prm sp src f settled entry
  have entered : ∀ e ∈ liveEdges prm sp src f,
      ∃ a ∈ (buildFn prm sp src f settled).arrivals, a.1.2 = e.dst := by
    intro e he
    obtain ⟨a, ha, eq⟩ := buildFn_arrivals prm sp src f settled entry e he
    exact ⟨a, ha, by rw [eq]⟩
  have source : ∀ x ∈ reachable (entryOf f) (fnEdges prm sp src f).2, SPt.of x ∈ order := by
    intro x hx
    rcases reachable_from _ _ _ x hx with h | ⟨y, hy, mem⟩
    · rw [List.mem_singleton] at h
      exact (machine x (.inl h)).1
    · obtain ⟨e, he, eq⟩ := List.mem_map.1 mem
      cases eq
      have live : e ∈ liveEdges prm sp src f :=
        List.mem_filter.2 ⟨he, List.contains_iff_mem.2 hy⟩
      exact (machine e.dst (.inr (entered e live))).1
  have sourceOf : ∀ e, e ∈ liveEdges prm sp src f ∨ e ∈ exitEdges prm sp src f → SPt.of e.src ∈ order := by
    intro e he
    refine source e.src (List.contains_iff_mem.1 ?_)
    rcases he with he | he
    · exact (List.mem_filter.1 he).2
    · exact (List.mem_filter.1 he).2
  have inTable : ∀ x, x ∈ (buildFn prm sp src f settled).table → ∀ m,
      (m = entryOf f ∨ ∃ a ∈ (buildFn prm sp src f settled).arrivals, a.1.2 = m) → x.1 = SPt.of m →
      ∀ d ∈ x.2.deps, d ∈ order := by
    intro x hx m hm eq d hd
    exact ((machine m hm).2 x.2 (by rw [← eq]; exact hx) d hd).1
  have listed : ∀ y ∈ (fnStages prm sp src f).flatMap (·.points),
      y ∈ (buildFn prm sp src f settled).table := by
    intro y hy
    rw [table]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      (stage_listed prm sp src f (fn_tables prm sp src f settled entry).1 y hy))))
  intro x hx
  have mem := hx
  rw [table] at mem
  rcases List.mem_append.1 mem with mem | mem
  rcases List.mem_append.1 mem with mem | mem
  rcases List.mem_append.1 mem with mem | mem
  rcases List.mem_append.1 mem with mem | mem
  · -- The entry and its invariant statements.
    obtain ⟨new, list, _, _, _, fed⟩ :=
      passChain_facts (σ := σ) f (sp.localInvariant f) { fn := f.name, pos := [], tag := "entry" } "entry"
        (entryWith f).2 ({ fn := f.name, pos := [], tag := "entry" }, []) 0 []
    have entryEq : (entryChain (σ := σ) (sp.localInvariant f) f).1 = new := by
      unfold entryChain
      rw [list, List.nil_append]
    have first : ({ fn := f.name, pos := [], tag := "entry" } : SPt) ∈ order := by
      refine maximal (_, .entry sig) ?_ (by simp [Into.deps])
      rw [table]
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ List.mem_cons_self))))
    obtain ⟨deps, last⟩ := fed order _ maximal (fun y hy => by
      rw [table]
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_cons_of_mem _ (entryEq ▸ hy))))))) first
    rcases List.mem_append.1 mem with mem | mem
    · rcases List.mem_cons.1 mem with rfl | mem
      · simp [Into.deps]
      · exact deps x (entryEq ▸ mem)
    · rw [List.mem_singleton] at mem
      subst mem
      intro d hd
      simp only [Into.deps, List.mem_singleton] at hd
      subst hd
      exact last
  · -- A continuation, or one of the transfers of a shared read.
    obtain ⟨slot, hs, assigned⟩ := List.mem_filterMap.mp mem
    obtain ⟨c, hc, hs⟩ := List.mem_flatMap.mp hs
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
    rcases raw_slot f (sp.localInvariant f) e slot hs with dep | ⟨p, acts, inv, site, kind⟩
    · obtain ⟨before, info, after, kind⟩ := dep
      simp only [assign, kind, Option.some.injEq] at assigned
      subst x
      rw [kind]
      simpa [Into.deps] using sourceOf e (.inl he)
    · simp only [assign, kind, Option.map_eq_some_iff] at assigned
      obtain ⟨i, found, rfl⟩ := assigned
      obtain ⟨s, hs, member⟩ := List.mem_flatMap.mp (mem_of_lookup _ _ _ found)
      have here : ∀ y ∈ s.points, y ∈ (buildFn prm sp src f settled).table :=
        fun y hy => listed y (List.mem_flatMap.mpr ⟨s, hs, hy⟩)
      obtain ⟨pos, _, formed⟩ := List.mem_filterMap.mp hs
      have nd := (occurrence_keys (sp.localInvariant f) (fnChains prm sp src f)).nodup
        ((read_keys _).nodup (fn_tables prm sp src f settled entry).1)
      obtain ⟨r, _, _, ⟨u, as', shape⟩ | ⟨b, _, _, _, j, fork, inputs, shape⟩⟩ :=
        stage_shape prm src f (fnReads prm sp src f) nd formed
      · rw [shape] at member here
        rw [List.mem_singleton.mp member]
        simpa [Into.deps] using (read _ _ _ _ _ (here _ List.mem_cons_self)).1
      · rw [shape] at member here
        have prior := read _ _ _ _ _ (here _ (List.mem_cons_of_mem _ List.mem_cons_self))
        rcases List.mem_cons.mp member with eq | eq
        · rw [eq]
          exact prior.2 _ (here _ List.mem_cons_self)
        · rw [List.mem_singleton.mp eq]
          simpa [Into.deps] using prior.1
  · -- A header.
    obtain ⟨part, hp, mem⟩ := List.mem_flatMap.1 mem
    have whole : ∀ y ∈ part.1, y ∈ (buildFn prm sp src f settled).table := by
      intro y hy
      rw [table]
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
        (List.mem_flatMap.2 ⟨part, hp, hy⟩)))
    obtain ⟨q, _, found⟩ := List.mem_filterMap.1 hp
    obtain ⟨e, he, _, rest, info, shape⟩ := headerPart_facts prm sp src f settled found
    obtain ⟨new, list, _, _, _, fed⟩ :=
      passChain_facts (σ := σ) f (sp.localInvariant f) { fn := f.name, pos := q, tag := "header" } "header"
        rest ({ fn := f.name, pos := q, tag := "header" }, []) 0 []
    let H : SPt := { fn := f.name, pos := q, tag := "header" }
    have headerMem := whole (H, Into.header (chainOf f (sp.localInvariant f) e).2.2.1.1
        (chainOf f (sp.localInvariant f) e).2.2.1.2 info) (by
      rw [shape]
      exact List.mem_append_left _ List.mem_cons_self)
    have entering : (chainOf f (sp.localInvariant f) e).2.2.1.1 ∈ order := by
      rcases first_input (σ := σ) f (sp.localInvariant f) H "header" rest (H, []) 0 [] with eq | ⟨v, as', i, site, hv⟩
      · have step := (machine e.dst (.inr (entered e he))).2
          (.step (passChain (σ := σ) f (sp.localInvariant f) H "header" (H, []) rest 0 []).2.1.1
            (passChain (σ := σ) f (sp.localInvariant f) H "header" (H, []) rest 0 []).2.1.2)
          (whole _ (by rw [shape]; exact List.mem_append_right _ List.mem_cons_self))
          H (List.mem_singleton.mpr eq.symm)
        exact step.2 _ headerMem _ List.mem_cons_self
      · have prior := read v H as' i site (whole _ (by
          rw [shape]
          exact List.mem_append_left _ (List.mem_cons_of_mem _ hv)))
        exact prior.2 _ headerMem _ List.mem_cons_self
    have head : ({ fn := f.name, pos := q, tag := "header" } : SPt) ∈ order := by
      refine maximal (_, .header (chainOf f (sp.localInvariant f) e).2.2.1.1
        (chainOf f (sp.localInvariant f) e).2.2.1.2 info) (whole _ ?_) (by simpa [Into.deps] using entering)
      rw [shape]
      exact List.mem_append_left _ List.mem_cons_self
    obtain ⟨deps, last⟩ := fed order _ maximal (fun y hy => whole _ (by
      rw [shape, list, List.nil_append]
      exact List.mem_append_left _ (List.mem_cons_of_mem _ hy))) head
    rw [shape, list, List.nil_append] at mem
    rcases List.mem_append.1 mem with mem | mem
    · rcases List.mem_cons.1 mem with rfl | mem
      · simpa [Into.deps] using entering
      · exact deps x mem
    · rw [List.mem_singleton] at mem
      subst mem
      intro d hd
      simp only [Into.deps, List.mem_singleton] at hd
      subst hd
      exact last
  · -- A machine point that is no header's.
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 mem
    obtain ⟨t, ht, is⟩ := List.mem_filterMap.1 hr
    obtain ⟨_, e, he, rfl, _⟩ := target_facts prm sp src f ht
    exact inTable _ hx e.dst (.inr (entered e he)) (joined_key prm src f _ is)
  · -- The ends of the activations.
    obtain ⟨r, hr, mem'⟩ := List.mem_flatMap.1 mem
    obtain ⟨e, he, found⟩ := List.mem_filterMap.1 hr
    have src' := sourceOf e (.inr he)
    have whole : ∀ y ∈ r.1, y ∈ (buildFn prm sp src f settled).table := by
      intro y hy
      rw [table]
      exact List.mem_append_right _ (List.mem_flatMap.2 ⟨r, hr, hy⟩)
    unfold SymEdge.exitPoints at found
    cases ex : e.exit with
    | none => simp [ex] at found
    | some v =>
      simp only [ex, Option.map_some, Option.some.injEq] at found
      subst found
      cases called : e.call with
      | none =>
        simp only [called, List.mem_singleton] at mem'
        subst mem'
        simpa [Into.deps] using src'
      | some c =>
        simp only [called] at mem' whole
        have cp : e.callPoint ∈ order :=
          maximal (_, .continuation (SPt.of e.src) e.acts c.info []) (whole _ List.mem_cons_self)
            (by simpa [Into.deps] using src')
        rcases List.mem_cons.1 mem' with rfl | mem'
        · simpa [Into.deps] using src'
        · rw [List.mem_singleton] at mem'
          subst mem'
          simpa [Into.deps] using cp

/-! ## The whole source -/

theorem settledFn_built (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (steps : Nat)
    (f : SourceFn) : ∃ settled, (settledFn prm sp src steps f).table = (buildFn prm sp src f settled).table ∧
      (settledFn prm sp src steps f).arrivals = (buildFn prm sp src f settled).arrivals ∧
      (settledFn prm sp src steps f).nexts = (buildFn prm sp src f settled).nexts := by
  unfold settledFn
  dsimp only
  split
  · exact ⟨[], rfl, rfl, rfl⟩
  · split
    · exact ⟨_, rfl, rfl, rfl⟩
    · exact ⟨[], rfl, rfl, rfl⟩

/-- A function lists the next-header inputs of points of its table, each
once. -/
theorem nexts_in_table (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (f : SourceFn)
    (settled : List (SPt × HeaderInfo)) {sig : EntrySig σ} (entry : sp.entry f = some sig) :
    ((buildFn prm sp src f settled).nexts.map (·.1)).Sublist
      ((buildFn prm sp src f settled).table.map (·.1)) := by
  have nexts : ((buildFn prm sp src f settled).nexts.map (·.1)) =
      (((fnLoops prm sp src f).filterMap (fnHeaderPart prm sp src f settled)).map (·.2.1)).map (·.1) := by
    unfold buildFn
    rw [entry]
    simp only [List.map_map]
    rfl
  have head : ∀ q part, fnHeaderPart prm sp src f settled q = some part →
      ∃ into tail, part.1 = (part.2.1.1, into) :: tail := by
    intro q part h
    unfold fnHeaderPart headerPartOf at h
    dsimp only at h
    split at h
    · rename_i e0 vs0 entering header0 rest found
      cases o : Kernel.headerOf prm sp src f q e0.dst (liveEdges prm sp src f) with
      | none => rw [o] at h; cases h
      | some opened =>
        rw [o] at h
        simp only [Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at h
        subst h
        exact ⟨_, _, rfl⟩
    · cases h
  have parts : ∀ l : List (HeaderPart σ), (∀ part ∈ l, ∃ into tail, part.1 = (part.2.1.1, into) :: tail) →
      ((l.map (·.2.1)).map (·.1)).Sublist ((l.flatMap (·.1)).map (·.1)) := by
    intro l
    induction l with
    | nil => intro _; exact List.Sublist.slnil
    | cons part rest ih =>
      intro each
      obtain ⟨into, tail, shape⟩ := each part List.mem_cons_self
      rw [List.flatMap_cons, shape]
      simp only [List.map_cons, List.cons_append, List.map_append]
      exact ((ih fun x hx => each x (List.mem_cons_of_mem _ hx)).trans
        (List.sublist_append_right _ _)).cons_cons _
  rw [buildFn_table prm sp src f settled entry, nexts]
  refine (parts _ fun part hp => ?_).trans (List.Sublist.map _ ?_)
  · obtain ⟨q, _, hq⟩ := List.mem_filterMap.1 hp
    exact head q part hq
  · exact ((List.sublist_append_right _ _).trans (List.sublist_append_left _ _)).trans
      (List.sublist_append_left _ _)

theorem flatMap_sublist {α β : Type} {F G : α → List β} : ∀ l : List α, (∀ a ∈ l, (F a).Sublist (G a)) →
    (l.flatMap F).Sublist (l.flatMap G)
  | [], _ => List.Sublist.slnil
  | a :: l, h => by
    rw [List.flatMap_cons, List.flatMap_cons]
    exact (h a List.mem_cons_self).append (flatMap_sublist l fun b hb => h b (List.mem_cons_of_mem _ hb))

/-- The code of one function of a source, as the source's code takes it. -/
abbrev partOf (R : Reader) (src : SourceProgram) (f : SourceFn) : FnCode (R.setting src) :=
  settledFn (R.params src) (R.stateParams src) (R.source src) (stepBound f) f

theorem symbolic_table (R : Reader) (src : SourceProgram) :
    (R.symbolic src).table = (R.source src).fns.flatMap fun f => (partOf R src f).table := by
  change ((R.source src).fns.map (partOf R src)).flatMap (·.table) = _
  rw [List.flatMap_map]

theorem symbolic_arrivals (R : Reader) (src : SourceProgram) :
    (R.symbolic src).arrivals = (R.source src).fns.flatMap fun f => (partOf R src f).arrivals := by
  change ((R.source src).fns.map (partOf R src)).flatMap (·.arrivals) = _
  rw [List.flatMap_map]

theorem part_built (R : Reader) (src : SourceProgram) (reads : R.Reads src) :
    ∀ f ∈ (R.source src).fns, ∃ settled sig, (R.stateParams src).entry f = some sig ∧
      (partOf R src f).table = (buildFn (R.params src) (R.stateParams src) (R.source src) f settled).table ∧
      (partOf R src f).arrivals = (buildFn (R.params src) (R.stateParams src) (R.source src) f settled).arrivals := by
  intro f hf
  obtain ⟨settled, t, a, _⟩ := settledFn_built (R.params src) (R.stateParams src) (R.source src) (stepBound f) f
  obtain ⟨sig, entry, _⟩ := reads.entry f hf
  exact ⟨settled, sig, entry, t, a⟩

/-- Each point of a function's part of the code is the function's. -/
theorem part_named (R : Reader) (src : SourceProgram) (reads : R.Reads src) {f : SourceFn}
    (hf : f ∈ (R.source src).fns) : ∀ x ∈ (partOf R src f).table, x.1.fn = f.name := by
  obtain ⟨settled, sig, entry, t, _⟩ := part_built R src reads f hf
  intro x hx
  exact (fn_nodup _ _ _ f settled entry).2 x (t ▸ hx)

/-- The code of a source lists no point twice. -/
theorem table_nodup (R : Reader) (src : SourceProgram) (reads : R.Reads src) :
    ((R.symbolic src).table.map (·.1)).Nodup := by
  rw [symbolic_table, List.map_flatMap]
  refine nodup_flatMap (·.name) _ _ reads.functionKeys (fun f hf => ?_) (fun a ha b hb x hxa hxb => ?_)
  · obtain ⟨settled, sig, entry, t, _⟩ := part_built R src reads f hf
    rw [t]
    exact (fn_nodup _ _ _ f settled entry).1
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hxa
    obtain ⟨z, hz, same⟩ := List.mem_map.1 hxb
    rw [← part_named R src reads ha y hy, ← same]
    exact part_named R src reads hb z hz

/-- Each function's first point and each point an edge arrives at has a state,
as acceptance asks. -/
theorem entered_stated (R : Reader) (src : SourceProgram) (accepts : R.Accepts src) {m : SourcePt}
    (entered : m ∈ (R.source src).fns.map entryOf ∨ m ∈ (R.symbolic src).arrivals.map (·.1.2)) :
    ∃ st, (statesOf (R.symbolic src) (R.derives src)).lookup (SPt.of m) = some st := by
  have none' := List.filter_eq_nil_iff.1 accepts.complete.1 m
    (List.mem_eraseDups.2 (List.mem_append.2 entered))
  cases found : (statesOf (R.symbolic src) (R.derives src)).lookup (SPt.of m) with
  | some st => exact ⟨st, rfl⟩
  | none =>
    change ¬((if ((statesOf (R.symbolic src) (R.derives src)).lookup (SPt.of m)).isNone = true then true
      else _) = true) at none'
    rw [found] at none'
    exact absurd rfl none'

/-- The headers with next-header inputs are listed once, as points of the
table. -/
theorem nexts_listed (R : Reader) (src : SourceProgram) (reads : R.Reads src) :
    ((R.symbolic src).nexts.map (·.1)).Sublist ((R.symbolic src).table.map (·.1)) := by
  have nexts : (R.symbolic src).nexts = (R.source src).fns.flatMap fun f => (partOf R src f).nexts := by
    change ((R.source src).fns.map (partOf R src)).flatMap (·.nexts) = _
    rw [List.flatMap_map]
  rw [nexts, symbolic_table, List.map_flatMap, List.map_flatMap]
  refine flatMap_sublist _ fun f hf => ?_
  obtain ⟨settled, t, _, n⟩ := settledFn_built (R.params src) (R.stateParams src) (R.source src) (stepBound f) f
  obtain ⟨sig, entry, _⟩ := reads.entry f hf
  rw [t, n]
  exact nexts_in_table _ _ _ f settled entry

/-- The table of an accepted program's symbolic code takes states only from
points of the order, which so has every point of the table. -/
theorem table_fed (R : Reader) (src : SourceProgram) (accepts : R.Accepts src) (reads : R.Reads src) :
    ∀ x ∈ (R.symbolic src).table, ∀ d ∈ x.2.deps, d ∈ (R.symbolic src).order := by
  intro x hx d hd
  let c := R.symbolic src
  have table : c.table = _ := symbolic_table R src
  have nodup : (c.table.map (·.1)).Nodup := table_nodup R src reads
  have order : c.order = topo c.table := rfl
  have maximal : Maximal c.order c.table := fun y hy deps => by
    rw [order] at deps ⊢
    exact (topo_spec c.table nodup).2.2.2 y hy deps
  rw [table] at hx
  obtain ⟨f, hf, hx⟩ := List.mem_flatMap.1 hx
  obtain ⟨settled, sig, entry, t, a⟩ := part_built R src reads f hf
  have sub : ∀ y ∈ (buildFn (R.params src) (R.stateParams src) (R.source src) f settled).table, y ∈ c.table := by
    intro y hy
    rw [table]
    exact List.mem_flatMap.2 ⟨f, hf, t ▸ hy⟩
  refine fn_fed _ _ _ f settled entry c.order (fun y hy => maximal y (sub y hy))
    (fun q p acts inv site hi => ?_) (fun m hm => ?_) x (t ▸ hx) d hd
  · have clean := accepts.states
    simp only [stateRejections, List.append_eq_nil_iff] at clean
    have ok := List.flatMap_eq_nil_iff.mp (show invariantRejections c (R.derives src) = [] from
      clean.1.1.1.2) _ (sub _ hi)
    cases state : stateAt c (R.derives src) p with
    | none => simp [state, refusedAt] at ok
    | some st =>
      obtain ⟨here, deps⟩ := states_fed c (R.derives src) p st state
      exact ⟨here, fun i hi u hu => deps u (by rw [into_entry nodup (sub _ hi)]; exact hu)⟩
  obtain ⟨st, found⟩ := entered_stated R src accepts (m := m) (by
    rcases hm with rfl | ⟨arrival, ha, rfl⟩
    · exact .inl (List.mem_map.2 ⟨f, hf, rfl⟩)
    · refine .inr (List.mem_map.2 ⟨arrival, ?_, rfl⟩)
      rw [symbolic_arrivals]
      exact List.mem_flatMap.2 ⟨f, hf, a ▸ ha⟩)
  obtain ⟨here, deps⟩ := states_fed_inputs c (R.derives src) (SPt.of m) st found
  refine ⟨here, fun i hi d hd => ?_⟩
  have prior := deps d (by rw [into_entry nodup (sub _ hi)]; exact hd)
  exact ⟨prior.1, fun j hj u hu => prior.2 u (by rw [into_entry nodup (sub _ hj)]; exact hu)⟩

/-- The order of an accepted program's symbolic code is ordered. -/
theorem ordered (R : Reader) (src : SourceProgram) (accepts : R.Accepts src) (reads : R.Reads src) :
    SymCode.Ordered (R.symbolic src) :=
  ordered_of rfl (table_nodup R src reads) (table_fed R src accepts reads)

end Kernel.DescribeProof.Formed

namespace Kernel

/-- **#1910.** The symbolic code of an accepted program read truly is
formed. -/
theorem acceptedCodeFormed : AcceptedCodeFormed := fun R src accepts reads =>
  codeFormed_of (DescribeProof.Formed.ordered R src accepts reads) accepts.complete.2.2.2

namespace DescribeProof.Formed

variable {σ : StateSetting}

theorem applyAll_wellFormed
    (step : ∀ (st : State σ) (act : Act σ), st.WellFormed = true → act.formedIn st = true →
      st.Extends (st.perform act) ∧ (st.perform act).WellFormed = true) :
    ∀ (acts : List (Act σ)) (st : State σ), st.WellFormed = true → st.actsFormed acts = true →
      (st.applyAll acts).WellFormed = true
  | [], _, wf, _ => wf
  | a :: rest, st, wf, formed => by
    simp only [State.actsFormed, Bool.and_eq_true] at formed
    exact applyAll_wellFormed step rest (st.perform a) (step st a wf formed.1).2 formed.2

theorem transferRule_some {P : Type} (derives : State σ → Obligation → Bool) (lookup : P → Option (State σ))
    (into : Into σ P) (h : ∀ d ∈ into.deps, ∃ s, lookup d = some s) :
    ∃ st, transferRule σ derives lookup into = some st := by
  have one : ∀ d ∈ into.deps, ∀ g : State σ → State σ, ∃ st, (lookup d).map g = some st := by
    intro d hd g
    obtain ⟨s, hs⟩ := h d hd
    exact ⟨g s, by rw [hs]; rfl⟩
  cases into with
  | entry sig => exact ⟨_, rfl⟩
  | step p acts => exact one p (by simp [Into.deps]) _
  | header p acts hd => exact one p (by simp [Into.deps]) _
  | continuation p before info after => exact one p (by simp [Into.deps]) _
  | invariant p acts inv site => exact one p (by simp [Into.deps]) _
  | join j f ins =>
    obtain ⟨fs, hf⟩ := h f (by simp [Into.deps])
    have all : ∀ (l : List (P × List (Act σ))), (∀ x ∈ l, ∃ s, lookup x.1 = some s) →
        ∃ sts, l.mapM (fun (p, acts) => (lookup p).map (·.applyAll acts)) = some sts := by
      intro l
      induction l with
      | nil => intro _; exact ⟨[], rfl⟩
      | cons x rest ih =>
        intro each
        obtain ⟨s, hs⟩ := each x List.mem_cons_self
        obtain ⟨sts, hsts⟩ := ih fun y hy => each y (List.mem_cons_of_mem _ hy)
        exact ⟨s.applyAll x.2 :: sts, by simp [List.mapM_cons, hs, hsts]⟩
    obtain ⟨sts, hsts⟩ := all ins fun x hx => h x.1 (by
      simp only [Into.deps, List.mem_cons, List.mem_map]
      exact .inr ⟨x, hx, rfl⟩)
    exact ⟨join σ j fs sts, by simp only [transferRule, hf, hsts]⟩

theorem transfer_some {P : Type} (derives : State σ → Obligation → Bool) (lookup : P → Option (State σ))
    (into : Into σ P) (h : ∀ d ∈ into.deps, ∃ s, lookup d = some s) :
    ∃ st, transfer σ derives lookup into = some st := by
  obtain ⟨st, hs⟩ := transferRule_some derives lookup into h
  exact ⟨st.readMeasures, by simp only [transfer, hs, Option.map_some]⟩

/-- Every point of the order of an accepted program's code has a state. -/
theorem accepted_stated (R : Reader) (src : SourceProgram) (accepts : R.Accepts src) (reads : R.Reads src) :
    ∀ p ∈ SymCode.order (R.symbolic src), ∃ st, stateAt (R.symbolic src) (R.derives src) p = some st := by
  have order := ordered R src accepts reads
  generalize R.symbolic src = c at order ⊢
  obtain ⟨_, before, _⟩ := order
  let derives := R.derives src
  let next := fun (acc : List (SPt × State (R.setting src))) (p : SPt) =>
    match transfer (R.setting src) derives (fun q => acc.lookup q) (SymCode.into c p) with
    | some st => (p, st) :: acc
    | none => acc
  have unfolded : statesOf c derives = (SymCode.order c).foldl next [] := by
    unfold statesOf
    congr 1
    funext acc p
    simp only [next]
    cases transfer (R.setting src) derives (fun q => acc.lookup q) (SymCode.into c p) <;> rfl
  have all : ∀ (post pre : List SPt), SymCode.order c = pre ++ post →
      (∀ p ∈ pre, ∃ st, (pre.foldl next []).lookup p = some st) →
      ∀ p ∈ pre ++ post, ∃ st, ((pre ++ post).foldl next []).lookup p = some st := by
    intro post
    induction post with
    | nil => intro pre _ has; simpa using has
    | cons p rest ih =>
      intro pre split has
      have here : SymCode.order c = (pre ++ [p]) ++ rest := by rw [split]; simp
      have := ih (pre ++ [p]) here ?_
      · simpa using this
      intro q hq
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
      obtain ⟨new, result⟩ := transfer_some derives (fun q => (pre.foldl next []).lookup q) (SymCode.into c p)
        fun d hd => has d (before pre p rest split d hd)
      have step : next (pre.foldl next []) p = (p, new) :: pre.foldl next [] := by
        simp only [next, result]
      rw [step]
      by_cases same : q = p
      · subst same
        exact ⟨new, by simp [List.lookup]⟩
      · have : (q == p) = false := by simpa using same
        simp only [List.lookup, this]
        refine has q ?_
        rcases List.mem_append.1 hq with h | h
        · exact h
        · exact absurd (List.mem_singleton.1 h) same
  intro p hp
  change ∃ st, (statesOf c derives).lookup p = some st
  rw [unfolded]
  exact all (SymCode.order c) [] rfl (fun _ h => by cases h) p hp

/-- A property of a point and its state holds of every state a formed code
computes, where each form of transfer gives it: `entry`, `step`, `join`,
`header`, `continuation` and `invariant` take it of the states the transfer
starts from, with the formation the code's gives, and `measures` keeps it over
the reads a transfer ends with. -/
theorem states_induction {c : SrcCode σ} {derives : State σ → Obligation → Bool} (formed : CodeFormed σ c derives)
    (P : SPt → State σ → Prop) (measures : ∀ p st, P p st → P p st.readMeasures)
    (entry : ∀ p ∈ SymCode.order c, ∀ sig, SymCode.into c p = .entry sig → sig.formed = true →
      P p (stateAtEntry σ sig))
    (step : ∀ p ∈ SymCode.order c, ∀ q acts s, SymCode.into c p = .step q acts → stateAt c derives q = some s →
      P q s → s.actsFormed acts = true → P p (s.applyAll acts))
    (join : ∀ p ∈ SymCode.order c, ∀ j f ins fs sts, SymCode.into c p = .join j f ins →
      stateAt c derives f = some fs → P f fs → joinFormed j fs sts = true →
      (∀ s ∈ sts, ∃ x ∈ ins, ∃ t, stateAt c derives x.1 = some t ∧ P x.1 t ∧ t.actsFormed x.2 = true ∧
        s = t.applyAll x.2) → P p (Kernel.join σ j fs sts))
    (header : ∀ p ∈ SymCode.order c, ∀ q acts h nexts s, SymCode.into c p = .header q acts h →
      stateAt c derives q = some s → P q s → s.actsFormed acts = true →
      h.formedIn (s.applyAll acts) nexts = true → P p (Kernel.header σ derives (s.applyAll acts) h))
    (continuation : ∀ p ∈ SymCode.order c, ∀ q before info after s,
      SymCode.into c p = .continuation q before info after → stateAt c derives q = some s → P q s →
      s.actsFormed before = true → info.formedIn (s.applyAll before) = true →
      (callContinuation σ (s.applyAll before) info).actsFormed after = true →
      P p ((callContinuation σ (s.applyAll before) info).applyAll after))
    (invariant : ∀ p ∈ SymCode.order c, ∀ q acts inv site s, SymCode.into c p = .invariant q acts inv site →
      stateAt c derives q = some s → P q s → s.actsFormed acts = true →
      P p ((s.applyAll acts).localInvariant derives inv site)) :
    ∀ p st, stateAt c derives p = some st → P p st := by
  obtain ⟨⟨nodup, before, _⟩, each⟩ := formed
  let next := fun (acc : List (SPt × State σ)) (p : SPt) =>
    match transfer σ derives (fun q => acc.lookup q) (SymCode.into c p) with
    | some st => (p, st) :: acc
    | none => acc
  have unfolded : statesOf c derives = (SymCode.order c).foldl next [] := by
    unfold statesOf
    congr 1
  -- Later points do not change what an earlier one looks up.
  have keeps : ∀ (post : List SPt) (acc : List (SPt × State σ)) (d : SPt), d ∉ post →
      (post.foldl next acc).lookup d = acc.lookup d := by
    intro post
    induction post with
    | nil => intro _ _ _; rfl
    | cons p rest ih =>
      intro acc d h
      rw [List.mem_cons, not_or] at h
      rw [List.foldl_cons, ih _ d h.2]
      simp only [next]
      split
      · have : (d == p) = false := by simpa using h.1
        simp [List.lookup, this]
      · rfl
  have all : ∀ (post pre : List SPt), SymCode.order c = pre ++ post →
      (∀ p st, (pre.foldl next []).lookup p = some st → P p st) →
      ∀ p st, ((pre ++ post).foldl next []).lookup p = some st → P p st := by
    intro post
    induction post with
    | nil => intro pre _ wf; simpa using wf
    | cons p rest ih =>
      intro pre split wf
      have here : SymCode.order c = (pre ++ [p]) ++ rest := by rw [split]; simp
      have := ih (pre ++ [p]) here ?_
      · simpa using this
      intro q st h
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil] at h
      generalize acc : pre.foldl next [] = states at h wf
      simp only [next] at h
      cases result : transfer σ derives (fun q => states.lookup q) (SymCode.into c p) with
      | none => rw [result] at h; exact wf q st h
      | some new =>
        rw [result] at h
        by_cases same : q = p
        case neg =>
          have : (q == p) = false := by simpa using same
          simp only [List.lookup, this] at h
          exact wf q st h
        case pos =>
          subst same
          simp only [List.lookup, beq_self_eq_true, Option.some.injEq] at h
          subst h
          obtain ⟨given, made, rfl⟩ := Option.map_eq_some_iff.1 result
          replace result := made
          refine measures q given ?_
          -- The inputs are looked up as in the final states.
          have agrees : ∀ d ∈ (SymCode.into c q).deps,
              states.lookup d = (stateAt c derives d) := by
            intro d hd
            have earlier := before pre q rest split d hd
            have later : d ∉ q :: rest := by
              intro h
              have := nodup
              rw [split, List.nodup_append] at this
              exact this.2.2 d earlier d h rfl
            have final : statesOf c derives = (q :: rest).foldl next states := by
              rw [unfolded]
              rw [split, List.foldl_append, acc]
            change _ = (statesOf c derives).lookup d
            rw [final, keeps _ _ d later]
          have checked := each q (by rw [split]; simp)
          simp only [SymCode.formedAt, Bool.and_eq_true] at checked
          have into := checked.2
          generalize (SymCode.nextInputs c q).filterMap (fun (x : SPt × List (Act σ)) =>
            (stateAt c derives x.1).map (·.applyAll x.2)) = nexts at into
          have here' : q ∈ SymCode.order c := by rw [split]; simp
          revert result into agrees
          cases kind : SymCode.into c q with
          | entry sig =>
            intro result _ into
            simp only [transferRule, Option.some.injEq] at result
            exact result ▸ entry q here' sig kind into
          | step from' acts =>
            intro result agrees into
            have look := agrees from' (by simp [Into.deps])
            simp only [transferRule, look] at result
            simp only [Into.formedIn] at into
            cases input : stateAt c derives from' with
            | none => simp [input] at result
            | some s =>
              rw [input, Option.map_some, Option.some.injEq] at result
              rw [input] at into
              exact result ▸ step q here' from' acts s kind input (wf from' s (look.trans input)) into
          | join j fork ins =>
            intro result agrees into
            simp only [transferRule] at result
            simp only [Into.formedIn, Bool.and_eq_true] at into
            have same : ∀ x ∈ ins, states.lookup x.1 = stateAt c derives x.1 := fun x hx =>
              agrees x.1 (by
                simp only [Into.deps, List.mem_cons, List.mem_map]
                exact .inr ⟨x, hx, rfl⟩)
            have looks : ins.mapM (fun (x : SPt × List (Act σ)) => (states.lookup x.1).map (·.applyAll x.2)) =
                ins.mapM (fun x => (stateAt c derives x.1).map (·.applyAll x.2)) := by
              clear result into agrees kind
              induction ins with
              | nil => rfl
              | cons x more ih =>
                simp only [List.mapM_cons, same x List.mem_cons_self,
                  ih fun y hy => same y (List.mem_cons_of_mem _ hy)]
            have forkLook := agrees fork (by simp [Into.deps])
            have into2 := into.2
            rw [← show states.lookup fork = stateAt c derives fork from forkLook, ← looks] at into2
            split at result
            · rename_i fs sts hf hs
              simp only [Option.some.injEq] at result
              rw [hf, hs] at into2
              have both : joinFormed j fs sts = true ∧ sts.all (·.knownRooted) = true := by
                have three : (joinFormed j fs sts && sts.all (·.knownRooted) &&
                  sts.all (·.sameRoots (_root_.Kernel.join σ j fs sts))) = true := into2
                exact (Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp three).1
              refine result ▸ join q here' j fork ins fs sts kind (forkLook.symm.trans hf) (wf fork fs hf) both.1
                fun s hs' => ?_
              have members : ∀ (l : List (SPt × List (Act σ))) (out : List (State σ)),
                  l.mapM (fun x => (states.lookup x.1).map (·.applyAll x.2)) = some out →
                  ∀ s ∈ out, ∃ x ∈ l, ∃ t, states.lookup x.1 = some t ∧ s = t.applyAll x.2 := by
                intro l
                induction l with
                | nil =>
                  intro out h s hs
                  simp at h
                  subst h
                  cases hs
                | cons x more ih =>
                  intro out h s hs
                  rw [List.mapM_cons] at h
                  cases hx : states.lookup x.1 with
                  | none => simp [hx] at h
                  | some t =>
                    cases hm : more.mapM (fun x => (states.lookup x.1).map (·.applyAll x.2)) with
                    | none => simp [hx, hm] at h
                    | some outs =>
                      simp [hx, hm] at h
                      subst h
                      rcases List.mem_cons.1 hs with rfl | hs
                      · exact ⟨x, List.mem_cons_self, t, hx, rfl⟩
                      · obtain ⟨y, hy, rest'⟩ := ih outs hm s hs
                        exact ⟨y, List.mem_cons_of_mem _ hy, rest'⟩
              obtain ⟨x, hx, t, found, eq⟩ := members ins sts hs s hs'
              have formedX := List.all_eq_true.1 into.1 x hx
              change ((stateAt c derives x.1).map (·.actsFormed x.2)).getD true = true at formedX
              have atX := (same x hx).symm.trans found
              rw [atX] at formedX
              exact ⟨x, hx, t, atX, wf x.1 t found, formedX, eq⟩
            · cases result
          | header entering acts h =>
            intro result agrees into
            have look := agrees entering (by simp [Into.deps])
            simp only [transferRule, look] at result
            simp only [Into.formedIn] at into
            cases input : stateAt c derives entering with
            | none => simp [input] at result
            | some s =>
              rw [input, Option.map_some, Option.some.injEq] at result
              rw [input, Option.map_some, Option.getD_some] at into
              simp only [Bool.and_eq_true] at into
              exact result ▸ header q here' entering acts h _ s kind input (wf entering s (look.trans input))
                into.1.1.1 into.1.1.2
          | continuation from' prior info after =>
            intro result agrees into
            have look := agrees from' (by simp [Into.deps])
            simp only [transferRule, look] at result
            simp only [Into.formedIn] at into
            cases input : stateAt c derives from' with
            | none => simp [input] at result
            | some s =>
              rw [input, Option.map_some, Option.some.injEq] at result
              rw [input, Option.map_some, Option.getD_some] at into
              simp only [Bool.and_eq_true] at into
              exact result ▸ continuation q here' from' prior info after s kind input
                (wf from' s (look.trans input)) into.1.1 into.1.2 into.2
          | invariant from' acts inv site =>
            intro result agrees into
            have look := agrees from' (by simp [Into.deps])
            simp only [transferRule, look] at result
            simp only [Into.formedIn] at into
            cases input : stateAt c derives from' with
            | none => simp [input] at result
            | some s =>
              rw [input, Option.map_some, Option.some.injEq] at result
              rw [input, Option.map_some, Option.getD_some] at into
              simp only [Bool.and_eq_true] at into
              exact result ▸ invariant q here' from' acts inv site s kind input (wf from' s (look.trans input))
                into.1.1
  intro p st h
  change (statesOf c derives).lookup p = some st at h
  rw [unfolded] at h
  exact all (SymCode.order c) [] rfl (by simp) p st h

/-- Every state the symbolic code of an accepted program computes is well
formed. -/
theorem accepted_wellFormed (R : Reader) (src : SourceProgram) (accepts : R.Accepts src) (reads : R.Reads src)
    (laws : StateLaws (R.setting src)) :
    ∀ p st, stateAt (R.symbolic src) (R.derives src) p = some st → st.WellFormed = true := by
  obtain ⟨entryWF, actWF, _, headerWF, callWF, invariantWF, joinWF⟩ :=
    transfersExtend (R.setting src) (R.derives src) laws
  refine states_induction (acceptedCodeFormed R src accepts reads) (fun _ st => st.WellFormed = true)
    (fun _ given wf => (measuresCover (R.setting src) given laws wf).1) ?_ ?_ ?_ ?_ ?_ ?_
  · exact fun _ _ sig _ hf => entryWF sig hf
  · exact fun _ _ _ acts s _ _ wf hf => applyAll_wellFormed actWF acts s wf hf
  · intro _ _ j _ _ fs sts _ _ _ hf inputs
    refine (joinWF j fs sts hf fun s hs => ?_).1
    obtain ⟨x, _, t, _, wf, hx, eq⟩ := inputs s hs
    exact eq ▸ applyAll_wellFormed actWF x.2 t wf hx
  · exact fun _ _ _ acts h _ s _ _ wf hf hh =>
      (headerWF _ h _ (applyAll_wellFormed actWF acts s wf hf) hh).2.2.2.2.2
  · exact fun _ _ _ prior info after s _ _ wf hp hi ha =>
      applyAll_wellFormed actWF after _ (callWF _ info (applyAll_wellFormed actWF prior s wf hp) hi).2 ha
  · exact fun _ _ _ acts inv site s _ _ wf hf => (invariantWF _ inv site (applyAll_wellFormed actWF acts s wf hf)).2

/-- Every point of the order of an accepted program's code has a well-formed
state. -/
theorem accepted_states (R : Reader) (src : SourceProgram) (accepts : R.Accepts src) (reads : R.Reads src)
    (laws : StateLaws (R.setting src)) :
    ∀ p ∈ SymCode.order (R.symbolic src),
      ∃ st, stateAt (R.symbolic src) (R.derives src) p = some st ∧ st.WellFormed = true := by
  intro p hp
  obtain ⟨st, h⟩ := accepted_stated R src accepts reads p hp
  exact ⟨st, h, accepted_wellFormed R src accepts reads laws p st h⟩

end DescribeProof.Formed

end Kernel
