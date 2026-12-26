import Whitefoot.DescribeProof.ClauseReads.RootsSites
import Whitefoot.DescribeProof.VersionsKept

/-!
# The way of the symbolic code along an edge (part L8, #2026)

An edge of a machine's point that makes no call has its acts at one transfer
of the code or spread over several: an invariant statement on the way takes
the acts before it, and leaves the roots still in its scope to the transfers
after it (`Spread`). `Route` is such a way with the acts still to take, and
`edge_route` says that the code has one from the source of each edge that leaves
a point with a state (`edge_live`) to where the edge goes.
-/

namespace Kernel

namespace DescribeProof.Formed

variable {σ : StateSetting}

/-! ## One transfer -/

/-- The code has the acts `acts` from the point `p` at a transfer into `q`. -/
inductive Enters (c : SrcCode σ) (p : SPt) (acts : List (Act σ)) (q : SPt) : Prop
  | step : SymCode.into c q = .step p acts → Enters c p acts q
  | join (j : String) (fork : SPt) (inputs : List (SPt × List (Act σ))) (i : Nat) :
      SymCode.into c q = .join j fork inputs → inputs[i]? = some (p, acts) → Enters c p acts q
  | headerEnter (h : HeaderInfo) : SymCode.into c q = .header p acts h → Enters c p acts q
  | headerNext (e : SPt) (eacts : List (Act σ)) (h : HeaderInfo) :
      SymCode.into c q = .header e eacts h → (p, acts) ∈ SymCode.nextInputs c q → Enters c p acts q
  | invariant (inv : LocalInvariant) (site : String) : SymCode.into c q = .invariant p acts inv site →
      Enters c p acts q

/-- Of the acts `all`, a transfer takes `now` and leaves `later`: the leaving of
roots in scope before a statement of `f`. -/
def Spread (f : SourceFn) (all now later : List (Act σ)) : Prop :=
  ∃ keep : Act σ → Bool, (∀ a, keep a = true → ∃ r pos, a = .leave r ∧ r ∈ rootsBefore f pos) ∧
    now = all.filter (fun a => !keep a) ∧ later = all.filter keep

theorem spread_all (f : SourceFn) (all : List (Act σ)) : Spread f all all [] :=
  ⟨fun _ => false, fun _ h => absurd h Bool.false_ne_true, (List.filter_eq_self.2 fun _ _ => rfl).symm,
    (List.filter_eq_nil_iff.2 fun _ _ => Bool.false_ne_true).symm⟩

/-- The code's way from `p` to the point `d`, the acts from `p` on being
`acts`. It passes no point of the machine between the two, and acts are left to
later transfers by an invariant statement alone. -/
inductive Route (c : SrcCode σ) (f : SourceFn) : SPt → List (Act σ) → SPt → Prop
  | last (p : SPt) (acts : List (Act σ)) (d : SPt) : Enters c p acts d → Route c f p acts d
  | via (p : SPt) (all now later : List (Act σ)) (q d : SPt) : Enters c p now q → q.tag ≠ "" → Spread f all now later →
      (later = [] ∨ ∃ inv site, SymCode.into c q = .invariant p now inv site) →
      Route c f q later d → Route c f p all d

/-! ## A walk -/

/-- The code goes on from the start of a walk as it does from its end: each
invariant statement of the walk is a point of its own, whose transfer takes the
acts of roots no more in its scope. -/
theorem chain_route (c : SrcCode σ) (f : SourceFn) (inv : SPos → Option LocalInvariant) (base : SPt) (label : String)
    (tagged : ∀ j : Nat, s!"{label} invariant {j}" ≠ "") (d : SPt) :
    ∀ (passed : List Passed) (start : SPt × List (Act σ)) (j : Nat) (pts : List (SPt × Into σ SPt)),
      (∀ x ∈ (passChain f inv base label start passed j pts).1, SymCode.into c x.1 = x.2) →
      Route c f (passChain f inv base label start passed j pts).2.1.1
        (passChain f inv base label start passed j pts).2.1.2 d → Route c f start.1 start.2 d := by
  intro passed
  induction passed with
  | nil => intro start j pts _ h; simpa [passChain] using h
  | cons p rest ih =>
    intro start j pts whole h
    cases p with
    | header q => simpa [passChain] using h
    | invariant ipos =>
      cases found : inv ipos with
      | none =>
        have step : passChain f inv base label start (.invariant ipos :: rest) j pts =
            passChain f inv base label start rest (j + 1) pts := by
          simp only [passChain, found]
        rw [step] at whole h
        exact ih start (j + 1) pts whole h
      | some i =>
        obtain ⟨keep, plain, step⟩ : ∃ keep : Act σ → Bool,
            (∀ a, keep a = true → ∃ r pos, a = .leave r ∧ r ∈ rootsBefore f pos) ∧
            passChain f inv base label start (.invariant ipos :: rest) j pts =
              passChain f inv base label
                ({ base with tag := s!"{label} invariant {j}" }, (start.2.partition keep).1) rest (j + 1)
                (pts ++ [({ base with tag := s!"{label} invariant {j}" },
                  .invariant start.1 (start.2.partition keep).2 i s!"invariant {ipos}")]) := by
          refine ⟨fun | .leave r => (rootsBefore f ipos).contains r | _ => false, fun a h => ?_, ?_⟩
          · cases a <;> first | exact ⟨_, ipos, rfl, List.contains_iff_mem.1 h⟩ | exact absurd h Bool.false_ne_true
          · rw [passChain]
            simp only [found]
            rfl
        obtain ⟨new, list, _⟩ := passChain_facts f inv base label rest
          ({ base with tag := s!"{label} invariant {j}" }, (start.2.partition keep).1) (j + 1)
          (pts ++ [({ base with tag := s!"{label} invariant {j}" },
            .invariant start.1 (start.2.partition keep).2 i s!"invariant {ipos}")])
        rw [step] at whole h
        have rest := ih _ _ _ whole h
        have here := whole ({ base with tag := s!"{label} invariant {j}" },
          .invariant start.1 (start.2.partition keep).2 i s!"invariant {ipos}") (by rw [list]; simp)
        refine .via _ _ _ _ _ _ (.invariant i _ here) (tagged j) ⟨keep, plain, ?_, ?_⟩
          (.inr ⟨i, _, here⟩) rest
        · rw [List.partition_eq_filter_filter]
          rfl
        · rw [List.partition_eq_filter_filter]

/-! ## The points a function reaches -/

private theorem range_some (n : Nat) : List.range (max 1 n) ≠ [] := by
  intro none'
  have len := congrArg List.length none'
  rw [List.length_range, List.length_nil] at len
  omega

/-- A point that needs edges or ends by its statement's form needs one at
least. -/
theorem needed_some {prm : RowParams} {src : Source} {f : SourceFn} {s : Tree} {p : SourcePt} {ks ends : List Nat}
    (h : neededEdges prm src f s p = some (ks, ends)) : ks ≠ [] ∨ ends ≠ [] := by
  unfold neededEdges at h
  dsimp only at h
  repeat' split at h
  all_goals first
    | (simp only [Option.bind_eq_some_iff] at h
       obtain ⟨_, _, h⟩ := h)
    | skip
  all_goals repeat' split at h
  all_goals first
    | (cases h; done)
    | (cases h; exact .inl (List.cons_ne_nil _ _))
    | (cases h; exact .inr (List.cons_ne_nil _ _))
    | (cases h; exact .inl (range_some _))

/-- The code goes on from each point it enters, or its activation ends
there. -/
theorem flow_left {prm : RowParams} {src : Source} {c : SrcCode σ} {states : List (SPt × State σ)}
    (none' : incompleteFlow prm src c states = []) {p : SourcePt}
    (entered : p ∈ src.fns.map entryOf ∨ p ∈ c.arrivals.map (·.1.2)) :
    (∃ a ∈ c.arrivals, a.1.1 = p) ∨ ∃ x ∈ c.exits, x.arrive.src = p := by
  have here := List.filter_eq_nil_iff.1 none' p (List.mem_eraseDups.2 (List.mem_append.2 entered))
  have arrival : ∀ a, a ∈ (c.arrivals.flatMap fun (key, es) => if key.1 == p then es else []) →
      ∃ a ∈ c.arrivals, a.1.1 = p := by
    intro a mem
    obtain ⟨⟨key, es⟩, listed, mem⟩ := List.mem_flatMap.1 mem
    dsimp only at mem
    split at mem
    · rename_i same
      exact ⟨_, listed, beq_iff_eq.1 same⟩
    · cases mem
  dsimp only at here
  split at here
  · exact absurd rfl here
  · split at here
    · exact absurd rfl here
    · rename_i f s _
      cases needed : neededEdges prm src f s p with
      | none =>
        rw [needed] at here
        dsimp only at here
        rw [List.isEmpty_iff] at here
        obtain ⟨a, mem⟩ := List.exists_mem_of_ne_nil _ here
        exact .inl (arrival a mem)
      | some both =>
        obtain ⟨ks, ends⟩ := both
        rw [needed] at here
        dsimp only at here
        rw [Bool.or_eq_true, not_or, Bool.not_eq_true', Bool.not_eq_true', Bool.not_eq_false, Bool.not_eq_false] at here
        rcases needed_some needed with some_ | some_
        · obtain ⟨k, mem⟩ := List.exists_mem_of_ne_nil _ some_
          obtain ⟨a, ha, _⟩ := List.any_eq_true.1 (List.all_eq_true.1 here.1 k mem)
          exact .inl (arrival a ha)
        · obtain ⟨k, mem⟩ := List.exists_mem_of_ne_nil _ some_
          obtain ⟨x, hx, is⟩ := List.any_eq_true.1 (List.all_eq_true.1 here.2 k mem)
          simp only [Bool.and_eq_true, beq_iff_eq] at is
          exact .inr ⟨x, hx, is.1.1⟩

section Source

variable {R : Reader} {src : SourceProgram}

theorem symbolic_exits (R : Reader) (src : SourceProgram) :
    (R.symbolic src).exits = (R.source src).fns.flatMap fun f => (partOf R src f).exits := by
  change ((R.source src).fns.map (partOf R src)).flatMap (·.exits) = _
  rw [List.flatMap_map]

/-- Each arrival a function's part of the code lists is one of an edge the
function reaches, and each end one of an edge that ends an activation. -/
theorem part_edges (reads : R.Reads src) {f : SourceFn} (hf : f ∈ (R.source src).fns) :
    (∀ a ∈ (partOf R src f).arrivals, ∃ e ∈ liveEdges (R.params src) (R.stateParams src) (R.source src) f,
        a.1.1 = e.src) ∧
      ∀ x ∈ (partOf R src f).exits, ∃ e ∈ exitEdges (R.params src) (R.stateParams src) (R.source src) f,
        x.arrive.src = e.src := by
  obtain ⟨settled, arrivals, exits⟩ : ∃ settled,
      (partOf R src f).arrivals = (buildFn (R.params src) (R.stateParams src) (R.source src) f settled).arrivals ∧
        (partOf R src f).exits = (buildFn (R.params src) (R.stateParams src) (R.source src) f settled).exits := by
    unfold partOf settledFn
    dsimp only
    split
    · exact ⟨[], rfl, rfl⟩
    · split
      · exact ⟨_, rfl, rfl⟩
      · exact ⟨[], rfl, rfl⟩
  obtain ⟨sig, entry, _⟩ := reads.entry f hf
  rw [arrivals, exits]
  constructor
  · intro a ha
    unfold buildFn at ha
    rw [entry] at ha
    obtain ⟨key, hk, rfl⟩ := List.mem_map.1 ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 (List.mem_eraseDups.1 hk)
    obtain ⟨chain, hc, rfl⟩ := List.mem_map.1 hb
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hc
    refine ⟨e, he, ?_⟩
    show (chainOf f ((R.stateParams src).localInvariant f) e).1.src = e.src
    rw [chainOf_edge]
  · intro x hx
    unfold buildFn at hx
    rw [entry] at hx
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
    obtain ⟨e, he, found⟩ := List.mem_filterMap.1 hr
    refine ⟨e, he, ?_⟩
    unfold SymEdge.exitPoints at found
    obtain ⟨v, _, rfl⟩ := Option.map_eq_some_iff.1 found
    rfl

/-- An edge that goes on from a point with a state is one its function
reaches. -/
theorem edge_live (accepts : R.Accepts src) (reads : R.Reads src) {p : SourcePt} (caller : p.caller = none)
    {st : State (R.setting src)} (state : R.stateAt src (SPt.of p) = some st) {f : SourceFn}
    (found : (R.source src).fn? p.fn = some f) {e : SymEdge (R.setting src)}
    (edge : e ∈ symEdgesOf (R.params src) (R.stateParams src) (R.source src) f p) (goes : e.exit = none) :
    f ∈ (R.source src).fns ∧ e.src = p ∧ e ∈ liveEdges (R.params src) (R.stateParams src) (R.source src) f := by
  have hf : f ∈ (R.source src).fns := List.mem_of_find?_eq_some found
  have own : f.name = p.fn := by simpa using List.find?_some found
  have source : e.src = p := ((symEdges_fine _ _ _).2.1 e edge).1
  have entered : p ∈ (R.source src).fns.map entryOf ∨ p ∈ (R.symbolic src).arrivals.map (·.1.2) := by
    obtain ⟨g, hg, _, same | ⟨e0, he0, same⟩⟩ := point_reached reads caller state
    · exact .inl (List.mem_map.2 ⟨g, hg, same.symm⟩)
    · obtain ⟨settled, sig, entry, _, arrivals⟩ := part_built R src reads g hg
      obtain ⟨a, ha, eq⟩ := buildFn_arrivals _ _ _ g settled entry e0 he0
      refine .inr (List.mem_map.2 ⟨a, ?_, by rw [eq]; exact same⟩)
      rw [symbolic_arrivals]
      exact List.mem_flatMap.2 ⟨g, hg, arrivals ▸ ha⟩
  obtain ⟨g, hg, e0, at0, some_⟩ : ∃ g ∈ (R.source src).fns, ∃ e0, e0.src = p ∧
      (e0 ∈ liveEdges (R.params src) (R.stateParams src) (R.source src) g ∨
        e0 ∈ exitEdges (R.params src) (R.stateParams src) (R.source src) g) := by
    rcases flow_left accepts.complete.1 entered with ⟨a, ha, same⟩ | ⟨x, hx, same⟩
    · rw [symbolic_arrivals] at ha
      obtain ⟨g, hg, ha⟩ := List.mem_flatMap.1 ha
      obtain ⟨e0, he0, eq⟩ := (part_edges reads hg).1 a ha
      exact ⟨g, hg, e0, eq.symm.trans same, .inl he0⟩
    · rw [symbolic_exits] at hx
      obtain ⟨g, hg, hx⟩ := List.mem_flatMap.1 hx
      obtain ⟨e0, he0, eq⟩ := (part_edges reads hg).2 x hx
      exact ⟨g, hg, e0, eq.symm.trans same, .inr he0⟩
  obtain ⟨mem, live⟩ : e0 ∈ (fnPoints g).flatMap (symEdgesOf (R.params src) (R.stateParams src) (R.source src) g) ∧
      (reachable (entryOf g) (fnEdges (R.params src) (R.stateParams src) (R.source src) g).2).contains e0.src := by
    rcases some_ with h | h
    · exact ⟨(live_edge h).1, (List.mem_filter.1 h).2⟩
    · exact ⟨(exit_edge h).1, (List.mem_filter.1 h).2⟩
  have same : g = f := same_of_nodup_map reads.functionKeys g hg f hf
    ((edge_at _ _ _ g mem).2.1.symm.trans ((congrArg SourcePt.fn at0).trans own.symm))
  subst same
  obtain ⟨pt, hpt, he0⟩ := List.mem_flatMap.1 mem
  have at' : p = pt := at0.symm.trans ((symEdges_fine _ _ _).2.1 e0 he0).1
  refine ⟨hf, source, List.mem_filter.2 ⟨?_, by rw [source, ← at0]; exact live⟩⟩
  rw [fnEdges_eq]
  exact List.mem_filter.2 ⟨List.mem_flatMap.2 ⟨pt, hpt, at' ▸ edge⟩, by rw [goes]; rfl⟩

/-! ## The way along an edge -/

theorem joined_shape {σ : StateSetting} {prm : RowParams} {src : Source} {f : SourceFn} {chains : List (EdgeChain σ)}
    {t : SourcePt} {r} (h : joinedOf prm src f chains t = some r) :
    (∃ p acts, r.1.2 = .step p acts) ∨ ∃ j fork ins, r.1.2 = .join j fork ins := by
  unfold joinedOf at h
  dsimp only at h
  split at h
  · cases h
  · cases h
    exact .inl ⟨_, _, rfl⟩
  · split at h
    · cases h
      exact .inr ⟨_, _, _, rfl⟩
    · cases h

/-- Each point of the code's table has a state. -/
theorem listed_stated (accepts : R.Accepts src) (reads : R.Reads src) {x} (h : x ∈ (R.symbolic src).table) :
    ∃ st, R.stateAt src x.1 = some st :=
  accepted_stated R src accepts reads x.1
    ((topo_spec _ (table_nodup R src reads)).2.2.2 x h (table_fed R src accepts reads x h))

/-- The next-header inputs of a header are those its function lists. -/
theorem nextInputs_listed (reads : R.Reads src) {H : SPt} {ins : List (SPt × List (Act (R.setting src)))}
    (h : (H, ins) ∈ (R.symbolic src).nexts) : SymCode.nextInputs (R.symbolic src) H = ins := by
  have nodup : ((R.symbolic src).nexts.map (·.1)).Nodup := (nexts_listed R src reads).nodup (table_nodup R src reads)
  show ((R.symbolic src).nexts.lookup H).getD [] = ins
  have keyed : ∀ (l : List (SPt × List (SPt × List (Act (R.setting src))))), (l.map (·.1)).Nodup → (H, ins) ∈ l →
      l.lookup H = some ins := by
    intro l
    induction l with
    | nil => intro _ mem; cases mem
    | cons x l ih =>
      intro nodup mem
      rw [List.map_cons, List.nodup_cons] at nodup
      rcases List.mem_cons.1 mem with rfl | later
      · simp [List.lookup]
      · have apart : (H == x.1) = false := beq_eq_false_iff_ne.2 fun same =>
          nodup.1 (List.mem_map.2 ⟨_, later, same⟩)
        obtain ⟨y, z⟩ := x
        simp only [List.lookup, apart]
        exact ih nodup.2 later
  rw [keyed _ nodup h]
  rfl

/-- The code has a way with the edge's acts along each edge without a call that
a function reaches. -/
theorem edge_route (accepts : R.Accepts src) (reads : R.Reads src) {f : SourceFn} (hf : f ∈ (R.source src).fns)
    {e : SymEdge (R.setting src)} (he : e ∈ liveEdges (R.params src) (R.stateParams src) (R.source src) f)
    (called : e.call = none) : Route (R.symbolic src) f (SPt.of e.src) e.acts (SPt.of e.dst) := by
  obtain ⟨settled, table, _, nexts⟩ := part_nexts R src f
  obtain ⟨sig, entry, _⟩ := reads.entry f hf
  have whole : ∀ x ∈ (buildFn (R.params src) (R.stateParams src) (R.source src) f settled).table,
      SymCode.into (R.symbolic src) x.1 = x.2 := by
    intro x hx
    refine into_entry (table_nodup R src reads) ?_
    rw [symbolic_table]
    exact List.mem_flatMap.2 ⟨f, hf, table ▸ hx⟩
  have listed := buildFn_table (R.params src) (R.stateParams src) (R.source src) f settled entry
  have chainIn : ∀ x ∈ (chainOf f ((R.stateParams src).localInvariant f) e).2.1,
      SymCode.into (R.symbolic src) x.1 = x.2 := by
    intro x hx
    refine whole x ?_
    rw [listed]
    refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_)))
    exact List.mem_flatMap.2 ⟨chainOf f ((R.stateParams src).localInvariant f) e, List.mem_map.2 ⟨e, he, rfl⟩, hx⟩
  have shape : chainOf f ((R.stateParams src).localInvariant f) e =
      (e, passChain f ((R.stateParams src).localInvariant f) (SPt.of e.src) s!"edge {e.k}" (SPt.of e.src, e.acts)
        e.passed 0 []) := by
    unfold chainOf
    rw [called]
  suffices rest : Route (R.symbolic src) f (chainOf f ((R.stateParams src).localInvariant f) e).2.2.1.1
      (chainOf f ((R.stateParams src).localInvariant f) e).2.2.1.2 (SPt.of e.dst) by
    rw [shape] at chainIn rest
    refine chain_route (R.symbolic src) f ((R.stateParams src).localInvariant f) (SPt.of e.src) s!"edge {e.k}"
      (fun j same => ?_) (SPt.of e.dst) e.passed (SPt.of e.src, e.acts) 0 [] chainIn rest
    have three := tagClass_edgeInvariant e.k j
    rw [same, tagClass_empty] at three
    cases three
  obtain ⟨good, _, dcaller, later⟩ := live_arrives _ _ _ f e he
  obtain ⟨i, mem⟩ := live_into accepts reads hf e he
  rw [table] at mem
  have alike : ∀ e' ∈ liveEdges (R.params src) (R.stateParams src) (R.source src) f, e'.dst = e.dst →
      headerOf e.passed = headerOf e'.passed := by
    intro e' he' same
    have a : headerOf e.passed = entryLoop f.body e.dst.pos e.dst.phase := good.1
    have b : headerOf e'.passed = entryLoop f.body e'.dst.pos e'.dst.phase := (live_arrives _ _ _ f e' he').1.1
    rw [a, b, same]
  rcases machine_entry _ _ _ f settled entry dcaller mem with
    same | ⟨q, part, hq, found, e', he', dst, headed⟩ | ⟨r, is, eq, e', he', dst, headed⟩
  · exact absurd same (entry_later (g := f) rfl good.2 later)
  · -- The walk ends at a loop's header, from which another one goes on.
    have passes : headerOf e.passed = some q := (alike e' he' dst).trans headed
    have hp := List.mem_filterMap.2 ⟨q, hq, found⟩
    have partIn : ∀ x ∈ part.1, SymCode.into (R.symbolic src) x.1 = x.2 := by
      intro x hx
      refine whole x ?_
      rw [listed]
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
        (List.mem_flatMap.2 ⟨part, hp, hx⟩)))
    obtain ⟨e0, he0, passes0, after, info, points, at', _, _⟩ := headerPart_whole found
    have goal : SPt.of e.dst = SPt.of e0.dst := congrArg SPt.of (header_dst he he0 passes passes0)
    have onward : Route (R.symbolic src) f (headerPt f q) [] (SPt.of e.dst) := by
      rw [points] at partIn
      refine chain_route (R.symbolic src) f ((R.stateParams src).localInvariant f) (headerPt f q) "header"
        (fun j same => ?_) (SPt.of e.dst) after (headerPt f q, []) 0 [] (fun x hx => ?_) ?_
      · have four := tagClass_headerInvariant j
        have same : s!"header invariant {j}" = "" := same
        rw [same, tagClass_empty] at four
        cases four
      · exact partIn x (List.mem_append_left _ (List.mem_cons_of_mem _ hx))
      · rw [goal]
        exact .last _ _ _ (.step (partIn _ (List.mem_append_right _ (List.mem_singleton.2 rfl))))
    refine .via _ _ _ _ (headerPt f q) _ ?_ (show "header" ≠ "" by decide) (spread_all f _) (.inl rfl) onward
    rcases headerPart_takes _ _ _ f settled found he passes with ⟨info', ht⟩ | taken
    · exact .headerEnter info' (partIn _ ht)
    · refine .headerNext _ _ info (partIn _ (by rw [points]; exact List.mem_append_left _ List.mem_cons_self)) ?_
      have listed' : (headerPt f q, part.2.1.2) ∈ (R.symbolic src).nexts := by
        rw [symbolic_nexts]
        refine List.mem_flatMap.2 ⟨f, hf, ?_⟩
        rw [nexts, buildFn_nexts _ _ _ f settled entry, ← at']
        exact List.mem_map.2 ⟨part, hp, rfl⟩
      rw [nextInputs_listed reads listed']
      exact taken
  · -- The walk ends at the edge's destination.
    have passes : headerOf e.passed = none := (alike e' he' dst).trans headed
    have taken := joined_takes _ _ _ f is he rfl passes
    have into := whole _ mem
    have value : r.1.2 = i := by rw [eq]
    refine .last _ _ _ ?_
    rcases joined_shape is with ⟨p, acts, step⟩ | ⟨j, fork, ins, join⟩
    · rw [step] at taken
      have last := List.mem_singleton.1 taken
      rw [last]
      exact .step (into.trans (value.symm.trans step))
    · rw [join] at taken
      obtain ⟨k, at'⟩ := List.getElem?_of_mem taken
      exact .join j fork ins k (into.trans (value.symm.trans join)) at'

end Source

end DescribeProof.Formed

end Kernel
