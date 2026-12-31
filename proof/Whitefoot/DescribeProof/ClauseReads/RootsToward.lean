module

public import Whitefoot.DescribeProof.Forms.Points
public import Whitefoot.DescribeProof.Formed.Inputs

/-!
# Where the way from a point between two machine points ends (part L8, #2028)

A step's way passes points at which no machine stands: a call's continuation,
an invariant statement or a loop's header. The code goes on from such a point
in one direction. `Toward` says which machine point it is: a function's first
point from its entry, and otherwise the point an edge arrives at, from the
points of the edge's own walk and from the loop's header the edge passes. Two
edges that pass one header arrive at one point (`header_target`). So a way that
is at such a point ends where `Toward` says (`way_ends`), and an invariant's
site on it is one of an edge that arrives there.
-/

@[expose] public section


namespace Kernel.DescribeProof.Formed

variable {σ : StateSetting}

/-! ## A header has one point after it -/

theorem loop_kind {body : List Tree} {b : SPos} (loop : isLoopBody body b = true) :
    prodAt body b.dropLast = some "loop_stmt" ∧ b = b.dropLast ++ [0] := by
  unfold isLoopBody at loop
  split at loop
  · rename_i s last at'
    refine ⟨?_, ?_⟩
    · unfold prodAt
      rw [at']
      simpa using loop
    · have ne : b ≠ [] := by
        rintro rfl
        simp at last
      have same := List.dropLast_concat_getLast ne
      rw [List.getLast?_eq_some_getLast ne] at last
      rw [Option.some.inj last] at same
      exact same.symm
  · cases loop

/-- No call started in a loop's body is joined where the body's first statement
to run is reached. -/
theorem no_first_join {body : List Tree} {b : SPos} {ss : List Tree} : joinsAt body b ss (firstRunnable ss 0) = [] := by
  cases joins : joinsAt body b ss (firstRunnable ss 0) with
  | nil => rfl
  | cons s rest =>
    exfalso
    obtain ⟨t, x, ck, at', spawn, site⟩ := mem_joinsAt (s := s) (by rw [joins]; exact List.mem_cons_self)
    obtain ⟨j, first, le⟩ := first_before ss 0 s t at' (by rw [spawnBinding_prod spawn]; decide)
    have lt := siteKey_after (site.trans first)
    omega

/-- What `entryLoop` finds, by the kind of the loop. -/
theorem entryLoop_cases {body : List Tree} {pos q : SPos} {phase : Nat} (h : entryLoop body pos phase = some q) :
    (prodAt body q = some "for_stmt" ∧ pos = q ∧ phase = 2) ∨
      (prodAt body q = some "loop_stmt" ∧ pos = q ∧ phase = emptyBodyPhase ∧
        (blockAt body (q ++ [0])).bind (firstRunnable · 0) = none) ∨
      ∃ ss j, prodAt body q = some "loop_stmt" ∧ blockAt body (q ++ [0]) = some ss ∧ firstRunnable ss 0 = some j ∧
        pos = q ++ [0] ++ [j] ∧ phase = 0 := by
  unfold entryLoop at h
  split at h
  · rename_i is
    cases h
    exact .inl ⟨is.2, rfl, is.1⟩
  · split at h
    · rename_i is
      cases h
      exact .inr (.inl ⟨is.2.1, rfl, is.1, is.2.2⟩)
    · split at h
      · rename_i ss block
        split at h
        · rename_i is
          cases h
          obtain ⟨kind, shape⟩ := loop_kind is.1
          rcases is.2 with ⟨zero, first⟩ | ⟨_, join⟩
          · have ne : pos ≠ [] := by
              rintro rfl
              simp at shape
            refine .inr (.inr ⟨ss, _, kind, by rw [← shape]; exact block, first, ?_, zero⟩)
            rw [← shape, List.getLast?_eq_some_getLast ne]
            exact (List.dropLast_concat_getLast ne).symm
          · rw [no_first_join] at join
            cases join
        · cases h
      · cases h

/-- A loop's header has one point after it. -/
theorem header_target {body : List Tree} {pos pos' q : SPos} {phase phase' : Nat}
    (h : entryLoop body pos phase = some q) (h' : entryLoop body pos' phase' = some q) : pos = pos' ∧ phase = phase' := by
  rcases entryLoop_cases h with ⟨kind, rfl, rfl⟩ | ⟨kind, rfl, rfl, none1⟩ | ⟨ss, j, kind, block, first, rfl, rfl⟩ <;>
    rcases entryLoop_cases h' with ⟨kind', eq, rfl⟩ | ⟨kind', eq, rfl, none2⟩ | ⟨ss', j', kind', block', first', eq, rfl⟩ <;>
    subst eq
  · exact ⟨rfl, rfl⟩
  · rw [kind] at kind'
    exact absurd kind' (by decide)
  · rw [kind] at kind'
    exact absurd kind' (by decide)
  · rw [kind] at kind'
    exact absurd kind' (by decide)
  · exact ⟨rfl, rfl⟩
  · rw [block', Option.bind_some, first'] at none1
    cases none1
  · rw [kind] at kind'
    exact absurd kind' (by decide)
  · rw [block, Option.bind_some, first] at none2
    cases none2
  · rw [block] at block'
    cases block'
    rw [first] at first'
    cases first'
    exact ⟨rfl, rfl⟩

/-! ## What a chain's points take their states from -/

/-- The points a walk passes, and its last, are its start and its own. -/
theorem passChain_within (f : SourceFn) (inv : SPos → Option LocalInvariant) (base : SPt) (label : String)
    (passed : List Passed) (start : SPt × List (Act σ)) :
    (∀ x ∈ (passChain f inv base label start passed 0 []).1, ∀ d ∈ x.2.deps,
        d = start.1 ∨ d ∈ (passChain f inv base label start passed 0 []).1.map (·.1)) ∧
      ((passChain f inv base label start passed 0 []).2.1.1 = start.1 ∨
        (passChain f inv base label start passed 0 []).2.1.1 ∈
          (passChain f inv base label start passed 0 []).1.map (·.1)) := by
  obtain ⟨new, list, _, _, _, fed⟩ := passChain_facts f inv base label passed start 0 []
  rw [List.nil_append] at list
  have maximal : Maximal (start.1 :: new.map (·.1)) new := fun x hx _ =>
    List.mem_cons_of_mem _ (List.mem_map.2 ⟨x, hx, rfl⟩)
  obtain ⟨deps, last⟩ := fed _ new maximal (fun _ hx => hx) List.mem_cons_self
  rw [list]
  exact ⟨fun x hx d hd => List.mem_cons.1 (deps x hx d hd), List.mem_cons.1 last⟩

/-- The points of an edge's chain, and its last, are its source and its own. -/
theorem chain_within (f : SourceFn) (inv : SPos → Option LocalInvariant) (e : SymEdge σ) :
    (∀ x ∈ (chainOf f inv e).2.1, ∀ d ∈ x.2.deps, d = SPt.of e.src ∨ d ∈ (chainOf f inv e).2.1.map (·.1)) ∧
      ((chainOf f inv e).2.2.1.1 = SPt.of e.src ∨ (chainOf f inv e).2.2.1.1 ∈ (chainOf f inv e).2.1.map (·.1)) := by
  have maximal : Maximal (SPt.of e.src :: (chainOf f inv e).2.1.map (·.1)) (chainOf f inv e).2.1 := fun x hx _ =>
    List.mem_cons_of_mem _ (List.mem_map.2 ⟨x, hx, rfl⟩)
  obtain ⟨deps, last⟩ := (chain_facts f inv e).2.2.2 _ _ maximal (fun _ hx => hx) List.mem_cons_self
  exact ⟨fun x hx d hd => List.mem_cons.1 (deps x hx d hd), List.mem_cons.1 last⟩

/-- A point of the walk of the edge `e`: at its source, with a tag of its
own. -/
def OnWalk (e : SymEdge σ) (x : SPt) : Prop := ∃ t, x = { SPt.of e.src with tag := t } ∧ ChainTag e.k t

theorem onWalk_of_key {f : SourceFn} {inv : SPos → Option LocalInvariant} {e : SymEdge σ} {x : SPt}
    (h : x ∈ (chainOf f inv e).2.1.map (·.1)) : OnWalk e x := by
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 h
  exact (chain_facts f inv e).1 y hy

theorem OnWalk.class {e : SymEdge σ} {x : SPt} (h : OnWalk e x) : tagClass x.tag = 2 ∨ tagClass x.tag = 3 := by
  obtain ⟨t, rfl, tag⟩ := h
  exact chainTag_class tag

/-- A point is on the walk of one edge. -/
theorem OnWalk.same {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {f : SourceFn} {e e' : SymEdge σ}
    (he : e ∈ (fnPoints f).flatMap (symEdgesOf prm sp src f)) (he' : e' ∈ (fnPoints f).flatMap (symEdgesOf prm sp src f))
    {x : SPt} (h : OnWalk e x) (h' : OnWalk e' x) : e = e' := by
  obtain ⟨t, rfl, tag⟩ := h
  obtain ⟨t', eq, tag'⟩ := h'
  obtain ⟨_, fn, caller, _⟩ := edge_at prm sp src f he
  obtain ⟨_, fn', caller', _⟩ := edge_at prm sp src f he'
  have eqTag : t = t' := congrArg SPt.tag eq
  have eqPos : e.src.pos = e'.src.pos := congrArg SPt.pos eq
  have eqPhase : e.src.phase = e'.src.phase := by
    have same := congrArg SPt.phase eq
    simpa [SPt.of_plain caller, SPt.of_plain caller'] using same
  subst eqTag
  have source : e.src = e'.src := of_inj caller caller' (fn.trans fn'.symm) (by
    rw [SPt.of_plain caller, SPt.of_plain caller', fn, fn', eqPos, eqPhase])
  have number := chainTag_same tag tag'
  exact same_of_nodup_map (edges_apart prm sp src f) e he e' he' (Prod.ext source number)

section Function

variable {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {f : SourceFn}
  {settled : List (SPt × HeaderInfo)}

theorem live_edge {e : SymEdge σ} (h : e ∈ liveEdges prm sp src f) :
    e ∈ (fnPoints f).flatMap (symEdgesOf prm sp src f) ∧ e.exit = none := by
  have mem := (List.mem_filter.1 h).1
  rw [fnEdges_eq] at mem
  exact ⟨(List.mem_filter.1 mem).1, by simpa using (List.mem_filter.1 mem).2⟩

theorem exit_edge {e : SymEdge σ} (h : e ∈ exitEdges prm sp src f) :
    e ∈ (fnPoints f).flatMap (symEdgesOf prm sp src f) ∧ e.exit.isSome := by
  have mem := (List.mem_filter.1 h).1
  rw [fnEdges_eq] at mem
  exact ⟨(List.mem_filter.1 mem).1, (List.mem_filter.1 mem).2⟩

/-- The point of the loop's header at `q`. -/
abbrev headerPt (f : SourceFn) (q : SPos) : SPt := { fn := f.name, pos := q, tag := "header" }

/-- What a header's part of the table is: the header, entered from the last
point of the walk of the edge `e0`, the loop statement's own at its first
phase; the invariants after it; and the point after them. The part's
next-header inputs are the last points of other edges' walks that pass the
header, none of them that statement's own at its first phase, and its record
for the arrivals has the header's own information and its entering input. -/
theorem headerPart_full {q : SPos} {part : HeaderPart σ} (h : fnHeaderPart prm sp src f settled q = some part) :
    ∃ e0 ∈ liveEdges prm sp src f, entersOwn e0 q = true ∧ headerOf e0.passed = some q ∧
      ∃ (rest : List Passed) (info : HeaderInfo),
        part.1 = (headerPt f q, .header (chainOf f (sp.localInvariant f) e0).2.2.1.1
            (chainOf f (sp.localInvariant f) e0).2.2.1.2 info) ::
          (passChain (σ := σ) f (sp.localInvariant f) (headerPt f q) "header" (headerPt f q, []) rest 0 []).1 ++
          [(SPt.of e0.dst, .step
            (passChain (σ := σ) f (sp.localInvariant f) (headerPt f q) "header" (headerPt f q, []) rest 0 []).2.1.1
            (passChain (σ := σ) f (sp.localInvariant f) (headerPt f q) "header" (headerPt f q, []) rest 0 []).2.1.2)] ∧
        part.2.1.1 = headerPt f q ∧
        (∀ x ∈ part.2.1.2, ∃ e ∈ liveEdges prm sp src f, entersOwn e q = false ∧ headerOf e.passed = some q ∧
          x = (chainOf f (sp.localInvariant f) e).2.2.1) ∧
        part.2.2.1 = (q, info, (chainOf f (sp.localInvariant f) e0).2.2.1) ∧
        (chainOf f (sp.localInvariant f) e0).2.2.2.map Prod.snd = some rest := by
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
    refine ⟨e0, he, is.1, by rw [← headed]; exact is.2, rest, ?_⟩
    cases o : Kernel.headerOf prm sp src f q e0.dst (liveEdges prm sp src f) with
    | none => rw [o] at h; cases h
    | some opened =>
      rw [o] at h
      simp only [Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at h
      subst h
      rw [shape]
      refine ⟨_, rfl, rfl, fun x hx => ?_, rfl, rfl⟩
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
      obtain ⟨hc, passes⟩ := List.mem_filter.1 hc
      obtain ⟨e, he', rfl⟩ := List.mem_map.1 hc
      have passes : ((chainOf f (sp.localInvariant f) e).2.2.2.map (·.1) == some q &&
        !entersOwn (chainOf f (sp.localInvariant f) e).1 q) = true := passes
      rw [chainOf_edge, Bool.and_eq_true, Bool.not_eq_true'] at passes
      refine ⟨e, he', passes.2, ?_, rfl⟩
      rw [← (chain_facts f (sp.localInvariant f) e).2.2.1]
      exact beq_iff_eq.1 passes.1
  · cases h

/-- What a header's part of the table is, without which edges are the loop
statement's own. -/
theorem headerPart_whole {q : SPos} {part : HeaderPart σ} (h : fnHeaderPart prm sp src f settled q = some part) :
    ∃ e0 ∈ liveEdges prm sp src f, headerOf e0.passed = some q ∧
      ∃ (rest : List Passed) (info : HeaderInfo),
        part.1 = (headerPt f q, .header (chainOf f (sp.localInvariant f) e0).2.2.1.1
            (chainOf f (sp.localInvariant f) e0).2.2.1.2 info) ::
          (passChain (σ := σ) f (sp.localInvariant f) (headerPt f q) "header" (headerPt f q, []) rest 0 []).1 ++
          [(SPt.of e0.dst, .step
            (passChain (σ := σ) f (sp.localInvariant f) (headerPt f q) "header" (headerPt f q, []) rest 0 []).2.1.1
            (passChain (σ := σ) f (sp.localInvariant f) (headerPt f q) "header" (headerPt f q, []) rest 0 []).2.1.2)] ∧
        part.2.1.1 = headerPt f q ∧
        (∀ x ∈ part.2.1.2, ∃ e ∈ liveEdges prm sp src f, headerOf e.passed = some q ∧
          x = (chainOf f (sp.localInvariant f) e).2.2.1) ∧
        part.2.2.1 = (q, info, (chainOf f (sp.localInvariant f) e0).2.2.1) := by
  obtain ⟨e0, he0, _, passes, rest, info, shape, at', inputs, record, _⟩ := headerPart_full h
  exact ⟨e0, he0, passes, rest, info, shape, at', fun x hx =>
    have ⟨e, he, _, input⟩ := inputs x hx
    ⟨e, he, input⟩, record⟩

/-- The acts a point no header's walk ends at takes, each with its point, are the
last of the walks of the edges that arrive there. -/
theorem joined_last {t : SourcePt} {r} (h : joinedOf prm src f (fnDistinct prm sp src f) t = some r) :
    ∀ d ∈ takes r.1.2, ∃ e ∈ liveEdges prm sp src f, e.dst = t ∧ headerOf e.passed = none ∧
      d = (EdgeLayout.finish (fnReads prm sp src f) (chainOf f (sp.localInvariant f) e)).2.2.1 := by
  have each : ∀ c ∈ (fnDistinct prm sp src f).filter (fun (e, _, _, hdr) => e.dst == t && hdr.isNone),
      ∃ e ∈ liveEdges prm sp src f, e.dst = t ∧ headerOf e.passed = none ∧
        c.2.2.1 = (EdgeLayout.finish (fnReads prm sp src f) (chainOf f (sp.localInvariant f) e)).2.2.1 := by
    intro c hc
    obtain ⟨hc, arrives⟩ := List.mem_filter.1 hc
    obtain ⟨e, he, _, rfl⟩ := distinct_origin prm sp src f hc
    have arrives : ((chainOf f (sp.localInvariant f) e).1.dst == t &&
      (chainOf f (sp.localInvariant f) e).2.2.2.isNone) = true := arrives
    have arrives := Bool.and_eq_true_iff.1 arrives
    have edge := chainOf_edge f (sp.localInvariant f) e
    refine ⟨e, he, ?_, ?_, rfl⟩
    · have to' := beq_iff_eq.1 arrives.1
      rwa [edge] at to'
    · rw [← (chain_facts f (sp.localInvariant f) e).2.2.1]
      have none' := arrives.2
      cases passes : (chainOf f (sp.localInvariant f) e).2.2.2 with
      | none => rfl
      | some _ => rw [passes] at none'; cases none'
  unfold joinedOf at h
  dsimp only at h
  split at h
  · cases h
  · rename_i e1 vs1 last1 hdr1 one
    obtain ⟨e, he, dst, headed, last⟩ := each (e1, vs1, last1, hdr1) (by
      have mem : (e1, vs1, last1, hdr1) ∈ [(e1, vs1, last1, hdr1)] := List.mem_singleton.2 rfl
      rw [← one] at mem
      exact mem)
    cases h
    intro d hd
    have hd : d = last1 := List.mem_singleton.1 hd
    refine ⟨e, he, dst, headed, ?_⟩
    rw [← last]
    exact hd
  · split at h
    · cases h
      intro d hd
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hd
      exact each c hc
    · cases h

theorem incoming_taken {i : Into σ SPt} {x : SPt} (h : x ∈ i.incoming) : ∃ acts, (x, acts) ∈ takes i := by
  cases i with
  | entry => cases h
  | join j fk ins =>
    obtain ⟨⟨_, acts⟩, hy, rfl⟩ := List.mem_map.1 h
    exact ⟨acts, hy⟩
  | step | header | continuation | invariant =>
    cases List.mem_singleton.1 h
    exact ⟨_, List.mem_singleton.2 rfl⟩

theorem taken_incoming {i : Into σ SPt} {x : SPt} {acts : List (Act σ)} (h : (x, acts) ∈ takes i) :
    x ∈ i.incoming := by
  cases i with
  | entry => cases h
  | join j fk ins => exact List.mem_map.2 ⟨_, h, rfl⟩
  | step | header | continuation | invariant =>
    cases List.mem_singleton.1 h
    exact List.mem_singleton.2 rfl

/-- The inputs of a point no header's walk ends at are the last points of the
walks of the edges that arrive there. -/
theorem joined_whole {t : SourcePt} {r} (h : joinedOf prm src f (fnDistinct prm sp src f) t = some r) :
    ∀ d ∈ r.1.2.incoming, ∃ e ∈ liveEdges prm sp src f, e.dst = t ∧ headerOf e.passed = none ∧
      d = EdgeLayout.output (fnReads prm sp src f) (chainOf f (sp.localInvariant f) e).2.2.1.1 := by
  intro d hd
  obtain ⟨acts, taken⟩ := incoming_taken hd
  obtain ⟨e, he, dst, headed, last⟩ := joined_last h _ taken
  exact ⟨e, he, dst, headed, congrArg Prod.fst last⟩

/-! ## The direction of a point -/

/-- The machine point the code goes on to from a point at which no machine
stands. -/
inductive Toward (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (f : SourceFn) : SPt → SourcePt → Prop
  | entry (x : SPt) : tagClass x.tag = 1 → Toward prm sp src f x (entryOf f)
  | edge (x : SPt) (e : SymEdge σ) : e ∈ liveEdges prm sp src f → OnWalk e x → Toward prm sp src f x e.dst
  | header (x : SPt) (e : SymEdge σ) : e ∈ liveEdges prm sp src f → headerOf e.passed = some x.pos →
      tagClass x.tag = 4 → Toward prm sp src f x e.dst

/-- Two edges that pass one header arrive at one point. -/
theorem header_dst {e e' : SymEdge σ} (he : e ∈ liveEdges prm sp src f) (he' : e' ∈ liveEdges prm sp src f) {q : SPos}
    (h : headerOf e.passed = some q) (h' : headerOf e'.passed = some q) : e.dst = e'.dst := by
  obtain ⟨good, fn, caller, _⟩ := live_arrives prm sp src f e he
  obtain ⟨good', fn', caller', _⟩ := live_arrives prm sp src f e' he'
  obtain ⟨pos, phase⟩ := header_target (good.1.symm.trans h) (good'.1.symm.trans h')
  refine of_inj caller caller' (fn.trans fn'.symm) ?_
  rw [SPt.of_plain caller, SPt.of_plain caller', fn, fn', show e.dst.pos = e'.dst.pos from pos, show e.dst.phase = e'.dst.phase from phase]

theorem toward_class {x : SPt} {d : SourcePt} (h : Toward prm sp src f x d) :
    tagClass x.tag = 1 ∨ tagClass x.tag = 2 ∨ tagClass x.tag = 3 ∨ tagClass x.tag = 4 := by
  cases h with
  | entry c => exact .inl c
  | edge _ _ on => rcases on.class with c | c <;> simp [c]
  | header _ _ _ c => simp [c]

/-- The machine point is the function's, and no member's. -/
theorem toward_plain {x : SPt} {d : SourcePt} (h : Toward prm sp src f x d) : d.fn = f.name ∧ d.caller = none := by
  cases h with
  | entry _ => exact ⟨(entry_point f).1, (entry_point f).2.1⟩
  | edge e he _ => exact ⟨(live_arrives _ _ _ f e he).2.1, (live_arrives _ _ _ f e he).2.2.1⟩
  | header e he _ _ => exact ⟨(live_arrives _ _ _ f e he).2.1, (live_arrives _ _ _ f e he).2.2.1⟩

/-- The end of an edge's walk goes on to where the edge does. -/
theorem last_toward {x : SPt} {d : SourcePt} (h : Toward prm sp src f x d) {e : SymEdge σ}
    (he : e ∈ (fnPoints f).flatMap (symEdgesOf prm sp src f))
    (from_ : x = SPt.of e.src ∨ OnWalk e x) : e ∈ liveEdges prm sp src f ∧ OnWalk e x ∧ d = e.dst := by
  have untagged : x ≠ SPt.of e.src := by
    rintro rfl
    obtain ⟨_, _, caller, _⟩ := edge_at prm sp src f he
    have zero : tagClass (SPt.of e.src).tag = 0 :=
      (congrArg (fun p : SPt => tagClass p.tag) (SPt.of_plain caller)).trans tagClass_empty
    rcases toward_class h with c | c | c | c <;> rw [zero] at c <;> cases c
  have on := from_.resolve_left untagged
  cases h with
  | entry c => rcases on.class with c' | c' <;> rw [c] at c' <;> cases c'
  | edge e' he' on' =>
    cases OnWalk.same (live_edge he').1 he on' on
    exact ⟨he', on, rfl⟩
  | header _ _ _ c => rcases on.class with c' | c' <;> rw [c] at c' <;> cases c'

theorem read_toward {r} (hr : r ∈ fnReads prm sp src f) :
    Toward prm sp src f r.point r.key.2 := by
  obtain ⟨e, he, _, dst, _, mem⟩ := read_origin prm sp src f hr
  rw [dst]
  exact .edge _ e he (onWalk_of_key (f := f) (inv := sp.localInvariant f) (List.mem_map.mpr ⟨_, mem, rfl⟩))

theorem read_destination {r} (hr : r ∈ fnReads prm sp src f) {d}
    (h : Toward prm sp src f r.point d) : d = r.key.2 := by
  obtain ⟨e, he, _, dst, _, mem⟩ := read_origin prm sp src f hr
  exact (last_toward h (live_edge he).1
    (.inr (onWalk_of_key (f := f) (inv := sp.localInvariant f) (List.mem_map.mpr ⟨_, mem, rfl⟩)))).2.2.trans dst.symm

/-- Replacing an edge's own read point by the group's first read
point preserves the destination, including its phase. -/
theorem output_toward {p x : SPt} {d}
    (h : Toward prm sp src f x d) (eq : x = EdgeLayout.output (fnReads prm sp src f) p) :
    Toward prm sp src f p d := by
  rcases output_origin (fnReads prm sp src f) p with same | ⟨a, ha, key, b, hb, same, found⟩
  · rw [← eq.trans same]
    exact h
  · have atB : Toward prm sp src f b.point d := by rw [← eq.trans found]; exact h
    rw [read_destination hb atB, same, ← key]
    exact read_toward ha

theorem edge_toward {x y : SPt} {d} (h : Toward prm sp src f x d)
    {i} (mem : (y, i) ∈ fnPointsOnEdges prm sp src f) (taken : x ∈ i.incoming) :
    Toward prm sp src f y d := by
  obtain ⟨acts, hx⟩ := incoming_taken taken
  rcases edge_input prm sp src f mem (x := (x, acts)) hx with
    ⟨e, he, raw, eq⟩ | ⟨a, ha, key, b, hb, same, input⟩
  · obtain ⟨_, _, rfl⟩ := last_toward h (live_edge he).1 (.inl eq)
    exact .edge _ e he (onWalk_of_key (f := f) (inv := sp.localInvariant f) (List.mem_map.mpr ⟨_, raw, rfl⟩))
  · have dst : d = b.key.2 := by
      rcases input with input | input
      · have atB : Toward prm sp src f b.input.1 d := output_toward h (congrArg Prod.fst input)
        obtain ⟨e, he, _, dest, _, hs⟩ := read_origin prm sp src f hb
        have dep := (chain_within f (sp.localInvariant f) e).1 _ hs b.input.1 List.mem_cons_self
        exact (last_toward atB (live_edge he).1 (dep.imp_right onWalk_of_key)).2.2.trans dest.symm
      · have eq : x = b.point := congrArg Prod.fst input
        rw [eq] at h
        exact read_destination hb h
    change a.point = y at key
    rw [dst, same, ← key]
    exact read_toward ha

/-- The next point of the code from one that goes on to `d` is `d`, or goes on
to `d` too. -/
theorem next_toward {sig : EntrySig σ} (entry : sp.entry f = some sig) {x : SPt} {d : SourcePt}
    (h : Toward prm sp src f x d) {y : SPt} :
    (∀ i, (y, i) ∈ (buildFn prm sp src f settled).table → x ∈ i.incoming → y = SPt.of d ∨ Toward prm sp src f y d) ∧
      ∀ ins, (y, ins) ∈ (buildFn prm sp src f settled).nexts → x ∈ ins.map (·.1) → Toward prm sp src f y d := by
  -- The entry's walk.
  have entryPoint : x = { fn := f.name, pos := [], tag := "entry" } ∨
      x ∈ (entryChain (σ := σ) (sp.localInvariant f) f).1.map (·.1) → d = entryOf f := by
    intro at'
    have one : tagClass x.tag = 1 := by
      rcases at' with rfl | mem
      · exact tagClass_entry
      · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 mem
        obtain ⟨new, list, keys, _⟩ :=
          passChain_facts (σ := σ) f (sp.localInvariant f) { fn := f.name, pos := [], tag := "entry" } "entry"
            (entryWith f).2 ({ fn := f.name, pos := [], tag := "entry" }, []) 0 []
        have hz : z ∈ new := by
          unfold entryChain at hz
          rw [list, List.nil_append] at hz
          exact hz
        obtain ⟨n, _, eq⟩ := keys z hz
        rw [eq]
        exact tagClass_entryInvariant n
    cases h with
    | entry => rfl
    | edge _ _ on => rcases on.class with c | c <;> rw [one] at c <;> cases c
    | header _ _ _ c => rw [one] at c; cases c
  have entryKey : ∀ z ∈ (entryChain (σ := σ) (sp.localInvariant f) f).1, tagClass z.1.tag = 1 := by
    intro z hz
    obtain ⟨new, list, keys, _⟩ :=
      passChain_facts (σ := σ) f (sp.localInvariant f) { fn := f.name, pos := [], tag := "entry" } "entry"
        (entryWith f).2 ({ fn := f.name, pos := [], tag := "entry" }, []) 0 []
    have hz : z ∈ new := by
      unfold entryChain at hz
      rw [list, List.nil_append] at hz
      exact hz
    obtain ⟨n, _, eq⟩ := keys z hz
    rw [eq]
    exact tagClass_entryInvariant n
  obtain ⟨entryDeps, entryLast⟩ := passChain_within (σ := σ) f (sp.localInvariant f)
    { fn := f.name, pos := [], tag := "entry" } "entry" (entryWith f).2
    ({ fn := f.name, pos := [], tag := "entry" }, [])
  -- What takes the last point of an edge's walk to a header.
  have headed : ∀ e ∈ liveEdges prm sp src f, ∀ q, headerOf e.passed = some q →
      x = (chainOf f (sp.localInvariant f) e).2.2.1.1 → Toward prm sp src f (headerPt f q) d := by
    intro e he q passes eq
    obtain ⟨_, _, rfl⟩ := last_toward h (live_edge he).1 (by
      rcases (chain_within f (sp.localInvariant f) e).2 with same | mem
      · exact .inl (eq.trans same)
      · exact .inr (onWalk_of_key (eq ▸ mem)))
    exact .header _ e he passes tagClass_header
  refine ⟨fun i mem takes => ?_, fun ins mem takes => ?_⟩
  · rw [buildFn_table prm sp src f settled entry] at mem
    have deps : ∀ z, z ∈ i.incoming → z ∈ i.deps := by
      intro z hz
      cases i with
      | join j fk is => exact List.mem_cons_of_mem _ hz
      | _ => exact hz
    rcases List.mem_append.1 mem with mem | mem
    rcases List.mem_append.1 mem with mem | mem
    rcases List.mem_append.1 mem with mem | mem
    rcases List.mem_append.1 mem with mem | mem
    · rcases List.mem_append.1 mem with mem | mem
      · rcases List.mem_cons.1 mem with same | mem
        · cases same
          simp [Into.incoming, Into.deps] at takes
        · refine .inr ?_
          rw [entryPoint (entryDeps _ mem x (deps x takes))]
          exact .entry y (entryKey _ mem)
      · cases List.mem_singleton.1 mem
        refine .inl ?_
        have eq : x = (entryChain (σ := σ) (sp.localInvariant f) f).2.1.1 := by
          simpa [Into.incoming, Into.deps] using takes
        rw [entryPoint (eq ▸ entryLast)]
    · exact .inr (edge_toward h mem takes)
    · obtain ⟨part, hp, mem⟩ := List.mem_flatMap.1 mem
      obtain ⟨q, _, found⟩ := List.mem_filterMap.1 hp
      obtain ⟨e0, he0, passes, rest, info, shape, _⟩ := headerPart_whole found
      rw [shape] at mem
      obtain ⟨headDeps, headLast⟩ :=
        passChain_within (σ := σ) f (sp.localInvariant f) (headerPt f q) "header" rest (headerPt f q, [])
      have key : ∀ z ∈ (passChain (σ := σ) f (sp.localInvariant f) (headerPt f q) "header"
          (headerPt f q, []) rest 0 []).1, z.1.pos = q ∧ tagClass z.1.tag = 4 := by
        intro z hz
        obtain ⟨new, list, keys, _⟩ :=
          passChain_facts (σ := σ) f (sp.localInvariant f) (headerPt f q) "header" rest (headerPt f q, []) 0 []
        rw [list, List.nil_append] at hz
        obtain ⟨n, _, eq⟩ := keys z hz
        rw [eq]
        exact ⟨rfl, tagClass_headerInvariant n⟩
      have after : x = headerPt f q ∨ x ∈ (passChain (σ := σ) f (sp.localInvariant f) (headerPt f q) "header"
          (headerPt f q, []) rest 0 []).1.map (·.1) → d = e0.dst := by
        intro at'
        have here : x.pos = q ∧ tagClass x.tag = 4 := by
          rcases at' with rfl | mem
          · exact ⟨rfl, tagClass_header⟩
          · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 mem
            exact key z hz
        cases h with
        | entry c => rw [here.2] at c; cases c
        | edge _ _ on => rcases on.class with c | c <;> rw [here.2] at c <;> cases c
        | header e he passes' _ =>
          rw [here.1] at passes'
          exact header_dst he he0 passes' passes
      rcases List.mem_append.1 mem with mem | mem
      · rcases List.mem_cons.1 mem with same | mem
        · cases same
          refine .inr (headed e0 he0 q passes ?_)
          simpa [Into.incoming, Into.deps] using takes
        · refine .inr ?_
          rw [after (headDeps _ mem x (deps x takes))]
          obtain ⟨pos, tag⟩ := key _ mem
          exact .header y e0 he0 (by rw [show y.pos = q from pos]; exact passes) tag
      · cases List.mem_singleton.1 mem
        refine .inl ?_
        have eq : x = (passChain (σ := σ) f (sp.localInvariant f) (headerPt f q) "header"
            (headerPt f q, []) rest 0 []).2.1.1 := by
          simpa [Into.incoming, Into.deps] using takes
        rw [after (eq ▸ headLast)]
    · obtain ⟨r, hr, eq⟩ := List.mem_map.1 mem
      obtain ⟨t, _, found⟩ := List.mem_filterMap.1 hr
      have at' : y = SPt.of t := by rw [← joined_key prm src f _ found, eq]
      obtain ⟨e, he, dst, _, last⟩ := joined_whole found x (by rw [eq]; exact takes)
      have prior := output_toward h last
      obtain ⟨_, _, rfl⟩ := last_toward prior (live_edge he).1
        ((chain_within f (sp.localInvariant f) e).2.imp_right onWalk_of_key)
      exact .inl (by rw [at', dst])
    · exfalso
      obtain ⟨r, hr, mem⟩ := List.mem_flatMap.1 mem
      obtain ⟨e, he, found⟩ := List.mem_filterMap.1 hr
      obtain ⟨edge, ends⟩ := exit_edge he
      have no : ¬ (x = SPt.of e.src ∨ x = e.callPoint) := by
        intro at'
        obtain ⟨live, _, _⟩ := last_toward h edge (at'.imp_right fun eq => ⟨_, eq, .inl rfl⟩)
        rw [(live_edge live).2] at ends
        cases ends
      unfold SymEdge.exitPoints at found
      cases ex : e.exit with
      | none => simp [ex] at found
      | some v =>
        simp only [ex, Option.map_some, Option.some.injEq] at found
        subst found
        cases called : e.call with
        | none =>
          simp only [called, List.mem_singleton, Prod.mk.injEq] at mem
          obtain ⟨_, rfl⟩ := mem
          exact no (.inl (by simpa [Into.incoming, Into.deps] using takes))
        | some c =>
          simp only [called, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at mem
          rcases mem with ⟨_, rfl⟩ | ⟨_, rfl⟩
          · exact no (.inl (by simpa [Into.incoming, Into.deps] using takes))
          · exact no (.inr (by simpa [Into.incoming, Into.deps] using takes))
  · rw [buildFn_nexts prm sp src f settled entry] at mem
    obtain ⟨part, hp, eq⟩ := List.mem_map.1 mem
    obtain ⟨q, _, found⟩ := List.mem_filterMap.1 hp
    obtain ⟨_, _, _, _, _, _, at', inputs, _⟩ := headerPart_whole found
    obtain ⟨z, hz, same⟩ := List.mem_map.1 takes
    have listed : z ∈ (EdgeLayout.nexts (fnReads prm sp src f) part.2.1).2 := by rw [eq]; exact hz
    obtain ⟨w, hw, out⟩ := back_origin (fnReads prm sp src f) [] part.2.1.2 z listed
    obtain ⟨e, he, passes, last⟩ := inputs w hw
    have prior : Toward prm sp src f (chainOf f (sp.localInvariant f) e).2.2.1.1 d :=
      output_toward h (by rw [← same, out, last])
    have dst := (last_toward prior (live_edge he).1
      ((chain_within f (sp.localInvariant f) e).2.imp_right onWalk_of_key)).2.2
    have key : part.2.1.1 = y := congrArg Prod.fst eq
    rw [← key, at', dst]
    exact .header _ e he passes tagClass_header

theorem raw_named {e : SymEdge σ} (he : e ∈ liveEdges prm sp src f) {p : SPt}
    (h : p = SPt.of e.src ∨ p ∈ (chainOf f (sp.localInvariant f) e).2.1.map (·.1)) :
    p.fn = f.name := by
  have fn := (live_at prm sp src f he).2.1
  rcases h with rfl | h
  · exact fn
  · obtain ⟨_, rfl, _⟩ := onWalk_of_key h
    exact fn

theorem read_named {r} (hr : r ∈ fnReads prm sp src f) :
    r.point.fn = f.name ∧ r.input.1.fn = f.name := by
  obtain ⟨e, he, _, _, _, mem⟩ := read_origin prm sp src f hr
  exact ⟨raw_named he (.inr (List.mem_map.mpr ⟨_, mem, rfl⟩)),
    raw_named he ((chain_within f (sp.localInvariant f) e).1 _ mem _ List.mem_cons_self)⟩

theorem output_named {p : SPt} (h : p.fn = f.name) :
    (EdgeLayout.output (fnReads prm sp src f) p).fn = f.name := by
  rcases output_origin (fnReads prm sp src f) p with eq | ⟨_, _, _, b, hb, _, eq⟩
  · rw [eq, h]
  · rw [eq, (read_named hb).1]

/-- The points a function's code takes a state from are the function's. -/
theorem incoming_named {sig : EntrySig σ} (entry : sp.entry f = some sig) {x y : SPt} :
    (∀ i, (y, i) ∈ (buildFn prm sp src f settled).table → x ∈ i.incoming → x.fn = f.name) ∧
      ∀ ins, (y, ins) ∈ (buildFn prm sp src f settled).nexts → x ∈ ins.map (·.1) → x.fn = f.name := by
  have walk : ∀ e ∈ (fnPoints f).flatMap (symEdgesOf prm sp src f), (x = SPt.of e.src ∨ OnWalk e x) → x.fn = f.name := by
    intro e he at'
    have fn := (edge_at prm sp src f he).2.1
    rcases at' with rfl | ⟨t, rfl, _⟩ <;> exact fn
  have ends : ∀ e ∈ liveEdges prm sp src f, x = (chainOf f (sp.localInvariant f) e).2.2.1.1 → x.fn = f.name := by
    intro e he eq
    refine walk e (live_edge he).1 ?_
    rcases (chain_within f (sp.localInvariant f) e).2 with same | mem
    · exact .inl (eq.trans same)
    · exact .inr (onWalk_of_key (eq ▸ mem))
  have passed : ∀ (base : SPt) (label : String) (rest : List Passed), base.fn = f.name →
      (x = base ∨ x ∈ (passChain (σ := σ) f (sp.localInvariant f) base label (base, []) rest 0 []).1.map (·.1)) →
        x.fn = f.name := by
    intro base label rest fn at'
    rcases at' with rfl | mem
    · exact fn
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 mem
      obtain ⟨new, list, keys, _⟩ :=
        passChain_facts (σ := σ) f (sp.localInvariant f) base label rest (base, []) 0 []
      rw [list, List.nil_append] at hz
      obtain ⟨n, _, eq⟩ := keys z hz
      rw [eq]
      exact fn
  refine ⟨fun i mem takes => ?_, fun ins mem takes => ?_⟩
  · rw [buildFn_table prm sp src f settled entry] at mem
    have deps : ∀ z, z ∈ i.incoming → z ∈ i.deps := by
      intro z hz
      cases i with
      | join j fk is => exact List.mem_cons_of_mem _ hz
      | _ => exact hz
    obtain ⟨entryDeps, entryLast⟩ := passChain_within (σ := σ) f (sp.localInvariant f)
      { fn := f.name, pos := [], tag := "entry" } "entry" (entryWith f).2
      ({ fn := f.name, pos := [], tag := "entry" }, [])
    rcases List.mem_append.1 mem with mem | mem
    rcases List.mem_append.1 mem with mem | mem
    rcases List.mem_append.1 mem with mem | mem
    rcases List.mem_append.1 mem with mem | mem
    · rcases List.mem_append.1 mem with mem | mem
      · rcases List.mem_cons.1 mem with same | mem
        · cases same
          simp [Into.incoming, Into.deps] at takes
        · exact passed _ _ _ rfl (entryDeps _ mem x (deps x takes))
      · cases List.mem_singleton.1 mem
        have eq : x = (entryChain (σ := σ) (sp.localInvariant f) f).2.1.1 := by
          simpa [Into.incoming, Into.deps] using takes
        exact passed _ _ _ rfl (eq ▸ entryLast)
    · obtain ⟨acts, hx⟩ := incoming_taken takes
      rcases edge_input prm sp src f mem (x := (x, acts)) hx with
        ⟨e, he, _, eq⟩ | ⟨_, _, _, b, hb, _, eq | eq⟩
      · exact raw_named he (.inl eq)
      · rw [(Prod.mk.inj eq).1]
        exact output_named (read_named hb).2
      · rw [(Prod.mk.inj eq).1]
        exact (read_named hb).1
    · obtain ⟨part, hp, mem⟩ := List.mem_flatMap.1 mem
      obtain ⟨q, _, found⟩ := List.mem_filterMap.1 hp
      obtain ⟨e0, he0, _, rest, info, shape, _⟩ := headerPart_whole found
      rw [shape] at mem
      obtain ⟨headDeps, headLast⟩ :=
        passChain_within (σ := σ) f (sp.localInvariant f) (headerPt f q) "header" rest (headerPt f q, [])
      rcases List.mem_append.1 mem with mem | mem
      · rcases List.mem_cons.1 mem with same | mem
        · cases same
          exact ends e0 he0 (by simpa [Into.incoming, Into.deps] using takes)
        · exact passed (headerPt f q) _ _ rfl (headDeps _ mem x (deps x takes))
      · cases List.mem_singleton.1 mem
        have eq : x = (passChain (σ := σ) f (sp.localInvariant f) (headerPt f q) "header"
            (headerPt f q, []) rest 0 []).2.1.1 := by
          simpa [Into.incoming, Into.deps] using takes
        exact passed (headerPt f q) _ _ rfl (eq ▸ headLast)
    · obtain ⟨r, hr, eq⟩ := List.mem_map.1 mem
      obtain ⟨t, _, found⟩ := List.mem_filterMap.1 hr
      obtain ⟨e, he, _, _, last⟩ := joined_whole found x (by rw [eq]; exact takes)
      rw [last]
      exact output_named (raw_named he (chain_within f (sp.localInvariant f) e).2)
    · obtain ⟨r, hr, mem⟩ := List.mem_flatMap.1 mem
      obtain ⟨e, he, found⟩ := List.mem_filterMap.1 hr
      have at' : ∀ z, (z = SPt.of e.src ∨ z = e.callPoint) → x = z → x.fn = f.name := fun z shape eq =>
        walk e (exit_edge he).1 (eq ▸ shape.imp_right fun eq => ⟨_, eq, .inl rfl⟩)
      unfold SymEdge.exitPoints at found
      cases ex : e.exit with
      | none => simp [ex] at found
      | some v =>
        simp only [ex, Option.map_some, Option.some.injEq] at found
        subst found
        cases called : e.call with
        | none =>
          simp only [called, List.mem_singleton, Prod.mk.injEq] at mem
          obtain ⟨_, rfl⟩ := mem
          exact at' _ (.inl rfl) (by simpa [Into.incoming, Into.deps] using takes)
        | some c =>
          simp only [called, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at mem
          rcases mem with ⟨_, rfl⟩ | ⟨_, rfl⟩
          · exact at' _ (.inl rfl) (by simpa [Into.incoming, Into.deps] using takes)
          · exact at' _ (.inr rfl) (by simpa [Into.incoming, Into.deps] using takes)
  · rw [buildFn_nexts prm sp src f settled entry] at mem
    obtain ⟨part, hp, eq⟩ := List.mem_map.1 mem
    obtain ⟨q, _, found⟩ := List.mem_filterMap.1 hp
    obtain ⟨_, _, _, _, _, _, _, inputs, _⟩ := headerPart_whole found
    obtain ⟨z, hz, same⟩ := List.mem_map.1 takes
    have listed : z ∈ (EdgeLayout.nexts (fnReads prm sp src f) part.2.1).2 := by rw [eq]; exact hz
    obtain ⟨w, hw, out⟩ := back_origin (fnReads prm sp src f) [] part.2.1.2 z listed
    obtain ⟨e, he, _, last⟩ := inputs w hw
    rw [← same, out, last]
    exact output_named (raw_named he (chain_within f (sp.localInvariant f) e).2)

end Function

/-! ## The way of a step -/

section Source

variable {R : Reader} {src : SourceProgram}

/-- A transfer is one of the code's: its target is in the table and takes a
state from its source, or is a header with a next-header input from there. -/
theorem symStep_listed (reads : R.Reads src) {p q : SPt} {a b : ArrivalAt (R.setting src)}
    {before after : SValuation → Prop} (step : SymStep (R.symbolic src) (R.derives src) p a before q b after) :
    (∃ i, (q, i) ∈ (R.symbolic src).table ∧ SymCode.into (R.symbolic src) q = i ∧ p ∈ i.incoming) ∨
      ∃ ins, (q, ins) ∈ (R.symbolic src).nexts ∧ p ∈ ins.map (·.1) := by
  have table : ∀ (i : Into (R.setting src) SPt) (st : State (R.setting src)), SymCode.into (R.symbolic src) q = i →
      p ∈ i.incoming → R.stateAt src p = some st →
      ∃ i, (q, i) ∈ (R.symbolic src).table ∧ SymCode.into (R.symbolic src) q = i ∧ p ∈ i.incoming := by
    intro i st into takes state
    cases found : (R.symbolic src).table.find? (·.1 == q) with
    | some x =>
      have mem := List.mem_of_find?_eq_some found
      have key : x.1 = q := by simpa using List.find?_some found
      have here : SymCode.into (R.symbolic src) q = x.2 := into_entry (table_nodup R src reads) (key ▸ mem)
      exact ⟨i, by rw [← into, here, ← key]; exact mem, into, takes⟩
    | none =>
      have own : SymCode.into (R.symbolic src) q = .step q [] := by
        show (((R.symbolic src).table.find? (·.1 == q)).map (·.2)).getD (.step q []) = _
        rw [found]
        rfl
      rw [own] at into
      subst into
      have same : p = q := by simpa [Into.incoming, Into.deps] using takes
      subst same
      obtain ⟨i, mem⟩ := stated_entry reads state
      exact absurd (List.find?_eq_none.1 found _ mem) (by simp)
  cases step with
  | step _ _ acts st _ _ _ _ into state => exact .inl (table _ st into (by simp [Into.incoming, Into.deps]) state)
  | join _ j fork inputs i _ acts st _ _ _ _ into input state =>
    exact .inl (table _ st into (List.mem_map.2 ⟨_, List.mem_of_getElem? input, rfl⟩) state)
  | headerEnter _ _ acts h st _ _ _ _ into state =>
    exact .inl (table _ st into (by simp [Into.incoming, Into.deps]) state)
  | headerNext _ _ e acts eacts h st est _ _ _ _ into next =>
    have next : (p, acts) ∈ ((R.symbolic src).nexts.lookup q).getD [] := next
    cases found : (R.symbolic src).nexts.lookup q with
    | none => rw [found] at next; cases next
    | some ins =>
      rw [found] at next
      exact .inr ⟨ins, found_mem found, List.mem_map.2 ⟨_, next, rfl⟩⟩
  | invariant _ _ acts inv site st _ _ _ _ into state =>
    exact .inl (table _ st into (by simp [Into.incoming, Into.deps]) state)

/-- A transfer from a point of a function that goes on to `d` leads to `d` or to
another such point of the function. -/
theorem step_toward (reads : R.Reads src) {f : SourceFn} (hf : f ∈ (R.source src).fns) {x y : SPt} {d : SourcePt}
    {a b : ArrivalAt (R.setting src)} {before after : SValuation → Prop} (named : x.fn = f.name)
    (h : Toward (R.params src) (R.stateParams src) (R.source src) f x d)
    (step : SymStep (R.symbolic src) (R.derives src) x a before y b after) :
    y = SPt.of d ∨ y.fn = f.name ∧ Toward (R.params src) (R.stateParams src) (R.source src) f y d := by
  rcases symStep_listed reads step with ⟨i, mem, _, takes⟩ | ⟨ins, mem, takes⟩
  · rw [symbolic_table] at mem
    obtain ⟨g, hg, mem⟩ := List.mem_flatMap.1 mem
    have own := part_named R src reads hg _ mem
    obtain ⟨settled, table, _, _⟩ := part_nexts R src g
    obtain ⟨sig, entry, _⟩ := reads.entry g hg
    rw [table] at mem
    have same : g = f := same_of_nodup_map reads.functionKeys g hg f hf
      (((incoming_named entry).1 i mem takes).symm.trans named)
    subst same
    exact ((next_toward entry h).1 i mem takes).imp_right fun t => ⟨own, t⟩
  · rw [symbolic_nexts] at mem
    obtain ⟨g, hg, mem⟩ := List.mem_flatMap.1 mem
    obtain ⟨settled, _, _, nexts⟩ := part_nexts R src g
    obtain ⟨sig, entry, _⟩ := reads.entry g hg
    rw [nexts] at mem
    have same : g = f := same_of_nodup_map reads.functionKeys g hg f hf
      (((incoming_named entry).2 ins mem takes).symm.trans named)
    subst same
    refine .inr ⟨?_, (next_toward entry h).2 ins mem takes⟩
    rw [buildFn_nexts _ _ _ g settled entry] at mem
    obtain ⟨part, hp, eq⟩ := List.mem_map.1 mem
    obtain ⟨q, _, found⟩ := List.mem_filterMap.1 hp
    obtain ⟨_, _, _, _, _, _, at', _⟩ := headerPart_whole found
    have key : part.2.1.1 = y := congrArg Prod.fst eq
    rw [key] at at'
    rw [show y = headerPt g q from at']

/-- A step's way from a point that goes on to `d` ends there. -/
theorem way_ends (reads : R.Reads src) {f : SourceFn} (hf : f ∈ (R.source src).fns)
    {passes : SPt → ArrivalAt (R.setting src) → Prop} {x z : SPt} {a last : ArrivalAt (R.setting src)}
    {before to_ : SValuation → Prop} (way : R.StepWay src passes x a before z last to_) :
    z.tag = "" → ∀ {d : SourcePt}, x.fn = f.name →
      Toward (R.params src) (R.stateParams src) (R.source src) f x d → z = SPt.of d := by
  have machine : ∀ {y : SPt} {d : SourcePt}, y.tag = "" →
      ¬ Toward (R.params src) (R.stateParams src) (R.source src) f y d := by
    intro y d none' h
    have zero : tagClass y.tag = 0 := by rw [none']; exact tagClass_empty
    rcases toward_class h with c | c | c | c <;> rw [zero] at c <;> cases c
  induction way with
  | here _ _ _ tagged _ => exact fun none' => absurd none' tagged
  | last p q a b before after step _ =>
    intro none' d named h
    exact (step_toward reads hf named h step).resolve_right fun t => machine none' t.2
  | more p q r a b e before here after step _ tagged _ ih =>
    intro none' d named h
    rcases step_toward reads hf named h step with rfl | ⟨own, t⟩
    · exact absurd (congrArg SPt.tag (SPt.of_plain (toward_plain h).2)) tagged
    · exact ih none' own t

end Source

end Kernel.DescribeProof.Formed
