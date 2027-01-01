module

public import Whitefoot.DescribeProof.Formed

/-!
# A join tells its inputs apart

No two edges of a source's symbolic code leave one point for one point
(`one_edge`), so the sources of the edges into a join are different points,
and the source of an arrival says which input of the join it takes
(`joinInputs_distinct`).
-/

@[expose] public section


namespace Kernel.DescribeProof.Formed

variable {σ : StateSetting}

/-- Two edges of a function that leave one point for one point have one
number, a loop's header on the way included. -/
theorem one_edge (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (f : SourceFn) {e e' : SymEdge σ}
    (h : e ∈ liveEdges prm sp src f) (h' : e' ∈ liveEdges prm sp src f) (source : e.src = e'.src)
    (target : e.dst = e'.dst) : e.k = e'.k := by
  have part : ∀ x ∈ liveEdges prm sp src f, x ∈ symEdgesOf prm sp src f x.src ∧ x.exit = none := by
    intro x hx
    have mem := (List.mem_filter.1 hx).1
    rw [fnEdges_eq] at mem
    obtain ⟨mem, noExit⟩ := List.mem_filter.1 mem
    exact ⟨(edge_at prm sp src f mem).1, by simpa using noExit⟩
  obtain ⟨here, none1⟩ := part e h
  obtain ⟨here', none2⟩ := part e' h'
  exact (symEdges_fine (f := f) (pt := e.src) prm sp src).2.2 e here e' (by rw [source]; exact here')
    none1 none2 target

theorem live_keys (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (f : SourceFn) :
    ((liveEdges prm sp src f).map fun e => (e.src, e.k)).Nodup := by
  have sub : (liveEdges prm sp src f).Sublist ((fnPoints f).flatMap (symEdgesOf prm sp src f)) := by
    unfold liveEdges
    rw [fnEdges_eq]
    exact List.filter_sublist.trans List.filter_sublist
  exact (sub.map _).nodup (edges_apart prm sp src f)

theorem nodup_map_on {α β γ : Type} {k : α → β} {g : α → γ} {l : List α} (h : (l.map k).Nodup)
    (imp : ∀ a ∈ l, ∀ b ∈ l, g a = g b → k a = k b) : (l.map g).Nodup := by
  rw [List.Nodup, List.pairwise_map] at h ⊢
  exact List.Pairwise.imp_of_mem (fun ha hb ne same => ne (imp _ ha _ hb same)) h

theorem found_mem {α β : Type} [BEq α] [LawfulBEq α] {k : α} {v : β} :
    ∀ {l : List (α × β)}, l.lookup k = some v → (k, v) ∈ l
  | [], h => by cases h
  | (a, w) :: l, h => by
    simp only [List.lookup] at h
    split at h
    · rename_i e
      cases h
      have same : k = a := by simpa using e
      subst same
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (found_mem h)

/-- The inputs a point that is no header's has, one for each edge into it. -/
theorem joined_inputs (prm : RowParams) (src : Source) (f : SourceFn) (chains : List (EdgeChain σ))
    {q : SourcePt} {r} (h : joinedOf prm src f chains q = some r) :
    r.2.1 = (q, (chains.filter fun (e, _, _, hdr) => e.dst == q && hdr.isNone).map fun c => c.1.src) ∧
      ∀ j, r.2.2 = some j → j.1 = q := by
  unfold joinedOf at h
  dsimp only at h
  split at h
  · cases h
  · rename_i eq
    cases h
    exact ⟨congrArg (fun ins : List (EdgeChain σ) => (q, ins.map fun c : EdgeChain σ => c.1.src)) eq.symm,
      fun j hj => by cases hj⟩
  · split at h
    · cases h
      exact ⟨rfl, fun j hj => by cases hj; rfl⟩
    · cases h

theorem buildFn_inputs (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (f : SourceFn)
    (settled : List (SPt × HeaderInfo)) {sig : EntrySig σ} (entry : sp.entry f = some sig) :
    (buildFn prm sp src f settled).joins =
        ((fnJoined prm sp src f).filterMap (·.2.2)).map (fun (q, j, _) => (q, j)) ∧
      (buildFn prm sp src f settled).preds =
        ((fnLoops prm sp src f).filterMap (fnHeaderPart prm sp src f settled)).map (·.2.2.2.1) ++
          (fnJoined prm sp src f).map (·.2.1) := by
  unfold buildFn
  rw [entry]
  exact ⟨rfl, rfl⟩

/-- A header's part records its inputs at the point its edges go to. -/
theorem headerPart_inputs (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (f : SourceFn)
    (settled : List (SPt × HeaderInfo)) {q : SPos} {part : HeaderPart σ}
    (h : fnHeaderPart prm sp src f settled q = some part) :
    ∃ e ∈ liveEdges prm sp src f, headerOf e.passed = some q ∧ part.2.2.2.1.1 = e.dst := by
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
    refine ⟨e0, he, by rw [← headed]; exact is.2, ?_⟩
    cases o : Kernel.headerOf prm sp src f q e0.dst (liveEdges prm sp src f) with
    | none => rw [o] at h; cases h
    | some opened =>
      rw [o] at h
      simp only [Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at h
      subst h
      rfl
  · cases h

/-- Filtering a list of keys by looking up a representative preserves
their order and uniqueness. -/
theorem representative_keys {α β : Type} (key : β → α) (get : α → Option β)
    (correct : ∀ k b, get k = some b → key b = k) :
    ∀ keys : List α, ((keys.filterMap get).map key).Sublist keys
  | [] => .slnil
  | k :: ks => by
    have ih := representative_keys key get correct ks
    cases h : get k with
    | none =>
      rw [List.filterMap_cons_none h]
      exact ih.cons _
    | some b =>
      rw [List.filterMap_cons_some h, List.map_cons, correct k b h]
      exact ih.cons_cons _

def edgeEnd (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (f : SourceFn) (e : SymEdge σ) :=
  (EdgeLayout.finish (fnReads prm sp src f) (chainOf f (sp.localInvariant f) e)).2.2.1

/-- The final choice in the machine itinerary. Several machine sources
can arrive through the same last invariant. -/
def finalChoice (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (f : SourceFn)
    (d : SourcePt) (p : SPt) : Option (String × Nat) :=
  ((fnJoined prm sp src f).filterMap (·.2.2)).findSome? fun (q, j, _) =>
    if q == d then
      let ins := (fnDistinct prm sp src f).filter fun c => c.1.dst == q && c.2.2.2.isNone
      (ins.findIdx? fun c => c.2.2.1.1 == p).map fun i => (j, i)
    else none

theorem finalChoice_eq (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (f : SourceFn)
    {d : SourcePt} {r} (made : joinedOf prm src f (fnDistinct prm sp src f) d = some r)
    (mem : r ∈ fnJoined prm sp src f) (p : SPt) :
    finalChoice prm sp src f d p = r.2.2.bind fun j =>
      (((fnDistinct prm sp src f).filter fun c => c.1.dst == d && c.2.2.2.isNone).findIdx?
        fun c => c.2.2.1.1 == p).map fun n => (j.2.1, n) := by
  let js := (fnJoined prm sp src f).filterMap (·.2.2)
  have only : ∀ x ∈ js, x.1 = d → r.2.2 = some x := by
    intro x hx hd
    obtain ⟨b, hb, eq⟩ := List.mem_filterMap.mp hx
    obtain ⟨q, _, found⟩ := List.mem_filterMap.mp hb
    have same := ((joined_inputs _ _ _ _ found).2 x eq).symm.trans hd
    subst q
    rw [made] at found
    cases found
    exact eq
  have present : ∀ x, r.2.2 = some x → x ∈ js ∧ x.1 = d :=
    fun x hx => ⟨List.mem_filterMap.mpr ⟨r, mem, hx⟩, (joined_inputs _ _ _ _ made).2 x hx⟩
  cases result : finalChoice prm sp src f d p with
  | none =>
    cases h : r.2.2 with
    | none => rfl
    | some x =>
      obtain ⟨hx, hd⟩ := present x h
      unfold finalChoice at result
      have miss := List.findSome?_eq_none_iff.mp result x hx
      simpa [hd] using miss.symm
  | some choice =>
    unfold finalChoice at result
    obtain ⟨⟨q, j, es⟩, hx, hit⟩ := List.exists_of_findSome?_eq_some result
    dsimp only at hit
    split at hit
    · rename_i same
      have eq : q = d := eq_of_beq same
      subst q
      rw [only _ hx rfl]
      exact hit.symm
    · cases hit

def chainKey (c : EdgeChain σ) := (c.1.dst, c.2.2.1.1)

theorem distinct_keys (chains : List (EdgeChain σ)) :
    ((EdgeLayout.distinctChains chains).map chainKey).Nodup := by
  have sub := representative_keys chainKey
    (fun k => chains.find? (fun c => chainKey c == k))
    (fun k b h => beq_iff_eq.mp (List.find?_some (p := fun c => chainKey c == k) h)) (chains.map chainKey).eraseDups
  exact sub.nodup (nodup_erased _ _ (Nat.le_refl _))

theorem distinct_origin (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (f : SourceFn)
    {c : EdgeChain σ} (h : c ∈ fnDistinct prm sp src f) :
    ∃ e ∈ liveEdges prm sp src f, c.1 = e ∧
      c = EdgeLayout.finish (fnReads prm sp src f) (chainOf f (sp.localInvariant f) e) := by
  obtain ⟨_, _, found⟩ := List.mem_filterMap.mp h
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some found)
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hw
  exact ⟨e, he, chainOf_edge f (sp.localInvariant f) e, rfl⟩

theorem distinct_rep (chains : List (EdgeChain σ)) {c : EdgeChain σ} (h : c ∈ chains) :
    ∃ b ∈ EdgeLayout.distinctChains chains, chainKey b = chainKey c := by
  cases found : chains.find? (fun b => chainKey b == chainKey c) with
  | none => exact absurd (beq_self_eq_true _) (List.find?_eq_none.mp found c h)
  | some b =>
    exact ⟨b, List.mem_filterMap.mpr ⟨chainKey c,
      List.mem_eraseDups.mpr (List.mem_map.mpr ⟨c, h, rfl⟩), found⟩, beq_iff_eq.mp (List.find?_some (p := fun t => chainKey t == chainKey c) found)⟩

/-- The terminal choice is looked up by the point after sharing reads.
An edge need not itself be the representative of that point. -/
theorem terminal_slot (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (f : SourceFn)
    {e : SymEdge σ} (he : e ∈ liveEdges prm sp src f) (headed : headerOf e.passed = none) :
    let reads := fnReads prm sp src f
    let p := EdgeLayout.output reads (chainOf f (sp.localInvariant f) e).2.2.1.1
    let ins := (fnDistinct prm sp src f).filter fun c => c.1.dst == e.dst && c.2.2.2.isNone
    ∃ n b, ins.findIdx? (fun c => c.2.2.1.1 == p) = some n ∧ ins[n]? = some b ∧ b.2.2.1.1 = p := by
  intro reads p ins
  let c := chainOf f (sp.localInvariant f) e
  have mem : EdgeLayout.finish reads c ∈ (fnChains prm sp src f).map (EdgeLayout.finish reads) :=
    List.mem_map.mpr ⟨c, List.mem_map.mpr ⟨e, he, rfl⟩, rfl⟩
  obtain ⟨b, hb, key⟩ := distinct_rep _ mem
  have dst : b.1.dst = e.dst :=
    (show b.1.dst = c.1.dst from congrArg Prod.fst key).trans
      (congrArg SymEdge.dst (chainOf_edge f (sp.localInvariant f) e))
  have point : b.2.2.1.1 = p := congrArg Prod.snd key
  obtain ⟨u, hu, eu, shape⟩ := distinct_origin prm sp src f hb
  have same : u.dst = e.dst := (congrArg SymEdge.dst eu.symm).trans dst
  have loop : headerOf u.passed = entryLoop f.body u.dst.pos u.dst.phase := (live_arrives prm sp src f u hu).1.1
  have target : headerOf e.passed = entryLoop f.body e.dst.pos e.dst.phase := (live_arrives prm sp src f e he).1.1
  rw [same, ← target, headed] at loop
  have hdr := (chain_facts f (sp.localInvariant f) u).2.2.1
  rw [loop, Option.map_eq_none_iff] at hdr
  have none' : b.2.2.2 = none := by rw [shape]; exact hdr
  have among : b ∈ ins := List.mem_filter.mpr ⟨hb, by simp [dst, none']⟩
  cases hit : ins.findIdx? (fun c => c.2.2.1.1 == p) with
  | none =>
    have miss := List.findIdx?_eq_none_iff.mp hit b among
    simp [point] at miss
  | some n =>
    obtain ⟨lt, at', _⟩ := List.findIdx?_eq_some_iff_getElem.mp hit
    exact ⟨n, ins[n], rfl, List.getElem?_eq_getElem lt, beq_iff_eq.mp at'⟩

/-- The index used by the arrival selects the same point and pending
acts in the symbolic join. With one predecessor there is only a step. -/
theorem terminal_transfer (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (f : SourceFn)
    {e : SymEdge σ} (he : e ∈ liveEdges prm sp src f) (headed : headerOf e.passed = none)
    {r} (made : joinedOf prm src f (fnDistinct prm sp src f) e.dst = some r) :
    let p := EdgeLayout.output (fnReads prm sp src f) (chainOf f (sp.localInvariant f) e).2.2.1.1
    let ins := (fnDistinct prm sp src f).filter fun c => c.1.dst == e.dst && c.2.2.2.isNone
    ∃ b ∈ ins, b.2.2.1.1 = p ∧
      ((r.1.2 = .step p b.2.2.1.2 ∧ r.2.2 = none) ∨
        ∃ j fk n es, r.1.2 = .join j fk (ins.map (·.2.2.1)) ∧ r.2.2 = some (e.dst, j, es) ∧
          ins.findIdx? (fun c => c.2.2.1.1 == p) = some n ∧
          (ins.map (·.2.2.1))[n]? = some (p, b.2.2.1.2)) := by
  intro p ins
  obtain ⟨n, b, index, at', point⟩ := terminal_slot prm sp src f he headed
  have point : b.2.2.1.1 = p := point
  have mem : b ∈ ins := List.mem_of_getElem? at'
  refine ⟨b, mem, point, ?_⟩
  unfold joinedOf at made
  dsimp only at made
  split at made
  · cases made
  · rename_i e1 vs1 last1 hdr1 one
    have single : ins = [(e1, vs1, last1, hdr1)] := one
    rw [single] at mem
    cases List.mem_singleton.mp mem
    cases made
    exact .inl ⟨by rw [← point], rfl⟩
  · split at made
    · cases made
      refine .inr ⟨_, _, n, _, rfl, rfl, index, ?_⟩
      have atB : ins[n]? = some b := at'
      rw [List.getElem?_map, atB, Option.map_some]
      exact congrArg some (Prod.ext point rfl)
    · cases made

/-- Every retained back input uses the output of one original walk,
with precisely that walk's pending acts. -/
theorem back_origin (reads : List (EdgeLayout.Occurrence σ)) :
    ∀ seen xs x, x ∈ EdgeLayout.backInputs reads seen xs →
      ∃ y ∈ xs, x = (EdgeLayout.output reads y.1, y.2)
  | _, [], _, h => by cases h
  | seen, (p, acts) :: rest, x, h => by
    have later : ∀ seen', x ∈ EdgeLayout.backInputs reads seen' rest →
        ∃ y ∈ (p, acts) :: rest, x = (EdgeLayout.output reads y.1, y.2) := by
      intro seen' hx
      obtain ⟨y, hy, eq⟩ := back_origin reads seen' rest x hx
      exact ⟨y, List.mem_cons_of_mem _ hy, eq⟩
    rw [EdgeLayout.backInputs] at h
    cases prev : EdgeLayout.previousRead reads p with
    | none =>
      rw [prev] at h
      rcases List.mem_cons.mp h with rfl | h
      · exact ⟨_, List.mem_cons_self, by simp [EdgeLayout.output, prev]⟩
      · exact later _ h
    | some q =>
      simp only [prev] at h
      split at h
      · exact later _ h
      · rcases List.mem_cons.mp h with rfl | h
        · exact ⟨_, List.mem_cons_self, by simp [EdgeLayout.output, prev]⟩
        · exact later _ h

/-- Within a function, each join's inputs come from different points. -/
theorem fn_inputs (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (f : SourceFn)
    (settled : List (SPt × HeaderInfo)) {sig : EntrySig σ} (entry : sp.entry f = some sig) :
    (∀ j ∈ (buildFn prm sp src f settled).joins, j.1.fn = f.name) ∧
      ∀ x ∈ (buildFn prm sp src f settled).preds, x.1.fn = f.name ∧
        ((∃ j ∈ (buildFn prm sp src f settled).joins, j.1 = x.1) → x.2.Nodup) := by
  obtain ⟨joins, preds⟩ := buildFn_inputs prm sp src f settled entry
  have arrives := live_arrives prm sp src f
  -- The point of a joined part: an edge that passes no header goes there.
  have target : ∀ r ∈ fnJoined prm sp src f, ∃ e ∈ liveEdges prm sp src f, headerOf e.passed = none ∧
      r.2.1 = (e.dst, ((fnDistinct prm sp src f).filter fun (e', _, _, hdr) =>
        e'.dst == e.dst && hdr.isNone).map fun c => c.1.src) ∧
      ∀ j, r.2.2 = some j → j.1 = e.dst := by
    intro r hr
    obtain ⟨q, hq, found⟩ := List.mem_filterMap.1 hr
    obtain ⟨_, e, he, rfl, none'⟩ := target_facts prm sp src f hq
    obtain ⟨inputs, at'⟩ := joined_inputs prm src f _ found
    exact ⟨e, he, none', inputs, at'⟩
  have joinAt : ∀ j ∈ (buildFn prm sp src f settled).joins,
      ∃ e ∈ liveEdges prm sp src f, headerOf e.passed = none ∧ j.1 = e.dst := by
    intro j hj
    rw [joins] at hj
    obtain ⟨j', hj', rfl⟩ := List.mem_map.1 hj
    obtain ⟨r, hr, some'⟩ := List.mem_filterMap.1 hj'
    obtain ⟨e, he, none', _, at'⟩ := target r hr
    exact ⟨e, he, none', at' j' some'⟩
  refine ⟨fun j hj => ?_, fun x hx => ?_⟩
  · obtain ⟨e, he, _, at'⟩ := joinAt j hj
    rw [at']
    exact (arrives e he).2.1
  · rw [preds] at hx
    rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨part, hp, rfl⟩ := List.mem_map.1 hx
      obtain ⟨q, _, found⟩ := List.mem_filterMap.1 hp
      obtain ⟨e, he, headed, at'⟩ := headerPart_inputs prm sp src f settled found
      refine ⟨by rw [at']; exact (arrives e he).2.1, fun ⟨j, hj, same⟩ => ?_⟩
      -- A join is reached past no header, and a header's point only past it.
      obtain ⟨e', he', none', to'⟩ := joinAt j hj
      have one := (arrives e he).1.1
      have two := (arrives e' he').1.1
      have dst : e'.dst = e.dst := by rw [← to', same, at']
      rw [dst] at two
      have : some q = none := by
        rw [← headed, ← none']
        exact one.trans two.symm
      cases this
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
      obtain ⟨e, he, _, inputs, _⟩ := target r hr
      rw [inputs]
      refine ⟨(arrives e he).2.1, fun _ => ?_⟩
      refine nodup_map_on (k := chainKey)
        ((List.filter_sublist.map _).nodup (distinct_keys _)) fun a ha b hb same => ?_
      obtain ⟨ma, da⟩ := List.mem_filter.mp ha
      obtain ⟨mb, db⟩ := List.mem_filter.mp hb
      simp only [Bool.and_eq_true, beq_iff_eq] at da db
      have dst : a.1.dst = b.1.dst := da.1.trans db.1.symm
      obtain ⟨u, hu, eu, au⟩ := distinct_origin prm sp src f ma
      obtain ⟨v, hv, ev, bv⟩ := distinct_origin prm sp src f mb
      change a.1.src = b.1.src at same
      rw [eu, ev] at same dst
      have eq := same_of_nodup_map (live_keys prm sp src f) u hu v hv
        (Prod.ext same (one_edge prm sp src f hu hv same dst))
      rw [au, bv, eq]

theorem settledFn_inputs (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (steps : Nat)
    (f : SourceFn) : ∃ settled, (settledFn prm sp src steps f).joins = (buildFn prm sp src f settled).joins ∧
      (settledFn prm sp src steps f).preds = (buildFn prm sp src f settled).preds := by
  unfold settledFn
  dsimp only
  split
  · exact ⟨[], rfl, rfl⟩
  · split
    · exact ⟨_, rfl, rfl⟩
    · exact ⟨[], rfl, rfl⟩

/-- **#1913.** At each join of a source's symbolic code the inputs come from
different points, so the point an arrival comes from names the input it takes
(`arrivalStep`). The source's functions have different names, as
`StateReading.functionKeys` says of one read truly. -/
theorem joinInputs_distinct (prm : RowParams) (sp : SourceStateParams σ) (src : Source)
    (steps : SourceFn → Nat) (names : (src.fns.map (·.name)).Nodup) :
    ∀ j ∈ (srcCode prm sp src steps).joins, ((srcCode prm sp src steps).preds j.1).Nodup := by
  have joins : (srcCode prm sp src steps).joins =
      src.fns.flatMap fun f => (settledFn prm sp src (steps f) f).joins := by
    change (src.fns.map fun f => settledFn prm sp src (steps f) f).flatMap (·.joins) = _
    rw [List.flatMap_map]
  have preds : (srcCode prm sp src steps).predecessors =
      src.fns.flatMap fun f => (settledFn prm sp src (steps f) f).preds := by
    change (src.fns.map fun f => settledFn prm sp src (steps f) f).flatMap (·.preds) = _
    rw [List.flatMap_map]
  -- A function with no entry signature has no code.
  have part : ∀ f, (∀ j ∈ (settledFn prm sp src (steps f) f).joins, j.1.fn = f.name) ∧
      ∀ x ∈ (settledFn prm sp src (steps f) f).preds, x.1.fn = f.name ∧
        ((∃ j ∈ (settledFn prm sp src (steps f) f).joins, j.1 = x.1) → x.2.Nodup) := by
    intro f
    obtain ⟨settled, js, ps⟩ := settledFn_inputs prm sp src (steps f) f
    rw [js, ps]
    cases entry : sp.entry f with
    | some sig => exact fn_inputs prm sp src f settled entry
    | none =>
      have empty : buildFn prm sp src f settled = {} := by simp only [buildFn, entry]
      rw [empty]
      exact ⟨fun _ h => (List.not_mem_nil h).elim, fun _ h => (List.not_mem_nil h).elim⟩
  intro j hj
  rw [joins] at hj
  obtain ⟨f, hf, hj⟩ := List.mem_flatMap.1 hj
  unfold SrcCode.preds
  cases found : (srcCode prm sp src steps).predecessors.lookup j.1 with
  | none => simp
  | some ps =>
    have mem := found_mem found
    rw [preds] at mem
    obtain ⟨g, hg, mem⟩ := List.mem_flatMap.1 mem
    obtain ⟨named, distinct⟩ := (part g).2 _ mem
    cases same_of_nodup_map names f hf g hg (((part f).1 j hj).symm.trans named)
    exact distinct ⟨j, hj, rfl⟩

end Kernel.DescribeProof.Formed
