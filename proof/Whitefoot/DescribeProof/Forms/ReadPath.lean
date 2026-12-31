module

public import Whitefoot.DescribeProof.ClauseReads.WalkInputs

/-! # The symbolic transfers selected by a single read event -/

@[expose] public section


namespace Kernel.DescribeProof.Formed

open EdgeLayout
variable {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {f : SourceFn}

theorem visit_positions (sp : SourceStateParams σ) (f : SourceFn) (e : SymEdge σ) :
    (visits sp f e).map (·.key.1.1) = readPositions (sp.localInvariant f) e.passed ∧
    ∀ a ∈ visits sp f e, sp.localInvariant f a.key.1.1 = some a.inv ∧
      a.site = s!"invariant {a.key.1.1}" := by
  have plan : ∀ (u : SymEdge σ) (last : SPt × List (Act σ)) ps ss,
      SlotsAt (sp.localInvariant f) ps ss →
      (plannedReads u last ps ss).map (·.key.1.1) = ps ∧
      ∀ a ∈ plannedReads u last ps ss, sp.localInvariant f a.key.1.1 = some a.inv ∧
        a.site = s!"invariant {a.key.1.1}" := by
    intro u last ps ss aligned
    induction aligned with
    | nil => exact ⟨rfl, by intro a h; cases h⟩
    | @cons pos ps v input i ss found _ ih =>
      let a : EdgeLayout.Occurrence σ := ⟨u.src,
        ((pos, ps, ss.map (fun s => exits s.2.1.2) ++ [exits last.2]), u.dst), v, input, i, s!"invariant {pos}"⟩
      have step : plannedReads u last (pos :: ps) ((v, input, i, s!"invariant {pos}") :: ss) =
          a :: plannedReads u last ps ss := rfl
      rw [step]
      refine ⟨congrArg (List.cons pos) ih.1, ?_⟩
      intro b hb
      rcases List.mem_cons.mp hb with rfl | tail
      · exact ⟨found, rfl⟩
      · exact ih.2 b tail
  unfold visits occurrences
  rw [chainOf_edge]
  exact plan e (chainOf f (sp.localInvariant f) e).2.2.1 _ _ (chain_slots f (sp.localInvariant f) e).2.1

/-- Both ways of entering the header resume with the very same statements. -/
theorem shared_tail {e u : SymEdge σ} (he : e ∈ liveEdges prm sp src f)
    (hu : u ∈ liveEdges prm sp src f) {q : SPos} (h : headerOf e.passed = some q)
    (k : headerOf u.passed = some q) {rest}
    (suffix : (chainOf f (sp.localInvariant f) u).2.2.2.map Prod.snd = some rest) :
    headerTail e.passed = rest := by
  have same := header_dst he hu h k
  have left : headerTail e.passed = bodyStart f.body q e.dst.phase :=
    (live_arrives _ _ _ f e he).1.suffix q h
  have right : headerTail u.passed = bodyStart f.body q u.dst.phase :=
    (live_arrives _ _ _ f u hu).1.suffix q k
  have eq := (chain_slots f (sp.localInvariant f) u).2.2
  rw [suffix, Option.getD_some] at eq
  rw [left, same, ← right, eq]

/-- The remaining positions strictly shorten along a walk, so a
single edge cannot contribute two occurrences at the same stage. -/
private theorem planned_keys (e : SymEdge σ) (last : SPt × List (Act σ)) :
    ∀ ps slots, ((plannedReads e last ps slots).map (·.key)).Nodup ∧
      ∀ a ∈ plannedReads e last ps slots, a.key.1.2.1.length < ps.length
  | [], _ => by simp [plannedReads, readPlans]
  | _ :: _, [] => by simp [plannedReads, readPlans]
  | p :: ps, (v, input, inv, site) :: slots => by
    let a : EdgeLayout.Occurrence σ := ⟨e.src,
      ((p, ps, slots.map (fun s => exits s.2.1.2) ++ [exits last.2]), e.dst), v, input, inv, site⟩
    have step : plannedReads e last (p :: ps) ((v, input, inv, site) :: slots) =
        a :: plannedReads e last ps slots := rfl
    rw [step, List.map_cons, List.nodup_cons]
    obtain ⟨unique, shorter⟩ := planned_keys e last ps slots
    refine ⟨⟨?_, unique⟩, ?_⟩
    · intro mem
      obtain ⟨b, hb, eq⟩ := List.mem_map.mp mem
      have lt := shorter b hb
      rw [eq] at lt
      exact (Nat.lt_irrefl ps.length) lt
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact Nat.lt_succ_self _
      · exact Nat.lt_succ_of_lt (shorter b hb)

theorem visit_keys (sp : SourceStateParams σ) (f : SourceFn) (e : SymEdge σ) :
    ((visits sp f e).map (·.key)).Nodup := by
  let c := chainOf f (sp.localInvariant f) e
  exact (planned_keys c.1 c.2.2.1 (readPositions (sp.localInvariant f) c.1.passed)
    (c.2.1.filterMap readSlot)).1

theorem different_visitors {a b} (ha : a ∈ fnReads prm sp src f) (hb : b ∈ fnReads prm sp src f)
    (same : a.key = b.key) (apart : a.point ≠ b.point) :
    ∃ e ∈ liveEdges prm sp src f, ∃ u ∈ liveEdges prm sp src f,
      a.key.2 = e.dst ∧ e.dst = u.dst ∧ e.src ≠ u.src := by
  obtain ⟨e, he, va⟩ := visit_origin ha
  obtain ⟨u, hu, vb⟩ := visit_origin hb
  have dst : e.dst = u.dst := (visit_dst va).symm.trans ((congrArg Prod.snd same).trans (visit_dst vb))
  refine ⟨e, he, u, hu, visit_dst va, dst, fun srcEq => ?_⟩
  have eq := same_of_nodup_map (live_keys prm sp src f) e he u hu
    (Prod.ext srcEq (one_edge prm sp src f he hu srcEq dst))
  subst u
  exact apart (congrArg EdgeLayout.Occurrence.point (same_of_nodup_map (visit_keys sp f e) a va b vb same))

theorem output_fixed {sig : EntrySig σ} (entry : sp.entry f = some sig) (p : SPt) :
    let rs := fnReads prm sp src f
    output rs (output rs p) = output rs p := by
  intro rs
  rcases output_origin rs p with eq | ⟨a, ha, point, b, hb, key, out⟩
  · exact congrArg (output rs) eq
  · obtain ⟨_, _, _, first, all⟩ := output_key entry ha
    rw [out]
    exact (all b hb key).trans (first.symm.trans (by rw [point]; exact out))

theorem output_untagged (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (f : SourceFn)
    {p : SPt} (off : tagClass p.tag ≠ 3) : output (fnReads prm sp src f) p = p := by
  rcases output_origin (fnReads prm sp src f) p with eq | ⟨a, ha, point, _⟩
  · exact eq
  exact absurd (point ▸ read_class ha : tagClass p.tag = 3) off

theorem stage_key (reads : List (EdgeLayout.Occurrence σ)) {pos s}
    (formed : EdgeLayout.stage prm src f reads pos = some s) : s.key = pos := by
  unfold EdgeLayout.stage at formed
  cases group : reads.filter (·.key == pos) with
  | nil => simp [group] at formed
  | cons r rest =>
    simp only [group, List.head?_cons, Option.bind_eq_bind, Option.bind_some] at formed
    split at formed
    · cases formed
    · cases formed; rfl
    · cases fork : forkOf prm src f ((r :: rest).map (·.source)) with
      | none => rw [fork] at formed; cases formed
      | some p =>
        rw [fork, Option.bind_some] at formed
        cases rest with
        | nil => cases formed
        | cons b bs =>
          simp only [Option.bind_some, List.getElem?_cons_succ, List.getElem?_cons_zero] at formed
          cases formed
          rfl

theorem find_stage {s} (hs : s ∈ fnStages prm sp src f) :
    (fnStages prm sp src f).find? (·.key == s.key) = some s := by
  cases found : (fnStages prm sp src f).find? (·.key == s.key) with
  | none => exact absurd (beq_self_eq_true _) (List.find?_eq_none.mp found s hs)
  | some t =>
    have eq : t.key = s.key := beq_iff_eq.mp (List.find?_some
      (p := fun r : EdgeLayout.Stage σ => r.key == s.key) found)
    obtain ⟨pos, _, formed⟩ := List.mem_filterMap.mp hs
    obtain ⟨pos', _, formed'⟩ := List.mem_filterMap.mp (List.mem_of_find?_eq_some found)
    have same : pos' = pos := (stage_key _ formed').symm.trans (eq.trans (stage_key _ formed))
    rw [same] at formed'
    exact formed'.symm.trans formed

theorem choice_visitors {sig : EntrySig σ} (entry : sp.entry f = some sig)
    {a} (ha : a ∈ fnReads prm sp src f) {j n}
    (log : events (fnReads prm sp src f) (fnStages prm sp src f) [a] =
      [.choose j n, .read a.key.1.1]) :
    ∃ e ∈ liveEdges prm sp src f, ∃ u ∈ liveEdges prm sp src f,
      a.key.2 = e.dst ∧ e.dst = u.dst ∧ e.src ≠ u.src := by
  let rs := fnReads prm sp src f
  have mem : a ∈ rs.filter (·.key == a.key) := List.mem_filter.mpr ⟨ha, beq_self_eq_true _⟩
  have sub : (rs.filter (·.key == a.key)).Sublist rs := List.filter_sublist
  have nd := (sub.map EdgeLayout.Occurrence.point).nodup (reads_unique entry)
  cases group : rs.filter (·.key == a.key) with
  | nil => rw [group] at mem; cases mem
  | cons r tail =>
    have hr := List.mem_filter.mp (show r ∈ rs.filter (·.key == a.key) by rw [group]; exact List.mem_cons_self)
    have kr : r.key = a.key := beq_iff_eq.mp hr.2
    cases tail with
    | nil =>
      have made : stage prm src f rs a.key =
          some ⟨a.key, [(r.point, .invariant (readInput rs r).1 (readInput rs r).2 r.inv r.site)], none⟩ := by
        unfold stage
        rw [group]
        have singleton : [inputKey rs r].eraseDups = [inputKey rs r] := rfl
        simp [representatives, singleton, readInput]
      have hs : (⟨a.key, [(r.point, .invariant (readInput rs r).1 (readInput rs r).2 r.inv r.site)], none⟩ : EdgeLayout.Stage σ) ∈
          fnStages prm sp src f := List.mem_filterMap.mpr ⟨a.key, List.mem_eraseDups.mpr
            (List.mem_map.mpr ⟨a, ha, rfl⟩), made⟩
      have hit := find_stage (prm := prm) (sp := sp) (src := src) (f := f) hs
      dsimp only at hit
      simp [events, hit] at log
    | cons b bs =>
      have hb := List.mem_filter.mp (show b ∈ rs.filter (·.key == a.key) by
        rw [group]; exact List.mem_cons_of_mem _ List.mem_cons_self)
      rw [group, List.map_cons, List.map_cons, List.nodup_cons] at nd
      have apart : r.point ≠ b.point := fun eq => nd.1 (List.mem_cons.mpr (.inl eq))
      rw [← kr]
      exact different_visitors hr.1 hb.1 (kr.trans (beq_iff_eq.mp hb.2).symm) apart

private theorem first_key (key : ReadKey) (rs : List (EdgeLayout.Occurrence σ)) :
    rs.find? (·.key == key) = (rs.filter (·.key == key)).head? := by
  rw [List.head?_filter]

theorem representative_slot {sig : EntrySig σ} (entry : sp.entry f = some sig)
    {a} (ha : a ∈ fnReads prm sp src f) :
    let rs := fnReads prm sp src f
    let reps := representatives rs (rs.filter (·.key == a.key))
    ∃ i, (reps.map (inputKey rs)).findIdx? (· == inputKey rs a) = some i ∧
      (reps.map (readInput rs))[i]? = some (readInput rs a) := by
  intro rs reps
  let group := rs.filter (·.key == a.key)
  have mem : a ∈ group := List.mem_filter.mpr ⟨ha, beq_self_eq_true _⟩
  have key : inputKey rs a ∈ reps.map (inputKey rs) := by
    cases found : group.find? (fun r => inputKey rs r == inputKey rs a) with
    | none => exact absurd (beq_self_eq_true _) (List.find?_eq_none.mp found a mem)
    | some b =>
      exact List.mem_map.mpr ⟨b, List.mem_filterMap.mpr ⟨_, List.mem_eraseDups.mpr
        (List.mem_map.mpr ⟨a, mem, rfl⟩), found⟩,
        beq_iff_eq.mp (List.find?_some (p := fun r => inputKey rs r == inputKey rs a) found)⟩
  cases hit : (reps.map (inputKey rs)).findIdx? (· == inputKey rs a) with
  | none =>
    have miss := List.findIdx?_eq_none_iff.mp hit _ key
    simp at miss
  | some i =>
    obtain ⟨lt, at', _⟩ := List.findIdx?_eq_some_iff_getElem.mp hit
    have bound : i < reps.length := by simpa using lt
    have hb : reps[i] ∈ reps := List.getElem_mem bound
    obtain ⟨_, _, chosen⟩ := List.mem_filterMap.mp hb
    have sub : reps[i] ∈ rs := (List.mem_filter.mp (List.mem_of_find?_eq_some chosen)).1
    rw [List.getElem_map] at at'
    refine ⟨i, rfl, ?_⟩
    rw [List.getElem?_map, List.getElem?_eq_getElem bound, Option.map_some,
      input_agree entry sub ha (beq_iff_eq.mp at')]

/-- The selected input includes the pending acts. When a join is needed
its choice is recorded immediately before this read. -/
theorem read_path_full {sig : EntrySig σ} (entry : sp.entry f = some sig)
    {a} (ha : a ∈ fnReads prm sp src f) :
    let rs := fnReads prm sp src f
    let out := output rs a.point
    let input := readInput rs a
    let rows := fnPointsOnEdges prm sp src f
    let log := events rs (fnStages prm sp src f) [a]
    ∃ inv site, sp.localInvariant f a.key.1.1 = some inv ∧ site = s!"invariant {a.key.1.1}" ∧
      (((out, Into.invariant input.1 input.2 inv site) ∈ rows ∧
        readSites (fnStages prm sp src f) [a] =
          [{ input, clauses := [.rel inv.rel], steps := inv.certificate.getD [] }] ∧ log = [.read a.key.1.1]) ∨
      ∃ p j fk ins, ∃ n : Nat, (p, Into.join j fk ins) ∈ rows ∧ ins[n]? = some input ∧
        (out, Into.invariant p [] inv site) ∈ rows ∧
        ins = (representatives rs (rs.filter (·.key == a.key))).map (readInput rs) ∧
        readSites (fnStages prm sp src f) [a] =
          [{ input := (p, []), clauses := [.rel inv.rel], steps := inv.certificate.getD [] }] ∧
        log = [.choose j n, .read a.key.1.1]) := by
  intro rs out input rows log
  obtain ⟨n, idx, slot⟩ := representative_slot entry ha
  have mem := List.mem_of_getElem? slot
  obtain ⟨s, made, _⟩ := stage_takes prm src f rs (pos := a.key) mem
  have hs : s ∈ fnStages prm sp src f := List.mem_filterMap.mpr
    ⟨a.key, List.mem_eraseDups.mpr (List.mem_map.mpr ⟨a, ha, rfl⟩), made⟩
  have listed : ∀ x ∈ s.points, x ∈ rows := fun x hx =>
    stage_listed prm sp src f (fn_tables prm sp src f [] entry).1 x (List.mem_flatMap.mpr ⟨s, hs, hx⟩)
  have lookup := find_stage hs
  rw [stage_key _ made] at lookup
  have self : rs.find? (·.point == a.point) = some a := by
    cases hit : rs.find? (·.point == a.point) with
    | none => exact absurd (beq_self_eq_true _) (List.find?_eq_none.mp hit a ha)
    | some b => exact congrArg some (same_of_nodup_map (reads_unique entry) b
        (List.mem_of_find?_eq_some hit) a ha (beq_iff_eq.mp (List.find?_some
          (p := fun t : EdgeLayout.Occurrence σ => t.point == a.point) hit)))
  change stage prm src f rs a.key = some s at made
  change ((representatives rs (rs.filter (·.key == a.key))).map (inputKey rs)).findIdx?
    (· == inputKey rs a) = some n at idx
  change input ∈ (representatives rs (rs.filter (·.key == a.key))).map (readInput rs) at mem
  unfold stage at made
  cases group : rs.filter (·.key == a.key) with
  | nil => simp [group] at made
  | cons r rest =>
    have point : out = r.point := by
      simp only [out, output, previousRead, self, Option.map_some, first_key, group, List.head?_cons, Option.getD_some]
    rw [point]
    rw [group] at idx mem
    simp only [group, List.head?_cons, Option.bind_eq_bind, Option.bind_some] at made
    have hr : r ∈ rs.filter (·.key == a.key) := by rw [group]; exact List.mem_cons_self
    obtain ⟨member, key⟩ := List.mem_filter.mp hr
    obtain ⟨e, _, visit⟩ := visit_origin (prm := prm) (src := src) (sp := sp) (f := f) member
    have origin := (visit_positions sp f e).2 r visit
    rw [beq_iff_eq.mp key] at origin
    refine ⟨r.inv, r.site, origin.1, origin.2, ?_⟩
    split at made
    · cases made
    · rename_i one
      rw [one] at mem
      have eq := List.mem_singleton.mp mem
      cases made
      refine .inl ⟨?_, ?_, ?_⟩
      · rw [eq]
        exact listed _ List.mem_cons_self
      · rw [eq]
        simp [readSites, lookup, localReads]
      · simp [log, events, lookup]
    · cases fork : forkOf prm src f ((r :: rest).map (·.source)) with
      | none => rw [fork] at made; cases made
      | some fk =>
        rw [fork, Option.bind_some] at made
        cases rest with
        | nil => cases made
        | cons b bs =>
          simp only [Option.bind_some, List.getElem?_cons_succ, List.getElem?_cons_zero] at made
          cases made
          refine .inr ⟨b.point, _, fk, _, n, listed _ List.mem_cons_self, ?_,
            listed _ (List.mem_cons_of_mem _ List.mem_cons_self), ?_, ?_, ?_⟩
          · change (representatives rs (rs.filter (·.key == a.key)) |>.map (readInput rs))[n]? = some input at slot
            rw [group] at slot
            exact slot
          · rfl
          · simp [readSites, lookup, localReads]
          · simp [log, events, lookup, idx]

theorem read_path {sig : EntrySig σ} (entry : sp.entry f = some sig)
    {a} (ha : a ∈ fnReads prm sp src f) :
    let rs := fnReads prm sp src f
    let out := output rs a.point
    let input := readInput rs a
    let rows := fnPointsOnEdges prm sp src f
    let log := events rs (fnStages prm sp src f) [a]
    ∃ inv site,
      ((out, Into.invariant input.1 input.2 inv site) ∈ rows ∧ log = [.read a.key.1.1]) ∨
      ∃ p j fk ins, ∃ n : Nat, (p, Into.join j fk ins) ∈ rows ∧ ins[n]? = some input ∧
        (out, Into.invariant p [] inv site) ∈ rows ∧ log = [.choose j n, .read a.key.1.1] := by
  obtain ⟨inv, site, _, _, ⟨row, _, log⟩ | ⟨p, j, fk, ins, n, row, slot, read, _, _, log⟩⟩ := read_path_full entry ha
  · exact ⟨inv, site, .inl ⟨row, log⟩⟩
  · exact ⟨inv, site, .inr ⟨p, j, fk, ins, n, row, slot, read, log⟩⟩

/-- Any visitor to a stage supplies the corresponding input, including
visitors whose slot is reused for the intermediate join. -/
theorem stage_slot {sig : EntrySig σ} (entry : sp.entry f = some sig)
    {a} (ha : a ∈ fnReads prm sp src f) {s}
    (made : stage prm src f (fnReads prm sp src f) a.key = some s) :
    let rs := fnReads prm sp src f
    let out := output rs a.point
    let input := readInput rs a
    ∃ i site, s.points = [(out, .invariant input.1 input.2 i site)] ∨
      ∃ p j fk ins, ∃ n : Nat, s.points = [(p, .join j fk ins), (out, .invariant p [] i site)] ∧
        ins[n]? = some input ∧ j = s!"I{p.phase :: p.pos}.{p.tag}" ∧
        ∀ x ∈ ins, ∃ b ∈ rs, x = readInput rs b := by
  intro rs out input
  obtain ⟨n, _, slot⟩ := representative_slot entry ha
  have self : rs.find? (·.point == a.point) = some a := by
    cases hit : rs.find? (·.point == a.point) with
    | none => exact absurd (beq_self_eq_true _) (List.find?_eq_none.mp hit a ha)
    | some b => exact congrArg some (same_of_nodup_map (reads_unique entry) b
        (List.mem_of_find?_eq_some hit) a ha (beq_iff_eq.mp (List.find?_some
          (p := fun t : EdgeLayout.Occurrence σ => t.point == a.point) hit)))
  change stage prm src f rs a.key = some s at made
  change (representatives rs (rs.filter (·.key == a.key)) |>.map (readInput rs))[n]? = some input at slot
  unfold stage at made
  cases group : rs.filter (·.key == a.key) with
  | nil => simp [group] at made
  | cons r rest =>
    have point : out = r.point := by
      simp only [out, output, previousRead, self, Option.map_some, first_key, group, List.head?_cons, Option.getD_some]
    rw [point]
    rw [group] at slot
    simp only [group, List.head?_cons, Option.bind_eq_bind, Option.bind_some] at made
    refine ⟨r.inv, r.site, ?_⟩
    split at made
    · cases made
    · rename_i one
      rw [one] at slot
      have eq := List.mem_singleton.mp (List.mem_of_getElem? slot)
      cases made
      exact .inl (by rw [eq])
    · cases fork : forkOf prm src f ((r :: rest).map (·.source)) with
      | none => rw [fork] at made; cases made
      | some fk =>
        rw [fork, Option.bind_some] at made
        cases rest with
        | nil => cases made
        | cons b bs =>
          simp only [Option.bind_some, List.getElem?_cons_succ, List.getElem?_cons_zero] at made
          cases made
          refine .inr ⟨b.point, _, fk, _, n, rfl, slot, rfl, ?_⟩
          intro x hx
          obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
          obtain ⟨_, _, chosen⟩ := List.mem_filterMap.mp hu
          have mem : u ∈ r :: b :: bs := List.mem_of_find?_eq_some chosen
          rw [← group] at mem
          exact ⟨u, (List.mem_filter.mp mem).1, rfl⟩

theorem assigned_stage {sig : EntrySig σ} (entry : sp.entry f = some sig)
    {x} (hx : x ∈ fnPointsOnEdges prm sp src f) :
    (∃ e ∈ liveEdges prm sp src f, x ∈ (chainOf f (sp.localInvariant f) e).2.1 ∧
      ∃ before info after, x.2 = .continuation (SPt.of e.src) before info after) ∨
    ∃ a ∈ fnReads prm sp src f, a.point = x.1 ∧ ∃ s ∈ fnStages prm sp src f,
      stage prm src f (fnReads prm sp src f) a.key = some s ∧ x ∈ s.points := by
  rcases edge_row entry hx with cont | other
  · exact .inl cont
  right
  obtain ⟨slot, hs, assigned⟩ := List.mem_filterMap.mp hx
  obtain ⟨c, hc, hs⟩ := List.mem_flatMap.mp hs
  obtain ⟨e, _, rfl⟩ := List.mem_map.mp hc
  rcases raw_slot f (sp.localInvariant f) e slot hs with ⟨_, _, _, kind⟩ | ⟨_, _, _, _, kind⟩
  · simp only [assign, kind, Option.some.injEq] at assigned
    subst slot
    rcases other with ⟨_, _, _, _, eq⟩ | ⟨_, _, _, eq⟩ <;> rw [kind] at eq <;> cases eq
  simp only [assign, kind, Option.map_eq_some_iff] at assigned
  obtain ⟨i, found, rfl⟩ := assigned
  obtain ⟨s, hs, row⟩ := List.mem_flatMap.mp (mem_of_lookup _ _ _ found)
  obtain ⟨key, _, made⟩ := List.mem_filterMap.mp hs
  have finish : ∀ a ∈ fnReads prm sp src f, a.key = key → a.point = slot.1 →
      ∃ a ∈ fnReads prm sp src f, a.point = (slot.1, i).1 ∧ ∃ s ∈ fnStages prm sp src f,
        stage prm src f (fnReads prm sp src f) a.key = some s ∧ (slot.1, i) ∈ s.points :=
    fun a ha eq at_ => ⟨a, ha, at_, s, hs, by rw [eq]; exact made, row⟩
  obtain ⟨r, hr, kr, one | two⟩ := stage_shape prm src f _ (reads_unique entry) made
  · obtain ⟨_, _, shape⟩ := one
    rw [shape] at row
    exact finish r hr kr (congrArg Prod.fst (List.mem_singleton.mp row)).symm
  · obtain ⟨b, hb, kb, _, _, _, _, shape⟩ := two
    rw [shape] at row
    rcases List.mem_cons.mp row with eq | tail
    · exact finish b hb kb (congrArg Prod.fst eq).symm
    · exact finish r hr kr (congrArg Prod.fst (List.mem_singleton.mp tail)).symm

theorem staged_join {sig : EntrySig σ} (entry : sp.entry f = some sig)
    {p j fk ins} (row : (p, Into.join j fk ins) ∈ fnPointsOnEdges prm sp src f) :
    j = s!"I{p.phase :: p.pos}.{p.tag}" ∧
    ∃ a ∈ fnReads prm sp src f, a.point = p ∧ ∃ n : Nat, ins[n]? = some (readInput (fnReads prm sp src f) a) := by
  rcases assigned_stage entry row with ⟨_, _, _, _, _, _, eq⟩ | ⟨a, ha, point, s, _, made, mem⟩
  · cases eq
  obtain ⟨_, _, direct | joined⟩ := stage_slot entry ha made
  · rw [direct] at mem
    cases List.mem_singleton.mp mem
  obtain ⟨_, _, _, _, n, shape, slot, name, _⟩ := joined
  rw [shape] at mem
  rcases List.mem_cons.mp mem with eq | tail
  · cases eq
    exact ⟨name, a, ha, point, n, slot⟩
  · cases List.mem_singleton.mp tail

/-- The acts after a shared read occur on the representative's own
walk too, which goes to the same machine point. -/
theorem read_input_key {sig : EntrySig σ} (entry : sp.entry f = some sig)
    {a} (ha : a ∈ fnReads prm sp src f) :
    ∃ b ∈ fnReads prm sp src f, b.key.2 = a.key.2 ∧ readInput (fnReads prm sp src f) a = b.input := by
  obtain ⟨e, he, visit⟩ := visit_origin ha
  rcases input_shape entry he (p := a.input.1) (k := some a.key) (acts := a.input.2)
      (.inr ⟨a, visit, rfl⟩) with ⟨miss, _⟩ | ⟨r, hr, prev, next, dst⟩
  · exact ⟨a, ha, rfl, by unfold readInput output; rw [miss]; rfl⟩
  obtain ⟨u, hu, member⟩ := visit_origin hr
  have follows := shared_next f (sp.localInvariant f) u member rfl
  rw [next] at follows
  rcases follows with eq | ⟨b, hb, eq⟩
  · cases (Prod.mk.inj (Prod.mk.inj eq).2).1
  refine ⟨b, visit_mem hu hb, ?_, ?_⟩
  · exact (visit_dst (sp := sp) (f := f) (e := u) hb).trans
      ((visit_dst member).symm.trans (dst.trans (visit_dst visit).symm))
  unfold readInput output
  rw [prev]
  exact Prod.ext (Prod.mk.inj eq).1 (Prod.mk.inj (Prod.mk.inj eq).2).2

/-- This gives the source position at which to type those acts. -/
theorem read_input_origin {sig : EntrySig σ} (entry : sp.entry f = some sig)
    {a} (ha : a ∈ fnReads prm sp src f) :
    ∃ b ∈ fnReads prm sp src f, readInput (fnReads prm sp src f) a = b.input :=
  have ⟨b, hb, _, eq⟩ := read_input_key entry ha
  ⟨b, hb, eq⟩

/-- The headers' records a function's arrivals are made with. -/
def fnHeaders (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (f : SourceFn)
    (settled : List (SPt × HeaderInfo)) : List (SPos × (HeaderInfo × (SPt × List (Act σ))) × List (ReadSite σ)) :=
  ((fnLoops prm sp src f).filterMap (fnHeaderPart prm sp src f settled)).map
    fun part => (part.2.2.1.1, part.2.2.1.2, localReads part.1)

def edgeSites (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (f : SourceFn) (e : SymEdge σ) :=
  EdgeLayout.readSites (fnStages prm sp src f)
    (EdgeLayout.occurrences (sp.localInvariant f) (chainOf f (sp.localInvariant f) e))

/-- Read sites and choices use the same ordered occurrences as buildFn. -/
def chainArrival (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (f : SourceFn)
    (settled : List (SPt × HeaderInfo)) (c : EdgeChain σ) (join : Option (String × Nat)) : Arrive σ :=
  let edge := EdgeLayout.occurrences (sp.localInvariant f) c
  let stages := fnStages prm sp src f
  Arrive.withHeader { c.1.arrive join with
      reads := EdgeLayout.readSites stages edge
      events := EdgeLayout.events (fnReads prm sp src f) stages edge ++
        (join.toList.map fun (j, i) => .choose j i) ++
        (afterPositions (sp.localInvariant f) c.2.2.2).map EdgeEvent.read }
    c.2.2.1 (separationSteps sp f (c.2.2.2.map (·.1)))
    (c.2.2.2.bind fun x => (fnHeaders prm sp src f settled).lookup x.1)

/-- An arrival over an edge, for the join input `join`. -/
def arriveOf (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (f : SourceFn)
    (settled : List (SPt × HeaderInfo)) (e : SymEdge σ) (join : Option (String × Nat)) : Arrive σ :=
  chainArrival prm sp src f settled
    (EdgeLayout.finish (fnReads prm sp src f) (chainOf f (sp.localInvariant f) e)) join

private theorem one_at {α β : Type} [BEq α] [LawfulBEq α] {l : List (α × β)}
    (nd : (l.map Prod.fst).Nodup) {a : α} {b : β} (mem : (a,b) ∈ l) :
    l.filter (·.1 == a) = [(a,b)] := by
  induction l with
  | nil => cases mem
  | cons x xs ih =>
    rw [List.map_cons, List.nodup_cons] at nd
    rcases List.mem_cons.mp mem with rfl | later
    · have miss : xs.filter (·.1 == a) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro y hy hit
        exact nd.1 (List.mem_map.mpr ⟨y, hy, eq_of_beq hit⟩)
      simp [miss]
    · have ne : x.1 ≠ a := fun eq => nd.1 (List.mem_map.mpr ⟨_, later, eq.symm⟩)
      simp [ne, ih nd.2 later]

def edgeLog (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (f : SourceFn) (e : SymEdge σ) :=
  events (fnReads prm sp src f) (fnStages prm sp src f) (visits sp f e) ++
    ((finalChoice prm sp src f e.dst (edgeEnd prm sp src f e).1).toList.map fun (j, i) => EdgeEvent.choose j i) ++
    (afterPositions (sp.localInvariant f) (chainOf f (sp.localInvariant f) e).2.2.2).map EdgeEvent.read

theorem arrival_log {settled : List (SPt × HeaderInfo)} {sig : EntrySig σ} (entry : sp.entry f = some sig)
    {key as} (listed : (key, as) ∈ (buildFn prm sp src f settled).arrivals) :
    ∃ e ∈ liveEdges prm sp src f, key = (e.src, e.dst) ∧
      ∃ a, as = [a] ∧ a.events = edgeLog prm sp src f e := by
  let make := fun e : SymEdge σ => arriveOf prm sp src f settled e
    (finalChoice prm sp src f e.dst (edgeEnd prm sp src f e).1)
  let pairs := (liveEdges prm sp src f).map fun e => ((e.src, e.dst), make e)
  have shape : (buildFn prm sp src f settled).arrivals =
      (pairs.map (·.1)).eraseDups.map (fun k => (k, (pairs.filter (·.1 == k)).map (·.2))) := by
    let chains := (fnChains prm sp src f).map (finish (fnReads prm sp src f))
    let raw := chains.map fun c =>
      ((c.1.src, c.1.dst), chainArrival prm sp src f settled c (finalChoice prm sp src f c.1.dst c.2.2.1.1))
    have eq : raw = pairs := by
      unfold raw chains fnChains pairs
      rw [List.map_map, List.map_map]
      apply List.map_congr_left
      intro e _
      dsimp only [Function.comp_apply, finish]
      rw [chainOf_edge]
      rfl
    rw [← eq]
    unfold buildFn
    rw [entry]
    rfl
  rw [shape] at listed
  obtain ⟨k, hk, eq⟩ := List.mem_map.mp listed
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp hk)
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
  have nd : (pairs.map Prod.fst).Nodup := by
    unfold pairs
    rw [List.map_map]
    apply nodup_map_on (live_keys prm sp src f)
    intro a ha b hb h
    have same : (a.src, a.dst) = (b.src, b.dst) := h
    obtain ⟨hs, hd⟩ := Prod.mk.inj same
    exact Prod.ext hs (one_edge prm sp src f ha hb hs hd)
  have single := one_at nd (show ((e.src, e.dst), make e) ∈ pairs from List.mem_map.mpr ⟨e, he, rfl⟩)
  refine ⟨e, he, (Prod.mk.inj eq).1.symm, make e, ?_, ?_⟩
  · rw [← (Prod.mk.inj eq).2]
    exact congrArg (List.map Prod.snd) single
  · unfold make arriveOf chainArrival
    dsimp only
    unfold Arrive.withHeader
    split <;> rfl

end Kernel.DescribeProof.Formed
