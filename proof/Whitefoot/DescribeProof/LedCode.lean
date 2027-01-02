module

public import Whitefoot.DescribeProof.LedRows

/-!
# From source statements to offset producers on transfers (#2191)

Follow the code construction as in KnownReferents.Code. Splitting a
chain at an invariant moves only leaves. A call separates its argument
evaluation from its continuation, each with its own offset producers.
-/

@[expose] public section


namespace Kernel.LedAlike

open DescribeProof DescribeProof.KnownReferents DescribeProof.Formed

variable {σ : StateSetting} {f : SourceFn}

theorem PathSources.parted {as : List (Act σ)} (h : PathSources f as) {keep : Act σ → Bool}
    (plain : ∀ a, lets a = false → keep a = false) :
    PathSources f (as.partition keep).1 ∧ PathSources f (as.partition keep).2 := by
  rw [List.partition_eq_filter_filter]
  constructor
  · apply PathSources.all_short
    intro a mem r path place
    have yes := (List.mem_filter.1 mem).2
    have leaves : lets a ≠ false := fun no => Bool.noConfusion (yes.symm.trans (plain a no))
    cases a <;> first | exact False.elim (leaves rfl) | cases place
  · intro a mem r path place y hy root
    obtain ⟨points, supplied⟩ := h a (List.mem_filter.1 mem).1 r path place y hy root
    refine ⟨points, fun i sub => ?_⟩
    obtain ⟨⟨b, hb, made⟩, name⟩ := supplied i sub
    have stays : lets b = false := by cases b <;> first | rfl | cases made
    exact ⟨⟨b, List.mem_filter.2 ⟨hb, by simp [plain b stays]⟩, made⟩, name⟩

def IntoSources (f : SourceFn) (fn : String) : Into σ SPt → Prop
  | .entry _ => True
  | .step q acts => q.fn = fn ∧ PathSources f acts
  | .join _ _ ins => ∀ x ∈ ins, x.1.fn = fn ∧ PathSources f x.2
  | .header q acts _ => q.fn = fn ∧ PathSources f acts
  | .continuation q before _ after => q.fn = fn ∧ PathSources f before ∧ PathSources f after
  | .invariant q acts _ _ => q.fn = fn ∧ PathSources f acts

/-- The reads of a body's constants name no path. -/
theorem constants_sources {prm : RowParams} {src : Source} {f : SourceFn} {as : List (Act σ)} (h : PathSources f as) :
    PathSources f (as ++ bodyConstants σ prm src f) := by
  intro act mem r path place y hy root
  rcases List.mem_append.1 mem with mem | mem
  · obtain ⟨points, supplied⟩ := h act mem r path place y hy root
    refine ⟨points, fun i sub => ?_⟩
    obtain ⟨⟨b, hb, made⟩, name⟩ := supplied i sub
    exact ⟨⟨b, List.mem_append_left _ hb, made⟩, name⟩
  · obtain ⟨_, _, rfl⟩ := List.mem_map.1 mem
    cases place

theorem passChain_sources {fn : String} (f : SourceFn) (inv : SPos → Option LocalInvariant) (base : SPt)
    (label : String) (here : base.fn = fn) :
    ∀ (passed : List Passed) (start : SPt × List (Act σ)) (j : Nat) (pts : List (SPt × Into σ SPt)),
      start.1.fn = fn ∧ PathSources f start.2 → (∀ x ∈ pts, IntoSources f fn x.2) →
      (∀ x ∈ (passChain f inv base label start passed j pts).1, IntoSources f fn x.2) ∧
        (passChain f inv base label start passed j pts).2.1.1.fn = fn ∧
        PathSources f (passChain f inv base label start passed j pts).2.1.2 := by
  intro passed
  induction passed with
  | nil => exact fun start j pts h all => ⟨by simpa [passChain] using all, by simpa [passChain] using h⟩
  | cons p rest ih =>
    intro start j pts h all
    cases p with
    | header q => exact ⟨by simpa [passChain] using all, by simpa [passChain] using h⟩
    | invariant ipos =>
      cases found : inv ipos with
      | none =>
        have step : passChain f inv base label start (.invariant ipos :: rest) j pts =
            passChain f inv base label start rest (j + 1) pts := by
          simp only [passChain, found]
        rw [step]
        exact ih start (j + 1) pts h all
      | some i =>
        obtain ⟨keep, plain, step⟩ : ∃ keep : Act σ → Bool, (∀ a, lets a = false → keep a = false) ∧
            passChain f inv base label start (.invariant ipos :: rest) j pts =
              passChain f inv base label
                ({ base with tag := s!"{label} invariant {j}" }, (start.2.partition keep).1) rest (j + 1)
                (pts ++ [({ base with tag := s!"{label} invariant {j}" },
                  .invariant start.1 (start.2.partition keep).2 i s!"invariant {ipos}")]) := by
          refine ⟨fun | .leave r => (rootsBefore f ipos).contains r | _ => false, fun a h => ?_, ?_⟩
          · cases a <;> first | rfl | exact absurd h (by simp [lets])
          · rw [passChain]
            simp only [found]
            rfl
        rw [step]
        obtain ⟨later, now⟩ := h.2.parted plain
        refine ih _ _ _ ⟨here, later⟩ fun x hx => ?_
        rcases List.mem_append.1 hx with hx | hx
        · exact all x hx
        · cases List.mem_singleton.1 hx
          exact ⟨h.1, now⟩

theorem chainOf_sources {fn : String} (f : SourceFn) (inv : SPos → Option LocalInvariant) {e : SymEdge σ}
    (here : (SPt.of e.src).fn = fn) (W : EdgeSources f e) :
    (∀ x ∈ (chainOf f inv e).2.1, IntoSources f fn x.2) ∧ (chainOf f inv e).2.2.1.1.fn = fn ∧
      PathSources f (chainOf f inv e).2.2.1.2 := by
  cases called : e.call with
  | none =>
    rw [RootTypes.chainOf_none f inv e called]
    exact passChain_sources f inv _ _ here e.passed _ 0 [] ⟨here, W.acts⟩ fun _ h => by cases h
  | some c =>
    obtain ⟨keep, plain, shape⟩ := RootTypes.chainOf_some f inv e called
    rw [shape]
    obtain ⟨later, now⟩ := (W.after c called).parted (keep := keep) fun a h => plain a (.inl h)
    refine passChain_sources f inv _ _ here e.passed _ 0 _ ⟨here, later⟩ fun x hx => ?_
    cases List.mem_singleton.1 hx
    exact ⟨here, W.acts, now⟩

variable {prm : RowParams} {sp : SourceStateParams σ} {src : Source}
  {settled : List (SPt × HeaderInfo)} {sig : EntrySig σ}

def FunctionSources (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (f : SourceFn) : Prop :=
  ∀ e, e ∈ liveEdges prm sp src f ∨ e ∈ exitEdges prm sp src f → EdgeSources f e

theorem function_sources {consts} (reads : StateReading src prm sp consts) (laws : StateLaws σ)
    (hf : f ∈ src.fns) : FunctionSources prm sp src f := by
  intro e he
  have mem := he.elim (fun h => (live_edge h).1) (fun h => (exit_edge h).1)
  have live : e.src ∈ reachable (entryOf f) (fnEdges prm sp src f).2 :=
    List.contains_iff_mem.1 (he.elim (fun h => (List.mem_filter.1 h).2) (fun h => (List.mem_filter.1 h).2))
  exact sym_sources reads laws hf (RootTypes.at_position mem) live e (edge_at prm sp src f mem).1

theorem table_sources (W : FunctionSources prm sp src f) (entry : sp.entry f = some sig) :
    (∀ t ∈ (buildFn prm sp src f settled).table, IntoSources f f.name t.2) ∧
    (∀ n ∈ (buildFn prm sp src f settled).nexts, ∀ x ∈ n.2, x.1.fn = f.name ∧ PathSources f x.2) ∧
    ∀ s ∈ (buildFn prm sp src f settled).starts, s.1.fn = f.name ∧ PathSources f s.2.1 := by
  have chain := fun e (he : e ∈ liveEdges prm sp src f) =>
    have at_ := live_at prm sp src f he
    chainOf_sources f (sp.localInvariant f) (of_fn at_.2.1 at_.2.2) (W e (.inl he))
  have retained : ∀ e ∈ liveEdges prm sp src f,
      (edgeEnd prm sp src f e).1.fn = f.name ∧ PathSources f (edgeEnd prm sp src f e).2 := by
    intro e he
    obtain ⟨u, hu, _, eq⟩ := end_origin entry he
    rw [eq]
    exact (chain u hu).2
  have staged : ∀ a ∈ fnReads prm sp src f,
      let x := EdgeLayout.readInput (fnReads prm sp src f) a
      x.1.fn = f.name ∧ PathSources f x.2 := by
    intro a ha
    obtain ⟨b, hb, raw⟩ := read_input_origin entry ha
    obtain ⟨e, he, _, _, _, row⟩ := read_origin prm sp src f hb
    rw [raw]
    exact (chain e he).1 _ row
  refine ⟨fun t ht => ?_, fun n hn x hx => ?_, fun s hs => ?_⟩
  · rw [buildFn_table prm sp src f settled entry] at ht
    rcases List.mem_append.1 ht with ht | ht
    rcases List.mem_append.1 ht with ht | ht
    rcases List.mem_append.1 ht with ht | ht
    rcases List.mem_append.1 ht with ht | ht
    · have walked := passChain_sources (σ := σ) (fn := f.name) f (sp.localInvariant f)
        { fn := f.name, pos := [], tag := "entry" } "entry" rfl (entryWith f).2
        ({ fn := f.name, pos := [], tag := "entry" }, []) 0 [] ⟨rfl, .nil⟩ fun _ h => by cases h
      rcases List.mem_append.1 ht with ht | ht
      · rcases List.mem_cons.1 ht with eq | ht
        · subst eq
          exact True.intro
        · exact walked.1 _ ht
      · cases List.mem_singleton.1 ht
        exact ⟨walked.2.1, constants_sources walked.2.2⟩
    · rcases assigned_stage entry ht with ⟨e, he, raw, _⟩ | ⟨a, ha, _, s, hs, made, row⟩
      · exact (chain e he).1 t raw
      obtain ⟨_, _, direct | joined⟩ := stage_slot entry ha made
      · rw [direct] at row
        rw [List.mem_singleton.mp row]
        exact staged a ha
      obtain ⟨p, j, fk, ins, _, shape, _, _, inputs⟩ := joined
      rw [shape] at row
      rcases List.mem_cons.mp row with eq | row
      · rw [eq]
        intro x hx
        obtain ⟨b, hb, rfl⟩ := inputs x hx
        exact staged b hb
      · rw [List.mem_singleton.mp row]
        have mem : (p, Into.join j fk ins) ∈ fnPointsOnEdges prm sp src f :=
          stage_listed prm sp src f (fn_tables prm sp src f [] entry).1 _
            (List.mem_flatMap.mpr ⟨s, hs, by rw [shape]; exact List.mem_cons_self⟩)
        obtain ⟨e, he, tag, eq, _⟩ := point_slot prm sp src f mem
        change p = _ at eq
        have at_ := live_at prm sp src f he
        exact ⟨by rw [eq]; exact of_fn at_.2.1 at_.2.2, .nil⟩
    · obtain ⟨part, hp, ht⟩ := List.mem_flatMap.1 ht
      obtain ⟨q, _, found⟩ := List.mem_filterMap.1 hp
      obtain ⟨e, he, _, _, rest, _, _, shape, _⟩ := RootTypes.headerPart_shape prm sp src f settled found
      have walked := passChain_sources (σ := σ) (fn := f.name) f (sp.localInvariant f)
        { fn := f.name, pos := q, tag := "header" } "header" rfl rest
        ({ fn := f.name, pos := q, tag := "header" }, []) 0 [] ⟨rfl, .nil⟩ fun _ h => by cases h
      rw [shape] at ht
      rcases List.mem_append.1 ht with ht | ht
      · rcases List.mem_cons.1 ht with eq | ht
        · subst eq
          exact (chain e he).2
        · exact walked.1 _ ht
      · cases List.mem_singleton.1 ht
        exact walked.2
    · obtain ⟨r, hr, eq⟩ := List.mem_map.1 ht
      obtain ⟨t', _, is⟩ := List.mem_filterMap.1 hr
      subst eq
      rcases RootTypes.joined_shape prm sp src f is with ⟨e, he, _, _, one⟩ | ⟨j, fk, ins, one, each, _⟩
      · rw [one]
        exact retained e he
      · rw [one]
        intro x hx
        obtain ⟨e, he, _, _, rfl⟩ := each x hx
        exact retained e he
    · obtain ⟨r, hr, ht⟩ := List.mem_flatMap.1 ht
      obtain ⟨e, he, found⟩ := List.mem_filterMap.1 hr
      obtain ⟨efn, caller⟩ := exit_at he
      have E := W e (.inr he)
      have own := of_fn efn caller
      unfold SymEdge.exitPoints at found
      cases ex : e.exit with
      | none => simp [ex] at found
      | some v =>
        simp only [ex, Option.map_some, Option.some.injEq] at found
        subst found
        cases called : e.call with
        | none =>
          simp only [called, List.mem_singleton] at ht
          subst ht
          exact ⟨own, E.acts⟩
        | some call =>
          simp only [called, List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl
          · exact ⟨own, E.acts, .nil⟩
          · exact ⟨own, E.after call called⟩
  · rw [buildFn_nexts prm sp src f settled entry] at hn
    obtain ⟨part, hp, rfl⟩ := List.mem_map.1 hn
    obtain ⟨q, _, found⟩ := List.mem_filterMap.1 hp
    obtain ⟨_, _, _, _, _, _, _, _, each⟩ := RootTypes.headerPart_shape prm sp src f settled found
    obtain ⟨y, hy, eq⟩ := back_origin (fnReads prm sp src f) [] part.2.1.2 x hx
    obtain ⟨e, he, rfl⟩ := each y hy
    rw [eq]
    exact retained e he
  · have starts : (buildFn prm sp src f settled).starts =
        (liveEdges prm sp src f).filterMap fun e => e.start.map (SPt.of e.src, ·) := by
      unfold buildFn
      rw [entry]
      rfl
    rw [starts] at hs
    obtain ⟨e, he, eq⟩ := List.mem_filterMap.1 hs
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 eq
    have at_ := live_at prm sp src f he
    exact ⟨of_fn at_.2.1 at_.2.2, (W e (.inl he)).start x hx⟩

theorem part_sources (R : Reader) (src : SourceProgram) {f : SourceFn}
    (W : FunctionSources (R.params src) (R.stateParams src) (R.source src) f) {sig : EntrySig (R.setting src)}
    (entry : (R.stateParams src).entry f = some sig) :
    (∀ t ∈ (partOf R src f).table, IntoSources f f.name t.2) ∧
    (∀ n ∈ (partOf R src f).nexts, ∀ x ∈ n.2, x.1.fn = f.name ∧ PathSources f x.2) ∧
    ∀ s ∈ (partOf R src f).starts, s.1.fn = f.name ∧ PathSources f s.2.1 := by
  unfold partOf settledFn
  dsimp only
  split
  · exact table_sources W entry
  · split <;> exact table_sources W entry

theorem transfer_sources {R : Reader} {prog : SourceProgram}
    (reads : R.Reads prog) (laws : StateLaws (R.setting prog))
    (hf : f ∈ (R.source prog).fns) {p : SPt} {st : State (R.setting prog)} {acts : List (Act (R.setting prog))}
    (mem : (p, some st, acts) ∈ (R.symbolic prog).transfers (R.derives prog)) (fn : p.fn = f.name) :
    PathSources f acts := by
  obtain ⟨g, hg, part⟩ := RootTypes.transfers_parts R prog mem
  obtain ⟨sig, entry, _⟩ := reads.entry g hg
  have W : FunctionSources (R.params prog) (R.stateParams prog) (R.source prog) g :=
    function_sources reads laws hg
  obtain ⟨inTable, inNexts, inStarts⟩ := part_sources R prog W entry
  have plain : ∀ {q : SPt} {as : List (Act (R.setting prog))} {state : Option (State (R.setting prog))},
      q.fn = g.name → PathSources g as → (p, some st, acts) = (q, state, as) → PathSources f acts := by
    intro q as state here w e
    obtain ⟨ep, e⟩ := Prod.mk.inj e
    have same := same_of_nodup_map reads.functionKeys g hg f hf (here.symm.trans ((congrArg SPt.fn ep.symm).trans fn))
    rw [← same, (Prod.mk.inj e).2]
    exact w
  rcases part with ⟨t, ht, hx⟩ | ⟨n, hn, y, hy, e⟩ | ⟨s, hs, e⟩
  · have I := inTable t ht
    obtain ⟨p', into⟩ := t
    cases into with
    | entry sig => cases hx
    | step q as | invariant q as _ _ => exact plain I.1 I.2 (List.mem_singleton.1 hx)
    | header q as h => exact plain I.1 I.2 (List.mem_singleton.1 hx)
    | join j fk ins =>
      obtain ⟨y, hy, e⟩ := List.mem_map.1 hx
      exact plain (I y hy).1 (I y hy).2 e.symm
    | continuation q before info after =>
      rcases List.mem_cons.1 hx with e | hx
      · exact plain I.1 I.2.1 e
      · exact plain I.1 I.2.2 (List.mem_singleton.1 hx)
  · exact plain (inNexts n hn y hy).1 (inNexts n hn y hy).2 e
  · exact plain (inStarts s hs).1 (inStarts s hs).2 e

open FormsProof StateProof StateProof.Extend

variable {v : SValuation}

/-- Use the symbolic transfer itself for the source and formation facts.
In particular the starting state need not be the point's state. -/
theorem PathInputs.of_transfer {R : Reader} {src : SourceProgram} {p : SPt}
    {initial : State (R.setting src)} {pre later tail : List (Act (R.setting src))}
    (accepts : R.Accepts src) (reads : R.Reads src) (laws : StateLaws (R.setting src))
    (hf : f ∈ (R.source src).fns) (fn : p.fn = f.name)
    (transfer : (p, some initial, pre ++ later ++ tail) ∈ (R.symbolic src).transfers (R.derives src))
    {a b : ArrivalAt (R.setting src)} {prior out : SValuation → Prop}
    (taken : ActsTaken (R.setting src) initial pre a b prior out) (held : out v)
    (_covers : CoversUnder (R.setting src) (initial.applyAll pre) b v) :
    PathInputs f initial pre later v := by
  have sources := transfer_sources reads laws hf transfer fn
  have along := walked_along (G := sourceFixes (R.stateParams src)) accepts reads laws
    (source_sound accepts reads laws) (source_walks R src accepts reads laws) hf p initial (pre ++ later ++ tail)
  obtain ⟨⟨wf, _⟩, walk⟩ := along [] _ transfer fn rfl
  obtain ⟨⟨after, good⟩, _⟩ := along pre (later ++ tail) transfer fn (List.append_assoc _ _ _)
  have ready := transfers_formed R src accepts reads _ initial _ transfer
  have prefixFormed := ready
  rw [List.append_assoc, actsFormed_append, Bool.and_eq_true] at prefixFormed
  refine PathInputs.of_sources laws (wellFormed_iff.2 wf) ready walk sources ?_
    (fun i supplied _ _ read => supplied_value_typed laws reads.counts supplied (wellFormed_iff.2 wf)
      prefixFormed.1 taken held read)
  intro r d formal
  rw [formal_known after, good.known] at formal
  obtain ⟨_, _, entry, _, placed, _⟩ := RootTypes.part_placed R src accepts reads laws hf
  exact known_param reads hf entry (RootTypes.entry_formed placed entry) (r, d) (mem_of_lookup _ formal)

end Kernel.LedAlike
