module

public import Whitefoot.DescribeProof.RootKeys.Guard

/-!
# The guard's declaration in a transfer

Only an untagged source point can start the guard. Splitting off
invariants keeps the declaration in the first list. A call, a start
or an exit at the same point would require another kind of statement.
-/

@[expose] public section


namespace Kernel.DescribeProof.RootKeys

open _root_.Kernel.DescribeProof.Formed

variable {σ : StateSetting} {p : SPt} {r : String}

def FromGuard (p : SPt) (r : String) (q : SPt) (acts : List (Act σ)) : Prop :=
  p = q → Binds r acts

def GuardLists (p : SPt) (r : String) : Into σ SPt → Prop
  | .entry _ => True
  | .step q acts | .header q acts _ | .invariant q acts _ _ => FromGuard p r q acts
  | .join _ _ ins => ∀ x ∈ ins, FromGuard p r x.1 x.2
  | .continuation q _ _ _ => p ≠ q

theorem pass_guard (f : SourceFn) (inv : SPos → Option LocalInvariant) (base : SPt)
    (label : String) (apart : ∀ j : Nat, p ≠ { base with tag := s!"{label} invariant {j}" }) :
    ∀ (passed : List Passed) (start : SPt × List (Act σ)) (j : Nat) (pts : List (SPt × Into σ SPt)),
      FromGuard p r start.1 start.2 → (∀ x ∈ pts, GuardLists p r x.2) →
      (∀ x ∈ (passChain f inv base label start passed j pts).1, GuardLists p r x.2) ∧
        FromGuard p r (passChain f inv base label start passed j pts).2.1.1
          (passChain f inv base label start passed j pts).2.1.2 := by
  intro passed
  induction passed with
  | nil => exact fun start j pts h all => by simpa only [passChain] using And.intro all h
  | cons pass rest ih =>
    intro start j pts h all
    cases pass with
    | header q => simpa only [passChain] using And.intro all h
    | invariant ipos =>
      rw [passChain]
      cases found : inv ipos with
      | none => exact ih _ _ _ h all
      | some i =>
        refine ih _ (j + 1) _ (fun eq => absurd eq (apart j)) ?_
        intro x hx
        rcases List.mem_append.1 hx with hx | hx
        · exact all x hx
        · cases List.mem_singleton.1 hx
          intro eq
          exact (h eq).partition (fun a ha => by cases a <;> first | rfl | exact absurd ha (by simp [lets]))

/-- A chain from a point apart from `p`, past invariants apart from it, ends at a point
apart from it. -/
theorem pass_apart (f : SourceFn) (inv : SPos → Option LocalInvariant) (base : SPt)
    (label : String) (apart : ∀ j : Nat, p ≠ { base with tag := s!"{label} invariant {j}" }) :
    ∀ (passed : List Passed) (start : SPt × List (Act σ)) (j : Nat) (pts : List (SPt × Into σ SPt)),
      p ≠ start.1 → p ≠ (passChain f inv base label start passed j pts).2.1.1 := by
  intro passed
  induction passed with
  | nil => exact fun start j pts h => by simpa only [passChain] using h
  | cons pass rest ih =>
    intro start j pts h
    cases pass with
    | header q => simpa only [passChain] using h
    | invariant ipos =>
      rw [passChain]
      cases inv ipos with
      | none => exact ih _ _ _ h
      | some i => exact ih _ (j + 1) _ (apart j)

variable {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {f : SourceFn}

def GuardEdges (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (f : SourceFn) (p : SPt) (r : String) : Prop :=
  ∀ e ∈ (fnPoints f).flatMap (symEdgesOf prm sp src f), p = SPt.of e.src →
    e.call = none ∧ e.start = none ∧ e.exit = none ∧ Binds r e.acts

theorem tagged_apart (zero : tagClass p.tag = 0) {q : SPt} {n : Nat}
    (tag : tagClass q.tag = n) (ne : n ≠ 0) : p ≠ q := by
  rintro rfl
  exact ne (tag.symm.trans zero)

theorem call_apart (zero : tagClass p.tag = 0) (e : SymEdge σ) : p ≠ e.callPoint :=
  tagged_apart zero (tagClass_call e.k) (by decide)

theorem chain_guard (zero : tagClass p.tag = 0) (edges : GuardEdges prm sp src f p r)
    {e : SymEdge σ} (he : e ∈ liveEdges prm sp src f) :
    (∀ x ∈ (chainOf f (sp.localInvariant f) e).2.1, GuardLists p r x.2) ∧
      FromGuard p r (chainOf f (sp.localInvariant f) e).2.2.1.1 (chainOf f (sp.localInvariant f) e).2.2.1.2 := by
  have mem := (List.mem_filter.1 he).1
  rw [fnEdges_eq] at mem
  have at_ := edges e (List.mem_filter.1 mem).1
  have walk := pass_guard (σ := σ) (r := r) f (sp.localInvariant f) (SPt.of e.src) s!"edge {e.k}"
    (fun j => tagged_apart zero (tagClass_edgeInvariant e.k j) (by decide))
  cases called : e.call with
  | none =>
    rw [RootTypes.chainOf_none _ _ e called]
    exact walk e.passed _ 0 [] (fun eq => (at_ eq).2.2.2) fun _ h => by cases h
  | some c =>
    obtain ⟨_, _, shape⟩ := RootTypes.chainOf_some f (sp.localInvariant f) e called
    rw [shape]
    refine walk e.passed _ 0 _ (fun eq => absurd eq (call_apart zero e)) fun x hx => ?_
    cases List.mem_singleton.1 hx
    exact fun eq => by cases called.symm.trans (at_ eq).1

def GuardCode (p : SPt) (r : String) (code : FnCode σ) : Prop :=
  (∀ t ∈ code.table, GuardLists p r t.2) ∧
  (∀ n ∈ code.nexts, ∀ x ∈ n.2, FromGuard p r x.1 x.2) ∧
  ∀ s ∈ code.starts, p ≠ s.1

theorem table_guard (zero : tagClass p.tag = 0) (edges : GuardEdges prm sp src f p r)
    {sig : EntrySig σ} (entry : sp.entry f = some sig) (settled : List (SPt × HeaderInfo)) :
    GuardCode p r (buildFn prm sp src f settled) := by
  have chain := fun e (he : e ∈ liveEdges prm sp src f) => chain_guard zero edges he
  have retained : ∀ e ∈ liveEdges prm sp src f,
      FromGuard p r (edgeEnd prm sp src f e).1 (edgeEnd prm sp src f e).2 := by
    intro e he
    obtain ⟨u, hu, _, eq⟩ := end_origin entry he
    rw [eq]
    exact (chain u hu).2
  have staged : ∀ a ∈ fnReads prm sp src f,
      let x := EdgeLayout.readInput (fnReads prm sp src f) a
      FromGuard p r x.1 x.2 := by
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
    · have walked := pass_guard (σ := σ) (r := r) f (sp.localInvariant f)
        { fn := f.name, pos := [], tag := "entry" } "entry"
        (fun j => tagged_apart zero (tagClass_entryInvariant j) (by decide)) (entryWith f).2
        ({ fn := f.name, pos := [], tag := "entry" }, []) 0 []
        (fun eq => absurd eq (tagged_apart zero tagClass_entry (by decide))) fun _ h => by cases h
      rcases List.mem_append.1 ht with ht | ht
      · rcases List.mem_cons.1 ht with eq | ht
        · subst eq
          exact True.intro
        · exact walked.1 _ ht
      · cases List.mem_singleton.1 ht
        exact fun same => absurd same (pass_apart (σ := σ) f (sp.localInvariant f)
          { fn := f.name, pos := [], tag := "entry" } "entry"
          (fun j => tagged_apart zero (tagClass_entryInvariant j) (by decide)) (entryWith f).2
          ({ fn := f.name, pos := [], tag := "entry" }, []) 0 [] (tagged_apart zero tagClass_entry (by decide)))
    · rcases assigned_stage entry ht with ⟨e, he, raw, _⟩ | ⟨a, ha, _, s, hs, made, row⟩
      · exact (chain e he).1 t raw
      obtain ⟨_, _, direct | joined⟩ := stage_slot entry ha made
      · rw [direct] at row
        rw [List.mem_singleton.mp row]
        exact staged a ha
      obtain ⟨z, j, fk, ins, _, shape, _, _, inputs⟩ := joined
      rw [shape] at row
      rcases List.mem_cons.mp row with eq | row
      · rw [eq]
        intro x hx
        obtain ⟨b, hb, rfl⟩ := inputs x hx
        exact staged b hb
      · rw [List.mem_singleton.mp row]
        have mem : (z, Into.join j fk ins) ∈ fnPointsOnEdges prm sp src f :=
          stage_listed prm sp src f (fn_tables prm sp src f [] entry).1 _
            (List.mem_flatMap.mpr ⟨s, hs, by rw [shape]; exact List.mem_cons_self⟩)
        obtain ⟨e, he, tag, eq, kind⟩ := point_slot prm sp src f mem
        change z = _ at eq
        intro same
        rw [same, eq] at zero
        change tagClass tag = 0 at zero
        have cls := chainTag_class kind
        omega
    · obtain ⟨part, hp, ht⟩ := List.mem_flatMap.1 ht
      obtain ⟨q, _, found⟩ := List.mem_filterMap.1 hp
      obtain ⟨e, he, _, _, rest, _, _, shape, _⟩ := RootTypes.headerPart_shape prm sp src f settled found
      have walked := pass_guard (σ := σ) (r := r) f (sp.localInvariant f)
        { fn := f.name, pos := q, tag := "header" } "header"
        (fun j => tagged_apart zero (tagClass_headerInvariant j) (by decide)) rest
        ({ fn := f.name, pos := q, tag := "header" }, []) 0 []
        (fun eq => absurd eq (tagged_apart zero tagClass_header (by decide))) fun _ h => by cases h
      rw [shape] at ht
      rcases List.mem_append.1 ht with ht | ht
      · rcases List.mem_cons.1 ht with eq | ht
        · subst eq
          exact (chain e he).2
        · exact walked.1 _ ht
      · cases List.mem_singleton.1 ht
        exact walked.2
    · obtain ⟨result, hr, eq⟩ := List.mem_map.1 ht
      obtain ⟨t', _, is⟩ := List.mem_filterMap.1 hr
      subst eq
      rcases RootTypes.joined_shape prm sp src f is with ⟨e, he, _, _, one⟩ | ⟨j, fk, ins, one, each, _⟩
      · rw [one]
        exact retained e he
      · rw [one]
        intro x hx
        obtain ⟨e, he, _, _, rfl⟩ := each x hx
        exact retained e he
    · obtain ⟨result, hr, ht⟩ := List.mem_flatMap.1 ht
      obtain ⟨e, he, found⟩ := List.mem_filterMap.1 hr
      have mem := (List.mem_filter.1 he).1
      rw [fnEdges_eq] at mem
      have away : p ≠ SPt.of e.src := fun eq => by
        have ex := (List.mem_filter.1 mem).2
        simp [(edges _ (List.mem_filter.1 mem).1 eq).2.2.1] at ex
      unfold SymEdge.exitPoints at found
      obtain ⟨v, _, rfl⟩ := Option.map_eq_some_iff.1 found
      cases called : e.call with
      | none =>
        simp only [called, List.mem_singleton] at ht
        subst ht
        exact fun eq => absurd eq away
      | some call =>
        simp only [called, List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl
        · exact away
        · exact fun eq => absurd eq (call_apart zero e)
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
    have mem := (List.mem_filter.1 he).1
    rw [fnEdges_eq] at mem
    exact fun eq => by cases hx.symm.trans (edges _ (List.mem_filter.1 mem).1 eq).2.1

variable {R : Reader} {prog : SourceProgram}

theorem guard_transfer (accepts : R.Accepts prog) (reads : R.Reads prog)
    {pt : SourcePt} {st : State (R.setting prog)} {acts : List (Act (R.setting prog))}
    (found : (R.source prog).fn? pt.fn = some f) (guard : GuardBinding f pt r)
    (mem : (SPt.of pt, some st, acts) ∈ (R.symbolic prog).transfers (R.derives prog)) : Binds r acts := by
  obtain ⟨phase, s, hs, is, x, t, target, rfl⟩ := guard
  have hf : f ∈ (R.source prog).fns := List.mem_of_find?_eq_some found
  have zero : tagClass (SPt.of pt).tag = 0 := by simp [SPt.of, phase, memberReturnPhase, tagClass_empty]
  obtain ⟨g, hg, part⟩ := RootTypes.transfers_parts R prog mem
  have edges : GuardEdges (R.params prog) (R.stateParams prog) (R.source prog) g (SPt.of pt)
      (binderName x (pt.pos ++ [0])) := by
    intro e he eq
    obtain ⟨at_, name, caller, _⟩ := edge_at _ _ _ g he
    rw [SPt.of_plain caller] at eq
    have same := same_of_nodup_map reads.functionKeys f hf g hg
      ((RootTypes.named_fn found).trans ((congrArg SPt.fn eq).trans name))
    subst g
    have pos : pt.pos = e.src.pos := congrArg SPt.pos eq
    have stage : e.src.phase = pt.sourcePhase := by
      have ep : (SPt.of pt).phase = e.src.phase := congrArg SPt.phase eq
      simpa [SPt.of, phase, memberReturnPhase] using ep.symm
    have stages : e.src.phase = 0 ∨ e.src.phase = 2 := by
      unfold SourcePt.sourcePhase at stage
      split at stage
      · exact .inr stage
      · exact .inl (stage.trans phase)
    rw [pos] at hs ⊢
    rcases stages with zero | two
    · exact atomic_edge zero hs is target
        (SourceGuards.guard_of_accepted accepts.contexts hf hs is) at_
    · rw [atomic_header two hs is] at at_
      cases at_
  obtain ⟨sig, entry, _⟩ := reads.entry g hg
  have code : GuardCode (SPt.of pt) (binderName x (pt.pos ++ [0])) (partOf R prog g) := by
    unfold partOf settledFn
    dsimp only
    split
    · exact table_guard zero edges entry []
    · split
      · exact table_guard zero edges entry _
      · exact table_guard zero edges entry []
  obtain ⟨table, nexts, starts⟩ := code
  rcases part with ⟨y, hy, hx⟩ | ⟨n, hn, y, hy, e⟩ | ⟨s, hs, e⟩
  · have I := table y hy
    obtain ⟨_, into⟩ := y
    cases into with
    | entry sig => cases hx
    | step q as | invariant q as _ _ | header q as _ =>
      have eq := List.mem_singleton.1 hx
      rw [(Prod.mk.inj (Prod.mk.inj eq).2).2]
      exact I (Prod.mk.inj eq).1
    | join j fork inputs =>
      obtain ⟨y, hy, e⟩ := List.mem_map.1 hx
      have eq := Prod.mk.inj e.symm
      rw [(Prod.mk.inj eq.2).2]
      exact I y hy eq.1
    | continuation q pre info post =>
      rcases List.mem_cons.1 hx with e | hx
      · exact absurd (Prod.mk.inj e).1 I
      · exact absurd (Prod.mk.inj (List.mem_singleton.1 hx)).1 I
  · rw [(Prod.mk.inj (Prod.mk.inj e).2).2]
    exact nexts n hn y hy (Prod.mk.inj e).1
  · exact absurd (Prod.mk.inj e).1 (starts s hs)

end Kernel.DescribeProof.RootKeys
