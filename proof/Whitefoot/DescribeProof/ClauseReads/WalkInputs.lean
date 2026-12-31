module

public import Whitefoot.DescribeProof.Forms.ReadOrder
public import Whitefoot.DescribeProof.ClauseReads.RootsToward

/-! # Following a shared read back to its incoming edges -/

@[expose] public section


namespace Kernel.DescribeProof.Formed

open EdgeLayout
variable {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {f : SourceFn}

def visits (sp : SourceStateParams σ) (f : SourceFn) (e : SymEdge σ) :=
  occurrences (sp.localInvariant f) (chainOf f (sp.localInvariant f) e)

theorem visit_mem {e : SymEdge σ} (he : e ∈ liveEdges prm sp src f) {a} (ha : a ∈ visits sp f e) :
    a ∈ fnReads prm sp src f :=
  List.mem_flatMap.mpr ⟨_, List.mem_map.mpr ⟨e, he, rfl⟩, ha⟩

theorem visit_origin {a} (ha : a ∈ fnReads prm sp src f) :
    ∃ e ∈ liveEdges prm sp src f, a ∈ visits sp f e := by
  obtain ⟨c, hc, h⟩ := List.mem_flatMap.mp ha
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
  exact ⟨e, he, h⟩

theorem visit_dst {e : SymEdge σ} {a} (ha : a ∈ visits sp f e) : a.key.2 = e.dst := by
  unfold visits occurrences at ha
  obtain ⟨_, _, _, _, rfl⟩ := zip_origin _ _ _ _ ha
  exact congrArg SymEdge.dst (chainOf_edge _ _ _)

theorem read_class {a} (ha : a ∈ fnReads prm sp src f) : tagClass a.point.tag = 3 := by
  obtain ⟨e, _, _, _, _, row⟩ := read_origin prm sp src f ha
  unfold chainOf at row
  cases called : e.call with
  | none =>
    rw [called] at row
    obtain ⟨_, list, keys, _⟩ := passChain_facts f (sp.localInvariant f) (SPt.of e.src) s!"edge {e.k}"
      e.passed (SPt.of e.src, e.acts) 0 []
    rw [list, List.nil_append] at row
    obtain ⟨n, _, eq⟩ := keys _ row
    exact (congrArg (fun x : SPt => tagClass x.tag) eq).trans (tagClass_edgeInvariant e.k n)
  | some c =>
    rw [called] at row
    let parts := c.after.partition fun | .leave _ => !e.passed.isEmpty | _ => false
    let call := (e.callPoint, Into.continuation (SPt.of e.src) e.acts c.info parts.2)
    obtain ⟨_, list, keys, _⟩ := passChain_facts f (sp.localInvariant f) (SPt.of e.src) s!"edge {e.k}"
      e.passed (e.callPoint, parts.1) 0 [call]
    change _ ∈ (passChain f (sp.localInvariant f) (SPt.of e.src) s!"edge {e.k}"
      (e.callPoint, parts.1) e.passed 0 [call]).1 at row
    rw [list] at row
    rcases List.mem_append.mp row with h | h
    · cases (Prod.mk.inj (List.mem_singleton.mp h)).2
    obtain ⟨n, _, eq⟩ := keys _ h
    exact (congrArg (fun x : SPt => tagClass x.tag) eq).trans (tagClass_edgeInvariant e.k n)

theorem output_key {sig : EntrySig σ} (entry : sp.entry f = some sig)
    {a} (ha : a ∈ fnReads prm sp src f) :
    ∃ b ∈ fnReads prm sp src f, b.key = a.key ∧
      output (fnReads prm sp src f) a.point = b.point ∧
      ∀ u ∈ fnReads prm sp src f, u.key = a.key → output (fnReads prm sp src f) u.point = b.point := by
  let rs := fnReads prm sp src f
  have unique : (rs.map (·.point)).Nodup := (occurrence_keys (sp.localInvariant f) (fnChains prm sp src f)).nodup
    ((read_keys _).nodup (fn_tables prm sp src f [] entry).1)
  have self : ∀ r ∈ rs, rs.find? (·.point == r.point) = some r := by
    intro r hr
    cases h : rs.find? (·.point == r.point) with
    | none => exact absurd (beq_self_eq_true _) (List.find?_eq_none.mp h r hr)
    | some v => exact congrArg some (same_of_nodup_map unique v (List.mem_of_find?_eq_some h) r hr
        (beq_iff_eq.mp (List.find?_some (p := fun t : EdgeLayout.Occurrence σ => t.point == r.point) h)))
  cases h : rs.find? (·.key == a.key) with
  | none => exact absurd (beq_self_eq_true _) (List.find?_eq_none.mp h a ha)
  | some b =>
    have all : ∀ u ∈ rs, u.key = a.key → output rs u.point = b.point := by
      intro u hu key
      simp only [output, previousRead, self u hu, Option.map_some, key, h, Option.getD_some]
    exact ⟨b, List.mem_of_find?_eq_some h,
      beq_iff_eq.mp (List.find?_some (p := fun t : EdgeLayout.Occurrence σ => t.key == a.key) h), all a ha rfl, all⟩

/-- Before a read, every occurrence sharing its key must support the
claim. Before the first read the edge is known directly. -/
def Supports (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (f : SourceFn)
    (x : SPt) (Q : SymEdge σ → Prop) : Prop :=
  (∃ e ∈ liveEdges prm sp src f, (x = SPt.of e.src ∨ x = e.callPoint) ∧ Q e) ∨
    ∃ a ∈ fnReads prm sp src f, a.point = x ∧
      ∀ e ∈ liveEdges prm sp src f, ∀ b ∈ visits sp f e, b.key = a.key → Q e

variable {Q Q' : SymEdge σ → Prop} {x : SPt}

theorem Supports.map (h : Supports prm sp src f x Q)
    (more : ∀ e ∈ liveEdges prm sp src f, Q e → Q' e) : Supports prm sp src f x Q' := by
  rcases h with ⟨e, he, on, ok⟩ | ⟨a, ha, eq, all⟩
  · exact .inl ⟨e, he, on, more e he ok⟩
  · exact .inr ⟨a, ha, eq, fun e he b hb key => more e he (all e he b hb key)⟩

theorem Supports.some (h : Supports prm sp src f x Q) :
    ∃ e ∈ liveEdges prm sp src f, (x = SPt.of e.src ∨ OnWalk e x) ∧ Q e := by
  rcases h with ⟨e, he, on, ok⟩ | ⟨a, ha, rfl, all⟩
  · exact ⟨e, he, on.imp_right (fun eq => ⟨_, eq, .inl rfl⟩), ok⟩
  · obtain ⟨e, he, mem⟩ := visit_origin ha
    obtain ⟨g, hg, source, dst, _, row⟩ := read_origin prm sp src f ha
    have eq : e = g := by
      unfold visits occurrences at mem
      obtain ⟨_, _, _, _, same⟩ := zip_origin _ _ _ _ mem
      have es : e.src = g.src := (congrArg SymEdge.src (chainOf_edge f (sp.localInvariant f) e)).symm.trans
        ((congrArg EdgeLayout.Occurrence.source same).trans source)
      have ed := (visit_dst (sp := sp) (f := f) (e := e) (a := a) mem).symm.trans dst
      exact same_of_nodup_map (live_keys prm sp src f) e he g hg (Prod.ext es (one_edge prm sp src f he hg es ed))
    subst g
    exact ⟨e, he, .inr (onWalk_of_key (f := f) (inv := sp.localInvariant f)
      (List.mem_map.mpr ⟨_, row, rfl⟩)), all e he a mem rfl⟩

theorem supports_input {sig : EntrySig σ} (entry : sp.entry f = some sig)
    {e : SymEdge σ} (he : e ∈ liveEdges prm sp src f) {p k acts}
    (input : HasInput (chainOf f (sp.localInvariant f) e).2.2.1 (visits sp f e) (p, k, acts))
    (ok : ∀ u ∈ liveEdges prm sp src f, u.dst = e.dst → ∀ z,
      output (fnReads prm sp src f) z = output (fnReads prm sp src f) p →
      HasInput (chainOf f (sp.localInvariant f) u).2.2.1 (visits sp f u) (z, k, acts) → Q u) :
    Supports prm sp src f (output (fnReads prm sp src f) p) Q := by
  rcases edge_inputs f (sp.localInvariant f) e input with first | ⟨a, ha, same⟩
  · change p = _ at first
    have on : p = SPt.of e.src ∨ p = e.callPoint := by split at first <;> simp [first]
    have off : tagClass p.tag ≠ 3 := by
      rcases on with eq | eq
      · rw [eq, SPt.of_plain (live_at prm sp src f he).2.2]
        exact (show tagClass "" ≠ 3 by rw [tagClass_empty]; decide)
      · rw [eq]
        exact (show tagClass s!"call {e.k}" ≠ 3 by rw [tagClass_call]; decide)
    have out : output (fnReads prm sp src f) p = p := by
      rcases output_origin (fnReads prm sp src f) p with h | ⟨r, hr, eq, _⟩
      · exact h
      exact absurd (eq ▸ read_class hr : tagClass p.tag = 3) off
    exact .inl ⟨e, he, by rw [out]; exact on, ok e he rfl p rfl input⟩
  · obtain ⟨point, next⟩ := Prod.mk.inj same
    subst p
    obtain ⟨b, hb, key, out, each⟩ := output_key entry (visit_mem he ha)
    refine .inr ⟨b, hb, out.symm, fun u hu v hv vk => ?_⟩
    have eq := vk.trans key
    have dst := (visit_dst hv).symm.trans ((congrArg Prod.snd eq).trans (visit_dst ha))
    apply ok u hu dst v.point ((each v (visit_mem hu hv) eq).trans out.symm)
    have follows := shared_next f (sp.localInvariant f) u hv eq
    rw [← next] at follows
    exact follows

theorem supports_read {sig : EntrySig σ} (entry : sp.entry f = some sig) {b}
    (hb : b ∈ fnReads prm sp src f)
    (all : ∀ e ∈ liveEdges prm sp src f, ∀ a ∈ visits sp f e, a.key = b.key → Q e) :
    Supports prm sp src f (output (fnReads prm sp src f) b.input.1) Q := by
  obtain ⟨e, he, mem⟩ := visit_origin hb
  refine supports_input entry he (k := some b.key) (acts := b.input.2) (.inr ⟨b, mem, rfl⟩) ?_
  rintro u hu _ z _ (eq | ⟨a, ha, eq⟩)
  · cases eq
  exact all u hu a ha (Option.some.inj (Prod.mk.inj (Prod.mk.inj eq).2).1).symm

theorem supports_end {sig : EntrySig σ} (entry : sp.entry f = some sig)
    {e : SymEdge σ} (he : e ∈ liveEdges prm sp src f) :
    Supports prm sp src f (edgeEnd prm sp src f e).1
      (fun u => u.dst = e.dst ∧ edgeEnd prm sp src f u = edgeEnd prm sp src f e) := by
  let last := (chainOf f (sp.localInvariant f) e).2.2.1
  refine supports_input entry he (p := last.1) (k := none) (acts := last.2) (.inl rfl) ?_
  rintro u hu dst z out (eq | ⟨_, _, eq⟩)
  · obtain ⟨point, rest⟩ := Prod.mk.inj eq
    rw [point] at out
    exact ⟨dst, Prod.ext out (congrArg Prod.snd rest).symm⟩
  · cases eq


theorem reads_unique {sig : EntrySig σ} (entry : sp.entry f = some sig) :
    ((fnReads prm sp src f).map (·.point)).Nodup :=
  (occurrence_keys (sp.localInvariant f) (fnChains prm sp src f)).nodup
    ((read_keys _).nodup (fn_tables prm sp src f [] entry).1)

/-- A shared predecessor determines the entire transfer after it, including
any leaves. The first transfer still belongs to the individual edge. -/
theorem input_shape {sig : EntrySig σ} (entry : sp.entry f = some sig)
    {e : SymEdge σ} (he : e ∈ liveEdges prm sp src f) {p k acts}
    (input : HasInput (chainOf f (sp.localInvariant f) e).2.2.1 (visits sp f e) (p, k, acts)) :
    let rs := fnReads prm sp src f
    (previousRead rs p = none ∧ (p = SPt.of e.src ∨ p = e.callPoint)) ∨
      ∃ a ∈ rs, previousRead rs p = some a.point ∧ afterRead a.key = (k, acts) ∧ a.key.2 = e.dst := by
  intro rs
  rcases edge_inputs f (sp.localInvariant f) e input with first | ⟨a, ha, same⟩
  · change p = _ at first
    have on : p = SPt.of e.src ∨ p = e.callPoint := by split at first <;> simp [first]
    refine .inl ⟨?_, on⟩
    have off : tagClass p.tag ≠ 3 := by
      rcases on with eq | eq
      · rw [eq, SPt.of_plain (live_at prm sp src f he).2.2]
        exact (show tagClass "" ≠ 3 by rw [tagClass_empty]; decide)
      · rw [eq]
        exact (show tagClass s!"call {e.k}" ≠ 3 by rw [tagClass_call]; decide)
    have miss : rs.find? (·.point == p) = none := by
      refine List.find?_eq_none.mpr fun r hr hit => ?_
      exact off (by rw [← beq_iff_eq.mp hit]; exact read_class hr)
    simp only [previousRead, miss, Option.map_none]
  · obtain ⟨point, next⟩ := Prod.mk.inj same
    subst p
    obtain ⟨b, hb, key, out, _⟩ := output_key entry (visit_mem he ha)
    refine .inr ⟨b, hb, ?_, by rw [key, ← next], (congrArg Prod.snd key).trans (visit_dst ha)⟩
    change output rs a.point = b.point at out
    unfold output at out
    cases found : previousRead rs a.point with
    | none =>
      unfold previousRead at found
      have miss := Option.map_eq_none_iff.mp found
      exact absurd (beq_self_eq_true _) (List.find?_eq_none.mp miss a (visit_mem he ha))
    | some t =>
      rw [found] at out
      exact congrArg some out

/-- A retained terminal input is also a raw end on a visiting edge.
The representative has the same destination and the same remaining acts. -/
theorem end_origin {sig : EntrySig σ} (entry : sp.entry f = some sig)
    {e : SymEdge σ} (he : e ∈ liveEdges prm sp src f) :
    ∃ u ∈ liveEdges prm sp src f, u.dst = e.dst ∧
      edgeEnd prm sp src f e = (chainOf f (sp.localInvariant f) u).2.2.1 := by
  let last := (chainOf f (sp.localInvariant f) e).2.2.1
  change ∃ u ∈ liveEdges prm sp src f, u.dst = e.dst ∧
    (output (fnReads prm sp src f) last.1, last.2) = (chainOf f (sp.localInvariant f) u).2.2.1
  rcases input_shape entry he (p := last.1) (k := none) (acts := last.2) (.inl rfl) with
    ⟨miss, _⟩ | ⟨a, ha, prev, next, dst⟩
  · exact ⟨e, he, rfl, by unfold output; rw [miss]; rfl⟩
  obtain ⟨u, hu, member⟩ := visit_origin ha
  refine ⟨u, hu, (visit_dst member).symm.trans dst, ?_⟩
  have follows := shared_next f (sp.localInvariant f) u member rfl
  rw [next] at follows
  unfold output
  rw [prev]
  rcases follows with eq | ⟨_, _, eq⟩
  · exact Prod.ext (Prod.mk.inj eq).1 (Prod.mk.inj (Prod.mk.inj eq).2).2
  · cases (Prod.mk.inj (Prod.mk.inj eq).2).1

theorem input_agree {sig : EntrySig σ} (entry : sp.entry f = some sig)
    {a b} (ha : a ∈ fnReads prm sp src f) (hb : b ∈ fnReads prm sp src f)
    (key : inputKey (fnReads prm sp src f) a = inputKey (fnReads prm sp src f) b) :
    readInput (fnReads prm sp src f) a = readInput (fnReads prm sp src f) b := by
  obtain ⟨e, he, h⟩ := visit_origin ha
  obtain ⟨u, hu, g⟩ := visit_origin hb
  have first := input_shape entry he (p := a.input.1) (k := some a.key) (acts := a.input.2) (.inr ⟨a, h, rfl⟩)
  have second := input_shape entry hu (p := b.input.1) (k := some b.key) (acts := b.input.2) (.inr ⟨b, g, rfl⟩)
  unfold inputKey at key
  rcases first with ⟨aa, _⟩ | ⟨v, hv, aa, va, _⟩ <;>
    rcases second with ⟨bb, _⟩ | ⟨w, hw, bb, wb, _⟩ <;> rw [aa, bb] at key
  · rw [same_of_nodup_map (reads_unique entry) a ha b hb (Prod.mk.inj key).2]
  · cases key
  · cases key
  · have same := same_of_nodup_map (reads_unique entry) v hv w hw (Prod.mk.inj key).2
    subst w
    unfold readInput output
    rw [aa, bb, (Prod.mk.inj (va.symm.trans wb)).2, Option.getD_some, Option.getD_some]

theorem end_agree {sig : EntrySig σ} (entry : sp.entry f = some sig)
    {e u : SymEdge σ} (he : e ∈ liveEdges prm sp src f) (hu : u ∈ liveEdges prm sp src f)
    (dst : e.dst = u.dst) (same : (edgeEnd prm sp src f e).1 = (edgeEnd prm sp src f u).1) :
    (edgeEnd prm sp src f e).2 = (edgeEnd prm sp src f u).2 := by
  let last := fun v : SymEdge σ => (chainOf f (sp.localInvariant f) v).2.2.1
  have shape := fun v (hv : v ∈ liveEdges prm sp src f) =>
    input_shape entry hv (p := (last v).1) (k := none) (acts := (last v).2) (.inl rfl)
  change output (fnReads prm sp src f) (last e).1 = output (fnReads prm sp src f) (last u).1 at same
  unfold output at same
  rcases shape e he with ⟨a, ea⟩ | ⟨v, hv, a, va, _⟩ <;>
    rcases shape u hu with ⟨b, ub⟩ | ⟨w, hw, b, wb, _⟩ <;> rw [a, b] at same
  · change (last e).1 = (last u).1 at same
    have caller := (live_at prm sp src f he).2.2
    have caller' := (live_at prm sp src f hu).2.2
    have source : e.src = u.src := by
      rcases ea with eq | eq <;> rcases ub with eq' | eq' <;> rw [eq, eq'] at same
      · exact of_inj caller caller' ((live_at prm sp src f he).2.1.trans (live_at prm sp src f hu).2.1.symm) same
      · have := congrArg (fun p : SPt => tagClass p.tag) same
        simp only [SPt.of_plain caller, SymEdge.callPoint, tagClass_empty, tagClass_call] at this
        cases this
      · have := congrArg (fun p : SPt => tagClass p.tag) same
        simp only [SPt.of_plain caller', SymEdge.callPoint, tagClass_empty, tagClass_call] at this
        cases this
      · have eq := OnWalk.same (live_edge he).1 (live_edge hu).1 (x := e.callPoint)
          ⟨_, rfl, .inl rfl⟩ ⟨_, same, .inl rfl⟩
        rw [eq]
    rw [same_of_nodup_map (live_keys prm sp src f) e he u hu
      (Prod.ext source (one_edge prm sp src f he hu source dst))]
  · change (last e).1 = w.point at same
    have c := read_class hw
    rw [← same] at c
    rcases ea with eq | eq
    · rw [eq, SPt.of_plain (live_at prm sp src f he).2.2, tagClass_empty] at c; cases c
    · rw [eq, SymEdge.callPoint, tagClass_call] at c; cases c
  · change v.point = (last u).1 at same
    have c := read_class hv
    rw [same] at c
    rcases ub with eq | eq
    · rw [eq, SPt.of_plain (live_at prm sp src f hu).2.2, tagClass_empty] at c; cases c
    · rw [eq, SymEdge.callPoint, tagClass_call] at c; cases c
  · have eq := same_of_nodup_map (reads_unique entry) v hv w hw same
    subst w
    exact (Prod.mk.inj (va.symm.trans wb)).2


theorem back_includes (rs : List (EdgeLayout.Occurrence σ)) (p : SPt) (acts : List (Act σ)) :
    ∀ (seen : List SPt) (xs : List (SPt × List (Act σ))), p ∉ seen →
      (∀ y ∈ xs, output rs y.1 = p → y.2 = acts) →
      (∃ y ∈ xs, output rs y.1 = p) →
      (p, acts) ∈ backInputs rs seen xs
  | _, [], _, _, ⟨_, h, _⟩ => nomatch h
  | seen, (q, as) :: xs, fresh, agree, present => by
    have tail : ∀ y ∈ xs, output rs y.1 = p → y.2 = acts :=
      fun y hy => agree y (List.mem_cons_of_mem _ hy)
    rw [backInputs]
    by_cases hit : output rs q = p
    · have eq : as = acts := agree _ List.mem_cons_self hit
      subst as
      unfold output at hit
      cases prev : previousRead rs q with
      | none =>
        rw [prev] at hit
        exact List.mem_cons.mpr (.inl (Prod.ext hit.symm rfl))
      | some u =>
        rw [prev] at hit
        change u = p at hit
        subst u
        simp [fresh]
    · have rest : ∃ y ∈ xs, output rs y.1 = p := by
        obtain ⟨y, hy, eq⟩ := present
        exact ⟨y, (List.mem_cons.mp hy).resolve_left fun same => hit (by rw [same] at eq; exact eq), eq⟩
      cases prev : previousRead rs q with
      | none =>
        exact List.mem_cons_of_mem _ (back_includes rs p acts seen xs fresh tail rest)
      | some u =>
        have ne : p ≠ u := fun eq => hit (by simp [output, prev, eq])
        change (p, acts) ∈ (if seen.contains u then backInputs rs seen xs else
          (u, as) :: backInputs rs (u :: seen) xs)
        split
        · exact back_includes rs p acts seen xs fresh tail rest
        · exact List.mem_cons_of_mem _ (back_includes rs p acts (u :: seen) xs
            (by simp [fresh, ne]) tail rest)

/-- Header back inputs use the same normalization as terminal joins. -/
theorem back_mem {sig : EntrySig σ} (entry : sp.entry f = some sig)
    {e : SymEdge σ} (he : e ∈ liveEdges prm sp src f) {q : SPos} (passes : headerOf e.passed = some q)
    {settled part} (found : fnHeaderPart prm sp src f settled q = some part)
    (mem : (chainOf f (sp.localInvariant f) e).2.2.1 ∈ part.2.1.2) :
    edgeEnd prm sp src f e ∈ (nexts (fnReads prm sp src f) part.2.1).2 := by
  obtain ⟨_, _, _, _, _, _, _, each, _⟩ := headerPart_whole found
  refine back_includes _ _ _ [] part.2.1.2 (by simp) ?_ ⟨_, mem, rfl⟩
  intro y hy same
  obtain ⟨u, hu, headed, rfl⟩ := each _ hy
  exact end_agree entry hu he (header_dst hu he headed passes) same

end Kernel.DescribeProof.Formed
