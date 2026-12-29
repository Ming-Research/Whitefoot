import Whitefoot.DescribeProof.Forms.ReadOrder
import Whitefoot.DescribeProof.ClauseReads.RootsToward

/-! # Following a shared read back to its incoming edges -/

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
    rw [list] at row
    rcases List.mem_append.mp row with h | h
    · cases List.mem_singleton.mp h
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
        (beq_iff_eq.mp (List.find?_some (p := fun t => t.point == r.point) h)))
  cases h : rs.find? (·.key == a.key) with
  | none => exact absurd (beq_self_eq_true _) (List.find?_eq_none.mp h a ha)
  | some b =>
    have all : ∀ u ∈ rs, u.key = a.key → output rs u.point = b.point := by
      intro u hu key
      simp only [output, previousRead, self u hu, Option.map_some, key, h, Option.getD_some]
    exact ⟨b, List.mem_of_find?_eq_some h,
      beq_iff_eq.mp (List.find?_some (p := fun t => t.key == a.key) h), all a ha rfl, all⟩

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

end Kernel.DescribeProof.Formed
