module

public import Whitefoot.HeaderPaths
public import Whitefoot.StateProof.Header.SummaryInputs
public import Whitefoot.StateProof.Identities

/-! # The reference carried to this visit of a loop header (REF-1, STATE-5) -/

@[expose] public section


namespace Kernel.HeaderPaths

open StateProof StateProof.HeaderArrived StateProof.HeaderSummary StateProof.Iterations

variable {σ : StateSetting} {E I : State σ} {h : HeaderInfo} {nexts : List (State σ)}
  {a0 a : ArrivalAt σ} {v0 v w w₀ : SValuation} {r : String} {ls : List HeaderLoc}

/-- Recover the entering or continuing input of this arrival. The source
judgment of the edge supplies the cover check of the input. -/
theorem arrived (ha : ArrivesAtHeader σ E h nexts I a v) (hd : h.describesInput I = true) :
    ∃ a0 v0, Arrived E I h nexts a0 a v0 v (h.atArrival E I a v (h.indexValues I v)) := by
  obtain ⟨laws, wf, next, formed, kept, arr⟩ := ha
  have parts := headerParts_of laws formed
  obtain ⟨first, u, F⟩ := fromFirst (fun e he x hx => (parts.params e he x hx).1) arr
  refine ⟨first, u, laws, wf, formed, kept, headerArrival_source arr,
    sharesRoots_of wf next parts arr, ?_, headerArrival_covers arr, F, hd, rfl⟩
  intro x ev ty root type
  rcases headerArrival_source arr with rfl | mem
  · exact ⟨ev, root, type⟩
  · obtain ⟨ver, ty1, ty2, h1, h2, h3, same⟩ :=
      (headerFormed_of formed).incoming _ mem x ev (mem_of_lookup _ root)
    obtain rfl := Option.some.inj (type.symm.trans h2)
    exact ⟨ver, h1, by rw [h3, laws.same_ty _ _ same]⟩

/-- The same published valuation works for all holders. -/
theorem covered (ha : ArrivesAtHeader σ E h nexts I a v) (A : Arrived E I h nexts a0 a v0 v w₀)
    (K : InputSelects I a v) (led : HeaderLed σ E I h v a) (named : HeaderPlaced σ E I h v a) :
    CoversUnder σ (headerSummaries E h) a w₀ ∧ HeaderInputs σ E h a v w₀ ∧ SummaryFrom σ E I h v w₀ a := by
  obtain ⟨inputs, from_, evidence⟩ :=
    summaryEvidence_at headerExtends ha _ (summaryHolds_atArrival A K led named)
  rw [A.values]
  exact ⟨summaryCoverage headerExtends headerIterationsKept ha inputs evidence, inputs, from_⟩

/-- The live choice depends on the incoming root, even when two parameters
point at the same storage. Other recorded values of w need not be those of w₀. -/
theorem sameSelection (A : Arrived E I h nexts a0 a v0 v w₀)
    (from_ : SummaryFrom σ E I h v w a) (hr : (r, ls) ∈ h.summaries) :
    let S := headerSummaries E h
    let ts := S.targetsOf S.nodes.length (h.summaryName r)
    ts.filter (RefTarget.selected w (evalAll σ w S)) =
      ts.filter (RefTarget.selected w₀ (evalAll σ w₀ S)) := by
  dsimp only
  rw [A.summary_targets hr]
  obtain ⟨ty, hty⟩ := (A.ok.typed r ls hr).1
  apply List.filter_congr
  intro t ht
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 ht
  have hx : h.choiceName r l.root l.numbered ∈ h.choiceNames r ls := List.mem_map.2 ⟨l, hl, rfl⟩
  rw [Arrived.target_selected, Arrived.target_selected, A.choice_content hr hl hty,
    own_content A.wfS w ((summariesShape A.ok).choices r ls hr _ hx ty hty),
    from_.2 r ls hr _ hx, withSummaries_choice A.ok.apart hr hl]

/-- An ended reference in a listed summary is still stored, but selects nothing. -/
theorem ended (A : Arrived E I h nexts a0 a v0 v w₀) (from_ : SummaryFrom σ E I h v w a)
    (hr : (r, ls) ∈ h.summaries) {p : Place} (hp : a.place r = some p)
    (invalid : σ.refValid a.history p.root = false) :
    let S := headerSummaries E h
    (∃ x, a.store.get? p = some x ∧ contentIn (evalAll σ w S) (h.summaryName r) = some x) ∧
      (S.targetsOf S.nodes.length (h.summaryName r)).filter (RefTarget.selected w (evalAll σ w S)) = [] := by
  obtain ⟨q, x, hq, hx, hc⟩ := summary_stored from_.1 hr
  obtain rfl := Option.some.inj (hq.symm.trans hp)
  refine ⟨⟨x, hx, hc⟩, ?_⟩
  rw [sameSelection A from_ hr, A.summary_targets hr]
  obtain ⟨ty, hty⟩ := (A.ok.typed r ls hr).1
  refine List.filter_eq_nil_iff.2 fun t ht => ?_
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 ht
  rw [Arrived.target_selected, A.choice_content hr hl hty, hp]
  simp [invalid]

variable {T : Type} [DecidableEq T] {tc : TypeCells T} {own : σ.Ty → Option T}
  {b : Body T} {pr : Nat → Query T → Bool} {j : Nat} {heads : Nat → Option String}
  {input : AState T} {g : Holder T} {act : ActId}

open SavedPaths HeaderBinder

/-- Values of the indices recorded above a saved tail, or along the whole
plain path. The incoming path may continue past the last recorded index. -/
def Recorded (I S : State σ) (v w : SValuation) (incoming published : RefTarget) : Prop :=
  ∀ x y, (x, y) ∈ published.path.subscripts.zip incoming.path.subscripts →
    ∃ z, contentIn (evalAll σ v I) y = some (.owned (.int 64 false z)) ∧
      typedHeld σ (.owned (.int 64 false z)) (σ.int 64 false) = true ∧
      contentIn (evalAll σ w S) x = some (.owned (.int 64 false z))

/-- Selection in an arbitrary covered valuation w, paired with the values
given by the incoming edge at w₀. No equality between their indices is needed. -/
theorem selected (read : Reading tc own b pr j heads E I h input)
    (A : Arrived E I h nexts a0 a v0 v w₀) (K : InputSelects I a v)
    (from_ : SummaryFrom σ E I h v w a)
    (mem : g ∈ input.holders) (req : required (reboundAt b j) g = true)
    (hp : a.place g.name = some (Place.binding act g.name))
    (valid : σ.refValid a.history (Place.binding act g.name).root = true) :
    let S := headerSummaries E h
    ∃ ls d t x ty loc, (g.name, ls) ∈ h.summaries ∧ d ∈ ls ∧
      incomingTargets I v g.name = [t] ∧ d.describes t = true ∧ d.root = t.root ∧
      loc ∈ g.targets ∧ Matches tc own S j g.name d loc ∧
      a.store.get? (Place.binding act g.name) = some x ∧
      contentIn (evalAll σ w S) (h.choiceName g.name d.root d.numbered) = some x ∧
      (let u := h.target (headerBases E h) g.name d
       (S.targetsOf S.nodes.length (h.summaryName g.name)).filter (RefTarget.selected w (evalAll σ w S)) = [u] ∧
       targetAt σ S w a.store u x ty = true ∧ Recorded I S v w₀ t u) := by
  obtain ⟨ls, hr⟩ := entry read.present mem req
  obtain ⟨rty, hty, _⟩ := (summariesShape A.ok).done g.name ls hr
  have href := A.ok.referent g.name ls hr
  rw [hty] at href
  obtain ⟨ty, href⟩ := Option.isSome_iff_exists.1 href
  have href : σ.referent rty = some ty := href
  obtain ⟨ev, hev, hevty⟩ := version_of_type hty
  obtain ⟨ver, hv, hverty⟩ := A.roots g.name ev rty hev hevty
  have nonformal := (formal_known A.wf A.shares.wf A.shares.known g.name).trans (A.ok.typed g.name ls hr).2
  obtain ⟨p, hpl, hstore, typed⟩ := plain_agrees A.covers nonformal hv
  obtain rfl := Option.some.inj (hp.symm.trans hpl)
  obtain ⟨known, reads, described⟩ := A.described hr hv
  obtain ⟨x, hx⟩ := K.held g.name ver rty hv hverty (by rw [href]; rfl) known
  have stored := hstore.trans hx
  have range := inTypeRange_of_typedHeld (typed x rty stored hverty)
  have source := K.live g.name ver _ x rty ty hv hp valid hx hverty href known reads
  obtain ⟨t, sel, hat⟩ := source.source
  have hm : t ∈ (I.targetsOf I.nodes.length ver).filter (RefTarget.selected v (evalAll σ v I)) :=
    sel.symm ▸ List.mem_singleton_self _
  have one := incoming_one hv sel
  obtain ⟨d, hd, desc, _, number⟩ := described t (List.mem_filter.1 hm).1
  have root := (described_path (i := fun _ => none) (j := fun _ => none) desc
    (nameBase h g.name d.root) fun _ _ _ => rfl).1
  obtain ⟨loc, hl, matched⟩ := read.paths g mem req ls hr ver hv t (List.mem_filter.1 hm).1 d hd desc
  have picked := (sameSelection A from_ hr).trans (A.one_chosen hr hd hty hv hp valid hx range one root number).2
  obtain ⟨y, u, ty', hy, _, leads, pick, ⟨key, keyEq, content⟩, _⟩ :=
    Identities.selected_target from_.1 hr hp valid
  obtain rfl := Option.some.inj (stored.symm.trans hy)
  obtain rfl := List.cons.inj (picked.symm.trans pick) |>.1
  have eq : h.choiceName g.name d.root d.numbered = key := Option.some.inj keyEq
  subst key
  exact ⟨ls, d, t, x, ty', loc, hr, hd, one, desc, root, hl, matched, stored, content, picked, leads,
    fun _ _ pair => A.subscript_values hr hd one root (source.counted t hm hat) pair⟩

end Kernel.HeaderPaths
