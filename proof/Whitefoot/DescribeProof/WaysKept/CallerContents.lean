import Whitefoot.DescribeProof.WaysKept.Occupancy
import Whitefoot.DescribeProof.HeldReferences.Alive

/-!
# Contents of the caller's surviving references [REF-2, TYPE-12]

Only a write covering the target lets us read the entire value from
the callee's end store. A change confined to descendants leaves the
head in place. For a range the distinction is made per element.
-/

namespace Kernel.WaysKept

open DescribeProof DescribeProof.Formed StateProof.Extend

/-- Apply the properness of a passed argument at one physical target.
For a range this uses the element type, never the range's own type. -/
theorem proper_at {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram}
    {env : Env} {start : EntryStart} {received : start.Formed}
    (h : DescribePremises w permits src env start received)
    {s : Store} {rty el : (R.setting src).Ty} {arg : Held} {p : Place}
    (proper : ReferentProper w src s rty arg) (mem : (p, el) ∈ arg.typedPlaces rty)
    {t : R.BodyTy} (own : R.ownType src el = some t) {b : Owned} (at_ : ownedAt s p = some b)
    (fit : holdsFitExcept (R.cells src) s t p [] = true) : (R.setting src).typed b el = true := by
  have shape : fitsTy (R.cells src) t b = true := by
    unfold ownedAt at at_
    cases found : s.get? p with
    | none => simp [found] at at_
    | some y =>
      cases y with
      | owned u =>
        simp only [found, Option.some.injEq] at at_
        subst u
        simpa [holdsFitExcept, found, exemptUnder, fitsTyExcept, fitsTy] using fit
      | ref => simp [found] at at_
      | range => simp [found] at at_
  rw [h.typed el t own b, shape, Bool.true_and]
  cases arg with
  | owned => cases mem
  | ref q ks =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp mem)
    exact proper.1 _ ks rfl b t at_ own shape
  | range base es ks =>
    obtain ⟨u, hu, listed⟩ := List.mem_flatMap.mp mem
    obtain ⟨q, hq, eq⟩ := List.mem_map.mp listed
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    exact proper.2 base es ks rfl _ (Option.mem_toList.mp hu) _ hq b t at_ own shape

section Parameters

variable {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram}
  {env : Env} {start : EntryStart} {received : start.Formed}

/-- Each place of the selection has both an ownership type and a value
of the corresponding state type. -/
theorem selection_typed (h : DescribePremises w permits src env start received)
    {rty : (R.setting src).Ty} {t : R.BodyTy} {s : Store} {arg : Held}
    (own : R.ownType src rty = some t) (proper : ReferentProper w src s rty arg)
    (fits : selFitsExcept (R.cells src) s [] t arg.sel? = true)
    {p : Place} {el : (R.setting src).Ty} (mem : (p, el) ∈ arg.typedPlaces rty) :
    ∃ u b, R.ownType src el = some u ∧ ownedAt s p = some b ∧ (R.setting src).typed b el = true := by
  suffices one : ∃ u, R.ownType src el = some u ∧ holdsFitExcept (R.cells src) s u p [] = true by
    obtain ⟨u, type, fit⟩ := one
    obtain ⟨b, at_⟩ := EntriesTyped.occupied fit
    have here : ownedAt s p = some b := by unfold ownedAt; rw [at_]
    exact ⟨u, b, type, here, proper_at h proper mem type here fit⟩
  cases arg with
  | owned => cases mem
  | ref q ks =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp mem)
    exact ⟨t, own, fits⟩
  | range base es ks =>
    obtain ⟨u, hu, listed⟩ := List.mem_flatMap.mp mem
    obtain ⟨q, hq, eq⟩ := List.mem_map.mp listed
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
    obtain ⟨e, type, elem⟩ := h.types.elements rty _ t own (Option.mem_toList.mp hu)
    simp only [Held.sel?, selFitsExcept] at fits
    split at fits
    · rename_i e' found
      obtain rfl : e' = e := Option.some.inj ((rangeElem_eq found).symm.trans elem)
      exact ⟨_, type, List.all_eq_true.mp fits _ hq⟩
    · cases fits

/-- A parameter the row writes through has typed targets at the end
of the body, including when the contract never reads that parameter. -/
theorem written_at_end (h : DescribePremises w permits src env start received)
    (code : CodeFormed (R.setting src) (R.symbolic src) (R.derives src))
    (free : RaceFreeRuns (R.started src start received) env) {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    (ex : Execution (R.started src start received) env (m :: prior))
    (direct : ∀ k l, (k :: l) <:+ prior → CallWrites.Direct (R.started src start received) env k)
    {s : StrandId} {act : ActId}
    {made : Machine SourcePt} {earlier : List (Machine SourcePt)} {g : Frame SourcePt} {strand : Strand SourcePt}
    {store : Store} {events : List RowEvent} {entry resume : SourcePt} {passed : List (String × Held)}
    {dests : List Place}
    (row : CallRow R src prior s act made earlier g strand store events (.call entry passed dests resume))
    {q : SPt} {before after : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
    {st : State (R.setting src)}
    (into : SymCode.into (R.symbolic src) q = .continuation (SPt.of g.point) before info after)
    (state : R.stateAt src (SPt.of g.point) = some st) {k : Frame SourcePt} {rs : List Owned}
    {atEnd : Machine SourcePt} (ends : CalleeEnds R src prior s g.act earlier k rs atEnd)
    {x : String} {region : RowRegion} (writes : (x, region) ∈ (R.setting src).rowWrites info.callee)
    {ty : (R.setting src).Ty} (param : (x, ty) ∈ info.ctx.params)
    {rty : (R.setting src).Ty} (referent : (R.setting src).referent ty = some rty) {v : Held}
    (given : (x, v) ∈ passed) {p : Place} {el : (R.setting src).Ty} (mem : (p, el) ∈ v.typedPlaces rty) :
    ∃ u b, R.ownType src el = some u ∧ ownedAt atEnd.store p = some b ∧ (R.setting src).typed b el = true := by
  obtain ⟨valid, _, t, _, own, _, fits⟩ :=
    ClauseReads.compared_passed h code free ex direct row into state ends (.inl ⟨region, writes⟩) param referent given
  have proper := (h.proper free m prior ex s act made earlier g strand store events entry passed dests
    resume row q before info after into x ty rty v param referent given).2 k rs atEnd ends valid
  exact selection_typed h own proper fits.atEnd mem

end Parameters

variable {σ : StateSetting} {st : State σ} {info : CallInfo σ} {v : SValuation} {a a' : ArrivalAt σ}
  {params sent : List (RootEntry σ.toRelSetting)} {result : RootEntry σ.toRelSetting}

/-- The obligations for a changed target, with the argument identified
from the valuation that gave the actual list passed to the machine. -/
theorem returned_referent (laws : StateLaws σ) (wf : WF st) (formed : info.formedIn st = true)
    (returned : CallReturned σ st info v a a' params result) (args : ReturnArgs σ st info v sent)
    {last : Store} (written : ∀ x ∈ callPlaces σ st info v a.store, a'.store.get? x.2 = last.get? x.2)
    {held : Held} {ty : σ.Ty}
    (present : ∀ q ∈ heldPlaces held, (ownedAt a.store q).isSome = true → (ownedAt a'.store q).isSome = true)
    (whole : ∀ q el, (q, el) ∈ held.typedPlaces ty → ∀ c d, ownedAt a.store q = some c →
      σ.typed c el = true → c ≠ d → ownedAt last q = some d →
      ∀ e ∈ sent, ∀ row, (e.name, row) ∈ σ.rowWrites info.callee →
      ∀ p ∈ heldPlaces e.held, p.covers q = true → σ.typed d el = true)
    (part : ∀ q el, (q, el) ∈ held.typedPlaces ty → ∀ c d, ownedAt a.store q = some c →
      σ.typed c el = true → c ≠ d → ownedAt a'.store q = some d →
      RowKept.SameHead (a.store.get? q) (a'.store.get? q) →
      ∀ x ∈ callPlaces σ st info v a.store, q.covers x.2 = true → q ≠ x.2 →
      ∀ e ∈ sent, ∀ row, (e.name, row) ∈ σ.rowWrites info.callee →
      ∀ p ∈ heldPlaces e.held, p.covers x.2 = true → σ.typed d el = true)
    (there : ReferentThere σ a.store ty held) : ReferentThere σ a'.store ty held := by
  refine referent_moves ?_ there
  intro q el mem c left typed
  obtain ⟨d, right⟩ := Option.isSome_iff_exists.mp
    (present q (HeldReferences.places_held mem) (Option.isSome_iff_exists.mpr ⟨c, left⟩))
  refine ⟨d, right, ?_⟩
  by_cases eq : c = d
  · subst d
    exact typed
  have old : σ.typed c el = true := (Bool.and_eq_true_iff.mp typed).2
  suffices fits : σ.typed d el = true from
    Bool.and_eq_true_iff.mpr ⟨StateProof.inTypeRange_of_typed laws fits, fits⟩
  by_cases hit : ∃ x ∈ callPlaces σ st info v a.store, x.2.covers q = true
  · obtain ⟨⟨name, z⟩, hz, over⟩ := hit
    obtain ⟨e, he, row, write, p, hp, above⟩ := written_argument wf formed args hz
    unfold ownedAt at right
    rw [get_below (written _ hz) over] at right
    exact whole q el mem c d left old eq right e he row write p hp (ov_covers_trans above over)
  have off : ∀ x ∈ callPlaces σ st info v a.store, x.2.covers q = false :=
    fun x hx => Bool.eq_false_iff.mpr fun over => hit ⟨x, hx, over⟩
  by_cases below : ∃ x ∈ callPlaces σ st info v a.store, q.covers x.2 = true
  · obtain ⟨⟨name, z⟩, hz, over⟩ := below
    obtain ⟨e, he, row, write, p, hp, above⟩ := written_argument wf formed args hz
    exact part q el mem c d left old eq right (head_unwritten returned off) _ hz over
      (fun same => hit ⟨_, hz, by rw [← same]; exact ov_covers_refl _⟩) e he row write p hp above
  have unchanged := held_unwritten (p := q) returned fun x hx => by
    have no := Bool.eq_false_iff.mpr (show ¬ q.covers x.2 = true from fun over => below ⟨x, hx, over⟩)
    simp only [Place.overlaps, off x hx, no, Bool.or_self]
  unfold ownedAt at right
  rw [unchanged] at right
  exact absurd (Option.some.inj (left.symm.trans right)) eq

end Kernel.WaysKept
