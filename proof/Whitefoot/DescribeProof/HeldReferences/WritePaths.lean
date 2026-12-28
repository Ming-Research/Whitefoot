import Whitefoot.DescribeProof.HeldReferences.Continuation
import Whitefoot.RowActsStatements.Storage

/-!
# Paths from the selected root to the places of a write

The target identifies the enclosing root even for a saved range. The
alignment of the live places then recovers the type of each physical
step, independently of the operation that will write the element.
-/

namespace Kernel.DescribeProof.HeldReferences

open StateProof StateProof.Growing StateProof.Extend ReferencesSelect

variable {σ : StateSetting}

theorem write_target {S : State σ} {v : SValuation} {a : ArrivalAt σ}
    (laws : StateLaws σ) (wf : S.WellFormed = true) (cover : CoversUnder σ S a v)
    {A : Place → σ.Ty → Prop} (al : Alive σ S v a A) {ref : String}
    (valid : referenceValid S a v ref = true) (resolves : TemporaryResolves σ S v a ref)
    (known : S.placesKnown ref = true) {t : RefTarget}
    (one : (S.targetsOf S.nodes.length ref).filter (RefTarget.selected v (evalAll σ v S)) = [t])
    {h : Held} {ty : σ.Ty} (content : contentIn (evalAll σ v S) (S.canon ref) = some h)
    (typed : (S.tyOf (S.canon ref)).bind σ.referent = some ty) :
    targetAt σ S v a.store t h ty = true ∧
      ∀ x ∈ h.typedPlaces ty, Reached σ a.store A x.1 x.2 ∨ (Wordlike σ a.store A x.1 ∧ ReadOnly S t.root) := by
  obtain ⟨tr, ht, refers⟩ := Option.bind_eq_some_iff.1 typed
  have has := has_of_tyOf ht
  refine ⟨?_, reference_spots laws wf cover al has valid resolves known one content ht refers⟩
  by_cases empty : S.holdersOf ref = []
  · obtain ⟨tg, selected, at_, _⟩ := resolves empty h tr ty content ht refers
    obtain rfl : t = tg := (List.cons.inj (one.symm.trans selected)).1
    exact at_
  have tracked := tracked_ref laws wf cover al (referenceValid_held valid empty) empty
  obtain ⟨tg, selected, settled⟩ := tracked_name (canon_of_has wf has) tracked content ht refers known
  obtain rfl : t = tg := (List.cons.inj (one.symm.trans selected)).1
  exact settled.at_

theorem ordinary_write_paths {S : State σ} {v : SValuation} {a : ArrivalAt σ}
    (laws : StateLaws σ) (wf : S.WellFormed = true) (cover : CoversUnder σ S a v)
    {A : Place → σ.Ty → Prop} (al : Alive σ S v a A) {ref : String}
    (valid : referenceValid S a v ref = true) (resolves : TemporaryResolves σ S v a ref)
    (known : S.placesKnown ref = true) {t : RefTarget}
    (one : (S.targetsOf S.nodes.length ref).filter (RefTarget.selected v (evalAll σ v S)) = [t])
    {h : Held} {ty : σ.Ty} (content : contentIn (evalAll σ v S) (S.canon ref) = some h)
    (typed : (S.tyOf (S.canon ref)).bind σ.referent = some ty) (ordinary : S.formal? t.root = none) :
    ∀ x ∈ h.typedPlaces ty, ∃ u ∈ rootPlaces S a t.root, LedFrom σ a.store u.1 u.2 x.1 x.2 := by
  obtain ⟨target, spots⟩ := write_target laws wf cover al valid resolves known one content typed
  obtain ⟨p, ver, base, parent, hp, hr, _, ht, hb, way⟩ := targetAt_open target
  have stand := stand_of cover hp hr ht hb
  have place : a.place t.root = some p := by rw [← cover.2.1, hp]
  have spot := (al.root t.root ver p base (mem_of_lookup _ hr) ordinary place ht).2
  intro x hx
  refine ⟨(p, base), by simp [rootPlaces, hr, ht, ordinary, place], ?_⟩
  rcases spots x hx with reached | ⟨_, d, formal, _⟩
  · refine aligned_leads laws al.aligned spot reached ?_
    have inside : Inside S t p parent x.1 := by
      cases h with
      | owned _ => cases hx
      | ref q ks =>
        rw [List.mem_singleton.1 hx]
        exact way_inside stand way
      | range b es ks => exact (way.2.each x.1 (places_held hx)).2
    obtain ⟨y, mem, above⟩ := (inside_iff stand).1 inside
    have proj : S.projectionOf t.root = none := by unfold State.projectionOf; rw [ordinary]; rfl
    rw [proj] at hb
    obtain rfl : Held.ref p = parent := Option.some.inj hb
    rw [List.mem_singleton.1 mem] at above
    exact above
  · rw [ordinary] at formal
    cases formal

/-- The path clause of WritesLed for an ordinary target, from either
edge origin. Only the prefix before the write has to have run. -/
theorem ordinary_paths_on_edge {R : Reader} {src : SourceProgram} {m : Machine SourcePt}
    {prior : List (Machine SourcePt)} (env : Env) (start : EntryStart)
    (know : FormalsApart.RunsKnown R src) (accepts : R.Accepts src)
    (trace : ReadsTrace (R.setting src) (R.history src))
    (point : ∀ s (f : Frame SourcePt) inputs,
      R.Standing src m prior s f.readAct (SPt.of f.point) (R.reading src m prior s f) inputs →
      HoldsInState R src (fun S v a => ∃ A, Alive (R.setting src) S v a A)
        (SPt.of f.point) (R.reading src m prior s f) inputs)
    {s : StrandId} {f : Frame SourcePt} {ref ver : String} {path : SPath} {what : WriteKind}
    {S : State (R.setting src)} {a : ArrivalAt (R.setting src)} {held : SValuation → Prop}
    (edge : OnEdge R src m prior s f [.through ref path what ver] S a held)
    {v : SValuation} (given : held v) (cover : CoversUnder (R.setting src) S a v)
    (valid : referenceValid S a v ref = true) (resolves : TemporaryResolves (R.setting src) S v a ref)
    {t : RefTarget}
    (one : (S.targetsOf S.nodes.length ref).filter (RefTarget.selected v (evalAll (R.setting src) v S)) = [t])
    {h : Held} {ty : (R.setting src).Ty} (content : contentIn (evalAll (R.setting src) v S) (S.canon ref) = some h)
    (typed : (S.tyOf (S.canon ref)).bind (R.setting src).referent = some ty) (ordinary : S.formal? t.root = none) :
    ∀ x ∈ h.typedPlaces ty, ∃ u ∈ rootPlaces S a t.root, LedFrom (R.setting src) a.store u.1 u.2 x.1 x.2 := by
  obtain ⟨T, b, pre, post, inputs, listed, rfl, origin, taken⟩ := edge
  rw [List.append_assoc] at listed
  obtain ⟨wf, _, _, _, _, _, initial⟩ := edge_origin env start know accepts trace point listed origin
  obtain ⟨made, kept, _⟩ := transfer_kept know accepts listed
  obtain ⟨ok, tail⟩ := actsKept_append (xs := pre) kept
  have formed : (Act.through ref path what ver).formedIn (T.applyAll pre) = true := tail.1
  simp only [Act.formedIn, Bool.and_eq_true] at formed
  obtain ⟨A, al⟩ := transfer_alive know accepts (pre := pre) (post := [.through ref path what ver] ++ post)
    listed wf taken (fun u hu cv => (initial u hu cv).2.1) given cover
  exact ordinary_write_paths know.laws (kept_wf know.laws wf ok) cover al valid resolves formed.2 one
    content typed ordinary

end Kernel.DescribeProof.HeldReferences
