import Fixtures.FrozenBorrow
import Whitefoot.ConcurrencyProof.HolderOrder
import Whitefoot.OwnProofs.Overlap

/-! # A retained path and a real writer [EXEC-4, PAR-1]

The path in a view need not have a read event in the borrowed step.
The writer has an event and supplies the exclusion of accumulation cells.
-/

namespace Kernel.FrozenBorrow.Order

open HandleOrder

variable {C P Q : Type} [Code C P] {c : C} {env : Env} {J : Judges Q}
  {V : Views Q} {den : Denotes Q} {m n : Machine P} {i j : Nat} {e d : Event}
  {w : Access} {p : Place}

/-- The prefix in each enclosing view can differ. In particular it need
not be the binding the reader uses to look up the reference. -/
def Listed (V : Views Q) (den : Denotes Q) (m : Machine P) (origin : StrandId) (p : Place) : Prop :=
  ∀ z k, (z, k) ∈ m.members → k.taken = true → z <+: origin →
    ∃ a, AccessCovered V den m z k a ∧ a.place.covers p = true

structure Facts (c : C) (env : Env) (J : Judges Q) (V : Views Q) (den : Denotes Q)
    (m : Machine P) : Prop where
  reach : Reaches c env (Machine.start c) m
  sound : SeparationSound J V den
  positions : PositionReadsApart J V den
  sites : SitesFaithfulIn c J V den env m
  permitted : PermittedChoice J V env
  names : CopiesUnnamedIn c env m

/-- Compare a real write with a path in a sibling's view. Only the writer
needs coverage as a trace event. -/
theorem sibling (f : Facts c env J V den m) {origin : StrandId}
    (listed : Listed V den m origin p) (hd : m.trace[j]? = some d)
    (kind : d.kind = .access w) (write : w.writes = true) (program : m.objectReleaseAt j = false)
    (actual : EnclosingCover V den m d.origin w) (apart : Apart m origin d.origin) :
    w.place.covers p = false := by
  obtain ⟨k, l, ⟨y, pre, mem⟩, ⟨z, sub, other⟩, tk, tl, org, site, ne⟩ := apart
  obtain ⟨_, launch, left, right⟩ :=
    LaunchAccesses.sharedLaunch f.reach other mem tl tk org.symm site.symm
  obtain ⟨a, cov, over⟩ := listed y k mem tk pre
  have far := LaunchAccesses.accessFar f.sites f.permitted f.names launch left hd kind sub program
  have sep := JoinSiblingsApart.viewsApart f.sound f.positions f.sites f.permitted launch
    left right ne.symm mem other (actual z l other tl sub) cov (.inl write)
    (fun own cl hc both => far.resolve_left own cl hc both.1)
  cases h : w.place.covers p with
  | false => rfl
  | true =>
    have bad := ov_apart_of_covers sep over h
    simp [Place.overlaps, ov_covers_refl] at bad

/-- Either order of a placement write and a use is decided by their
indices once the holder and writer are in the same context and the
retaining path is covered. -/
theorem ordered (f : Facts c env J V den m)
    (he : m.trace[i]? = some e) (use : e.kind.isUse = true)
    (listed : Listed V den m e.origin p) (hd : m.trace[j]? = some d)
    (kind : d.kind = .access w) (write : w.writes = true) (program : m.objectReleaseAt j = false)
    (actual : EnclosingCover V den m d.origin w) (covers : w.place.covers p = true)
    (home : ∀ x, x ≠ [] → IsContext m x → (x <+: e.strand ↔ x <+: d.strand)) :
    (i < j → HappensBefore m.trace i j) ∧ (j < i → HappensBefore m.trace j i) := by
  have no : ¬ Apart m e.origin d.origin := fun apart =>
    Bool.noConfusion (covers.symm.trans (sibling f listed hd kind write program actual apart))
  constructor
  · intro lt
    rcases strandsOrdered C P c env m f.reach i j e d lt he hd use (use_of_access kind) with
      h | ⟨x, ne, ctx, cut⟩ | apart
    · exact h
    · exact absurd (home x ne ctx) cut
    · exact absurd apart no
  · intro lt
    rcases strandsOrdered C P c env m f.reach j i d e lt hd he (use_of_access kind) use with
      h | ⟨x, ne, ctx, cut⟩ | ⟨k, l, left, right, tk, tl, org, site, ne⟩
    · exact h
    · exact absurd (home x ne ctx).symm cut
    · exact (no ⟨l, k, right, left, tl, tk, org.symm, site.symm, ne.symm⟩).elim

/-- The write case of the first take reaches the existing transfer
judgment, even when the endpoint is not known to be race free. -/
theorem firstWrite {src : StepSource} (reach : Reaches c env (Machine.start c) m)
    (step : stepAt c env m src = some n) (f : Facts c env J V den n)
    (he : m.trace[i]? = some e) (use : e.kind.isUse = true)
    (listed : Listed V den n e.origin p) (low : m.trace.size ≤ j) (hd : n.trace[j]? = some d)
    (kind : d.kind = .access w) (write : w.writes = true) (program : n.objectReleaseAt j = false)
    (actual : EnclosingCover V den n d.origin w) (covers : w.place.covers p = true)
    (home : ∀ x, x ≠ [] → IsContext n x → (x <+: e.strand ↔ x <+: d.strand)) :
    HolderOrder.Comes m n i := by
  have pre := prefix_of_reaches reach (Reaches.step _ _ _ _ step (.refl _))
  have old := StrandTrace.inside he
  have before := (ordered f (at_longer pre he) use listed hd kind write program actual covers home).1
    (Nat.lt_of_lt_of_le old low)
  obtain ⟨k, lead, hb⟩ := HolderOrder.lead_before reach step old low hd (use_of_access kind)
    (fun _ eq => by rw [kind] at eq; cases eq) before
  exact .inl ⟨k, lead, .inr hb⟩

end Kernel.FrozenBorrow.Order

namespace RowPlaces.Frozen

open Kernel

/-- Event projections only. No permission or execution is asserted for
the sibling that consumes the retaining handle. -/
private def forkEvents : Array Event :=
  #[event param, ⟨[], .start [0], [], false⟩, ⟨[], .start [1], [], false⟩,
    ⟨[0], .access incoming, [0], false⟩, ⟨[0], .access value, [0], false⟩]

private def siblingTake := forkEvents.push { take "k" with strand := [1], origin := [1] }
private def joinedTake := (forkEvents.push ⟨[], .join [0], [], false⟩).push (take "k")

theorem delayed :
    HappensBefore siblingTake 0 4 ∧ HappensBefore siblingTake 0 5 ∧
    ¬ HappensBefore siblingTake 4 5 ∧ ¬ HappensBefore siblingTake 5 4 ∧
    HappensBefore joinedTake 4 6 := by
  unfold HappensBefore
  decide +kernel

end RowPlaces.Frozen
