module

public import Whitefoot.ConcurrencyProof.JoinSiblingsApart
public import Whitefoot.ConcurrencyProof.MemberPlaceSources

/-! # Accesses judged where both are made do not overlap (#1753)

[PAR-1] judges two accesses with the facts each member establishes itself on
the way to its access. This file states what that judgment gives of the
machine: of two different members of a taken site, each run alone from the
launch, two accesses of which one writes do not overlap, unless they are
accumulating accesses of one of the site's cells. Each run is one member's
alone, so what a member before it does is no premise. That an interleaving
of the members makes only such accesses is `ChapterTwelveRaceFree`'s, which
stays open; `PermissionSeparates` (`Separation.lean`) separates the accesses
of an interleaving from the cover of its own trace, and
`Fixtures/SoloMembers.lean` shows that step for members apart from the
machine.
-/

@[expose] public section


namespace Kernel

-- spec PAR-1 05ed2fa8ed9332c8
-- spec PAR-2 002efe7ba637d7e3
/-- Two accesses of two different members of a taken site, each made by its
member run alone from the site's launch, one of them a write, do not overlap,
where no cell of the site covers both and neither lies in the value of a
frozen object. The member's obligations give the
cover of each access, the site's permission the disjointness of the views'
places, and the derivation's soundness that of the places themselves. -/
def SoloAccessesApart : Prop :=
  ∀ (C P Q : Type) [Code C P] (c : C) (env : Env) (J : Judges Q) (V : Views Q) (den : Denotes Q)
    (m : Machine P),
    SeparationSound J V den → PositionReadsApart J V den → ObligationsSound c J V den env m →
    PermittedChoice J V env →
    SitesFaithfulIn c J V den env m →
    ∀ (b : MemberSite P) (z w : StrandId) (k l : MemberKey) (u v : Machine P),
      b.Occurs c env m → b.Starts z k → b.Starts w l → k.index ≠ l.index →
      StepsAlone c env.solo z (fun _ => True) b.start u →
      StepsAlone c env.solo w (fun _ => True) b.start v →
      ∀ (i j : Nat) (e e' : Event) (a d : Access), u.trace[i]? = some e → v.trace[j]? = some e' →
        z <+: e.origin → w <+: e'.origin → e.kind = .access a → e'.kind = .access d →
        u.objectReleaseAt i = false → v.objectReleaseAt j = false →
        (a.writes = true ∨ d.writes = true) →
        (∀ cl ∈ b.cells, ¬ (cl.places.covers a.place = true ∧ cl.places.covers d.place = true)) →
        a.place.root.isFrozen = false → d.place.overlaps a.place = false

/-- An access a direct child makes in its run alone is covered by the
child's view. -/
private theorem soloCover {C P Q : Type} [Code C P] {c : C} {env : Env} {J : Judges Q}
    {V : Views Q} {den : Denotes Q} {m : Machine P} (obligations : ObligationsSound c J V den env m)
    (permitted : PermittedChoice J V env) (sites : SitesFaithfulIn c J V den env m)
    {b : MemberSite P} {z : StrandId} {k : MemberKey} {u : Machine P}
    (launch : b.Occurs c env m) (starts : b.Starts z k)
    (run : StepsAlone c env.solo z (fun _ => True) b.start u)
    {i : Nat} {e : Event} {a : Access} (record : u.trace[i]? = some e) (origin : z <+: e.origin)
    (kind : e.kind = .access a) (rel : u.objectReleaseAt i = false) :
    AccessCovered V den u z k a := by
  have proved := JoinSiblingsApart.provedAt sites permitted launch starts
  have birth : MemberStart c env m z k b.start := by
    obtain ⟨path, _, _, _, _, _, _, step, rest⟩ := launch
    exact ⟨b.before, b.starter.id, path, step, rest, starts.2.2.2.2.2.1, starts.2.2.2.2.2.2,
      starts.2.2.1⟩
  have cover := (obligations z k b.start birth proved u run).2.2.2.1 i e a record origin kind rel
  exact cover z k (PlaceSource.soloMembers launch starts run _ starts.2.2.2.2.2.2) starts.2.2.1
    ⟨[], List.append_nil z⟩

theorem soloAccessesApart : SoloAccessesApart := by
  intro C P Q _ c env J V den m separation positions obligations permitted sites b z w k l u v launch left
    right ne runL runR i j e e' a d recL recR origL origR kindL kindR relL relR writing noPair plain
  exact JoinSiblingsApart.viewsApart separation positions sites permitted launch left right ne
    (PlaceSource.soloMembers launch left runL _ right.2.2.2.2.2.2)
    (PlaceSource.soloMembers launch right runR _ left.2.2.2.2.2.2)
    (soloCover obligations permitted sites launch left runL recL origL kindL relL)
    (soloCover obligations permitted sites launch right runR recR origR kindR relR)
    writing (fun _ => noPair) plain

end Kernel
