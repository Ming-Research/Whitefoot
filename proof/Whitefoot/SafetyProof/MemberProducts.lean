module

public import Whitefoot.SafetyProof.MemberPoints
public import Whitefoot.SiteRunProducts

/-!
# The products of an accepted member are made by formed transfers [PRF-1, PAR-1]

That the products a member's table saves hold along its runs asks that each
transfer of the table is formed (`TableFormed`). The judgment of the member gives
it at the member's own points and what `LaunchFormed` says gives it at the points
before them (`member_formed`).

It takes that each operation's act has the type of its result (`PointResults`).
The judgment states no such thing: it is how the source types an act.
-/

@[expose] public section


namespace Kernel.SiteEdges

open StateProof StateProof.SourceEdges StateProof.Extend DescribeProof.Formed SiteSteps SiteProductProof

variable {src : Source} {c : SrcCode (siteStateSetting src)} {derive : SiteState src → Obligation → Bool}
  {D : SPt → Prop}

/-- A judged point comes from judged points by formed edges. -/
theorem PointFormed.edges {look : SPt → Option (SiteState src)} {into : Into (siteStateSetting src) SPt}
    (h : PointFormed look D into) {p : SPt} {acts : List (Act (siteStateSetting src))} (mem : (p, acts) ∈ into.edges) :
    D p ∧ ∀ s, look p = some s → EdgeFormed s acts := by
  cases into with
  | entry sig => cases mem
  | join j fork inputs => exact h.1 (p, acts) mem
  | step q as =>
    cases List.mem_singleton.mp mem
    exact h
  | invariant q as inv site =>
    cases List.mem_singleton.mp mem
    exact h
  | header q as info =>
    cases List.mem_singleton.mp mem
    exact ⟨h.1, fun s look => (h.2 s look).1⟩
  | continuation q before info after =>
    cases List.mem_singleton.mp mem
    exact ⟨h.1, fun s look => (h.2 s look).1⟩

private theorem edge_batch {into : Into (siteStateSetting src) SPt} (h : TransferActs Shaped into) {p : SPt}
    {acts : List (Act (siteStateSetting src))} (mem : (p, acts) ∈ into.edges) : Batch acts := by
  cases into with
  | entry sig => cases mem
  | join j fork inputs => exact h (p, acts) mem
  | continuation q before info after =>
    cases List.mem_singleton.mp mem
    exact fun act inside => h act (List.mem_append_left _ inside)
  | step q as =>
    cases List.mem_singleton.mp mem
    exact h
  | invariant q as inv site =>
    cases List.mem_singleton.mp mem
    exact h
  | header q as info =>
    cases List.mem_singleton.mp mem
    exact h

/-- The operations read the same types where the site takes them as in the
ordinary states. -/
theorem results_fit {st : SiteState src} {acts : List (Act (siteStateSetting src))} (edge : EdgeFormed st acts)
    (batch : Batch acts) (typed : ResultsTyped st acts) : RowsFit st acts := by
  intro before name r args ty after eq occ row rt read selected loud
  subst eq
  have differ := (edge_differ (EdgeFormed.first edge) (fun act mem => batch act (List.mem_append_left _ mem))
    (.refl _)).2
  rw [reads_alike differ] at read
  exact typed before name r args ty after occ row rt rfl read selected loud

/-- At the points judged each operation's act has the type of its result, on an
edge into the point and after a call. -/
structure PointResults (c : SrcCode (siteStateSetting src)) (derive : SiteState src → Obligation → Bool)
    (D : SPt → Prop) : Prop where
  edge : ∀ q ∈ c.order, D q → ∀ p acts st, (p, acts) ∈ (SymCode.into c q : Into (siteStateSetting src) SPt).edges →
    (siteStatesOf c derive).lookup p = some st → ResultsTyped st acts
  called : ∀ q ∈ c.order, D q → ∀ p before info after st, SymCode.into c q = .continuation p before info after →
    (siteStatesOf c derive).lookup p = some st → ResultsTyped (callContinuation _ (siteActs st before) info) after

/-- **The transfers into judged points are formed.** -/
theorem table_formed (laws : StateLaws (siteStateSetting src)) (named : NamedCode c) (F : PointsFormed c derive D)
    (results : PointResults c derive D) : TableFormed c derive fun p => D p ∧ p ∈ c.order where
  wf := fun _ here _ look => (siteTable_wf laws named F (siteTable_some.2 ⟨here.1, look⟩)).wellFormed
  edge := fun q here p acts mem st look => by
    obtain ⟨from_, formed⟩ := (F.each q here.2 here.1).edges mem
    have edge := formed st look
    exact ⟨⟨from_, listed_of_state look⟩, edge,
      results_fit edge (edge_batch (named.into q).1 mem) (results.edge q here.2 here.1 p acts st mem look)⟩
  joined := fun q here j fork inputs fs sts into atFork states => by
    have formed := F.each q here.2 here.1
    rw [into] at formed
    exact (formed.2 fs sts atFork states).1
  header := fun q here p acts info st into look => by
    have formed := F.each q here.2 here.1
    rw [into] at formed
    exact (formed.2 st look).2
  returned := fun q here p before info after st into look => by
    have formed := F.each q here.2 here.1
    have shaped := (named.into q).1
    rw [into] at formed shaped
    obtain ⟨_, asked, rest⟩ := formed.2 st look
    exact ⟨asked, rest, results_fit rest (fun act mem => shaped act (List.mem_append_right _ mem))
      (results.called q here.2 here.1 p before info after st into look)⟩

/-- **So are those of an accepted member**, with the points before it. -/
theorem member_formed {prm : RowParams} {f : SourceFn} {m : SoloMember} {ms : List SoloMember} {B : SPt → Prop}
    (laws : StateLaws (siteStateSetting src)) (ok : m.owesNothing prm src f (soloCode prm src f ms) = true)
    (launch : LaunchFormed prm src f ms m B)
    (results : PointResults (soloCode prm src f ms) (siteJudge prm src f ms)
      fun p => B p ∨ m.holds f.name p = true) :
    TableFormed (soloCode prm src f ms) (siteJudge prm src f ms) fun p =>
      (B p ∨ m.holds f.name p = true) ∧ p ∈ (soloCode prm src f ms).order :=
  table_formed laws (solo_named prm src f ms) (member_points ok launch) results

#print axioms table_formed
#print axioms member_formed

end Kernel.SiteEdges
