module

public import Whitefoot.SafetyProof.AddedCalls
public import Whitefoot.SafetyProof.SiteHeaders
public import Whitefoot.SafetyProof.SiteSource

/-!
# The points of an accepted member are judged [PAR-1, STATE-4, STATE-5, CALL-6]

The types, the names and the referents of a site's states are proved at the
points whose edges the site's judgment found formed (`PointsFormed`). Here a
member's own judgment gives that for each of the member's points
(`member_points`), a joined one, a loop's header and a call's continuation among
them.

What it takes as given is of the edges that come from outside the member
(`LaunchFormed`): those before the launch, and those that enter the member. They
run in the starter, so the site judges them and not the member.
-/

@[expose] public section


namespace Kernel.SiteEdges

open StateProof StateProof.SourceEdges DescribeProof.Formed SiteSteps

theorem hasRoots_trans {σ : StateSetting} {a b c : State σ} (first : a.hasRootsOf b = true)
    (second : b.hasRootsOf c = true) : a.hasRootsOf c = true := by
  refine List.all_eq_true.2 fun x mem => ?_
  obtain ⟨v, at_⟩ := Option.isSome_iff_exists.1 (List.all_eq_true.1 second x mem)
  exact List.all_eq_true.1 first (x.1, v) (StateProof.mem_of_lookup _ at_)

theorem AllBeside.refl {σ : StateSetting} : ∀ ss : List (State σ), AllBeside ss ss
  | [] => .nil
  | s :: ss => .cons (.refl s) (AllBeside.refl ss)

variable {src : Source}

/-- **A point the judgment found formed is formed where the site takes its edges**, once each
edge into it is: what the point's form makes of the ordinary states it makes of the site's. -/
theorem point_formed {c : SrcCode (siteStateSetting src)} (named : NamedCode c)
    {derives : SiteState src → Obligation → Bool} {look : SPt → Option (SiteState src)} {D : SPt → Prop} {q : SPt}
    (here : SymCode.formedAt c derives look q = true)
    (edges : ∀ x ∈ (SymCode.into c q : Into (siteStateSetting src) SPt).edges,
      D x.1 ∧ ∀ s, look x.1 = some s → EdgeFormed s x.2)
    (called : ∀ p before info after,
      (SymCode.into c q : Into (siteStateSetting src) SPt) = .continuation p before info after →
      ∀ s, look p = some s → EdgeFormed (callContinuation _ (siteActs s before) info) after) :
    PointFormed look D (SymCode.into c q) := by
  obtain ⟨shaped, makes⟩ := named.into q
  unfold SymCode.formedAt at here
  dsimp only at here
  have formed := (Bool.and_eq_true_iff.1 here).2
  clear here
  generalize (SymCode.into c q : Into (siteStateSetting src) SPt) = into at formed shaped makes edges called ⊢
  cases into with
  | entry sig => exact formed
  | step p acts => exact edges (p, acts) List.mem_cons_self
  | invariant p acts inv site => exact edges (p, acts) List.mem_cons_self
  | header e acts h =>
    obtain ⟨d, edge⟩ := edges (e, acts) List.mem_cons_self
    refine ⟨d, fun s at_ => ⟨edge s at_, ?_⟩⟩
    simp only [Into.formedIn, at_, Option.map_some, Option.getD_some, Bool.and_eq_true] at formed
    have beside := siteActs_beside (.refl s) (edge s at_) shaped
    exact ⟨_, (formed_beside beside.differ.facts (AllBeside.refl _) h).trans formed.1.1.2⟩
  | join j fork ins =>
    refine ⟨fun x mem => edges x mem, fun fs sts atFork arms => ?_⟩
    obtain ⟨ss, ordinary, same⟩ := edges_differ (fun x mem t at_ =>
      siteActs_beside (.refl t) ((edges x mem).2 t at_) fun act there => shaped x mem act there) arms
    simp only [Into.formedIn, Bool.and_eq_true] at formed
    have joined := formed.2
    have ordinary : ins.mapM (fun x => (look x.1).map fun st => st.applyAll x.2) = some ss := ordinary
    rw [atFork, ordinary] at joined
    simp only [Bool.and_eq_true] at joined
    refine ⟨joined_differ same makes.2 joined.1.1, fun s among t among' => ?_⟩
    obtain ⟨s', inside, beside⟩ := same.source s among
    obtain ⟨t', inside', beside'⟩ := same.source t among'
    have roots := List.all_eq_true.1 joined.2
    have all := hasRoots_trans (Bool.and_eq_true_iff.1 (roots t' inside')).1
      (Bool.and_eq_true_iff.1 (roots s' inside)).2
    unfold State.hasRootsOf at all ⊢
    rw [beside.differ.facts.roots, beside'.differ.facts.rootVer]
    exact all
  | continuation p before info after =>
    obtain ⟨d, edge⟩ := edges (p, before) List.mem_cons_self
    refine ⟨d, fun s at_ => ⟨edge s at_, ?_, called p before info after rfl s at_⟩⟩
    simp only [Into.formedIn, at_, Option.map_some, Option.getD_some, Bool.and_eq_true] at formed
    have beside := siteActs_beside (.refl s) (edge s at_) fun act there => shaped act (List.mem_append_left _ there)
    exact (beside.differ.facts.callFormed info).trans formed.1.2

/-! ## The acts after a call -/

/-- The site judges the acts that take a call's result from the state the site's call leaves. -/
theorem after_listed {c : SrcCode (siteStateSetting src)} {states : List (SPt × SiteState src)} {p q : SPt}
    {before after : List (Act (siteStateSetting src))} {info : CallInfo (siteStateSetting src)}
    (into : (SymCode.into c q : Into (siteStateSetting src) SPt) = .continuation p before info after) :
    (p, (states.lookup p).map fun st => callContinuation _ (siteActs st before) info, after) ∈ siteEdges c states := by
  have into : ((c.table.find? fun x => x.1 == q).map fun x => x.2).getD
      (Into.step q [] : Into (siteStateSetting src) SPt) = .continuation p before info after := into
  cases found : c.table.find? (·.1 == q) with
  | none =>
    rw [found] at into
    cases into
  | some x =>
    rw [found] at into
    obtain ⟨r, i⟩ := x
    have into : i = .continuation p before info after := into
    subst into
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.2
      ⟨_, List.mem_of_find?_eq_some found, List.mem_append_right _ (List.mem_singleton.2 rfl)⟩))

variable {prm : RowParams} {f : SourceFn} {m : SoloMember} {ms : List SoloMember} {p q : SPt}

/-- **After a call in an accepted member** the acts are formed in the state the site's call
leaves, and no operation of them is withheld. -/
theorem judged_after (ok : m.owesNothing prm src f (soloCode prm src f ms) = true)
    (from_ : m.holds f.name p = true) (to : m.holds f.name q = true) (inside : q ∈ (soloCode prm src f ms).order)
    {before after : List (Act (siteStateSetting src))} {info : CallInfo (siteStateSetting src)}
    (into : (SymCode.into (soloCode prm src f ms) q : Into (siteStateSetting src) SPt) =
      .continuation p before info after) {s : SiteState src}
    (at_ : (siteStatesOf (soloCode prm src f ms) (siteJudge prm src f ms)).lookup p = some s) :
    EdgeFormed (callContinuation _ (siteActs s before) info) after ∧
      siteFaults (siteStateParams src prm) (siteJudge prm src f ms)
        (some (callContinuation _ (siteActs s before) info)) after = [] := by
  have beside := (judged_edge ok from_ to inside (acts := before)
    (List.mem_append_left _ (by rw [into]; exact List.mem_cons_self)) at_).beside
  have listed := after_listed (states := siteStatesOf (soloCode prm src f ms) (siteJudge prm src f ms)) into
  rw [at_, Option.map_some] at listed
  have clean := MemberEntry.cleanEdge ok from_ listed
  obtain ⟨_, _, formed⟩ := after_formed (formed_of_owes ok to inside) into at_
  have steps := edge_steps listed (beside.differ.callContinuation info).facts formed clean
  exact ⟨⟨steps.formed, steps.kept⟩, clean⟩

/-- Those acts are an edge the site judges. -/
theorem member_after {D : SPt → Prop} (ok : m.owesNothing prm src f (soloCode prm src f ms) = true)
    (from_ : m.holds f.name p = true) (to : m.holds f.name q = true) (inside : q ∈ (soloCode prm src f ms).order)
    {before after : List (Act (siteStateSetting src))} {info : CallInfo (siteStateSetting src)}
    (into : (SymCode.into (soloCode prm src f ms) q : Into (siteStateSetting src) SPt) =
      .continuation p before info after) (judged : D q) {s : SiteState src}
    (at_ : (siteStatesOf (soloCode prm src f ms) (siteJudge prm src f ms)).lookup p = some s) :
    SiteEdge prm src f ms D p (callContinuation _ (siteActs s before) info) after := by
  obtain ⟨formed, clean⟩ := judged_after ok from_ to inside into at_
  exact .after q inside into judged at_ formed clean

/-! ## The member's points -/

/-- What the site's judgment gives of the points `B` before the member and of the edges that enter
it. No member's judgment says it: these edges run in the starter.

- `before`: each point before the member is formed, and its edges come from such points.
- `enters`: each edge into the member from outside is formed where the site takes it.
- `called`: so are the acts after a call, where the call is outside and its continuation inside. -/
structure LaunchFormed (prm : RowParams) (src : Source) (f : SourceFn) (ms : List SoloMember) (m : SoloMember)
    (B : SPt → Prop) : Prop where
  before : ∀ q ∈ (soloCode prm src f ms).order, B q →
    PointFormed (fun p => (siteStatesOf (soloCode prm src f ms) (siteJudge prm src f ms)).lookup p) B
      (SymCode.into (soloCode prm src f ms) q)
  enters : ∀ q ∈ (soloCode prm src f ms).order, m.holds f.name q = true →
    ∀ x ∈ (SymCode.into (soloCode prm src f ms) q : Into (siteStateSetting src) SPt).edges,
      m.holds f.name x.1 = false → B x.1 ∧ ∀ s,
        (siteStatesOf (soloCode prm src f ms) (siteJudge prm src f ms)).lookup x.1 = some s → EdgeFormed s x.2
  called : ∀ q ∈ (soloCode prm src f ms).order, m.holds f.name q = true → ∀ p before info after,
    (SymCode.into (soloCode prm src f ms) q : Into (siteStateSetting src) SPt) = .continuation p before info after →
      m.holds f.name p = false → ∀ s,
        (siteStatesOf (soloCode prm src f ms) (siteJudge prm src f ms)).lookup p = some s →
          EdgeFormed (callContinuation _ (siteActs s before) info) after

/-- What is judged with fewer points is judged with more. -/
theorem PointFormed.mono {look : SPt → Option (SiteState src)} {D E : SPt → Prop} (more : ∀ p, D p → E p)
    {into : Into (siteStateSetting src) SPt} (h : PointFormed look D into) : PointFormed look E into := by
  cases into with
  | entry sig => exact h
  | join j fork ins => exact ⟨fun x mem => ⟨more _ (h.1 x mem).1, (h.1 x mem).2⟩, h.2⟩
  | _ => exact ⟨more _ h.1, h.2⟩

/-- **Every point of an accepted member is judged**, with the points before it. -/
theorem member_points {B : SPt → Prop} (ok : m.owesNothing prm src f (soloCode prm src f ms) = true)
    (ordered : SymCode.Ordered (soloCode prm src f ms)) (launch : LaunchFormed prm src f ms m B) :
    PointsFormed (soloCode prm src f ms) (siteJudge prm src f ms) (fun p => B p ∨ m.holds f.name p = true) where
  ordered := ordered
  each := fun q inside judged => by
    rcases judged with old | mine
    · exact (launch.before q inside old).mono fun _ => .inl
    refine point_formed (solo_named prm src f ms) (formed_of_owes ok mine inside) (fun x mem => ?_)
      fun p before info after into s at_ => ?_
    · cases from_ : m.holds f.name x.1 with
      | true => exact ⟨.inr rfl, fun s at_ => (judged_edge ok from_ mine inside (List.mem_append_left _ mem) at_).edge⟩
      | false =>
        obtain ⟨b, edge⟩ := launch.enters q inside mine x mem from_
        exact ⟨.inl b, edge⟩
    · cases from_ : m.holds f.name p with
      | true => exact (judged_after ok from_ mine inside into at_).1
      | false => exact launch.called q inside mine p before info after into from_ s at_

#print axioms point_formed
#print axioms judged_after
#print axioms member_points

end Kernel.SiteEdges
