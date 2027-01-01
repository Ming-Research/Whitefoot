module

public import Whitefoot.SafetyProof.SiteRows
public import Whitefoot.SafetyProof.SiteNames
public import Whitefoot.SiteRuns

/-!
# The joins of a member's own table are formed [STATE-4]

The judgment checks a join on the states the ordinary steps leave along its
edges (`SymCode.formedAt`), while the table of a site joins the states its own
steps leave (`siteActs`), which have the facts of each operation beside them.
`joined_differ` carries the check over: of what it asks, the facts of an
operation can touch only that an input keeps the facts of the fork, that it
names the join nowhere and that it has no fact of a name the join gives. They
keep each fact that was there, their conditions are made of choices that were
named before, and their names begin with a program point, as no join's does.

That two inputs give one name of a fact one body is no part of it
(`joinFactsAgree`): the judgment asks it beside the form of the join, and no
statement about a join takes it.
-/

@[expose] public section


namespace Kernel.SiteEdges

open StateProof StateProof.SourceEdges DescribeProof.Formed SiteSteps

section Joined

variable {σ : StateSetting} {s t : State σ} {j : String}

/-- The facts of an operation name no join that none of the others names. -/
theorem names_no_join (h : FactsDiffer s t) (no : s.namesJoin j = false) : t.namesJoin j = false := by
  have beside := h.2
  obtain ⟨⟨F, rfl⟩, _⟩ := h
  unfold State.namesJoin at no ⊢
  simp only [Bool.or_eq_false_iff] at no ⊢
  refine ⟨⟨no.1.1, List.any_eq_false.2 fun f mem named => ?_⟩, no.2⟩
  obtain ⟨a, here, eq⟩ := List.any_eq_true.1 (named : f.cond.any (·.join == j) = true)
  obtain ⟨g, among, there⟩ := beside.conds f mem a here
  exact List.any_eq_false.1 no.1.2 g among (List.any_eq_true.2 ⟨a, there, eq⟩)

/-- A join's name begins what it gives a name to, so none of these begins with a
program point. -/
theorem not_prefixed {x : String} (word : Worded j) (point : Pointed x) : x.startsWith (j ++ " ") = false := by
  rw [Bool.eq_false_iff]
  intro starts
  obtain ⟨c, cs, eq, no⟩ := word
  obtain ⟨ds, eq'⟩ := point
  obtain ⟨rest, whole⟩ := String.startsWith_string_iff.1 starts
  rw [String.toList_append, eq, eq'] at whole
  exact no (List.cons.inj whole).1

/-- **A join formed of states is formed of the same states with the facts of
operations beside them.** -/
theorem joined_differ {fork : State σ} {ss ts : List (State σ)} (same : List.Forall₂ FactsDiffer ss ts)
    (word : Worded j) (formed : joinFormed j fork ss = true) : joinFormed j fork ts = true := by
  have from_ : ∀ t ∈ ts, ∃ s ∈ ss, FactsDiffer s t := by
    clear formed
    induction same with
    | nil => exact fun _ h => by cases h
    | cons one _ ih =>
      intro t mem
      rcases List.mem_cons.1 mem with rfl | mem
      · exact ⟨_, List.mem_cons_self, one⟩
      · obtain ⟨s, among, differ⟩ := ih t mem
        exact ⟨s, List.mem_cons_of_mem _ among, differ⟩
  have some_ : ts.isEmpty = ss.isEmpty := by cases same <;> rfl
  unfold joinFormed at formed ⊢
  simp only [Bool.and_eq_true, List.all_eq_true] at formed ⊢
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩ := formed
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨by rw [some_]; exact h1, h2⟩, h3⟩, fun t mem => ?_⟩, fun t mem => ?_⟩, fun t mem => ?_⟩,
    fun t mem u mem' => ?_⟩, fun t mem => ?_⟩, fun t mem => ?_⟩, fun t mem => ?_⟩, fun t mem => ?_⟩, fun t mem => ?_⟩
  · obtain ⟨s, among, ⟨F, rfl⟩, _⟩ := from_ t mem
    exact h4 s among
  · obtain ⟨s, among, differ⟩ := from_ t mem
    have beside := differ.2
    obtain ⟨⟨F, rfl⟩, _⟩ := differ
    refine ⟨⟨fun f hf => ?_, (h5 s among).1.2⟩, (h5 s among).2⟩
    obtain ⟨g, hg, eq⟩ := List.any_eq_true.1 ((h5 s among).1.1 f hf)
    exact List.any_eq_true.2 ⟨g, beside.kept g hg, eq⟩
  · obtain ⟨s, among, ⟨F, rfl⟩, _⟩ := from_ t mem
    exact h6 s among
  · obtain ⟨s, among, ⟨F, rfl⟩, _⟩ := from_ t mem
    obtain ⟨r, among', ⟨G, rfl⟩, _⟩ := from_ u mem'
    exact h7 s among r among'
  · obtain ⟨s, among, differ⟩ := from_ t mem
    have named := names_no_join differ (by simpa using (h8 s among).1)
    obtain ⟨⟨F, rfl⟩, _⟩ := differ
    exact ⟨by rw [named]; rfl, (h8 s among).2⟩
  · obtain ⟨s, among, differ⟩ := from_ t mem
    have beside := differ.2
    obtain ⟨⟨F, rfl⟩, _⟩ := differ
    refine ⟨fun f hf => ?_, (h9 s among).2⟩
    rcases beside.ids f hf with ⟨g, hg, eq⟩ | ⟨point, _⟩
    · rw [← eq]
      exact (h9 s among).1 g hg
    · rw [not_prefixed word point]
      rfl
  · obtain ⟨s, among, ⟨F, rfl⟩, _⟩ := from_ t mem
    exact h10 s among
  · obtain ⟨s, among, ⟨F, rfl⟩, _⟩ := from_ t mem
    exact h11 s among
  · obtain ⟨s, among, ⟨F, rfl⟩, _⟩ := from_ t mem
    exact h12 s among

end Joined

variable {src : Source} {prm : RowParams} {f : SourceFn}

/-- The states a site's edges leave are those of the ordinary steps with the
facts of the operations beside them. -/
theorem edges_differ {lookup : SPt → Option (SiteState src)} :
    ∀ {ins : List (SPt × List (Act (siteStateSetting src)))} {ts : List (SiteState src)},
    (∀ x ∈ ins, ∀ t, lookup x.1 = some t → FactsDiffer (t.applyAll x.2) (siteActs t x.2)) →
    (ins.mapM fun (p, acts) => (lookup p).map fun st => siteActs st acts) = some ts →
      ∃ ss, (ins.mapM fun (p, acts) => (lookup p).map (·.applyAll acts)) = some ss ∧
        List.Forall₂ FactsDiffer ss ts
  | [], ts, _, made => by
    cases made
    exact ⟨[], rfl, .nil⟩
  | (p, acts) :: ins, ts, each, made => by
    rw [List.mapM_cons] at made
    obtain ⟨t, one, made⟩ := Option.bind_eq_some_iff.1 made
    obtain ⟨us, more, made⟩ := Option.bind_eq_some_iff.1 made
    cases made
    obtain ⟨st, at_, rfl⟩ := Option.map_eq_some_iff.1 one
    obtain ⟨ss, eq, rest⟩ := edges_differ (fun x mem => each x (List.mem_cons_of_mem _ mem)) more
    refine ⟨st.applyAll acts :: ss, ?_, .cons (each (p, acts) List.mem_cons_self st at_) rest⟩
    rw [List.mapM_cons, eq]
    dsimp only
    rw [at_]
    rfl

/-- **A join of an accepted member's own table is formed**, each input has the
roots of its parameters' referents, and none names the join. The judgment gives
all of it: the join is at a point of the member, and so is each edge's source. -/
theorem judged_join {m : SoloMember} {ms : List SoloMember} {q fork : SPt} {j : String}
    {ins : List (SPt × List (Act (siteStateSetting src)))} {fs : SiteState src} {ts : List (SiteState src)}
    (ok : m.owesNothing prm src f (soloCode prm src f ms) = true) (to : m.holds f.name q = true)
    (inside : q ∈ (soloCode prm src f ms).order) (froms : ∀ x ∈ ins, m.holds f.name x.1 = true)
    (into : SymCode.into (soloCode prm src f ms) q = Into.join j fork ins)
    (atFork : siteAt (soloCode prm src f ms) (siteDerivationFor src (soloCode prm src f ms)) fork = some fs)
    (states : edgeStates (soloCode prm src f ms) (siteDerivationFor src (soloCode prm src f ms)) ins = some ts) :
    joinFormed j fs ts = true ∧ (∀ t ∈ ts, t.knownRooted = true) ∧ ∀ t ∈ ts, t.namesJoin j = false := by
  have here := formed_of_owes ok to inside
  have named := ((solo_named prm src f ms).into q).2
  rw [into] at named
  obtain ⟨ss, ordinary, same⟩ := edges_differ (fun x mem t at_ => by
    have steps := judged_steps (acts := x.2) ok (froms x mem) to inside
      (List.mem_append_left _ (by rw [into]; exact mem)) at_
    exact steps.differ x.2 [] (List.append_nil _).symm) states
  unfold SymCode.formedAt at here
  dsimp only at here
  rw [into] at here
  simp only [Into.formedIn, Bool.and_eq_true] at here
  have joined := here.2.2
  rw [show (siteStatesOf (soloCode prm src f ms) (siteDerivationFor src (soloCode prm src f ms))).lookup fork =
    some fs from atFork, ordinary] at joined
  simp only [Bool.and_eq_true] at joined
  have formed := joined_differ same named.2 joined.1.1
  refine ⟨formed, fun t mem => ?_, fun t mem => ?_⟩
  · obtain ⟨s, among, differ⟩ : ∃ s ∈ ss, FactsDiffer s t := by
      clear ordinary joined formed states
      induction same with
      | nil => cases mem
      | cons one _ ih =>
        rcases List.mem_cons.1 mem with rfl | mem
        · exact ⟨_, List.mem_cons_self, one⟩
        · obtain ⟨s, among, differ⟩ := ih mem
          exact ⟨s, List.mem_cons_of_mem _ among, differ⟩
    have rooted := List.all_eq_true.1 joined.1.2 s among
    obtain ⟨⟨F, rfl⟩, _⟩ := differ
    exact rooted
  · unfold joinFormed at formed
    simp only [Bool.and_eq_true, List.all_eq_true] at formed
    simpa using (formed.1.1.1.1.2 t mem).1

#print axioms joined_differ
#print axioms judged_join

end Kernel.SiteEdges
