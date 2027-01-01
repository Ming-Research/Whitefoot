module

public import Whitefoot.SafetyProof.SiteRows
public import Whitefoot.SafetyProof.SiteNames
public import Whitefoot.SafetyProof.OrdinaryFacts
public import Whitefoot.SiteRuns
public import Whitefoot.SiteSteps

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

/-- `t` is `s` with the facts of operations beside its own: each has a name of
its own at a program point, and a condition made of choices that conditions of
`s` name. -/
structure RowsBeside (s t : State σ) : Prop where
  differ : Differ RowFactId s t
  kept : ∀ f ∈ s.facts, f ∈ t.facts
  named : ∀ f ∈ t.facts, f ∈ s.facts ∨ Pointed f.id
  conds : ∀ f ∈ t.facts, ∀ a ∈ f.cond, ∃ g ∈ s.facts, a ∈ g.cond

namespace RowsBeside

theorem refl (s : State σ) : RowsBeside s s :=
  ⟨⟨.refl s, fun _ _ => Iff.rfl⟩, fun _ h => h, fun _ h => .inl h, fun f h _ here => ⟨f, h, here⟩⟩

/-- An ordinary step takes such states to such states. -/
theorem perform (h : RowsBeside s t) {act : Act σ} (site : OrdinarySite act) :
    RowsBeside (s.perform act) (t.perform act) := by
  have next := h.differ.perform act
  have left := perform_ordinary s site
  have right := perform_ordinary t site
  have shared : ∀ f ∈ (t.perform act).facts, f ∈ t.facts ∨ f ∈ (s.perform act).facts := fun f mem =>
    (right.plain f mem).imp_right fun off => (next.same f off).1 mem
  refine ⟨next, fun f mem => ?_, fun f mem => ?_, fun f mem a here => ?_⟩
  · rcases left.plain f mem with old | off
    · exact right.keeps f (h.kept f old)
    · exact (next.same f off).2 mem
  · rcases shared f mem with old | new
    · exact (h.named f old).imp_left (left.keeps f)
    · exact .inl new
  · rcases shared f mem with old | new
    · obtain ⟨g, among, there⟩ := h.conds f old a here
      exact ⟨g, left.keeps g among, there⟩
    · exact ⟨f, new, here⟩

/-- The facts of an operation name no join that none of the others names. -/
theorem no_join (h : RowsBeside s t) (no : s.namesJoin j = false) : t.namesJoin j = false := by
  have conds := h.conds
  obtain ⟨⟨F, rfl⟩, _⟩ := h.differ.facts
  unfold State.namesJoin at no ⊢
  simp only [Bool.or_eq_false_iff] at no ⊢
  refine ⟨⟨no.1.1, List.any_eq_false.2 fun f mem named => ?_⟩, no.2⟩
  obtain ⟨a, here, eq⟩ := List.any_eq_true.1 (named : f.cond.any (·.join == j) = true)
  obtain ⟨g, among, there⟩ := conds f mem a here
  exact List.any_eq_false.1 no.1.2 g among (List.any_eq_true.2 ⟨a, there, eq⟩)

end RowsBeside

/-- Two lists of states related so, one by one. -/
inductive AllBeside : List (State σ) → List (State σ) → Prop
  | nil : AllBeside [] []
  | cons {s t : State σ} {ss ts : List (State σ)} :
      RowsBeside s t → AllBeside ss ts → AllBeside (s :: ss) (t :: ts)

theorem AllBeside.source {ss ts : List (State σ)} (same : AllBeside ss ts) :
    ∀ t ∈ ts, ∃ s ∈ ss, RowsBeside s t := by
  induction same with
  | nil => exact fun _ h => by cases h
  | cons one _ ih =>
    intro t mem
    rcases List.mem_cons.1 mem with rfl | mem
    · exact ⟨_, List.mem_cons_self, one⟩
    · obtain ⟨s, among, beside⟩ := ih t mem
      exact ⟨s, List.mem_cons_of_mem _ among, beside⟩

/-- No name at a program point begins with a join's name. -/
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
theorem joined_differ {fork : State σ} {ss ts : List (State σ)} (same : AllBeside ss ts)
    (word : Worded j) (formed : joinFormed j fork ss = true) : joinFormed j fork ts = true := by
  have from_ := same.source
  have some_ : ts.isEmpty = ss.isEmpty := by cases same <;> rfl
  unfold joinFormed at formed ⊢
  simp only [Bool.and_eq_true, List.all_eq_true] at formed ⊢
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩ := formed
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨by rw [some_]; exact h1, h2⟩, h3⟩, fun t mem => ?_⟩, fun t mem => ?_⟩, fun t mem => ?_⟩,
    fun t mem u mem' => ?_⟩, fun t mem => ?_⟩, fun t mem => ?_⟩, fun t mem => ?_⟩, fun t mem => ?_⟩, fun t mem => ?_⟩
  · obtain ⟨s, among, ⟨⟨⟨F, rfl⟩, _⟩, _⟩, _⟩ := from_ t mem
    exact h4 s among
  · obtain ⟨s, among, beside⟩ := from_ t mem
    have kept := beside.kept
    obtain ⟨⟨F, rfl⟩, _⟩ := beside.differ.facts
    refine ⟨⟨fun f hf => ?_, (h5 s among).1.2⟩, (h5 s among).2⟩
    obtain ⟨g, hg, eq⟩ := List.any_eq_true.1 ((h5 s among).1.1 f hf)
    exact List.any_eq_true.2 ⟨g, kept g hg, eq⟩
  · obtain ⟨s, among, ⟨⟨⟨F, rfl⟩, _⟩, _⟩, _⟩ := from_ t mem
    exact h6 s among
  · obtain ⟨s, among, ⟨⟨⟨F, rfl⟩, _⟩, _⟩, _⟩ := from_ t mem
    obtain ⟨r, among', ⟨⟨⟨G, rfl⟩, _⟩, _⟩, _⟩ := from_ u mem'
    exact h7 s among r among'
  · obtain ⟨s, among, beside⟩ := from_ t mem
    have named := beside.no_join (by simpa using (h8 s among).1)
    obtain ⟨⟨F, rfl⟩, _⟩ := beside.differ.facts
    exact ⟨by rw [named]; rfl, (h8 s among).2⟩
  · obtain ⟨s, among, beside⟩ := from_ t mem
    have named := beside.named
    obtain ⟨⟨F, rfl⟩, _⟩ := beside.differ.facts
    refine ⟨fun f hf => ?_, (h9 s among).2⟩
    rcases named f hf with old | point
    · exact (h9 s among).1 f old
    · rw [not_prefixed word point]
      rfl
  · obtain ⟨s, among, ⟨⟨⟨F, rfl⟩, _⟩, _⟩, _⟩ := from_ t mem
    exact h10 s among
  · obtain ⟨s, among, ⟨⟨⟨F, rfl⟩, _⟩, _⟩, _⟩ := from_ t mem
    exact h11 s among
  · obtain ⟨s, among, ⟨⟨⟨F, rfl⟩, _⟩, _⟩, _⟩ := from_ t mem
    exact h12 s among

end Joined

variable {src : Source} {prm : RowParams} {f : SourceFn}

/-- The source's edges give no branch, arm or counted binder a fact named as an
operation's. -/
theorem shaped_site {σ : StateSetting} {act : Act σ} (h : Shaped act) : OrdinarySite act := by
  have point := h.point
  cases act <;> first
    | exact fun row => point row.tabled
    | exact trivial

/-- A choice in the condition of an operand's form is one of a fact's condition. -/
private theorem operands_from {s : SiteState src} {x y : Term} {ops : List String} {c : Cond}
    (mem : (c, y) ∈ Kernel.rowOperands s x ops) : ∀ a ∈ c, ∃ g ∈ s.facts, a ∈ g.cond := by
  unfold Kernel.rowOperands at mem
  rcases List.mem_cons.1 mem with eq | mem
  · cases eq
    exact nofun
  · obtain ⟨f, hf, eq⟩ := List.mem_filterMap.1 mem
    split at eq
    · split at eq
      · cases eq
        exact fun a here => ⟨f, hf, here⟩
      · cases eq
    · cases eq

private theorem applications_from {s : SiteState src} {r : String} {terms : List Term} {c : Cond} {app : Term}
    (mem : (c, app) ∈ resultApplications s r terms) : ∀ a ∈ c, ∃ g ∈ s.facts, a ∈ g.cond := by
  unfold resultApplications at mem
  split at mem
  · have eq := List.mem_singleton.1 mem
    cases eq
    exact nofun
  · obtain ⟨⟨c', d⟩, there, eq⟩ := List.mem_map.1 mem
    cases eq
    exact operands_from there
  · dsimp only at mem
    obtain ⟨⟨c', u⟩, left, mem⟩ := List.mem_flatMap.1 mem
    obtain ⟨⟨d, w⟩, right, eq⟩ := List.mem_filterMap.1 mem
    dsimp only at eq
    split at eq
    · cases eq
    · cases eq
      intro a here
      rcases List.mem_append.1 (List.mem_eraseDups.1 here) with here | here
      · exact operands_from left a here
      · exact operands_from right a here
  · cases mem

/-- What a site's step adds beside the ordinary one. -/
theorem records_beside {t : SiteState src} {act : Act (siteStateSetting src)} {g : Fact} (shaped : Shaped act)
    (h : Records t act g) : RowFactId g.id ∧ Pointed g.id ∧ ∀ a ∈ g.cond, ∃ k ∈ t.facts, a ∈ k.cond := by
  have point := shaped.point
  cases h with
  | row _ _ _ _ _ made =>
    cases made with
    | result => exact ⟨result_id _ _, (Pointed.append point ":result").append _, nofun⟩
    | application mem =>
      exact ⟨application_id _ _, (Pointed.append point ":application").append _, applications_from mem⟩

/-- **Along an edge without a withheld operation, a site's state is the ordinary
one with the facts of operations beside it.** -/
theorem siteActs_beside {acts : List (Act (siteStateSetting src))} {s t : SiteState src} (start : RowsBeside s t)
    (edge : EdgeFormed t acts) (shaped : Batch acts) : RowsBeside (s.applyAll acts) (siteActs t acts) := by
  induction acts generalizing s t with
  | nil => exact start
  | cons act acts ih =>
    have here : Shaped act := shaped act List.mem_cons_self
    refine ih ?_ edge.tail fun a mem => shaped a (List.mem_cons_of_mem _ mem)
    have next := start.perform (shaped_site here)
    have adds := siteAct_adds t act
    rw [edge.ordinary] at adds
    have keeps := (perform_ordinary s (shaped_site here)).keeps
    have differ : FactsDiffer (t.perform act) (siteAct t act) :=
      siteAct_differ (fun name r args ty eq => edge.kept [] name r args ty acts (by rw [eq]; rfl))
        fun name r args ty eq => by
          have point := here.point
          rw [eq] at point
          exact point
    refine ⟨⟨next.differ.facts.trans differ, fun g off => ?_⟩, fun g mem => adds.keeps g (next.kept g mem),
      fun g mem => ?_, fun g mem => ?_⟩
    · refine Iff.trans ⟨fun mem => ?_, adds.keeps g⟩ (next.differ.same g off)
      exact (adds.new g mem).resolve_right fun new => off (records_beside here new.2).1
    · rcases adds.new g mem with old | new
      · exact next.named g old
      · exact .inr (records_beside here new.2).2.1
    · rcases adds.new g mem with old | new
      · exact next.conds g old
      · intro a held
        obtain ⟨k, among, there⟩ := (records_beside here new.2).2.2 a held
        obtain ⟨l, among, there⟩ := start.conds k among a there
        exact ⟨l, keeps l among, there⟩

/-- The states a site's edges leave are those of the ordinary steps with the
facts of the operations beside them. -/
theorem edges_differ {lookup : SPt → Option (SiteState src)} :
    ∀ {ins : List (SPt × List (Act (siteStateSetting src)))} {ts : List (SiteState src)},
    (∀ x ∈ ins, ∀ t, lookup x.1 = some t → RowsBeside (t.applyAll x.2) (siteActs t x.2)) →
    (ins.mapM fun (p, acts) => (lookup p).map fun st => siteActs st acts) = some ts →
      ∃ ss, (ins.mapM fun (p, acts) => (lookup p).map (·.applyAll acts)) = some ss ∧
        AllBeside ss ts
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

/-- What the judgment of a member gives of an edge a run takes: the acts are
formed and none is withheld, they have the shape and the names the source gives
them, and no state on the way has the variable a quotient's certificate binds. -/
structure Judged (t : SiteState src) (acts : List (Act (siteStateSetting src))) : Prop where
  edge : EdgeFormed t acts
  shaped : Batch acts
  free : ∀ before after, acts = before ++ after → (siteActs t before).has "%quotient bound" = false

/-- **Each edge between two points of an accepted member is judged.** It asks
nothing of a run: an edge into the point, of a join or a header too, or one
back to a header. -/
theorem judged_edge {m : SoloMember} {ms : List SoloMember} {p q : SPt} {t : SiteState src}
    {acts : List (Act (siteStateSetting src))} (ok : m.owesNothing prm src f (soloCode prm src f ms) = true)
    (from_ : m.holds f.name p = true) (to : m.holds f.name q = true) (inside : q ∈ (soloCode prm src f ms).order)
    (edge : (p, acts) ∈ (SymCode.into (soloCode prm src f ms) q : Into (siteStateSetting src) SPt).edges ++
      SymCode.nextInputs (soloCode prm src f ms) q)
    (at_ : SiteSteps.siteAt (soloCode prm src f ms) (siteDerivationFor src (soloCode prm src f ms)) p = some t) :
    Judged t acts := by
  have steps := judged_steps ok from_ to inside edge at_
  have shaped : Batch acts := by
    rcases edge_listed (states := siteStatesOf (soloCode prm src f ms)
      (siteDerivationFor src (soloCode prm src f ms))) edge with rfl | listed
    · exact fun _ mem => by cases mem
    · exact (solo_named prm src f ms).edge listed
  refine ⟨⟨steps.formed, steps.kept⟩, shaped, fun before after eq => ?_⟩
  exact actsFree (after := after) (by rw [← eq]; exact shaped) (states_free (solo_named prm src f ms) at_)

/-- A state of the member's own table after such an edge is the ordinary one with
the facts of the operations beside it. -/
theorem Judged.beside {t : SiteState src} {acts : List (Act (siteStateSetting src))} (h : Judged t acts) :
    RowsBeside (t.applyAll acts) (siteActs t acts) := siteActs_beside (.refl t) h.edge h.shaped

/-- **A join of an accepted member's own table is formed**, each input has the
roots of its parameters' referents, and none names the join. The judgment gives
all of it: the join is at a point of the member, and so is each edge's source. -/
theorem judged_join {m : SoloMember} {ms : List SoloMember} {q fork : SPt} {j : String}
    {ins : List (SPt × List (Act (siteStateSetting src)))} {fs : SiteState src} {ts : List (SiteState src)}
    (ok : m.owesNothing prm src f (soloCode prm src f ms) = true) (to : m.holds f.name q = true)
    (inside : q ∈ (soloCode prm src f ms).order) (froms : ∀ x ∈ ins, m.holds f.name x.1 = true)
    (into : SymCode.into (soloCode prm src f ms) q = Into.join j fork ins)
    (atFork : SiteSteps.siteAt (soloCode prm src f ms) (siteDerivationFor src (soloCode prm src f ms)) fork = some fs)
    (states : edgeStates (soloCode prm src f ms) (siteDerivationFor src (soloCode prm src f ms)) ins = some ts) :
    joinFormed j fs ts = true ∧ (∀ t ∈ ts, t.knownRooted = true) ∧ ∀ t ∈ ts, t.namesJoin j = false := by
  have here := formed_of_owes ok to inside
  have named := ((solo_named prm src f ms).into q).2
  rw [into] at named
  obtain ⟨ss, ordinary, same⟩ := edges_differ (fun x mem t at_ => by
    have edge := List.mem_append_left (SymCode.nextInputs (soloCode prm src f ms) q)
      (show x ∈ (SymCode.into (soloCode prm src f ms) q : Into (siteStateSetting src) SPt).edges by
        rw [into]; exact mem)
    exact (judged_edge ok (froms x mem) to inside edge at_).beside) states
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
  · obtain ⟨s, among, beside⟩ := same.source t mem
    have rooted := List.all_eq_true.1 joined.1.2 s among
    obtain ⟨⟨F, rfl⟩, _⟩ := beside.differ.facts
    exact rooted
  · unfold joinFormed at formed
    simp only [Bool.and_eq_true, List.all_eq_true] at formed
    simpa using (formed.1.1.1.1.2 t mem).1

#print axioms joined_differ
#print axioms judged_edge
#print axioms judged_join

end Kernel.SiteEdges
