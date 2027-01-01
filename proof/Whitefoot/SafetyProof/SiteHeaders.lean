module

public import Whitefoot.SafetyProof.SiteJoins

/-!
# The headers of a member's own table are formed [STATE-5]

The judgment checks a loop's header on the states the ordinary steps leave along
its edges, while a visit of the header in a member's own table has the states
its site's steps leave (`siteActs`), with the facts of the operations beside
them. The form of a header reads no fact (`formed_beside`). What its next-header
inputs keep reads one, that the counter was below its upper endpoint, and a
site's step keeps each fact (`kept_beside`). `judged_header` gives both for each
header of an accepted member.
-/

@[expose] public section


namespace Kernel.SiteEdges

open StateProof StateProof.SourceEdges DescribeProof.Formed SiteSteps

section Related

variable {σ : StateSetting} {s t : State σ}

/-! ## The state of a header -/

/-- `t` is `s` with other facts. -/
def Alike (s t : State σ) : Prop := ∃ F, t = { s with facts := F }

namespace Alike

theorem symm (h : Alike s t) : Alike t s := by
  obtain ⟨F, rfl⟩ := h
  exact ⟨s.facts, rfl⟩

theorem trans {u : State σ} (h : Alike s t) (h' : Alike t u) : Alike s u := by
  obtain ⟨F, rfl⟩ := h
  obtain ⟨G, rfl⟩ := h'
  exact ⟨G, rfl⟩

theorem addFact (s : State σ) (id : String) (c : Cond) (f : Stated) (src : FactSource)
    (route : Option (String × String)) : Alike s (s.addFact id c f src route) := by
  unfold State.addFact
  split
  · exact ⟨s.facts, rfl⟩
  · exact ⟨_, rfl⟩

theorem renamed (h : Alike s t) (g : List (String × String) → List (String × String)) :
    Alike { s with names := g s.names } { t with names := g t.names } := by
  obtain ⟨F, rfl⟩ := h
  exact ⟨F, rfl⟩

theorem apart (h : Alike s t) (names : List String) : t.bindingsApart names = s.bindingsApart names := by
  obtain ⟨F, rfl⟩ := h
  rfl

end Alike

variable {N : String → Prop}

theorem bases_differ (h : Differ N s t) (info : HeaderInfo) : Differ N (headerBases s info) (headerBases t info) := by
  unfold Kernel.headerBases
  dsimp only
  rw [h.facts.projectionOf]
  refine Differ.foldl ?_ _ (Differ.foldl ?_ _ h)
  · intro _ _ _ h
    exact h.addNode _ _ _
  intro a b r h
  rw [h.facts.rootVer]
  cases a.rootVer r with
  | none => exact h
  | some ver =>
    dsimp only
    rw [h.facts.tyOf]
    cases a.tyOf ver with
    | none => exact h
    | some ty => exact (h.addNode _ _ _).setRoot _ _

theorem summaries_differ (h : Differ N s t) (info : HeaderInfo) :
    Differ N (headerSummaries s info) (headerSummaries t info) := by
  have bases := bases_differ h info
  have same : ∀ r ls, info.targets (headerBases t info) r ls = info.targets (headerBases s info) r ls := by
    intro r ls
    obtain ⟨⟨F, eq⟩, _⟩ := bases.facts
    rw [eq]
    rfl
  unfold headerSummaries
  simp only [same]
  refine Differ.foldl ?_ _ bases
  intro a b x h
  obtain ⟨r, ls⟩ := x
  dsimp only
  rw [h.facts.rootVer, h.facts.tyOf]
  cases (a.rootVer r).bind a.tyOf with
  | none => exact h
  | some ty =>
    have keys := Differ.foldl (f := fun (st : State σ) key => st.addNode key (.val .own) ty)
      (fun _ _ _ h => h.addNode _ _ _) (info.choiceNames r ls) h
    exact ((keys.addValue _ _ _).addNode _ _ _).setRoot _ _

/-- The states a header makes of two such states are so, whatever each derives
of the counter's upper endpoint. -/
theorem values_alike (h : Differ N s t) (derive derive' : State σ → Obligation → Bool) (info : HeaderInfo) :
    Alike (headerValues σ derive s info) (headerValues σ derive' t info) := by
  have base := summaries_differ h info
  unfold headerValues
  dsimp only
  cases info.counted with
  | none => exact base.facts.1
  | some b =>
    dsimp only
    have walks := base.valuesFor [b.lower, b.upper]
    generalize (headerSummaries s info).valuesFor [b.lower, b.upper] (fun _ => none) (some []) = left at walks ⊢
    generalize (headerSummaries t info).valuesFor [b.lower, b.upper] (fun _ => none) (some []) = right at walks ⊢
    obtain ⟨s', m⟩ := left
    obtain ⟨t', n⟩ := right
    obtain ⟨h', names, _⟩ := walks
    dsimp only at h' names ⊢
    rw [names]
    cases m.name b.lower with
    | none => exact h'.facts.1
    | some lo =>
      cases m.name b.upper with
      | none => exact h'.facts.1
      | some hi =>
        dsimp only
        rw [h'.facts.tyOf]
        cases s'.tyOf lo with
        | none => exact h'.facts.1
        | some ty =>
          dsimp only
          have built := ((h'.addValue b.value .own ty).addNode b.ver (.ver (.value b.value)) ty).setRoot b.root b.ver
          have inner := Alike.renamed built.facts.1 fun names => (b.name, b.root) :: names.filter (·.1 != b.name)
          refine Alike.trans (Alike.symm ?_) (Alike.trans inner ?_)
          · split
            · exact (Alike.addFact _ _ _ _ _ _).trans (Alike.addFact _ _ _ _ _ _)
            · exact Alike.addFact _ _ _ _ _ _
          · split
            · exact (Alike.addFact _ _ _ _ _ _).trans (Alike.addFact _ _ _ _ _ _)
            · exact Alike.addFact _ _ _ _ _ _

/-! ## Its form -/

private theorem both {a b c d : Bool} (left : a = b) (right : c = d) : (a && c) = (b && d) := by
  rw [left, right]

theorem AllBeside.all {ss ts : List (State σ)} (same : AllBeside ss ts) {p q : State σ → Bool}
    (each : ∀ (s : State σ) (F : List Fact), p { s with facts := F } = q s) : ts.all p = ss.all q := by
  induction same with
  | nil => rfl
  | cons one _ ih =>
    obtain ⟨⟨⟨⟨F, rfl⟩, _⟩, _⟩, _⟩ := one
    rw [List.all_cons, List.all_cons, each, ih]

theorem withBinder_facts (s : State σ) (F : List Fact) (h : HeaderInfo) (root : Option String) :
    ({ s with facts := F } : State σ).withBinder h root = { s.withBinder h root with facts := F } := by
  unfold State.withBinder
  cases h.counted <;> cases root <;> rfl

theorem base_apart (s : State σ) (F : List Fact) (h : HeaderInfo) (names : List String) :
    (baseBatchState { s with facts := F } h).bindingsApart names = (baseBatchState s h).bindingsApart names := by
  unfold baseBatchState
  rw [withBinder_facts]
  rfl

theorem next_apart (s : State σ) (F : List Fact) (h : HeaderInfo) (names : List String) :
    (nextBatchState { s with facts := F } h).bindingsApart names = (nextBatchState s h).bindingsApart names := by
  unfold nextBatchState
  rw [withBinder_facts]
  rfl

/-- **The form of a header reads no fact.** -/
theorem formed_beside {ss ts : List (State σ)} (h : FactsDiffer s t) (same : AllBeside ss ts) (info : HeaderInfo) :
    info.formedIn t ts = info.formedIn s ss := by
  obtain ⟨G, bases⟩ := (bases_differ h.all info).facts.1
  obtain ⟨⟨F, rfl⟩, _⟩ := h
  have version : ({ s with facts := F } : State σ).versionType = s.versionType := rfl
  unfold HeaderInfo.formedIn
  dsimp only
  rw [bases]
  refine both (both (both (both (both (both (both (both (both (both (both (both (both rfl rfl) rfl) rfl) ?_) ?_)
    rfl) rfl) rfl) ?_) rfl) ?_) ?_) ?_
  · exact base_apart _ _ _ _
  · exact same.all fun s F => both (both rfl (next_apart s F info _)) (next_apart s F info _)
  · cases info.counted with
    | none => rfl
    | some b =>
      dsimp only
      refine both rfl ?_
      simp only [version]
      generalize (s.names.lookup b.lower).bind (fun x => s.versionType x []) = lower
      generalize (s.names.lookup b.upper).bind (fun x => s.versionType x []) = upper
      cases lower with
      | none => rfl
      | some lo =>
        cases upper with
        | none => rfl
        | some hi => exact both rfl (same.all fun _ _ => rfl)
  · exact same.all fun _ _ => rfl
  · exact same.all fun _ _ => rfl
  · refine congrArg (List.all _) (funext fun x => ?_)
    exact congrArg (List.all _) (funext fun y => both rfl (same.all fun _ _ => rfl))

/-! ## What an iteration keeps -/

private theorem any_mono {α : Type} {o : Option α} {p q : α → Bool} (h : ∀ x, p x = true → q x = true)
    (here : o.any p = true) : o.any q = true := by
  cases o with
  | none => exact here
  | some x => exact h x here

/-- A further iteration counts one, below the upper endpoint, in each state that
has the facts of one that does. -/
theorem counts_beside {u : State σ} (beside : RowsBeside s t) {info : HeaderInfo} (counts : info.countsIn u s = true) :
    info.countsIn u t = true := by
  have kept := beside.kept
  obtain ⟨⟨F, rfl⟩, _⟩ := beside.differ.facts
  unfold HeaderInfo.countsIn at counts ⊢
  cases here : info.counted with
  | none => rfl
  | some b =>
    simp only [here, Option.all_some, Bool.and_eq_true] at counts ⊢
    refine ⟨⟨⟨counts.1.1.1, any_mono (fun u found => ?_) counts.1.1.2⟩, counts.1.2⟩, counts.2⟩
    obtain ⟨f, mem, ok⟩ := List.any_eq_true.1 found
    exact List.any_eq_true.2 ⟨f, kept f mem, ok⟩

theorem kept_beside {ss ts : List (State σ)} (h : FactsDiffer s t) (same : AllBeside ss ts) {info : HeaderInfo}
    (kept : info.keptByNexts s ss = true) : info.keptByNexts t ts = true := by
  obtain ⟨⟨F, rfl⟩, _⟩ := h
  unfold HeaderInfo.keptByNexts at kept ⊢
  rw [Bool.and_eq_true, List.all_eq_true] at kept ⊢
  refine ⟨kept.1, fun u mem => ?_⟩
  obtain ⟨r, among, beside⟩ := same.source u mem
  have one := kept.2 r among
  simp only [Bool.and_eq_true] at one ⊢
  have counts : info.countsIn { s with facts := F } u = true := counts_beside beside one.1.1.1
  obtain ⟨⟨G, rfl⟩, _⟩ := beside.differ.facts
  exact ⟨⟨⟨counts, one.1.1.2⟩, one.1.2⟩, one.2⟩

end Related

/-! ## The headers of a member -/

variable {src : Source} {prm : RowParams} {f : SourceFn}

theorem nexts_beside {lookup : SPt → Option (SiteState src)} :
    ∀ {edges : List (SPt × List (Act (siteStateSetting src)))},
    (∀ x ∈ edges, ∀ t, lookup x.1 = some t → RowsBeside (t.applyAll x.2) (siteActs t x.2)) →
      AllBeside (edges.filterMap fun (p, acts) => (lookup p).map (·.applyAll acts))
        (edges.filterMap fun (p, acts) => (lookup p).map fun st => siteActs st acts)
  | [], _ => .nil
  | (p, acts) :: edges, each => by
    have rest := nexts_beside fun x mem => each x (List.mem_cons_of_mem _ mem)
    have one := each (p, acts) List.mem_cons_self
    dsimp only at one
    rw [List.filterMap_cons, List.filterMap_cons]
    dsimp only
    cases found : lookup p with
    | none => exact rest
    | some t => exact .cons (one t found) rest

/-- **A header of an accepted member's own table is formed**, and its
next-header inputs keep what it takes from the state on entering the loop. What
it makes of that state reads each name its invariants have apart from the
constants, whatever is derived there. -/
theorem judged_header {m : SoloMember} {ms : List SoloMember} {q e : SPt} {info : HeaderInfo}
    {acts : List (Act (siteStateSetting src))} {st : SiteState src}
    (ok : m.owesNothing prm src f (soloCode prm src f ms) = true) (to : m.holds f.name q = true)
    (inside : q ∈ (soloCode prm src f ms).order) (from_ : m.holds f.name e = true)
    (froms : ∀ x ∈ SymCode.nextInputs (soloCode prm src f ms) q, m.holds f.name x.1 = true)
    (into : SymCode.into (soloCode prm src f ms) q = Into.header e acts info)
    (at_ : SiteSteps.siteAt (soloCode prm src f ms) (siteDerivationFor src (soloCode prm src f ms)) e = some st)
    (derive : SiteState src → Obligation → Bool) :
    let nexts := nextStates (soloCode prm src f ms) (siteDerivationFor src (soloCode prm src f ms)) q
    info.formedIn (siteActs st acts) nexts = true ∧ info.keptByNexts (siteActs st acts) nexts = true ∧
      (headerValues _ derive (siteActs st acts) info).bindingsApart
        (info.stated.flatMap Stated.names).eraseDups = true := by
  intro nexts
  have here := formed_of_owes ok to inside
  have enter := (judged_edge ok from_ to inside (acts := acts)
    (List.mem_append_left _ (by rw [into]; exact List.mem_singleton.2 rfl)) at_).beside
  have same := nexts_beside (edges := SymCode.nextInputs (soloCode prm src f ms) q) fun x mem t found =>
    (judged_edge ok (froms x mem) to inside (List.mem_append_right _ mem) found).beside
  unfold SymCode.formedAt at here
  dsimp only at here
  rw [into] at here
  simp only [Into.formedIn, at_, Option.map_some, Option.getD_some] at here
  have judged := (Bool.and_eq_true_iff.1 here).2
  have last := Bool.and_eq_true_iff.1 judged
  have apart := Bool.and_eq_true_iff.1 last.1
  have formed := (Bool.and_eq_true_iff.1 apart.1).2
  refine ⟨(formed_beside enter.differ.facts same info).trans formed,
    kept_beside enter.differ.facts same (Bool.and_eq_true_iff.1 last.2).2, ?_⟩
  exact (values_alike enter.differ _ derive info).apart _ |>.trans apart.2

/-- **Each state that goes on with a loop has the endpoints' names where the entering state
has them**, in an accepted member. -/
theorem judged_names {m : SoloMember} {ms : List SoloMember} {q e : SPt} {info : HeaderInfo}
    {acts : List (Act (siteStateSetting src))} {st : SiteState src}
    (ok : m.owesNothing prm src f (soloCode prm src f ms) = true) (to : m.holds f.name q = true)
    (inside : q ∈ (soloCode prm src f ms).order) (from_ : m.holds f.name e = true)
    (froms : ∀ x ∈ SymCode.nextInputs (soloCode prm src f ms) q, m.holds f.name x.1 = true)
    (into : SymCode.into (soloCode prm src f ms) q = Into.header e acts info)
    (at_ : SiteSteps.siteAt (soloCode prm src f ms) (siteDerivationFor src (soloCode prm src f ms)) e = some st) :
    ∀ t ∈ nextStates (soloCode prm src f ms) (siteDerivationFor src (soloCode prm src f ms)) q,
      ∀ y ∈ info.endpoints, t.names.lookup y = (siteActs st acts).names.lookup y := by
  intro t mem y is
  have here := formed_of_owes ok to inside
  have enter := (judged_edge ok from_ to inside (acts := acts)
    (List.mem_append_left _ (by rw [into]; exact List.mem_singleton.2 rfl)) at_).beside
  have same := nexts_beside (edges := SymCode.nextInputs (soloCode prm src f ms) q) fun x mem t found =>
    (judged_edge ok (froms x mem) to inside (List.mem_append_right _ mem) found).beside
  unfold SymCode.formedAt at here
  dsimp only at here
  rw [into] at here
  simp only [Into.formedIn, at_, Option.map_some, Option.getD_some] at here
  have last := Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 here).2
  have next := (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 last.2).1).1).2
  obtain ⟨s, among, beside⟩ := same.source t mem
  have one := Bool.and_eq_true_iff.1 (List.all_eq_true.1 next s among)
  have named := List.all_eq_true.1 one.2 y (List.mem_append.2 (.inl is))
  obtain ⟨⟨F, eq⟩, _⟩ := beside.differ.facts
  obtain ⟨⟨G, eq'⟩, _⟩ := enter.differ.facts
  rw [eq, eq']
  exact beq_iff_eq.1 named

#print axioms formed_beside
#print axioms kept_beside
#print axioms judged_header

end Kernel.SiteEdges
