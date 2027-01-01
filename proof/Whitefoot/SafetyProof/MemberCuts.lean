module

public import Whitefoot.SafetyProof.MemberValues

/-! # Entering successive ordered members on one strand [PAR-1, PAR-2]

The code for a private iteration has no back edge to its header.
Save the cut before the header while a nested activation runs. Each
sibling starts there with its own index. The stack contains controls
and arrivals, with no run or chosen valuation in the step relation. -/

@[expose] public section

namespace Kernel.SiteEdges

open StateProof SiteSteps

structure ActiveCut (src : Source) where
  id : ActId
  region : SPt → Prop
  cut : EdgeCut src

variable {src : Source} {prm : RowParams} {f : SourceFn} {ms : List SoloMember}
  {derive : SiteState src → Obligation → Bool} {D : SPt → Prop} {row : List RowEntry}
  {alive : String → Prop} {bound : List (String × Owned)} {root : Entered src}

/-- Choices used by a node at the outermost member's entry. -/
def EntryChoices (root : Entered src) (v : SValuation) : Prop :=
  ∀ j, (∃ n ∈ root.state.nodes, n.namesJoin j = true) → v.took j = root.value.took j

/-- Keep the name as well as its choice so that the next activation
can use freshness even for names mentioned only in conditions. -/
def NamedChoices (root : Entered src) (s : SiteState src) (v : SValuation) : Prop :=
  ∀ j, root.state.namesJoin j = true → v.took j = root.value.took j ∧ s.namesJoin j = true

/-- The activation's own run, keeping the original member's inputs
through any intervening nested entries. -/
def ActiveCut.Reached (prm : RowParams) (f : SourceFn) (ms : List SoloMember)
    (derive : SiteState src → Obligation → Bool) (D : SPt → Prop) (row : List RowEntry)
    (alive : String → Prop) (bound : List (String × Owned)) (root : Entered src) (x : ActiveCut src) : Prop :=
  ∃ e : Entered src, e.region = x.region ∧ SiteSteps.Begun (some root) e.state e.value ∧
    RunGround prm src f ms derive D row alive (some e) bound ∧
    x.cut.Reached prm f ms derive D row alive x.id (some e) ∧ NamedChoices root e.state e.value

theorem ActiveCut.initial (G : RunGround prm src f ms derive D row alive (some root) bound) (id : ActId) :
    ActiveCut.Reached prm f ms derive D row alive bound root ⟨id, root.region, EnteredCut root⟩ := by
  refine ⟨root, rfl, ?_, G, MemberRun.begin_ rfl, fun _ used => ⟨rfl, used⟩⟩
  intro m eq
  cases Option.some.inj eq
  exact ⟨(G.begun root rfl).2.measured.wf.wellFormed, fun _ h => h, fun _ _ => rfl⟩

private theorem through_entry {e : Entered src} {s : SiteState src} {v : SValuation}
    (first : SiteSteps.Begun (some root) e.state e.value) (next : SiteSteps.Begun (some e) s v) :
    SiteSteps.Begun (some root) s v := by
  obtain ⟨wf, sub, kept⟩ := next e rfl
  exact first.onward wf sub kept

theorem ActiveCut.Reached.point {x : ActiveCut src}
    (h : x.Reached prm f ms derive D row alive bound root) {s : SiteState src}
    (look : codeAt prm src f ms derive x.cut.point = some s) :
    ∃ v, SitePoint row alive s x.cut.arrival x.cut.prior v ∧ SiteSteps.Begun (some root) s v := by
  obtain ⟨e, _, first, G, run, _⟩ := h
  obtain ⟨v, point, visits⟩ := MemberRun.point G run look
  exact ⟨v, point, through_entry first visits.begun⟩

/-- The currently selected valuation agrees with the original member
even when its frame is running a different activation. -/
theorem ActiveCut.Reached.choices {x : ActiveCut src}
    (h : x.Reached prm f ms derive D row alive bound root) {s : SiteState src} {v : SValuation}
    (point : SitePoint row alive s x.cut.arrival x.cut.prior v) : EntryChoices root v := by
  obtain ⟨e, _, _, G, run, inherited⟩ := h
  intro j named
  have used : root.state.namesJoin j = true := by
    obtain ⟨n, mem, useNode⟩ := named
    simp only [State.namesJoin, Bool.or_eq_true, List.any_eq_true]
    exact .inr ⟨n, mem, useNode⟩
  obtain ⟨same, present⟩ := inherited j used
  have kept := MemberRun.named_run G (MemberRun.run run) (m := e) rfl j present ⟨v, point.measured.input⟩
  rw [point.measured.covered.1, kept.1, ← (G.begun e rfl).2.measured.covered.1]
  exact same

theorem ActiveCut.Reached.named {x : ActiveCut src}
    (h : x.Reached prm f ms derive D row alive bound root) {s : SiteState src} {v : SValuation}
    (look : codeAt prm src f ms derive x.cut.point = some s)
    (point : SitePoint row alive s x.cut.arrival x.cut.prior v) : NamedChoices root s v := by
  obtain ⟨e, _, _, G, run, inherited⟩ := h
  intro j used
  obtain ⟨same, present⟩ := inherited j used
  obtain ⟨current, kept⟩ := MemberRun.state_choice G run (m := e) rfl look point j present
  exact ⟨current.trans same, kept⟩

#print axioms ActiveCut.Reached.named
#print axioms ActiveCut.Reached.choices

/-- Edges of one transition, allowing a switch of activation between
two ordinary segments. Only the top cut can move. -/
inductive CutSteps (prm : RowParams) (src : Source) (f : SourceFn) (ms : List SoloMember)
    (derive : SiteState src → Obligation → Bool) (D : SPt → Prop) (row : List RowEntry)
    (alive : String → Prop) : List (ActiveCut src) → List (ActiveCut src) → Prop where
  | ordinary {id region a b rest}
      (edges : ∀ e : Entered src, e.region = region →
        Segment prm src f ms derive D row alive id (some e) a b) :
      CutSteps prm src f ms derive D row alive (⟨id, region, a⟩ :: rest) (⟨id, region, b⟩ :: rest)
  | statement {x : ActiveCut src} {rest} {st : SiteState src} (y : StrandId) (region : SPt → Prop)
      (look : codeAt prm src f ms derive x.cut.point = some st) :
      CutSteps prm src f ms derive D row alive (x :: rest)
        (⟨(y,0), region, ⟨x.cut.point, x.cut.arrival, x.cut.prior, []⟩⟩ :: x :: rest)
  | iteration {x : ActiveCut src} {rest} {p : SPt} {st start : SiteState src}
      {acts : List (Act (siteStateSetting src))} {info : HeaderInfo} {b out} {n : Counted}
      {lower upper z : Int} {y : StrandId} (region : SPt → Prop)
      (look : codeAt prm src f ms derive x.cut.point = some st)
      (into : SymCode.into (soloCode prm src f ms) p = .header x.cut.point acts (alone info))
      (stated : codeAt prm src f ms derive p = some start)
      (taken : SiteSteps.SiteEdge row x.id st acts x.cut.arrival b x.cut.prior out)
      (range : CountedRange derive (siteActs st acts) b info n lower upper)
      (fresh : FreshPlacement (siteActs st acts) b (.binding (y,0) n.root))
      (low : lower ≤ z) (high : z < upper) (zero : 0 ≤ z) (limit : z < 2^64) :
      CutSteps prm src f ms derive D row alive (x :: rest)
        (⟨(y,0), region, ⟨p, launchedAt b y n.root z, FromLaunch (siteActs st acts) b out, []⟩⟩ :: x :: rest)
  | resume {x parent rest} :
      CutSteps prm src f ms derive D row alive (x :: parent :: rest) (parent :: rest)
  | append {a b c} : CutSteps prm src f ms derive D row alive a b →
      CutSteps prm src f ms derive D row alive b c → CutSteps prm src f ms derive D row alive a c

theorem CutSteps.advance {xs ys : List (ActiveCut src)}
    (edges : CutSteps prm src f ms derive D row alive xs ys)
    (before : ∀ x ∈ xs, ActiveCut.Reached prm f ms derive D row alive bound root x) :
    ∀ x ∈ ys, ActiveCut.Reached prm f ms derive D row alive bound root x := by
  induction edges with
  | ordinary edges =>
    intro x mem
    rcases List.mem_cons.mp mem with rfl | tail
    · obtain ⟨e, region, first, G, run, choices⟩ := before _ List.mem_cons_self
      exact ⟨e, region, first, G, (edges e region).advance G run, choices⟩
    · exact before _ (List.mem_cons_of_mem _ tail)
  | @statement parent rest st y region look =>
    intro x mem
    rcases List.mem_cons.mp mem with rfl | tail
    · have parentRun := before _ List.mem_cons_self
      obtain ⟨e, _, first, G, run, _⟩ := parentRun
      obtain ⟨v, point, visits⟩ := MemberRun.point G run look
      let child : Entered src := ⟨parent.cut.point, st, parent.cut.arrival, parent.cut.prior, v, region⟩
      refine ⟨child, rfl, through_entry first visits.begun, ?_, MemberRun.begin_ (m := child) rfl,
        (before _ List.mem_cons_self).named look point⟩
      refine ⟨G.reads, G.rules, G.listed, G.flat, G.starts, G.runs, G.formed, G.checks, ?_⟩
      intro m eq
      cases Option.some.inj eq
      exact ⟨look, point⟩
    · exact before _ tail
  | @iteration parent rest p st start acts info b out n lower upper z y region look into stated taken range fresh low high zero limit =>
    intro x mem
    rcases List.mem_cons.mp mem with rfl | tail
    · have parentRun := before _ List.mem_cons_self
      obtain ⟨e, _, first, G, run, _⟩ := parentRun
      obtain ⟨_, _, entries⟩ := MemberRun.nested G run look into stated taken range region
      obtain ⟨w, _, visits, ground, child⟩ := entries _ _ fresh low high zero limit
      refine ⟨_, rfl, through_entry first visits.begun, ground, child, ?_⟩
      have installed := (ground.begun _ rfl).2.measured
      obtain ⟨u, input, _⟩ := installed.input
      obtain ⟨same, _⟩ := taken.run.choices ⟨u, input⟩
      obtain ⟨_, point, _⟩ := MemberRun.point G run look
      have kept := (before _ List.mem_cons_self).named look point
      intro j named
      obtain ⟨old, present⟩ := kept j named
      refine ⟨(congrFun installed.covered.1 j).trans
        ((congrFun same j).trans ((congrFun point.measured.covered.1.symm j).trans old)), ?_⟩
      obtain ⟨wf, used⟩ := MemberRun.edge_name G.rules.laws taken.run point.measured.wf present
      have carry := (Carries.refl wf).header G.rules.laws derive range.formed
      have more := Extend.readMeasures_more G.rules.laws carry.wf
      have carried := carry.adds more.quiet.adds more.wf
      have eq := made_at G.formed.listed.once stated into
        (raw := Kernel.header _ derive (siteActs st acts) (alone info)) (by
          change ((codeAt prm src f ms derive parent.cut.point).map (fun s => siteActs s acts)).map _ = _
          rw [look]
          rfl)
      change start.namesJoin j = true
      rw [eq]
      exact DescribeProof.Headers.names_join carried.nodes carried.records used
    · exact before _ tail
  | resume => exact fun _ mem => before _ (List.mem_cons_of_mem _ mem)
  | append _ _ left right => exact right (left before)

#print axioms CutSteps.advance
end Kernel.SiteEdges

namespace Kernel.SiteEdges
open StateProof SiteSteps

variable {src : Source} {prm : RowParams} {f : SourceFn} {ms : List SoloMember}
  {derive : SiteState src → Obligation → Bool} {D : SPt → Prop} {row : List RowEntry}
  {alive : String → Prop} {bound : List (String × Owned)} {root : Entered src}
  {c : Started SiteCode} {env : Env} {y : StrandId} {fn : String} {os : List SiteOffset}

/-- Local to one successful equation. The supporting actions are those
of each ordinary segment and the edges into newly installed members. -/
def CutStepAt (c : Started SiteCode) (env : Env) (y : StrandId) (fn : String) (os : List SiteOffset)
    (prm : RowParams) (f : SourceFn) (ms : List SoloMember)
    (derive : SiteState src → Obligation → Bool) (D : SPt → Prop) (row : List RowEntry)
    (alive : String → Prop) (localAt : Machine SourcePt → List (ActiveCut src) → Prop)
    (u : Machine SourcePt) (xs : List (ActiveCut src)) : Prop :=
  ∀ w, stepBy c env.solo u y = some w →
    ∃ z rest, CutSteps prm src f ms derive D row alive xs (z :: rest) ∧
      localAt w (z :: rest) ∧ Aligned y fn os w z.cut

theorem reached_stack (G : RunGround prm src f ms derive D row alive (some root) bound)
    {localAt : Machine SourcePt → List (ActiveCut src) → Prop}
    (advance : ∀ u x rest, localAt u (x :: rest) → Aligned y fn os u x.cut →
      CutStepAt c env y fn os prm f ms derive D row alive localAt u (x :: rest))
    {start u : Machine SourcePt} {initial L : Ledger} {seen : List (Option Nat)}
    (birth : ∃ x rest, CutSteps prm src f ms derive D row alive
      [⟨(y,0), root.region, EnteredCut root⟩] (x :: rest) ∧
      localAt start (x :: rest) ∧ Aligned y fn os start x.cut)
    (path : OffsetsSeen c env y fn os start initial u seen L) :
    ∃ z rest, (∀ x ∈ z :: rest, ActiveCut.Reached prm f ms derive D row alive bound root x) ∧
      localAt u (z :: rest) ∧ Aligned y fn os u z.cut := by
  induction path with
  | start =>
    obtain ⟨x, rest, edges, first, aligned⟩ := birth
    refine ⟨x, rest, edges.advance ?_, first, aligned⟩
    intro x mem
    obtain rfl := List.mem_singleton.mp mem
    exact ActiveCut.initial G _
  | step _ step ih =>
    obtain ⟨x, rest, reached, source, here⟩ := ih
    obtain ⟨z, tail, steps, next, there⟩ := advance _ x rest source here _ step
    exact ⟨z, tail, steps.advance reached, next, there⟩

#print axioms reached_stack
end Kernel.SiteEdges
