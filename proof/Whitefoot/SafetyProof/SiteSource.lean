module

public import Whitefoot.DescribeProof.LedCuts
public import Whitefoot.SafetyProof.QuotientStates
public import Whitefoot.SafetyProof.SiteReferents
public import Whitefoot.SafetyProof.SiteTaken

/-!
# The edges a site judges, as edges an evaluation is taken along [PAR-1, OP-17, STATE-1]

What an evaluation does of the acts of an edge is proved of any edges that have
what the proof reads of them (`EdgeSource`, `EdgeFacts`). Here the edges are
those a site judges: of the function's own code with the headers of the members
set aside (`SiteEdge`), from any point judged, and not only from a member's first
one. Their states are the site's own (`siteStatesOf`).

The judgments of a subscript are answered in the site's states, which have facts
of the operations beside those of the ordinary steps. A run along an edge is
covered there too (`judged_beside`), since it takes the site's steps as well
(`performs_taken`). So the edges have what an evaluation reads of them
(`site_facts`), and wherever an evaluation is on one of them the run so far has
taken the site's steps with its own operands and results (`site_performs`).

What these take as given is named where it is used: that each operation has the
type its row gives (`ResultsTyped`).
-/

@[expose] public section


namespace Kernel.SiteEdges

open StateProof StateProof.SourceEdges StateProof.Extend DescribeProof.Formed SiteSteps
open DescribeProof (EdgeSource EdgeTyping EdgeFacts JudgedBeside Referents)
open DescribeProof.RootTypes (Want)
open QuotientProof (Published RowsFrom asked_soundly)
open SoloArgumentNames (Free)

/-! ## The edges -/

section Edges

variable (prm : RowParams) (src : Source) (f : SourceFn) (ms : List SoloMember)

/-- The derivation the site's code is judged with. -/
abbrev siteJudge : SiteState src → Obligation → Bool := siteDerivationFor src (soloCode prm src f ms)

/-- The acts of an edge of the site's code from the point `p`, with the state they begin in. `D`
holds of the points judged.

- `plain`: an edge into a point, or one a header takes again.
- `after`: the acts that take a call's result, from the state the call leaves. -/
inductive SiteEdge (D : SPt → Prop) (p : SPt) : SiteState src → List (Act (siteStateSetting src)) → Prop
  | plain (q : SPt) {st : SiteState src} {acts : List (Act (siteStateSetting src))}
      (inside : q ∈ (soloCode prm src f ms).order)
      (edge : (p, acts) ∈ (SymCode.into (soloCode prm src f ms) q : Into (siteStateSetting src) SPt).edges ++
        SymCode.nextInputs (soloCode prm src f ms) q)
      (judged : D p) (look : (siteStatesOf (soloCode prm src f ms) (siteJudge prm src f ms)).lookup p = some st)
      (formed : EdgeFormed st acts)
      (clean : siteFaults (siteStateParams src prm) (siteJudge prm src f ms) (some st) acts = []) :
      SiteEdge D p st acts
  | after (q : SPt) {st : SiteState src} {before after : List (Act (siteStateSetting src))}
      {info : CallInfo (siteStateSetting src)} (inside : q ∈ (soloCode prm src f ms).order)
      (into : SymCode.into (soloCode prm src f ms) q = Into.continuation p before info after)
      (judged : D q) (look : (siteStatesOf (soloCode prm src f ms) (siteJudge prm src f ms)).lookup p = some st)
      (formed : EdgeFormed (callContinuation _ (siteActs st before) info) after)
      (clean : siteFaults (siteStateParams src prm) (siteJudge prm src f ms)
        (some (callContinuation _ (siteActs st before) info)) after = []) :
      SiteEdge D p (callContinuation _ (siteActs st before) info) after

end Edges

variable {prm : RowParams} {src : Source} {f : SourceFn} {ms : List SoloMember} {D : SPt → Prop} {p : SPt}
  {st : SiteState src} {acts pre post : List (Act (siteStateSetting src))}

namespace SiteEdge

/-- Each act is formed where the site takes it. -/
theorem steps (h : SiteEdge prm src f ms D p st acts) : EdgeFormed st acts := by
  cases h with
  | plain _ _ _ _ _ formed _ => exact formed
  | after _ _ _ _ _ formed _ => exact formed

theorem faultless (h : SiteEdge prm src f ms D p st acts) :
    siteFaults (siteStateParams src prm) (siteJudge prm src f ms) (some st) acts = [] := by
  cases h with
  | plain _ _ _ _ _ _ clean => exact clean
  | after _ _ _ _ _ _ clean => exact clean

theorem batch (h : SiteEdge prm src f ms D p st acts) : Batch acts := by
  have named := solo_named prm src f ms
  cases h with
  | plain q _ edge _ _ _ _ =>
    rcases edge_listed (states := siteStatesOf (soloCode prm src f ms) (siteJudge prm src f ms)) edge with rfl | listed
    · exact fun _ mem => by cases mem
    · exact named.edge listed
  | after q _ into _ _ _ _ =>
    have shaped := (named.into q).1
    rw [into] at shaped
    exact fun act mem => shaped act (List.mem_append_right _ mem)

/-- No node of the state an edge begins in is named as a quotient's bound variable. -/
theorem free (h : SiteEdge prm src f ms D p st acts) : Free st := by
  have named := solo_named prm src f ms
  cases h with
  | plain _ _ _ _ look _ _ => exact states_free named look
  | after q _ into _ look _ _ =>
    obtain ⟨shaped, makes⟩ := named.into q
    rw [into] at shaped makes
    exact free_from ((siteActs_named (fun act mem => shaped act (List.mem_append_left _ mem)) _).trans
      (NamesFrom.callContinuation _ makes)) (states_free named look)

end SiteEdge

theorem EdgeFormed.first (h : EdgeFormed st (pre ++ post)) : EdgeFormed st pre :=
  ⟨fun before act after eq => h.formed before act (after ++ post) (by rw [eq]; simp),
    fun before name r args ty after eq => h.kept before name r args ty (after ++ post) (by rw [eq]; simp)⟩

section Typing

variable {bound : List (String × Owned)} (reads : SiteReads src prm bound) (laws : StateLaws (siteStateSetting src))
  (hf : f ∈ src.fns) (starts : ∀ sig, (siteStateParams src prm).entry f = some sig → sig.formed = true)
  (F : PointsFormed (soloCode prm src f ms) (siteJudge prm src f ms) D)

include reads laws hf starts F

/-- The states along such an edge have the types of the source's names. -/
theorem SiteEdge.typed (h : SiteEdge prm src f ms D p st acts) (split_ : acts = pre ++ post) :
    WF (st.applyAll pre) ∧
      DescribeProof.RootTypes.Typed (Want prm (siteSourceParams src prm) src f p.pos p.phase) (st.applyAll pre) := by
  have named := h.batch
  cases h with
  | plain q inside edge judged look formed _ =>
    exact (edge_typed reads laws hf starts F inside edge judged look (edge_differ formed named (.refl _)).1 split_).2
  | after q inside into judged look _ _ => exact (after_typed reads laws hf starts F inside into judged look split_).2

/-- The state it begins in knows of the formals as referents alone. -/
theorem SiteEdge.referents (h : SiteEdge prm src f ms D p st acts) : Referents st := by
  have named := h.batch
  cases h with
  | plain q inside edge judged look formed _ =>
    exact referents_of reads hf starts (edge_good reads laws hf starts F inside edge judged look
      (edge_differ formed named (.refl _)).1 (pre := []) (post := acts) rfl).2
  | after q inside into judged look _ _ =>
    exact referents_of reads hf starts
      (after_good reads laws hf starts F inside into judged look (pre := []) (List.nil_append _).symm).2

/-- An ordinary range parameter's referent lists its elements along it. -/
theorem SiteEdge.runs (h : SiteEdge prm src f ms D p st acts) (split_ : acts = pre ++ post) :
    FormsProof.RunsListed (siteStateSetting src) (st.applyAll pre) := by
  have named := h.batch
  cases h with
  | plain q inside edge judged look formed _ =>
    exact edge_runs reads laws hf starts F inside edge judged look (edge_differ formed named (.refl _)).1 split_
  | after q inside into judged look _ _ => exact after_runs reads laws hf starts F inside into judged look split_

/-- The families of each state of the site along it are as their rows publish them. -/
theorem SiteEdge.published (h : SiteEdge prm src f ms D p st (pre ++ post)) :
    Published (siteActs st pre).facts := by
  have named := solo_named prm src f ms
  have batch := h.batch
  have well : WF (st.applyAll []) := (h.typed reads laws hf starts F (pre := []) (List.nil_append _).symm).1
  have begun : Published st.facts := by
    cases h with
    | plain _ _ _ judged look _ _ => exact states_published laws named F (siteTable_some.2 ⟨judged, look⟩)
    | @after q s before _ info inside into judged look _ _ =>
      have formed := F.each q inside judged
      obtain ⟨shaped, makes⟩ := named.into q
      rw [into] at formed shaped makes
      obtain ⟨edge, asked, _⟩ := formed.2 s look
      have there : siteTable (soloCode prm src f ms) (siteJudge prm src f ms) D p = some s :=
        siteTable_some.2 ⟨formed.1, look⟩
      exact (call_published laws edge (fun act mem => shaped act (List.mem_append_left _ mem)) asked makes
        (siteTable_wf laws named F there) (states_free named look) (states_published laws named F there)).2.2
  exact edge_published laws (EdgeFormed.first h.steps) (fun act mem => batch act (List.mem_append_left _ mem))
    well h.free begun

end Typing

/-- **Every edge between two points of an accepted member is one**, from the member's first
point or any other. The judgment gives the formation and the clean acts. -/
theorem member_edge {m : SoloMember} {q : SPt} (ok : m.owesNothing prm src f (soloCode prm src f ms) = true)
    (from_ : m.holds f.name p = true) (to : m.holds f.name q = true) (inside : q ∈ (soloCode prm src f ms).order)
    (edge : (p, acts) ∈ (SymCode.into (soloCode prm src f ms) q : Into (siteStateSetting src) SPt).edges ++
      SymCode.nextInputs (soloCode prm src f ms) q)
    (judged : D p) (look : (siteStatesOf (soloCode prm src f ms) (siteJudge prm src f ms)).lookup p = some st) :
    SiteEdge prm src f ms D p st acts := by
  have steps := judged_steps ok from_ to inside edge look
  refine .plain q inside edge judged look ⟨steps.formed, steps.kept⟩ ?_
  rcases edge_listed (states := siteStatesOf (soloCode prm src f ms) (siteJudge prm src f ms)) edge with rfl | listed
  · rfl
  · rw [look] at listed
    exact MemberEntry.cleanEdge ok from_ listed

/-! ## The arrivals -/

/-- The edges the site judges from a point, taken from the arrivals `B` gives: the stores hold
the named constants, and the facts of operations the site's state has are of typed operands where
the arrival is covered. `row` says where a row stands. -/
def siteSource (prm : RowParams) (src : Source) (f : SourceFn) (ms : List SoloMember) (D : SPt → Prop) (p : SPt)
    (B : SiteState src → ArrivalAt (siteStateSetting src) → (SValuation → Prop) → Prop)
    (row : List RowEvent → List (Act (siteStateSetting src)) → SiteState src → ArrivalAt (siteStateSetting src) →
      (SValuation → Prop) → Prop) : EdgeSource (siteStateSetting src) where
  edge := SiteEdge prm src f ms D p
  begins st a inputs := (∃ acts, SiteEdge prm src f ms D p st acts) ∧ StoresFold a ∧
    (∀ v, inputs v → CoversUnder _ st a v → RowsTyped st v) ∧ B st a inputs
  row := row
  told := True

variable {B : SiteState src → ArrivalAt (siteStateSetting src) → (SValuation → Prop) → Prop}
  {row : List RowEvent → List (Act (siteStateSetting src)) → SiteState src → ArrivalAt (siteStateSetting src) →
    (SValuation → Prop) → Prop}

theorem ResultsTyped.first (h : ResultsTyped st (pre ++ post)) : ResultsTyped st pre :=
  fun before name r args ty after occ row rt eq =>
    h before name r args ty (after ++ post) occ row rt (by rw [eq]; simp)

/-- A run part of the way along an edge of the site has taken the site's steps. -/
theorem steps_taken (laws : StateLaws (siteStateSetting src)) (edge : SiteEdge prm src f ms D p st (pre ++ post))
    (well : st.WellFormed = true) (results : ResultsTyped st (pre ++ post)) {a b : ArrivalAt (siteStateSetting src)}
    {inputs held : SValuation → Prop} (begins : (siteSource prm src f ms D p B row).begins st a inputs)
    (taken : ActsTaken _ st pre a b inputs held) (ran : (siteSource prm src f ms D p B row).Ran st pre b held) :
    ∃ out, Performs st pre a b inputs out ∧ SiteBeside held out (st.applyAll pre) (siteActs st pre) b := by
  obtain ⟨_, folds, typed, _⟩ := begins
  exact performs_taken laws taken (.start well edge.free typed fun _ => folds) (EdgeFormed.first edge.steps)
    (fun act mem => edge.batch act (List.mem_append_left _ mem)) (fun w holds covers => ran trivial w holds covers)
    (ResultsTyped.first results)

/-- **The states a site judges an edge in are beside those of the ordinary steps**: they have
the same values, and a run that takes the steps is covered there too. -/
theorem judged_beside (laws : StateLaws (siteStateSetting src)) (edge : SiteEdge prm src f ms D p st (pre ++ post))
    (well : st.WellFormed = true) (results : ResultsTyped st (pre ++ post)) :
    JudgedBeside (siteSource prm src f ms D p B row) st pre (siteActs st pre) where
  alike := (edge_differ (EdgeFormed.first edge.steps) (fun act mem => edge.batch act (List.mem_append_left _ mem))
    (.refl _)).2
  wellFormed := fun _ => (edge_wf laws (EdgeFormed.first edge.steps) (wellFormed_iff.1 well)).wellFormed
  covers := fun begins taken ran v holds covers => by
    obtain ⟨_, _, beside⟩ := steps_taken laws edge well results begins taken ran
    exact (beside.beside.right v holds covers).2

/-! ## The reader -/

/-- What a reader says in the terms of a setting of its states, beside the states and the
judgments of them. An evaluation reads none of it. -/
structure StateParts (R : Reader) (setting : SourceProgram → StateSetting) where
  history : (p : SourceProgram) → Array Event → (setting p).History
  ownType : (p : SourceProgram) → (setting p).Ty → Option R.BodyTy
  declaration : (p : SourceProgram) → String →
    Option (EntrySig (setting p) × (setting p).Ty × List (setting p).Ty)
  hostArguments : (p : SourceProgram) → SourcePt → ActId → Store → List (RootEntry (setting p).toRelSetting)
  inputTy : (p : SourceProgram) → SourcePt → Option (setting p).Ty

/-- The reader of the same sources with other states. -/
abbrev withStates (R : Reader) (setting : SourceProgram → StateSetting)
    (stateParams : (p : SourceProgram) → SourceStateParams (setting p))
    (derives : (p : SourceProgram) → State (setting p) → Obligation → Bool) (parts : StateParts R setting) : Reader :=
  { R with
    setting := setting
    stateParams := stateParams
    derives := derives
    history := parts.history
    ownType := parts.ownType
    declaration := parts.declaration
    hostArguments := parts.hostArguments
    inputTy := parts.inputTy }

/-- What a reader of a site's states says beside them. -/
abbrev SiteParts (R : Reader) : Type := StateParts R fun p => siteStateSetting (R.source p)

/-- The reader of the same sources whose states are a site's. -/
abbrev siteReader (R : Reader) (parts : SiteParts R) : Reader :=
  withStates R (fun p => siteStateSetting (R.source p)) (fun p => siteSourceParams (R.source p) (R.params p))
    (fun _ => rowDerives) parts

section Reader

variable {R : Reader} {parts : SiteParts R} {program : SourceProgram} {fr : Frame SourcePt} {fn : SourceFn}
  {ms : List SoloMember} {D : SPt → Prop}
  {B : SiteState (R.source program) → ArrivalAt (siteStateSetting (R.source program)) → (SValuation → Prop) → Prop}
  {row : List RowEvent → List (Act (siteStateSetting (R.source program))) → SiteState (R.source program) →
    ArrivalAt (siteStateSetting (R.source program)) → (SValuation → Prop) → Prop}

/-- **The edges the site judges from the point of a frame have the types of the source.** -/
theorem site_typing
    (reads : SiteReads (R.source program) (R.params program) (Code.consts (P := SourcePt) (R.code program)))
    (laws : StateLaws (siteStateSetting (R.source program))) (found : (R.source program).fn? fr.point.fn = some fn)
    (starts : ∀ sig, (siteStateParams (R.source program) (R.params program)).entry fn = some sig → sig.formed = true)
    (F : PointsFormed (soloCode (R.params program) (R.source program) fn ms)
      (siteJudge (R.params program) (R.source program) fn ms) D) :
    EdgeTyping (siteReader R parts) program fr fn
      (siteSource (R.params program) (R.source program) fn ms D (SPt.of fr.point) B row) where
  reads := reads
  laws := laws
  fn_ := found
  formed := fun {_ _} (h : SiteEdge _ _ _ _ _ _ _ _) => (edge_differ h.steps h.batch (.refl _)).1
  formals := by
    intro st a inputs begins
    obtain ⟨⟨acts, h⟩, _⟩ := begins
    exact ⟨(h.typed reads laws (List.mem_of_find?_eq_some found) starts F (pre := []) (List.nil_append _).symm).1.wellFormed,
      h.referents reads laws (List.mem_of_find?_eq_some found) starts F⟩
  typed := fun {_ _ _ _} (h : SiteEdge _ _ _ _ _ _ _ _) split_ =>
    h.typed reads laws (List.mem_of_find?_eq_some found) starts F split_
  listed := fun {_ _ _ _} (h : SiteEdge _ _ _ _ _ _ _ _) split_ =>
    h.runs reads laws (List.mem_of_find?_eq_some found) starts F split_

/-- **They have what an evaluation reads of edges.** The bound of a subscript and the variant of
a payload step are what the site derives at its own state (`SoloMember.indexFaultsAt`,
`SoloMember.payloadFaultsAt`), by a derivation that is sound there. -/
theorem site_facts
    (reads : SiteReads (R.source program) (R.params program) (Code.consts (P := SourcePt) (R.code program)))
    (laws : StateLaws (siteStateSetting (R.source program))) (found : (R.source program).fn? fr.point.fn = some fn)
    (starts : ∀ sig, (siteStateParams (R.source program) (R.params program)).entry fn = some sig → sig.formed = true)
    (F : PointsFormed (soloCode (R.params program) (R.source program) fn ms)
      (siteJudge (R.params program) (R.source program) fn ms) D)
    (results : ∀ {st acts}, SiteEdge (R.params program) (R.source program) fn ms D (SPt.of fr.point) st acts →
      ResultsTyped st acts) :
    EdgeFacts (siteReader R parts) program fr fn
      (siteSource (R.params program) (R.source program) fn ms D (SPt.of fr.point) B row) where
  toEdgeTyping := site_typing reads laws found starts F
  folds := by
    intro st a inputs begins
    obtain ⟨_, folds, _⟩ := begins
    exact folds
  subscripts := by
    intro st pre post act base i front tl h place
    have h : SiteEdge (R.params program) (R.source program) fn ms D (SPt.of fr.point) st (pre ++ act :: post) := h
    obtain ⟨rest, split_, _⟩ := LedAlike.evaluating_split
      ((⟨base, front ++ .index i :: tl⟩ : ActPath).namesTo (front.length + 1)) pre
    have first_ : SiteEdge (R.params program) (R.source program) fn ms D (SPt.of fr.point) st
        (evaluating ((⟨base, front ++ .index i :: tl⟩ : ActPath).namesTo (front.length + 1)) pre ++
          (rest ++ act :: post)) := by
      rw [← List.append_assoc, ← split_]
      exact h
    obtain ⟨r, length, asked⟩ := SoloMember.indexFaultsAt h.faultless place
    have hf := List.mem_of_find?_eq_some found
    have views := (first_.published reads laws hf starts F).rows ((RowsFrom.lengthAt length).trans
      (RowsFrom.bindOperand r.1 "the offset" "the offset's version" i))
    obtain ⟨d, sound, asked⟩ := asked_soundly laws views asked
    have well : WF (st.applyAll []) := (h.typed reads laws hf starts F (pre := []) (List.nil_append _).symm).1
    exact ⟨_, d, judged_beside laws first_ well.wellFormed (results first_), sound, r, length, asked⟩
  payloads := by
    intro st pre post act base variant g front tl h place
    have h : SiteEdge (R.params program) (R.source program) fn ms D (SPt.of fr.point) st (pre ++ act :: post) := h
    obtain ⟨rest, split_, _⟩ := FormsProof.settled_split
      (⟨base, front ++ .payload variant g :: tl⟩ : ActPath) front.length pre
    have first_ : SiteEdge (R.params program) (R.source program) fn ms D (SPt.of fr.point) st
        ((⟨base, front ++ .payload variant g :: tl⟩ : ActPath).settled front.length pre ++
          (rest ++ act :: post)) := by
      rw [← List.append_assoc, ← split_]
      exact h
    obtain ⟨view, enum, ty, bound, asked⟩ := SoloMember.payloadFaultsAt h.faultless place
    have hf := List.mem_of_find?_eq_some found
    have views := (first_.published reads laws hf starts F).rows (RowsFrom.bindPlace bound)
    obtain ⟨d, sound, asked⟩ := asked_soundly laws views asked
    have well : WF (st.applyAll []) := (h.typed reads laws hf starts F (pre := []) (List.nil_append _).symm).1
    exact ⟨_, d, judged_beside laws first_ well.wellFormed (results first_), sound, view, enum, ty, bound, asked⟩

/-- **Wherever an evaluation is on an edge of the site, the run has taken the site's steps so
far**, with its own operands and results at each operation, and the site's state there covers it. -/
theorem site_performs
    (typing : EdgeTyping (siteReader R parts) program fr fn
      (siteSource (R.params program) (R.source program) fn ms D (SPt.of fr.point) B row))
    (results : ∀ {st acts}, SiteEdge (R.params program) (R.source program) fn ms D (SPt.of fr.point) st acts →
      ResultsTyped st acts)
    {acts : List (Act (siteStateSetting (R.source program)))} {st : SiteState (R.source program)}
    {a : ArrivalAt (siteStateSetting (R.source program))} {held : SValuation → Prop}
    (on : (siteSource (R.params program) (R.source program) fn ms D (SPt.of fr.point) B row).At acts st a held) :
    ∃ st0 a0 before after inputs out,
      SiteEdge (R.params program) (R.source program) fn ms D (SPt.of fr.point) st0 (before ++ acts ++ after) ∧
      B st0 a0 inputs ∧ st = st0.applyAll before ∧ Performs st0 before a0 a inputs out ∧
      SiteBeside held out st (siteActs st0 before) a := by
  obtain ⟨st0, a0, before, after, inputs, edge, rfl, begins, taken, ran⟩ := on
  have edge : SiteEdge (R.params program) (R.source program) fn ms D (SPt.of fr.point) st0
    (before ++ acts ++ after) := edge
  have whole : SiteEdge (R.params program) (R.source program) fn ms D (SPt.of fr.point) st0
      (before ++ (acts ++ after)) := by
    rw [← List.append_assoc]
    exact edge
  have well : WF (st0.applyAll []) := (typing.typed (pre := []) edge rfl).1
  obtain ⟨out, performed, beside⟩ := steps_taken typing.laws whole well.wellFormed (results whole) begins taken ran
  obtain ⟨_, _, _, given⟩ := begins
  exact ⟨st0, a0, before, after, inputs, out, edge, given, rfl, performed, beside⟩

end Reader

#print axioms member_edge
#print axioms judged_beside
#print axioms site_typing
#print axioms site_facts
#print axioms site_performs

end Kernel.SiteEdges
