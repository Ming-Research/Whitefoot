module

public import Whitefoot.SafetyProof.SiteSource
public import Whitefoot.SafetyProof.SiteWrites

/-!
# The writes of an edge a site judges [EFF-1, PAR-1]

The declaration of a function fixes the parameters its states know and the
type of each referent. So every state along an edge of the site's code has its
written regions under the row checked at the entry (`SiteEdge.rows`), and
every write names what the source may write (`SiteEdge.names`). `edge_support`
gives the evidence a part of an edge needs, from the start of the activation.
It asks about a run only for the value a write through a reference replaces.
-/

@[expose] public section


namespace Kernel.SiteEdges

open StateProof SiteSteps ReferentVersions DescribeProof

variable {prm : RowParams} {src : Source} {f : SourceFn} {ms : List SoloMember} {D : SPt → Prop} {p : SPt}
  {st : SiteState src} {acts pre post : List (Act (siteStateSetting src))} {bound : List (String × Owned)}

/-- Each written region of a declared parameter is under a written entry of
the row. Only the declaration is read. -/
def EntrySelected (σ : StateSetting) (sig : EntrySig σ) (entries : List RowEntry) : Prop :=
  ∀ x xty ty, (x, xty, true) ∈ sig.params → σ.referent xty = some ty →
    ∀ row ∈ (formalReads σ sig x).writes, ∀ store p h,
      captureTyped σ ty (formalReads σ sig x).mode store p h = true → ∀ eval,
        ∃ e ∈ entries, e.cat = .writes ∧ e.path.param = (formalReads σ sig x).parameter ∧
          CutSelects σ ty h (row.region eval) e.path ∧ CutSelects σ ty h (row.reached.region eval) e.path

section Source

variable (reads : SiteReads src prm bound) (laws : StateLaws (siteStateSetting src))
  (hf : f ∈ src.fns) (starts : ∀ sig, (siteStateParams src prm).entry f = some sig → sig.formed = true)
  (F : PointsFormed (soloCode prm src f ms) (siteJudge prm src f ms) D)

include reads laws hf starts F

/-- The states along such an edge know the referents the source fixes. -/
theorem SiteEdge.good (h : SiteEdge prm src f ms D p st acts) (split_ : acts = pre ++ post) :
    Extend.WF (st.applyAll pre) ∧ KnownReferents.Good (siteFixes src prm f) (st.applyAll pre) := by
  have named := h.batch
  cases h with
  | plain q inside edge judged look formed _ =>
    exact edge_good reads laws hf starts F inside edge judged look (edge_differ formed named (.refl _)).1 split_
  | after q inside into judged look _ _ => exact after_good reads laws hf starts F inside into judged look split_

/-- A direct write of such an edge names no referent, and no act stands for an effect. -/
theorem SiteEdge.names (h : SiteEdge prm src f ms D p st acts) : ∀ act ∈ acts, NamesWrite act := by
  obtain ⟨_, _, _, _, _, E, inTable, inNexts⟩ := site_good reads laws hf starts F
  cases h with
  | plain q inside edge _ _ _ _ => exact walks_names (edge_walks E F.listed inTable inNexts inside edge).2
  | after q inside into _ _ _ _ =>
    have kind := E.into (F.listed.known q inside)
    rw [into] at kind
    cases kind with
    | same in_ => exact walks_names (inTable _ in_).2.2

/-- The states the site judges along such an edge know the declared parameters,
and the row of the declaration covers their written regions. -/
theorem SiteEdge.rows (h : SiteEdge prm src f ms D p st acts) (split_ : acts = pre ++ post) {entries : List RowEntry}
    (declared : ∀ sig, (siteStateParams src prm).entry f = some sig → EntrySelected _ sig entries) :
    (siteActs st pre).known = (siteFixes src prm f).known ∧ RowsSelected _ (siteActs st pre) entries := by
  obtain ⟨wf, good⟩ := h.good reads laws hf starts F split_
  obtain ⟨_, types⟩ := h.typed reads laws hf starts F split_
  have selected : RowsSelected _ (st.applyAll pre) entries := by
    intro r d ver ty formal root type
    have mem := formal
    rw [KnownReferents.formal_known wf, good.known] at mem
    have mem := StateProof.mem_of_lookup _ mem
    obtain ⟨sig, entry, _⟩ := reads.entry f hf
    have names := KnownReferents.known_param reads hf entry (starts sig entry) _ mem
    have here : (siteFixes src prm f).known = (entryRoots _ sig).known :=
      (KnownReferents.source_entry reads hf entry).known
    rw [here] at mem
    obtain ⟨x, xty, rty, param, referent, rfl⟩ := EntryArguments.known_param (starts sig entry) mem
    have want := types r ty (RootTypes.rootTyOf_some root type)
    obtain ⟨t, fixed, refers⟩ := want.referent x (List.mem_append_left _ names.1) names.2
    obtain ⟨rootTy, pageTy, map⟩ := RootTypes.map_read reads hf
    have one : rootTy x = some t := fixed rootTy pageTy map.toMapGiven
    obtain ⟨u, given, two⟩ := map.given (some xty, rootTy x) (by
      unfold typeEquations
      refine List.mem_append_left _ (List.mem_append_left _ (List.mem_map.2 ⟨(x, xty, true), ?_, rfl⟩))
      rw [entry]
      exact param)
    have given : some xty = some u := given
    have two : rootTy x = some u := two
    obtain rfl : t = xty := Option.some.inj ((one.symm.trans two).trans given.symm)
    exact declared sig entry x t ty param refers
  have named := h.batch
  have steps := h.steps
  subst split_
  obtain ⟨⟨facts, eq⟩, _⟩ := (edge_differ (EdgeFormed.first steps)
    (fun act mem => named act (List.mem_append_left _ mem)) (.refl _)).2
  rw [eq]
  exact ⟨good.known, fun r d ver ty formal root type => selected r d ver ty formal root type⟩

end Source

/-- **A part of an edge keeps what the activation compares its writes with.** -/
theorem edge_support {α : Type} {body : Body α} {id : ActId} {a : ArrivalAt (siteStateSetting src)}
    {prior : SValuation → Prop} {v : SValuation}
    (reads : SiteReads src prm bound) (laws : StateLaws (siteStateSetting src))
    (cells : SourceCells (siteStateSetting src))
    (hf : f ∈ src.fns) (starts : ∀ sig, (siteStateParams src prm).entry f = some sig → sig.formed = true)
    (F : PointsFormed (soloCode prm src f ms) (siteJudge prm src f ms) D)
    (edge : SiteEdge prm src f ms D p st (pre ++ post)) (measured : Measured st a prior v) (typed : RowsTyped st v)
    (start : RowStart (siteFixes src prm f).known body id st a)
    (declared : ∀ sig, (siteStateParams src prm).entry f = some sig → EntrySelected _ sig body.row)
    (through : ∀ before ref path wk ver after, pre = before ++ .through ref path wk ver :: after →
      ∀ d mid, Performs st before a d prior mid → FillsAt (siteActs st before) [.through ref path wk ver] d mid) :
    StepsSupport body.row id st pre a prior := by
  refine support_writes laws cells measured typed start (EdgeFormed.first edge.steps)
    (fun act mem => (edge.batch act (List.mem_append_left _ mem)).edge)
    (fun act mem => edge.names reads laws hf starts F act (List.mem_append_left _ mem)) ?_ through
  intro before act after eq
  exact edge.rows reads laws hf starts F (pre := before) (post := act :: after ++ post)
    (by rw [eq, List.append_assoc]) declared

#print axioms SiteEdge.rows
#print axioms edge_support

end Kernel.SiteEdges
