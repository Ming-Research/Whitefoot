module

public import Whitefoot.QuotientForms
public import Whitefoot.SafetyProof.QuotientViews
public import Whitefoot.SafetyProof.SiteTyping

/-!
# The families of a site's states [STATE-1, OP-17]

Only an operation adds a family to a state, and it adds it in one form
(`QuotientProof.published_row`). Entry, a join, a header, an invariant and a call
keep those of the states they are made from. So the families of every state of a
site's code are in that form at the points judged (`states_published`), and so
are those of the states on the way along an edge (`edge_published`).
-/

@[expose] public section


namespace Kernel.SiteEdges

open StateProof StateProof.SourceEdges StateProof.Extend DescribeProof.Formed SiteSteps
open QuotientProof (Published RowsFrom published_row published_measures published_joined)
open SoloArgumentNames (Free)

variable {src : Source}

theorem edge_published (laws : StateLaws (siteStateSetting src)) {acts : List (Act (siteStateSetting src))}
    {t : SiteState src} (h : EdgeFormed t acts) (named : Batch acts) (well : WF t) (free : Free t)
    (prior : Published t.facts) : Published (siteActs t acts).facts := by
  induction acts generalizing t with
  | nil => exact prior
  | cons act acts ih =>
    have one : EdgeFormed t [act] := ⟨fun before x after eq => h.formed before x (after ++ acts)
        ((congrArg (· ++ acts) eq).trans (List.append_assoc before (x :: after) acts)),
      fun before name r args ty after eq => h.kept before name r args ty (after ++ acts)
        ((congrArg (· ++ acts) eq).trans (List.append_assoc before (.row name r args ty :: after) acts))⟩
    have shaped : Shaped act := named act List.mem_cons_self
    have formed : act.formedIn t = true := h.formed [] act acts rfl
    refine ih h.tail (fun a mem => named a (List.mem_cons_of_mem _ mem)) (edge_wf laws one well)
      (free_from (siteAct_named t shaped.names) free) ?_
    by_cases operation : ∃ name r args ty, act = .row name r args ty
    · obtain ⟨name, r, args, ty, rfl⟩ := operation
      exact published_row well.wellFormed free (Pointed.unlike (x := name) shaped.point).ne formed prior
    · have same : siteAct t act = t.perform act := by
        cases act with
        | row name r args ty => exact absurd ⟨name, r, args, ty, rfl⟩ operation
        | _ => rfl
      rw [same]
      exact prior.rows (RowsFrom.perform t act fun name r args ty eq => operation ⟨name, r, args, ty, eq⟩)

variable {c : SrcCode (siteStateSetting src)} {derive : SiteState src → Obligation → Bool} {D : SPt → Prop}

/-- The state a call leaves, before the acts that take its result. -/
theorem call_published (laws : StateLaws (siteStateSetting src)) {before : List (Act (siteStateSetting src))}
    {info : CallInfo (siteStateSetting src)} {t : SiteState src} (h : EdgeFormed t before) (named : Batch before)
    (asked : info.formedIn (siteActs t before) = true) (result : Unlike info.result) (well : WF t) (free : Free t)
    (prior : Published t.facts) :
    WF (callContinuation _ (siteActs t before) info) ∧ Free (callContinuation _ (siteActs t before) info) ∧
      Published (callContinuation _ (siteActs t before) info).facts :=
  ⟨(callContinuation_quiet laws (edge_wf laws h well) asked).2,
    free_from ((siteActs_named named t).trans (NamesFrom.callContinuation _ result)) free,
    (edge_published laws h named well free prior).rows (RowsFrom.callContinuation _ _)⟩

/-- **The families of a site's states are as their rows publish them**, at every point judged. -/
theorem states_published (laws : StateLaws (siteStateSetting src)) (named : NamedCode c) (F : PointsFormed c derive D)
    {p : SPt} {st : SiteState src} (h : siteTable c derive D p = some st) : Published st.facts := by
  have all := stated_induct (c := c) (derive := derive) F.listed.once (P := fun p st => D p → Published st.facts)
    fun p st look pre closed old d => by
      have ih : ∀ q ∈ (SymCode.into c p).deps, ∀ s, siteTable c derive D q = some s → Published s.facts :=
        fun q dep s hs => old q (closed p (.inl rfl) q dep) s (siteTable_some.1 hs).2 (siteTable_some.1 hs).1
      obtain ⟨mem, look, _⟩ := SoloTable.stated_at c derive F.listed.once look
      have formed := F.each p mem d
      obtain ⟨shaped, makes⟩ := named.into p
      have given : ∀ q s, q ∈ (SymCode.into c p).deps → D q → (siteStatesOf c derive).lookup q = some s →
          WF s ∧ Free s ∧ Published s.facts := fun q s dep dq at_ =>
        ⟨siteTable_wf laws named F (siteTable_some.2 ⟨dq, at_⟩), states_free named at_,
          ih q dep s (siteTable_some.2 ⟨dq, at_⟩)⟩
      generalize SymCode.into c p = into at formed shaped makes given look
      unfold siteTransfer at look
      obtain ⟨t, ruled, rfl⟩ := Option.map_eq_some_iff.1 look
      clear look
      refine published_measures ?_
      unfold siteTransferRule at ruled
      dsimp only at ruled
      cases into with
      | entry sig =>
        cases ruled
        have none_ : Published ({} : SiteState src).facts := fun g mem => by cases mem
        exact none_.rows (RowsFrom.entry sig)
      | step q acts =>
        obtain ⟨s, at_, rfl⟩ := Option.map_eq_some_iff.1 ruled
        obtain ⟨well, free, prior⟩ := given q s List.mem_cons_self formed.1 at_
        exact edge_published laws (formed.2 s at_) shaped well free prior
      | header q acts h =>
        obtain ⟨u, arrived, rfl⟩ := Option.map_eq_some_iff.1 ruled
        obtain ⟨s, at_, rfl⟩ := Option.map_eq_some_iff.1 arrived
        obtain ⟨well, free, prior⟩ := given q s List.mem_cons_self formed.1 at_
        exact (edge_published laws (formed.2 s at_).1 shaped well free prior).rows (RowsFrom.header derive _ h)
      | invariant q acts inv site =>
        obtain ⟨u, arrived, rfl⟩ := Option.map_eq_some_iff.1 ruled
        obtain ⟨s, at_, rfl⟩ := Option.map_eq_some_iff.1 arrived
        obtain ⟨well, free, prior⟩ := given q s List.mem_cons_self formed.1 at_
        exact (edge_published laws (formed.2 s at_) shaped well free prior).rows
          (RowsFrom.localInvariant derive _ inv site)
      | continuation q before info after =>
        obtain ⟨u, arrived, rfl⟩ := Option.map_eq_some_iff.1 ruled
        obtain ⟨s, at_, rfl⟩ := Option.map_eq_some_iff.1 arrived
        obtain ⟨well, free, prior⟩ := given q s List.mem_cons_self formed.1 at_
        obtain ⟨edge, asked, rest⟩ := formed.2 s at_
        obtain ⟨well, free, prior⟩ := call_published laws edge (fun act mem => shaped act (List.mem_append_left _ mem))
          asked makes well free prior
        exact edge_published laws rest (fun act mem => shaped act (List.mem_append_right _ mem)) well free prior
      | join j fork inputs =>
        obtain ⟨fs, at_, ruled⟩ := Option.bind_eq_some_iff.1 ruled
        obtain ⟨sts, arms, ruled⟩ := Option.bind_eq_some_iff.1 ruled
        cases ruled
        have each : ∀ u ∈ sts, Published u.facts := by
          refine gives_mapM inputs (fun x mem => ?_) sts arms
          intro u made
          obtain ⟨s, at_, rfl⟩ := Option.map_eq_some_iff.1 made
          obtain ⟨dx, edge⟩ := formed.1 x mem
          obtain ⟨well, free, prior⟩ := given x.1 s (List.mem_cons_of_mem _ (List.mem_map_of_mem mem)) dx at_
          exact edge_published laws (edge s at_) (shaped x mem) well free prior
        refine published_joined j fs sts (fun empty => ?_) fun i s live =>
          each s (List.mem_of_getElem? (JoinStages.mem_liveInputs live))
        have asked := (formed.2 fs sts at_ arms).1
        rw [empty] at asked
        simp [joinFormed] at asked
  exact all p st (siteTable_some.1 h).2 (siteTable_some.1 h).1

#print axioms edge_published
#print axioms states_published

end Kernel.SiteEdges
