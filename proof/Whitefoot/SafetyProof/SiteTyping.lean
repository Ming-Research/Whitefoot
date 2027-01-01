module

public import Whitefoot.SafetyProof.SiteNames
public import Whitefoot.SiteFactForms
public import Whitefoot.SiteRowTypes
public import Whitefoot.SiteSeparation
public import Whitefoot.DescribeProof.RootTypes.Entered
public import Whitefoot.DescribeProof.RootTypes.Proved

/-!
# The types of the roots in a site's own states [STATE-1, PAR-1]

The states of a site's code (`siteStatesOf`) come of the site's own walk, which
adds facts about each operation to the ordinary step, and of a code whose
members' headers ask for less. The walk that types the roots of an accepted
program's states reads neither the facts nor what a header asks. So the same
walk over the function's code types the site's states
(`site_typed`), and the states on the way along each of its edges
(`edge_typed`, `after_typed`).

`PointsFormed` is what this takes of the site's judgment, for the points that
`D` holds of: their edges are formed where the site takes them, and so are their
joins, headers and calls. A member's own judgment gives it for the member's
points; the edges before the launch are the site's to judge.
-/

@[expose] public section


namespace Kernel.SiteEdges

open StateProof StateProof.SourceEdges StateProof.Extend DescribeProof.Formed SiteSteps
open DescribeProof.RootTypes (FactsApart TableFrom StateTable EnteredCode Want EntryList)

variable {src : Source}

/-! ## An edge -/

/-- Acts formed where the site takes them are formed along the ordinary steps,
from a state that differs only in facts, and lead to one that does. -/
theorem edge_differ {acts : List (Act (siteStateSetting src))} {s t : SiteState src} (h : EdgeFormed t acts)
    (named : Batch acts) (start : FactsDiffer s t) :
    s.actsFormed acts = true ∧ FactsDiffer (s.applyAll acts) (siteActs t acts) := by
  induction acts generalizing s t with
  | nil => exact ⟨rfl, start⟩
  | cons act acts ih =>
    have first : act.formedIn s = true := (start.formedIn act).symm.trans (h.formed [] act acts rfl)
    have step : FactsDiffer (s.perform act) (siteAct t act) := (start.perform act).trans
      (siteAct_differ (fun name r args ty eq => h.kept [] name r args ty acts (by rw [eq]; rfl))
        fun name r args ty eq => by
          have point := (named act List.mem_cons_self).point
          rw [eq] at point
          exact point)
    obtain ⟨formed, last⟩ := ih h.tail (fun a mem => named a (List.mem_cons_of_mem _ mem)) step
    refine ⟨?_, last⟩
    unfold State.actsFormed
    rw [Bool.and_eq_true]
    exact ⟨first, formed⟩

/-- The site's steps keep a state well formed. -/
theorem edge_wf (laws : StateLaws (siteStateSetting src)) {acts : List (Act (siteStateSetting src))}
    {t : SiteState src} (h : EdgeFormed t acts) (w : WF t) : WF (siteActs t acts) := by
  induction acts generalizing t with
  | nil => exact w
  | cons act acts ih =>
    have ok : (taken t act).formedIn t = true := by
      rw [h.ordinary]
      exact h.formed [] act acts rfl
    exact ih h.tail (wellFormed_iff.1 (siteAct_wf (Identities.perform_ok laws w.wellFormed ok).2
      (records_formed laws w.wellFormed ok)))

theorem edge_apart (laws : StateLaws (siteStateSetting src)) {acts : List (Act (siteStateSetting src))}
    {s : SiteState src} (h : EdgeFormed s acts) (named : Batch acts) (w : WF s) :
    s.actsFormed acts = true ∧ FactsApart (s.applyAll acts) (siteActs s acts) := by
  obtain ⟨formed, differ⟩ := edge_differ h named (.refl _)
  exact ⟨formed, ⟨differ.1, fun _ => edge_wf laws h w⟩⟩

/-! ## A table over the points judged -/

/-- What the judgment of a point gives of the edges into it, where `D` holds of
the points judged: each comes from one and is formed where the site takes it,
and so is what the point's form makes. -/
def PointFormed (look : SPt → Option (SiteState src)) (D : SPt → Prop) : Into (siteStateSetting src) SPt → Prop
  | .entry sig => sig.formed = true
  | .step q acts => D q ∧ ∀ s, look q = some s → EdgeFormed s acts
  | .invariant q acts _ _ => D q ∧ ∀ s, look q = some s → EdgeFormed s acts
  | .join j fork inputs => (∀ x ∈ inputs, D x.1 ∧ ∀ s, look x.1 = some s → EdgeFormed s x.2) ∧
      ∀ fs sts, look fork = some fs →
        inputs.mapM (fun (p, acts) => (look p).map fun st => siteActs st acts) = some sts →
          joinFormed j fs sts = true ∧ ∀ s ∈ sts, ∀ t ∈ sts, t.hasRootsOf s = true
  | .header q acts h => D q ∧ ∀ s, look q = some s → EdgeFormed s acts ∧
      ∃ nexts, h.formedIn (siteActs s acts) nexts = true
  | .continuation q before info after => D q ∧ ∀ s, look q = some s → EdgeFormed s before ∧
      info.formedIn (siteActs s before) = true ∧ EdgeFormed (callContinuation _ (siteActs s before) info) after

variable (c : SrcCode (siteStateSetting src)) (derive : SiteState src → Obligation → Bool) (D : SPt → Prop)

/-- The points `D` holds of are judged, in a code that lists each point once. -/
structure PointsFormed : Prop where
  listed : SoloTable.Listed c
  each : ∀ p ∈ c.order, D p → PointFormed (fun q => (siteStatesOf c derive).lookup q) D (SymCode.into c p)

open Classical in
/-- The states of the points judged. -/
noncomputable def siteTable (p : SPt) : Option (SiteState src) :=
  if D p then (siteStatesOf c derive).lookup p else none

variable {c derive D}

theorem siteTable_some {p : SPt} {st : SiteState src} :
    siteTable c derive D p = some st ↔ D p ∧ (siteStatesOf c derive).lookup p = some st := by
  unfold siteTable
  split
  · rename_i d
    exact ⟨fun h => ⟨d, h⟩, fun h => h.2⟩
  · rename_i d
    exact ⟨fun h => (by cases h), fun h => absurd h.1 d⟩

/-- How a judged point's state comes of the states of the table. -/
theorem transfer_from (laws : StateLaws (siteStateSetting src)) {look S : SPt → Option (SiteState src)}
    {into : Into (siteStateSetting src) SPt} (acts : TransferActs Shaped into) (formed : PointFormed look D into)
    (is : ∀ q s, D q → look q = some s → S q = some s) {P : SPt → SiteState src → Prop}
    (old : ∀ d ∈ into.deps, ∀ s, S d = some s → P d s ∧ WF s) {st : SiteState src}
    (made : siteTransfer derive look into = some st) : TableFrom S derive P st into := by
  unfold siteTransfer at made
  obtain ⟨t, ruled, same⟩ := Option.map_eq_some_iff.1 made
  clear made
  subst same
  unfold siteTransferRule at ruled
  dsimp only at ruled
  cases into with
  | entry sig =>
    cases ruled
    exact ⟨formed, (DescribeProof.RootTypes.Measured.refl _).more⟩
  | step q as =>
    obtain ⟨s, at_, rfl⟩ := Option.map_eq_some_iff.1 ruled
    have here := is q s formed.1 at_
    obtain ⟨p, w⟩ := old q List.mem_cons_self s here
    obtain ⟨ok, apart⟩ := edge_apart laws (formed.2 s at_) acts w
    exact ⟨s, _, here, p, ok, apart, (DescribeProof.RootTypes.Measured.refl _).more⟩
  | header q as h =>
    obtain ⟨u, arrived, rfl⟩ := Option.map_eq_some_iff.1 ruled
    obtain ⟨s, at_, rfl⟩ := Option.map_eq_some_iff.1 arrived
    have here := is q s formed.1 at_
    obtain ⟨p, w⟩ := old q List.mem_cons_self s here
    obtain ⟨edge, nexts, asked⟩ := formed.2 s at_
    obtain ⟨ok, apart⟩ := edge_apart laws edge acts w
    exact ⟨nexts, s, _, h, here, p, ok, apart, .refl _, asked, (DescribeProof.RootTypes.Measured.refl _).more⟩
  | invariant q as inv site =>
    obtain ⟨u, arrived, rfl⟩ := Option.map_eq_some_iff.1 ruled
    obtain ⟨s, at_, rfl⟩ := Option.map_eq_some_iff.1 arrived
    have here := is q s formed.1 at_
    obtain ⟨p, w⟩ := old q List.mem_cons_self s here
    obtain ⟨ok, apart⟩ := edge_apart laws (formed.2 s at_) acts w
    exact ⟨s, _, here, p, ok, apart, (DescribeProof.RootTypes.Measured.refl _).more⟩
  | continuation q before info after =>
    obtain ⟨u, arrived, rfl⟩ := Option.map_eq_some_iff.1 ruled
    obtain ⟨s, at_, rfl⟩ := Option.map_eq_some_iff.1 arrived
    have here := is q s formed.1 at_
    obtain ⟨p, w⟩ := old q List.mem_cons_self s here
    have first : Batch before := fun act mem => acts act (List.mem_append_left _ mem)
    have last : Batch after := fun act mem => acts act (List.mem_append_right _ mem)
    obtain ⟨edge, asked, rest⟩ := formed.2 s at_
    obtain ⟨ok, apart⟩ := edge_apart laws edge first w
    obtain ⟨ok', apart'⟩ := edge_apart laws rest last (callContinuation_quiet laws (edge_wf laws edge w) asked).2
    exact ⟨s, _, _, here, p, ok, apart, asked, ok', apart', (DescribeProof.RootTypes.Measured.refl _).more⟩
  | join j fork inputs =>
    obtain ⟨fs, at_, ruled⟩ := Option.bind_eq_some_iff.1 ruled
    obtain ⟨sts, arms, ruled⟩ := Option.bind_eq_some_iff.1 ruled
    cases ruled
    refine ⟨fs, sts, (formed.2 fs sts at_ arms).1, ?_, (DescribeProof.RootTypes.Measured.refl _).more⟩
    refine gives_mapM inputs (fun x mem => ?_) sts arms
    intro u made
    obtain ⟨s, at_, rfl⟩ := Option.map_eq_some_iff.1 made
    obtain ⟨d, edge⟩ := formed.1 x mem
    have here := is x.1 s d at_
    obtain ⟨p, w⟩ := old x.1 (List.mem_cons_of_mem _ (List.mem_map_of_mem mem)) s here
    obtain ⟨ok, apart⟩ := edge_apart laws (edge s at_) (acts x mem) w
    exact ⟨x, mem, s, here, p, ok, apart⟩

/-- What holds of a point's state where it holds of every earlier one holds of each state of the
table. The earlier points, `pre`, have with each of them and with the point those its state is
made from. -/
theorem stated_induct (once : c.order.Nodup) {P : SPt → SiteState src → Prop}
    (step : ∀ p st, (siteStatesOf c derive).lookup p = some st → ∀ pre : List SPt,
      (∀ q, q = p ∨ q ∈ pre → ∀ d ∈ (SymCode.into c q).deps, d ∈ pre) →
      (∀ q ∈ pre, ∀ s, (siteStatesOf c derive).lookup q = some s → P q s) → P p st) :
    ∀ p st, (siteStatesOf c derive).lookup p = some st → P p st := by
  have walk : ∀ l post : List SPt, c.order = l.reverse ++ post →
      ∀ p ∈ l, ∀ st, (siteStatesOf c derive).lookup p = some st → P p st := by
    intro l
    induction l with
    | nil => exact fun _ _ p mem => by cases mem
    | cons q l ih =>
      intro post eq p mem st look
      have eq : c.order = l.reverse ++ q :: post := by
        simpa only [List.reverse_cons, List.append_assoc, List.singleton_append] using eq
      have before := ih (q :: post) eq
      rcases List.mem_cons.1 mem with same | mem
      · rw [same] at look ⊢
        have inside : ∀ left r right, c.order = left ++ r :: right → (∀ d ∈ left, d ∈ l.reverse) →
            ∀ s, (siteStatesOf c derive).lookup r = some s → ∀ d ∈ (SymCode.into c r).deps,
              d ∈ l.reverse.filter fun d => ((siteStatesOf c derive).lookup d).isSome := by
          intro left r right eq sub s at_ d dep
          obtain ⟨mem, here⟩ := (SoloTable.stated_at c derive once at_).2.2 left right eq d dep
          exact List.mem_filter.2 ⟨sub d mem, Option.isSome_iff_exists.2 here⟩
        refine step q st look (l.reverse.filter fun d => ((siteStatesOf c derive).lookup d).isSome) ?_
          fun d mem s at_ => before d (List.mem_reverse.1 (List.mem_filter.1 mem).1) s at_
        intro r which d dep
        rcases which with same | earlier
        · rw [same] at dep
          exact inside _ q post eq (fun _ h => h) st look d dep
        · obtain ⟨earlier, has⟩ := List.mem_filter.1 earlier
          obtain ⟨s, at_⟩ := Option.isSome_iff_exists.1 has
          obtain ⟨left, right, split_⟩ := List.append_of_mem earlier
          refine inside left r (right ++ q :: post) ?_ (fun d h => ?_) s at_ d dep
          · rw [eq, split_, List.append_assoc, List.cons_append]
          · rw [split_]
            exact List.mem_append_left _ h
      · exact before p mem st look
  exact fun p st look => walk c.order.reverse [] (by rw [List.reverse_reverse, List.append_nil]) p
    (List.mem_reverse.2 (SoloTable.stated_at c derive once look).1) st look

/-- A member's code lists each point of its order once and has an entry for it. -/
theorem solo_listed (prm : RowParams) (src : Source) (f : SourceFn) (ms : List SoloMember) :
    SoloTable.Listed (soloCode prm src f ms) := by
  have once : ((siteSym prm src f).table.map (·.1)).Nodup := by
    obtain ⟨settled, table, _, _⟩ := settledFn_built prm (siteStateParams src prm) src (stepBound f) f
    have table : (siteSym prm src f).table = (buildFn prm (siteStateParams src prm) src f settled).table := table
    rw [table]
    cases entry : (siteStateParams src prm).entry f with
    | some sig => exact (fn_nodup _ _ _ f settled entry).1
    | none =>
      have empty : (buildFn prm (siteStateParams src prm) src f settled).table = [] := by
        unfold buildFn
        simp only [entry]
      rw [empty]
      exact List.nodup_nil
  have order : ∀ (ms : List SoloMember) (c : SrcCode (siteStateSetting src)),
      (ms.foldl (enterAlone src f.name) c).order = c.order := by
    intro ms
    induction ms with
    | nil => exact fun _ => rfl
    | cons m ms ih =>
      intro c
      rw [List.foldl_cons, ih]
      have one : (m.code f.name c).order = c.order := by
        cases m with
        | iteration q => rfl
        | statement first here =>
          simp only [SoloMember.code]
          split <;> rfl
      exact SoloTable.enterAlone_cases (fun k => k.order = c.order) one fun d =>
        (SoloTable.without_points _ d).trans one
  have same : (soloCode prm src f ms).order = topo (siteSym prm src f).table := order ms _
  have placed := DescribeProof.Formed.topo_spec (siteSym prm src f).table once
  have E := DescribeProof.RootTypes.solo_entered (prm := prm) (src := src) (f := f) ms rfl rfl rfl
  refine ⟨by rw [same]; exact placed.1, fun p mem => ?_⟩
  rw [same] at mem
  rw [E.keys]
  exact placed.2.1 p mem

/-- The states of the points judged are well formed. -/
theorem siteTable_wf (laws : StateLaws (siteStateSetting src)) (named : NamedCode c) (F : PointsFormed c derive D)
    {p : SPt} {st : SiteState src} (h : siteTable c derive D p = some st) : WF st := by
  have all := stated_induct (c := c) (derive := derive) F.listed.once (P := fun p st => D p → WF st)
    fun p st look pre closed old d => by
      have ih : ∀ q ∈ (SymCode.into c p).deps, ∀ s, siteTable c derive D q = some s → WF s := fun q dep s hs =>
        old q (closed p (.inl rfl) q dep) s (siteTable_some.1 hs).2 (siteTable_some.1 hs).1
      obtain ⟨mem, look, _⟩ := SoloTable.stated_at c derive F.listed.once look
      exact (transfer_from (S := siteTable c derive D) (P := fun _ s => WF s) laws (named.into p).1 (F.each p mem d)
        (fun _ _ d look => siteTable_some.2 ⟨d, look⟩) (fun q dep s hs => ⟨ih q dep s hs, ih q dep s hs⟩) look).wf laws
  exact all p st (siteTable_some.1 h).2 (siteTable_some.1 h).1

/-- A point on the way of an edge has the function's own entry in the site's code. -/
theorem on_edge {prm : RowParams} {sp : SourceStateParams (siteStateSetting src)} {f : SourceFn}
    {settled : List (SPt × HeaderInfo)} {sig : EntrySig (siteStateSetting src)} (entry : sp.entry f = some sig)
    {N : List (SPt × List (SPt × List (Act (siteStateSetting src))))}
    {A : List (SPt × List (Act (siteStateSetting src)) × CallInfo (siteStateSetting src))}
    (E : EnteredCode (buildFn prm sp src f settled).table N A f.name c) {x : SPt × Into (siteStateSetting src) SPt}
    (hx : x ∈ fnPointsOnEdges prm sp src f) : SymCode.into c x.1 = x.2 :=
  E.tagged (fn_nodup prm sp src f settled entry).1 (DescribeProof.RootTypes.on_table entry hx)
    (DescribeProof.RootTypes.edge_points_tagged hx) (DescribeProof.RootTypes.edge_points_plain entry hx)

/-- Where the inputs of a join have the same roots, the join keeps the type each of its roots has
at any of them. -/
theorem typed_input {σ : StateSetting} (laws : StateLaws σ) {j : String} {fork : State σ} {inputs : List (State σ)}
    (formed : joinFormed j fork inputs = true) (wf : ∀ s ∈ inputs, WF s) {t : State σ} (mem : t ∈ inputs)
    (roots : ∀ s ∈ inputs, t.hasRootsOf s = true) :
    DescribeProof.RootTypes.Typed (fun r ty => t.rootTyOf r = some ty) (Kernel.join σ j fork inputs).readMeasures := by
  intro r ty has
  rw [DescribeProof.RootTypes.rootTyOf_measures laws (wellFormed_iff.1
    (joinExtends σ laws j fork inputs formed fun s hs => (wf s hs).wellFormed).1)] at has
  obtain ⟨s, among, same⟩ := DescribeProof.RootTypes.rootTyOf_join laws formed wf has
  obtain ⟨ver, at_, type⟩ := DescribeProof.RootTypes.rootTyOf_ver same
  obtain ⟨u, here⟩ := Option.isSome_iff_exists.1
    (List.all_eq_true.1 (roots s among) (r, ver) (StateProof.mem_of_lookup _ at_))
  obtain ⟨a, b, ha, hb, eq⟩ := (JoinStages.joinFormed_parts formed).rootTy s among t mem
    (r, ver) (StateProof.mem_of_lookup _ at_) u here
  have tyEq : ty = b := (Option.some.inj (type.symm.trans ha)).trans (laws.same_ty a b eq)
  exact DescribeProof.RootTypes.rootTyOf_some here (tyEq.symm ▸ hb)

/-- **The states of a site's code are a table over the function's own code**, at
the points judged, where a later statement of a run has the state of the run's first
statement: `J` holds of the two. -/
theorem site_table_by {J : SPos → SPos → Prop} (laws : StateLaws (siteStateSetting src)) (named : NamedCode c)
    (F : PointsFormed c derive D)
    {prm : RowParams} {sp : SourceStateParams (siteStateSetting src)} {f : SourceFn} {settled : List (SPt × HeaderInfo)}
    {sig : EntrySig (siteStateSetting src)} (entry : sp.entry f = some sig)
    {N : List (SPt × List (SPt × List (Act (siteStateSetting src))))}
    {A : List (SPt × List (Act (siteStateSetting src)) × CallInfo (siteStateSetting src))}
    (E : EnteredCode (buildFn prm sp src f settled).table N A f.name c)
    (jumps : ∀ here first, (SymCode.into c ({ fn := f.name, pos := here } : SPt) : Into (siteStateSetting src) SPt) =
      .step { fn := f.name, pos := first } [] → (({ fn := f.name, pos := here } : SPt),
        Into.step { fn := f.name, pos := first } []) ∈ (buildFn prm sp src f settled).table ∨ J first here) :
    StateTable prm sp src f settled derive (siteTable c derive D) J where
  wf := fun _ _ h => siteTable_wf laws named F h
  came := fun x hx st h way => by
    obtain ⟨d, look⟩ := siteTable_some.1 h
    obtain ⟨mem, look, _⟩ := SoloTable.stated_at c derive F.listed.once look
    have from_ := transfer_from (S := siteTable c derive D) (P := fun _ _ => True) laws (named.into x.1).1
      (F.each x.1 mem d) (fun _ _ d look => siteTable_some.2 ⟨d, look⟩)
      (fun _ _ _ hs => ⟨trivial, siteTable_wf laws named F hs⟩) look
    rwa [E.way (fn_nodup prm sp src f settled entry).1 (DescribeProof.RootTypes.onWay_tagged entry) hx way] at from_
  joins := fun p j fk ins row st h q acts input => by
    obtain ⟨d, look⟩ := siteTable_some.1 h
    obtain ⟨mem, look, _⟩ := SoloTable.stated_at c derive F.listed.once look
    have formed := F.each p mem d
    have shapes := (named.into p).1
    have into : SymCode.into c p = (Into.join j fk ins : Into (siteStateSetting src) SPt) := on_edge entry E row
    rw [into] at look formed shapes
    unfold siteTransfer at look
    obtain ⟨made, ruled, same⟩ := Option.map_eq_some_iff.1 look
    unfold siteTransferRule at ruled
    dsimp only at ruled
    obtain ⟨fs, atFork, ruled⟩ := Option.bind_eq_some_iff.1 ruled
    obtain ⟨sts, arms, ruled⟩ := Option.bind_eq_some_iff.1 ruled
    cases ruled
    obtain ⟨joined, rooted⟩ := formed.2 fs sts atFork arms
    have along : ∀ x ∈ ins, ∀ s, (siteStatesOf c derive).lookup x.1 = some s →
        siteTable c derive D x.1 = some s ∧ s.actsFormed x.2 = true ∧ FactsApart (s.applyAll x.2) (siteActs s x.2) := by
      intro x among s at_
      have here := siteTable_some.2 ⟨(formed.1 x among).1, at_⟩
      exact ⟨here, edge_apart laws ((formed.1 x among).2 s at_) (shapes x among) (siteTable_wf laws named F here)⟩
    have wfs : ∀ s ∈ sts, WF s := by
      intro s among
      obtain ⟨x, inside, made⟩ := FormsProof.mapM_from ins sts arms s among
      obtain ⟨t, at_, rfl⟩ := Option.map_eq_some_iff.1 made
      obtain ⟨here, ok, apart⟩ := along x inside t at_
      exact apart.wf (DescribeProof.RootTypes.applyAll_wf laws (siteTable_wf laws named F here) ok)
    obtain ⟨n, at_⟩ := List.getElem?_of_mem input
    obtain ⟨s, made, place⟩ := FormsProof.mapM_get ins sts arms n _ at_
    obtain ⟨t, at_, rfl⟩ := Option.map_eq_some_iff.1 made
    obtain ⟨here, ok, apart⟩ := along (q, acts) input t at_
    refine ⟨t, here, ok, fun r ty has => ?_⟩
    have inside := List.mem_of_getElem? place
    rw [← same] at has
    exact (apart.rootTyOf r).symm.trans
      (typed_input laws joined wfs inside (fun s among => rooted s among _ inside) r ty has)
  induct := fun P each p st h => by
    have all := stated_induct (c := c) (derive := derive) F.listed.once (P := fun p st => D p → P p st)
      fun p st look pre closed old d => each p st (siteTable_some.2 ⟨d, look⟩) pre (fun x hx at_ => by
        have h := closed _ at_
        rw [on_edge entry E hx] at h
        exact h) (fun q mem s hs => old q mem s (siteTable_some.1 hs).2 (siteTable_some.1 hs).1) fun _ => by
        have ih : ∀ q ∈ (SymCode.into c p).deps, ∀ s, siteTable c derive D q = some s → P q s := fun q dep s hs =>
          old q (closed p (.inl rfl) q dep) s (siteTable_some.1 hs).2 (siteTable_some.1 hs).1
        obtain ⟨mem, look, _⟩ := SoloTable.stated_at c derive F.listed.once look
        have formed := F.each p mem d
        have from_ := transfer_from (S := siteTable c derive D) (P := P) laws (named.into p).1 formed
          (fun _ _ d look => siteTable_some.2 ⟨d, look⟩)
          (fun q dep s hs => ⟨ih q dep s hs, siteTable_wf laws named F hs⟩) look
        have kind := E.into (F.listed.known p mem)
        generalize into : SymCode.into c p = i at look formed from_ kind ih
        cases kind with
        | same in_ => exact .inl ⟨_, in_, from_⟩
        | header in_ count =>
          obtain ⟨nexts, s, u, h', at_, holds, ok, apart, counts, asked, measured⟩ := from_
          exact .inl ⟨_, in_, nexts, s, u, h', at_, holds, ok, apart, counts.trans count, asked, measured⟩
        | redirect here first =>
          rcases jumps here first into with in_ | jump
          · exact .inl ⟨_, in_, from_⟩
          unfold siteTransfer at look
          obtain ⟨t, ruled, same⟩ := Option.map_eq_some_iff.1 look
          unfold siteTransferRule at ruled
          dsimp only at ruled
          obtain ⟨s, at_, eq⟩ := Option.map_eq_some_iff.1 ruled
          have hs := siteTable_some.2 ⟨formed.1, at_⟩
          have a : SPt.of { fn := f.name, pos := first } = { fn := f.name, pos := first } := SPt.of_plain rfl
          have b : SPt.of { fn := f.name, pos := here } = { fn := f.name, pos := here } := SPt.of_plain rfl
          refine .inr ⟨{ fn := f.name, pos := first }, { fn := f.name, pos := here }, b.symm, ⟨rfl, rfl, rfl⟩,
            ⟨rfl, rfl, rfl⟩, jump, s, by rw [a]; exact hs, by rw [a]; exact ih _ List.mem_cons_self s hs, ?_⟩
          rw [← same, ← eq]
          exact (DescribeProof.RootTypes.Measured.refl s).more
    exact all p st (siteTable_some.1 h).2 (siteTable_some.1 h).1

/-- The same where no more is said of the statements a member is entered at. -/
theorem site_table (laws : StateLaws (siteStateSetting src)) (named : NamedCode c) (F : PointsFormed c derive D)
    {prm : RowParams} {sp : SourceStateParams (siteStateSetting src)} {f : SourceFn} {settled : List (SPt × HeaderInfo)}
    {sig : EntrySig (siteStateSetting src)} (entry : sp.entry f = some sig)
    {N : List (SPt × List (SPt × List (Act (siteStateSetting src))))}
    {A : List (SPt × List (Act (siteStateSetting src)) × CallInfo (siteStateSetting src))}
    (E : EnteredCode (buildFn prm sp src f settled).table N A f.name c) :
    StateTable prm sp src f settled derive (siteTable c derive D) (fun _ _ => True) :=
  site_table_by laws named F entry E fun _ _ _ => .inr trivial

/-! ## The types -/

section Typed

variable {prm : RowParams} {bound : List (String × Owned)} {f : SourceFn} {ms : List SoloMember}

/-- The site's states at the points judged, as the walk over the function's
code types them, and the states on the way along the lists of acts of that code. -/
theorem site_walked (reads : SiteReads src prm bound) (laws : StateLaws (siteStateSetting src)) (hf : f ∈ src.fns)
    (starts : ∀ sig, (siteStateParams src prm).entry f = some sig → sig.formed = true)
    (F : PointsFormed (soloCode prm src f ms) derive D) :
    ∃ T N A, EnteredCode T N A f.name (soloCode prm src f ms) ∧
      (∀ p st, siteTable (soloCode prm src f ms) derive D p = some st → p.fn = f.name → p.tag = "" →
        DescribeProof.RootTypes.At (Want prm (siteSourceParams src prm) src f)
          (DescribeProof.RootTypes.Reached prm (siteSourceParams src prm) src f) p.pos p.phase st) ∧
      (∀ t ∈ T, ∀ x, EntryList (siteTable (soloCode prm src f ms) derive D) t.2 x →
        DescribeProof.RootTypes.Fine f (Want prm (siteSourceParams src prm) src f) x) ∧
      (∀ n ∈ N, ∀ x ∈ n.2, DescribeProof.RootTypes.Fine f (Want prm (siteSourceParams src prm) src f)
        (x.1, siteTable (soloCode prm src f ms) derive D x.1, x.2)) ∧
      ∀ s ∈ A, DescribeProof.RootTypes.Fine f (Want prm (siteSourceParams src prm) src f)
        (s.1, siteTable (soloCode prm src f ms) derive D s.1, s.2.1) := by
  obtain ⟨settled, counts, table, nexts, begins⟩ :=
    DescribeProof.RootTypes.settledFn_counts prm (siteSourceParams src prm) src (stepBound f) f
  obtain ⟨sameTable, sameNexts, sameStarts⟩ := siteSym_source prm src f
  obtain ⟨sig, entry, _⟩ := reads.entry f hf
  have E := DescribeProof.RootTypes.solo_entered (prm := prm) (src := src) (f := f) ms
    (sameTable.symm.trans table) (sameNexts.symm.trans nexts) (sameStarts.symm.trans begins)
  have P := site_table laws (solo_named prm src f ms) F entry E
  obtain ⟨rootTy, pageTy, map⟩ := DescribeProof.RootTypes.map_read reads hf
  have O := DescribeProof.RootTypes.walk_ok (S := siteTable (soloCode prm src f ms) derive D) (jump := fun _ _ => True)
    reads laws hf map entry (starts sig entry) counts
  obtain ⟨inTable, inNexts, inStarts⟩ :=
    DescribeProof.RootTypes.lists_typed laws P entry O (DescribeProof.RootTypes.lists_ok reads laws hf map)
  refine ⟨_, _, _, E, fun p st h fn plain => ?_, inTable, inNexts, inStarts⟩
  refine DescribeProof.RootTypes.arrived_at
    ((DescribeProof.RootTypes.base_all laws P entry O p st h fn).1 (.inl (by rw [plain]; exact tagClass_empty)) st ?_)
  rw [← plain]
  exact h

/-- **The roots of a site's state have the types their names give**, at every
point judged. -/
theorem site_typed (reads : SiteReads src prm bound) (laws : StateLaws (siteStateSetting src)) (hf : f ∈ src.fns)
    (starts : ∀ sig, (siteStateParams src prm).entry f = some sig → sig.formed = true)
    (F : PointsFormed (soloCode prm src f ms) derive D) {pt : SourcePt} (fn : pt.fn = f.name) (own : pt.caller = none)
    (judged : D (SPt.of pt)) {st : SiteState src}
    (look : (siteStatesOf (soloCode prm src f ms) derive).lookup (SPt.of pt) = some st) :
    DescribeProof.RootTypes.At (Want prm (siteSourceParams src prm) src f)
      (DescribeProof.RootTypes.Reached prm (siteSourceParams src prm) src f) pt.pos pt.phase st := by
  obtain ⟨_, _, _, _, points, _⟩ := site_walked reads laws hf starts F
  have h := siteTable_some.2 ⟨judged, look⟩
  rw [SPt.of_plain own] at h
  exact points _ st h fn rfl

/-- Every state on the way along an edge from a point judged has the types that
may come on the way from the point. The states are the ordinary ones: the
site's own differ from them only in facts (`edge_apart`). -/
theorem edge_typed (reads : SiteReads src prm bound) (laws : StateLaws (siteStateSetting src)) (hf : f ∈ src.fns)
    (starts : ∀ sig, (siteStateParams src prm).entry f = some sig → sig.formed = true)
    (F : PointsFormed (soloCode prm src f ms) derive D) {p q : SPt} {acts : List (Act (siteStateSetting src))}
    (inside : q ∈ (soloCode prm src f ms).order)
    (edge : (p, acts) ∈ (SymCode.into (soloCode prm src f ms) q : Into (siteStateSetting src) SPt).edges ++
      SymCode.nextInputs (soloCode prm src f ms) q)
    (judged : D p) {st : SiteState src} (look : (siteStatesOf (soloCode prm src f ms) derive).lookup p = some st)
    (formed : st.actsFormed acts = true) {pre post : List (Act (siteStateSetting src))} (split_ : acts = pre ++ post) :
    p.fn = f.name ∧ WF (st.applyAll pre) ∧
      DescribeProof.RootTypes.Typed (Want prm (siteSourceParams src prm) src f p.pos p.phase) (st.applyAll pre) := by
  obtain ⟨T, N, A, E, points, inTable, inNexts, _⟩ := site_walked reads laws hf starts F
  have h := siteTable_some.2 ⟨judged, look⟩
  have use : DescribeProof.RootTypes.Fine f (Want prm (siteSourceParams src prm) src f)
      (p, siteTable (soloCode prm src f ms) derive D p, acts) → p.fn = f.name ∧ WF (st.applyAll pre) ∧
        DescribeProof.RootTypes.Typed (Want prm (siteSourceParams src prm) src f p.pos p.phase) (st.applyAll pre) :=
    fun fine => ⟨fine.1, fine.2 st h formed pre post split_⟩
  rcases List.mem_append.1 edge with edge | edge
  · have kind := E.into (F.listed.known q inside)
    generalize SymCode.into (soloCode prm src f ms) q = i at edge kind
    cases kind with
    | same in_ =>
      refine use (inTable _ in_ _ ?_)
      cases i with
      | entry sig => cases edge
      | join j fork inputs => exact ⟨(p, acts), edge, rfl⟩
      | continuation d before info after =>
        cases List.mem_singleton.1 edge
        exact .inl rfl
      | step d as =>
        cases List.mem_singleton.1 edge
        exact (rfl : _ = _)
      | header d as h =>
        cases List.mem_singleton.1 edge
        exact (rfl : _ = _)
      | invariant d as inv site =>
        cases List.mem_singleton.1 edge
        exact (rfl : _ = _)
    | header in_ _ =>
      cases List.mem_singleton.1 edge
      exact use (inTable _ in_ _ (rfl : _ = _))
    | redirect here first =>
      cases List.mem_singleton.1 edge
      obtain ⟨rfl, _⟩ := List.append_eq_nil_iff.1 split_.symm
      have at_ := points _ st h rfl rfl
      exact ⟨rfl, at_.wf, fun r ty has => at_.typed r ty has⟩
  · have edge : (p, acts) ∈ ((soloCode prm src f ms).nexts.lookup q).getD [] := edge
    cases found : (soloCode prm src f ms).nexts.lookup q with
    | none =>
      rw [found] at edge
      cases edge
    | some xs =>
      rw [found] at edge
      exact use (inNexts _ (E.nexts _ (mem_of_lookup q xs _ found)) (p, acts) edge)

/-- The same of the acts that take a call's result, from the state the site's
call leaves. -/
theorem after_typed (reads : SiteReads src prm bound) (laws : StateLaws (siteStateSetting src)) (hf : f ∈ src.fns)
    (starts : ∀ sig, (siteStateParams src prm).entry f = some sig → sig.formed = true)
    (F : PointsFormed (soloCode prm src f ms) derive D) {p q : SPt} {before after : List (Act (siteStateSetting src))}
    {info : CallInfo (siteStateSetting src)} (inside : q ∈ (soloCode prm src f ms).order)
    (into : SymCode.into (soloCode prm src f ms) q = Into.continuation p before info after)
    (judged : D q) {st : SiteState src} (look : (siteStatesOf (soloCode prm src f ms) derive).lookup p = some st)
    {pre post : List (Act (siteStateSetting src))} (split_ : after = pre ++ post) :
    p.fn = f.name ∧ WF ((callContinuation _ (siteActs st before) info).applyAll pre) ∧
      DescribeProof.RootTypes.Typed (Want prm (siteSourceParams src prm) src f p.pos p.phase)
        ((callContinuation _ (siteActs st before) info).applyAll pre) := by
  obtain ⟨T, N, A, E, _, inTable, _, _⟩ := site_walked reads laws hf starts F
  have formed := F.each q inside judged
  have shaped := ((solo_named prm src f ms).into q).1
  have kind := E.into (F.listed.known q inside)
  rw [into] at formed shaped kind
  have h := siteTable_some.2 ⟨formed.1, look⟩
  have w := siteTable_wf laws (solo_named prm src f ms) F h
  obtain ⟨edge, asked, rest⟩ := formed.2 st look
  obtain ⟨ok, apart⟩ := edge_apart laws edge (fun act mem => shaped act (List.mem_append_left _ mem)) w
  obtain ⟨last, _⟩ := edge_apart laws rest (fun act mem => shaped act (List.mem_append_right _ mem))
    (callContinuation_quiet laws (edge_wf laws edge w) asked).2
  cases kind with
  | same in_ =>
    have fine := inTable _ in_ (p, some (callContinuation _ (siteActs st before) info), after)
      (.inr ⟨st, _, h, ok, apart, asked, rfl⟩)
    exact ⟨fine.1, fine.2 _ rfl last pre post split_⟩

end Typed

#print axioms solo_listed
#print axioms site_table
#print axioms site_typed
#print axioms edge_typed
#print axioms after_typed

end Kernel.SiteEdges
