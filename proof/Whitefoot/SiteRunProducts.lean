module

public import Whitefoot.SiteRuns
public import Whitefoot.SiteSavedProducts

/-!
# Every product a member's table saves holds on its path [PRF-1, STATE-3, STATE-5]

`available` gives each point the products the walk of a site saves there
(`ProductTable`). Two things are shown of them.

- In the table itself each is a node of the state at its point, on every path
  that leads there (`made_nodes`). It asks that the table's edges, joins,
  headers and calls are formed.
- At each arrival of a run it holds a value, so it is the product of what its
  operands hold (`run_products`, `run_valid`).

A header keeps the products of the state on entering the loop alone. The run
carries those of each loop it is in, which are nodes of that entering state
(`Nested`). So a later visit of the header has them, though the input it comes
from may save the same pair under another name.
-/

@[expose] public section


namespace Kernel.SiteProductProof

open StateProof StateProof.Growing SiteSteps QuotientProof

variable {src : Source} {c : SrcCode (siteStateSetting src)} {derive : SiteState src → Obligation → Bool}
  {available : List (SPt × HeldProducts)} {z : String × String × String}

/-- The products saved at a point. -/
abbrev savedAt (available : List (SPt × HeldProducts)) (p : SPt) : HeldProducts := (available.lookup p).getD []

/-- What the walk of a site saves at each point that has a state: what comes of
the products at the points before it. -/
def ProductTable (c : SrcCode (siteStateSetting src)) (derive : SiteState src → Obligation → Bool)
    (available : List (SPt × HeldProducts)) : Prop :=
  ∀ p ∈ c.order, ∀ st, SiteSteps.siteAt c derive p = some st →
    savedAt available p = productsInto src (siteStatesOf c derive) available (SymCode.into c p)

/-! ## What comes of the products before a transfer -/

theorem saved_step {p : SPt} {acts : List (Act (siteStateSetting src))} {st : SiteState src}
    {states : List (SPt × SiteState src)} (look : states.lookup p = some st)
    (mem : z ∈ productsInto src states available (.step p acts)) :
    z ∈ productsAfter src st acts (savedAt available p) := by
  simp only [productsInto, Into.edges, List.map_cons, List.map_nil, look] at mem
  exact (List.mem_filter.mp mem).1

theorem saved_header {p : SPt} {acts : List (Act (siteStateSetting src))} {info : HeaderInfo} {st : SiteState src}
    {states : List (SPt × SiteState src)} (look : states.lookup p = some st)
    (mem : z ∈ productsInto src states available (.header p acts info)) :
    z ∈ productsAfter src st acts (savedAt available p) := by
  simp only [productsInto, Into.edges, List.map_cons, List.map_nil, look] at mem
  exact (List.mem_filter.mp mem).1

theorem saved_invariant {p : SPt} {acts : List (Act (siteStateSetting src))} {inv : LocalInvariant} {site : String}
    {st : SiteState src} {states : List (SPt × SiteState src)} (look : states.lookup p = some st)
    (mem : z ∈ productsInto src states available (.invariant p acts inv site)) :
    z ∈ productsAfter src st acts (savedAt available p) := by
  simp only [productsInto, Into.edges, List.map_cons, List.map_nil, look] at mem
  exact (List.mem_filter.mp mem).1

theorem saved_returned {p : SPt} {before after : List (Act (siteStateSetting src))}
    {info : CallInfo (siteStateSetting src)} {st : SiteState src} {states : List (SPt × SiteState src)}
    (look : states.lookup p = some st)
    (mem : z ∈ productsInto src states available (.continuation p before info after)) :
    z ∈ productsAfter src (callContinuation _ (siteActs st before) info) after
      (productsAfter src st before (savedAt available p)) := by
  simp only [productsInto, Into.edges, List.map_cons, List.map_nil, look] at mem
  exact (List.mem_filter.mp mem).1

/-- A join keeps its first input's products. -/
theorem saved_join {j : String} {fork : SPt} {inputs : List (SPt × List (Act (siteStateSetting src)))}
    {states : List (SPt × SiteState src)}
    (mem : z ∈ productsInto src states available (.join j fork inputs)) :
    ∃ p acts st, (p, acts) ∈ inputs ∧ states.lookup p = some st ∧
      z ∈ productsAfter src st acts (savedAt available p) := by
  cases inputs with
  | nil => cases mem
  | cons first rest =>
    obtain ⟨p, acts⟩ := first
    simp only [productsInto, Into.edges, List.map_cons] at mem
    have inside := (List.mem_filter.mp mem).1
    cases look : states.lookup p with
    | none =>
      rw [look] at inside
      cases inside
    | some st =>
      rw [look] at inside
      exact ⟨p, acts, st, List.mem_cons_self, look, inside⟩

/-! ## They are nodes of the table's states -/

/-- The type of each operation's act is that of its result. -/
def RowsFit (st : SiteState src) (acts : List (Act (siteStateSetting src))) : Prop :=
  ∀ before name r args ty after, acts = before ++ .row name r args ty :: after → ∀ occ row rt,
    readOccurrence (σ := siteStateSetting src) MT.ownedTy? (siteActs st before) r args = some occ →
    occ.op.select? (Inventory.of []) [] occ.targs occ.tys = some (row, rt) → silent occ.op rt = false →
    ty = MT.owned rt

theorem acts_nodes (laws : StateLaws (siteStateSetting src)) {acts : List (Act (siteStateSetting src))} :
    ∀ {st : SiteState src}, st.WellFormed = true → EdgeFormed st acts → RowsFit st acts →
      (siteActs st acts).WellFormed = true ∧ (∀ n ∈ st.nodes, n ∈ (siteActs st acts).nodes) ∧
      ∀ z, SavedNode st z ∨ MadeBy st acts z → SavedNode (siteActs st acts) z := by
  induction acts with
  | nil =>
    intro st wf _ _
    refine ⟨wf, fun _ hn => hn, fun z from_ => ?_⟩
    rcases from_ with old | ⟨before, _, _, _, _, _, _, eq, _⟩
    · exact old
    · cases before <;> cases eq
  | cons act acts ih =>
    intro st wf edge fit
    have same := edge.ordinary
    have formed : act.formedIn st = true := edge.formed [] act acts rfl
    have taken_ : (taken st act).formedIn st = true := by
      rw [same]
      exact formed
    obtain ⟨sub, ordinary⟩ := Identities.perform_ok laws wf formed
    have next : (siteAct st act).WellFormed = true :=
      siteAct_wf (Identities.perform_ok laws wf taken_).2 (records_formed laws wf taken_)
    have inside : ∀ n ∈ (st.perform act).nodes, n ∈ (siteAct st act).nodes := by
      rw [siteAct_nodes, same]
      exact fun _ hn => hn
    obtain ⟨last, more, rest⟩ := ih next edge.tail fun before name r args ty after eq =>
      fit (act :: before) name r args ty after (congrArg (List.cons act) eq)
    refine ⟨last, fun n hn => more n (inside n (sub n hn)), fun z from_ => rest z ?_⟩
    rcases from_ with old | ⟨before, name, r, a, b, ty, after, eq, key, clean, is⟩
    · exact .inl (old.kept next fun n hn => inside n (sub n hn))
    · cases before with
      | nil =>
        injection eq with first _
        subst first
        rw [is]
        exact .inl ((row_node laws wf key clean formed fun occ row rt read selected loud =>
          fit [] name r [a, b] ty acts rfl occ row rt read selected loud).kept next inside)
      | cons first before =>
        injection eq with first' rest'
        subst first'
        exact .inr ⟨before, name, r, a, b, ty, after, rest', key, clean, is⟩

/-- What the judgment of a code gives of the transfers into the points `region`
holds of, such as a member's own with those before it. Each edge into one that
has a state to begin in comes from another. -/
structure TableFormed (c : SrcCode (siteStateSetting src)) (derive : SiteState src → Obligation → Bool)
    (region : SPt → Prop) : Prop where
  wf : ∀ p, region p → ∀ st, SiteSteps.siteAt c derive p = some st → st.WellFormed = true
  edge : ∀ q, region q → ∀ p acts, (p, acts) ∈ (SymCode.into c q : Into (siteStateSetting src) SPt).edges →
    ∀ st, SiteSteps.siteAt c derive p = some st → region p ∧ EdgeFormed st acts ∧ RowsFit st acts
  joined : ∀ q, region q → ∀ j fork inputs fs sts, SymCode.into c q = .join j fork inputs →
    SiteSteps.siteAt c derive fork = some fs → edgeStates c derive inputs = some sts → joinFormed j fs sts = true
  header : ∀ q, region q → ∀ p acts info st, SymCode.into c q = .header p acts info →
    SiteSteps.siteAt c derive p = some st → ∃ nexts, info.formedIn (siteActs st acts) nexts = true
  returned : ∀ q, region q → ∀ p before info after st, SymCode.into c q = .continuation p before info after →
    SiteSteps.siteAt c derive p = some st → info.formedIn (siteActs st before) = true ∧
      EdgeFormed (callContinuation _ (siteActs st before) info) after ∧
      RowsFit (callContinuation _ (siteActs st before) info) after

/-- A point with a state is one the walk has. -/
theorem listed_of_state {p : SPt} {st : SiteState src} (look : SiteSteps.siteAt c derive p = some st) :
    p ∈ c.order := by
  refine Classical.byContradiction fun absent => ?_
  have none_ := SoloTable.untouched c derive c.order [] p absent
  have whole : SiteSteps.siteAt c derive p = none := none_
  rw [look] at whole
  cases whole

private theorem closed (laws : StateLaws (siteStateSetting src)) {st : SiteState src} (wf : st.WellFormed = true) :
    st.readMeasures.WellFormed = true ∧ ∀ n ∈ st.nodes, n ∈ st.readMeasures.nodes := by
  have more := Extend.readMeasures_more laws (Extend.wellFormed_iff.mp wf)
  exact ⟨more.wf.wellFormed, more.quiet.adds.nodes⟩

private theorem made_from (ordered : SymCode.Ordered c) {q : SPt} {s : SiteState src}
    (look : SiteSteps.siteAt c derive q = some s) :
    ∃ raw, siteTransferRule derive (fun d => SiteSteps.siteAt c derive d) (SymCode.into c q) = some raw ∧
      s = raw.readMeasures := by
  have made := (SoloTable.at_point c derive ordered (listed_of_state look)).symm.trans look
  obtain ⟨raw, eq, is⟩ := Option.map_eq_some_iff.mp made
  exact ⟨raw, eq, is.symm⟩

private theorem node_step (laws : StateLaws (siteStateSetting src)) (ordered : SymCode.Ordered c)
    (table : ProductTable c derive available) {region : SPt → Prop} (ok : TableFormed c derive region)
    {q : SPt} (here : region q)
    (ih : ∀ p ∈ (SymCode.into c q : Into (siteStateSetting src) SPt).deps, region p → ∀ st,
      SiteSteps.siteAt c derive p = some st →
      ∀ z ∈ savedAt available p, SavedNode st z) {s : SiteState src} (look : SiteSteps.siteAt c derive q = some s) :
    ∀ z ∈ savedAt available q, SavedNode s z := by
  intro z mem
  rw [table q (listed_of_state look) s look] at mem
  obtain ⟨raw, made, rfl⟩ := made_from ordered look
  have edges := ok.edge q here
  have along : ∀ p acts st, (p, acts) ∈ (SymCode.into c q : Into (siteStateSetting src) SPt).edges →
      p ∈ (SymCode.into c q : Into (siteStateSetting src) SPt).deps → SiteSteps.siteAt c derive p = some st →
      (siteActs st acts).WellFormed = true ∧
        ∀ z ∈ productsAfter src st acts (savedAt available p), SavedNode (siteActs st acts) z := by
    intro p acts st edge dep at_
    obtain ⟨from_, formed, fit⟩ := edges p acts edge st at_
    obtain ⟨wf, _, nodes⟩ := acts_nodes laws (ok.wf p from_ st at_) formed fit
    exact ⟨wf, fun z mem => nodes z ((made_origin mem).imp_left (ih p dep from_ st at_ z))⟩
  have joined := ok.joined q here
  have header_ := ok.header q here
  have returned := ok.returned q here
  generalize SymCode.into c q = into at mem made along joined header_ returned
  cases into with
  | entry sig => cases mem
  | step p acts =>
    obtain ⟨st, at_, rfl⟩ := Option.map_eq_some_iff.mp
      (show (SiteSteps.siteAt c derive p).map (fun st => siteActs st acts) = some raw from made)
    obtain ⟨wf, nodes⟩ := along p acts st (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) at_
    exact (nodes z (saved_step at_ mem)).kept (closed laws wf).1 (closed laws wf).2
  | join j fork inputs =>
    obtain ⟨fs, atFork, rest⟩ := Option.bind_eq_some_iff.mp
      (show ((SiteSteps.siteAt c derive fork).bind fun f => (edgeStates c derive inputs).bind fun xs =>
        some (join _ j f xs)) = some raw from made)
    obtain ⟨sts, states, is⟩ := Option.bind_eq_some_iff.mp rest
    cases is
    obtain ⟨p, acts, st, edge, at_, mem⟩ := saved_join mem
    have formed := joined j fork inputs fs sts rfl atFork states
    have wfs : ∀ t ∈ sts, t.WellFormed = true := by
      intro t among
      obtain ⟨i, at_i⟩ := List.getElem?_of_mem among
      obtain ⟨⟨p', acts'⟩, from_, eq⟩ := mapM_get states at_i
      obtain ⟨st', at', rfl⟩ := Option.map_eq_some_iff.mp eq
      have inside := List.mem_of_getElem? from_
      exact (along p' acts' st' inside (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_, inside, rfl⟩)) at').1
    obtain ⟨i, at_i⟩ := List.getElem?_of_mem edge
    obtain ⟨t, eq, place⟩ := FormsProof.mapM_get inputs sts states i _ at_i
    have eq : (SiteSteps.siteAt c derive p).map (fun st => siteActs st acts) = some t := eq
    rw [show SiteSteps.siteAt c derive p = some st from at_, Option.map_some, Option.some.injEq] at eq
    subst eq
    have node := (along p acts st edge (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_, edge, rfl⟩)) at_).2 z mem
    have wf := (joinExtends _ laws j fs sts formed wfs).1
    exact (node.kept wf (join_nodes laws formed wfs _ (List.mem_of_getElem? place))).kept
      (closed laws wf).1 (closed laws wf).2
  | header p acts info =>
    obtain ⟨t, eq, rfl⟩ := Option.map_eq_some_iff.mp
      (show ((SiteSteps.siteAt c derive p).map fun st => siteActs st acts).map
        (fun st => header _ derive st info) = some raw from made)
    obtain ⟨st, at_, rfl⟩ := Option.map_eq_some_iff.mp eq
    obtain ⟨wf, nodes⟩ := along p acts st (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) at_
    obtain ⟨nexts, formed⟩ := header_ p acts info st rfl at_
    obtain ⟨_, _, _, _, more, after⟩ := headerExtends _ derive laws (siteActs st acts) info nexts wf formed
    exact ((nodes z (saved_header at_ mem)).kept after more.1.1).kept (closed laws after).1 (closed laws after).2
  | continuation p before info after =>
    obtain ⟨t, eq, rfl⟩ := Option.map_eq_some_iff.mp
      (show ((SiteSteps.siteAt c derive p).map fun st => siteActs st before).map
        (fun st => siteActs (callContinuation _ st info) after) = some raw from made)
    obtain ⟨st, at_, rfl⟩ := Option.map_eq_some_iff.mp eq
    obtain ⟨wf, nodes⟩ := along p before st (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) at_
    obtain ⟨formed, edge, fit⟩ := returned p before info after st rfl at_
    obtain ⟨adds, called⟩ := Extend.callContinuation_wf laws (Extend.wellFormed_iff.mp wf) formed
    obtain ⟨last, _, more⟩ := acts_nodes laws called.wellFormed edge fit
    have node := more z ((made_origin (saved_returned at_ mem)).imp_left fun mem =>
      (nodes z mem).kept called.wellFormed adds.nodes)
    exact node.kept (closed laws last).1 (closed laws last).2
  | invariant p acts inv site =>
    obtain ⟨t, eq, rfl⟩ := Option.map_eq_some_iff.mp
      (show ((SiteSteps.siteAt c derive p).map fun st => siteActs st acts).map
        (fun st => State.localInvariant derive st inv site) = some raw from made)
    obtain ⟨st, at_, rfl⟩ := Option.map_eq_some_iff.mp eq
    obtain ⟨wf, nodes⟩ := along p acts st (List.mem_singleton.mpr rfl) (List.mem_singleton.mpr rfl) at_
    obtain ⟨quiet, after⟩ := FormsProof.invariant_quiet laws derive (siteActs st acts) inv site wf
    exact ((nodes z (saved_invariant at_ mem)).kept after quiet.adds.nodes).kept
      (closed laws after).1 (closed laws after).2

/-- **Every product saved at a point of the region is a node of the state there**,
whichever path the state was made over. -/
theorem made_nodes (laws : StateLaws (siteStateSetting src)) (ordered : SymCode.Ordered c)
    (table : ProductTable c derive available) {region : SPt → Prop} (ok : TableFormed c derive region)
    {p : SPt} (here : region p) {st : SiteState src} (look : SiteSteps.siteAt c derive p = some st) :
    ∀ z ∈ savedAt available p, SavedNode st z := by
  have all : ∀ n (before after : List SPt), before.length = n → SymCode.order c = before ++ after →
      ∀ p ∈ before, region p → ∀ st, SiteSteps.siteAt c derive p = some st →
        ∀ z ∈ savedAt available p, SavedNode st z := by
    intro n
    induction n with
    | zero =>
      intro before after size _ p mem
      rw [List.length_eq_zero_iff.mp size] at mem
      cases mem
    | succ n ih =>
      intro before after size order p mem here st look
      rcases List.eq_nil_or_concat before with none_ | ⟨early, last, eq⟩
      · rw [none_] at mem
        cases mem
      have eq : before = early ++ [last] := by simpa using eq
      subst eq
      have size' : early.length = n := by simpa using size
      have order' : SymCode.order c = early ++ last :: after := by simpa using order
      have earlier := ih early (last :: after) size' order'
      rcases List.mem_append.mp mem with old | new
      · exact earlier p old here st look
      obtain rfl := List.mem_singleton.mp new
      exact node_step laws ordered table ok here
        (fun d dep from_ st at_ => earlier d (ordered.2.1 early p after order' d dep) from_ st at_) look
  exact all _ (SymCode.order c) [] rfl (List.append_nil _).symm p (listed_of_state look) here st look

/-! ## They hold along a run -/

variable {row : List RowEntry} {alive : String → Prop} {id : ActId} {base : Option (Entered src)}

/-- A product saved at the point or at the header of a loop the run is in. -/
def Carried (available : List (SPt × HeldProducts)) (p : SPt) (loops : List (OpenLoop src))
    (z : String × String × String) : Prop :=
  z ∈ savedAt available p ∨ ∃ loop ∈ loops, z ∈ savedAt available loop.point

/-- The products at the header of each loop, and those of the loops around it,
are nodes of the state on entering it. -/
def Nested (available : List (SPt × HeldProducts)) : List (OpenLoop src) → Prop
  | [] => True
  | loop :: loops => (∀ z, Carried available loop.point loops z → SavedNode loop.enter z) ∧ Nested available loops

/-- **Each product saved at a point of a run, or at a loop the run is in, holds a
value there**, at every valuation the run leaves that covers the arrival. Of a
run that begins at a member it asks the same of the member's first arrival. -/
theorem run_products (rules : SiteRules src) (ordered : SymCode.Ordered c)
    (sound : DerivesSound (siteStateSetting src) derive) (table : ProductTable c derive available)
    {region : SPt → Prop} (ok : TableFormed c derive region)
    (reached : ∀ q ∈ c.order, (∀ m, base = some m → m.region q) → region q)
    (begun : ∀ m, base = some m → SiteSteps.siteAt c derive m.point = some m.state ∧
      SitePoint row alive m.state m.at_ m.prior m.value)
    (start : ∀ m, base = some m → ∀ z ∈ savedAt available m.point, ∀ v, m.prior v →
      CoversUnder _ m.state m.at_ v → SavedHere m.state v z)
    {p : SPt} {a : ArrivalAt (siteStateSetting src)} {prior : SValuation → Prop} {loops : List (OpenLoop src)}
    (run : RunFrom c derive row alive id base p a prior loops) :
    (∀ s, SiteSteps.siteAt c derive p = some s → ∀ z, Carried available p loops z → ∀ v, prior v →
      CoversUnder _ s a v → SavedHere s v z) ∧ Nested available loops := by
  have laws := rules.laws
  induction run with
  | entry q sig a listed edge arr whole =>
    refine ⟨fun s look z mem => ?_, trivial⟩
    rcases mem with mem | ⟨_, mem, _⟩
    · rw [table q listed s look, edge] at mem
      cases mem
    · cases mem
  | member m eq =>
    refine ⟨fun s look z mem v input cover => ?_, trivial⟩
    obtain rfl := Option.some.inj ((begun m eq).1.symm.trans look)
    rcases mem with mem | ⟨_, mem, _⟩
    · exact start m eq z mem v input cover
    · cases mem
  | step p q acts st a b prior out loops listed edge look before taken ih =>
    obtain ⟨s, v, here, point, _⟩ := run_covered rules ordered sound before begun
    obtain rfl := Option.some.inj (look.symm.trans here)
    obtain ⟨_, next, _, _⟩ := point.acts rules taken
    have wf := next.measured.wf.wellFormed
    refine ⟨fun s at_ z mem v input cover => ?_, ih.2⟩
    have made := made_at ordered listed edge (raw := siteActs st acts) (derive := derive) (by
      change (SiteSteps.siteAt c derive p).map (fun st => siteActs st acts) = _
      rw [look]
      rfl)
    obtain rfl := Option.some.inj (made.symm.trans at_)
    refine (performs_saved laws taken.run point.measured.wf.wellFormed ?_ v input
      (FormsProof.covers_down laws wf cover)).kept wf (closed laws wf).1 (closed laws wf).2 fun _ _ => rfl
    rcases mem with mem | outer
    · rw [table q listed _ at_, edge] at mem
      exact (made_origin (saved_step look mem)).imp_left fun old => ih.1 st look z (.inl old)
    · exact .inl (ih.1 st look z (.inr outer))
  | join q j fork fs inputs sts i p acts st a b prior out loops listed edge atFork states formed wfs rooted selected
      look fresh within before taken ih =>
    obtain ⟨s, v, here, point, _⟩ := run_covered rules ordered sound before begun
    obtain rfl := Option.some.inj (look.symm.trans here)
    obtain ⟨_, next, _, _⟩ := point.acts rules taken
    have wf := next.measured.wf.wellFormed
    have joined := (joinExtends _ laws j fs sts formed wfs).1
    obtain ⟨t, eq, place⟩ := FormsProof.mapM_get inputs sts states i _ selected
    have eq : (SiteSteps.siteAt c derive p).map (fun st => siteActs st acts) = some t := eq
    rw [look, Option.map_some, Option.some.injEq] at eq
    subst eq
    have sub := join_nodes laws formed wfs _ (List.mem_of_getElem? place)
    refine ⟨fun s at_ z mem w input cover => ?_, ih.2⟩
    have made := made_at ordered listed edge (raw := Kernel.join _ j fs sts) (derive := derive) (by
      change ((SiteSteps.siteAt c derive fork).bind fun f => (edgeStates c derive inputs).bind fun xs =>
        some (Kernel.join _ j f xs)) = _
      rw [atFork, states]
      rfl)
    obtain rfl := Option.some.inj (made.symm.trans at_)
    obtain ⟨v, left_, covered, rfl⟩ := input
    have keeps := Identities.keeps_atJoin fresh v b i
    have along : ∀ z, (∀ v, prior v → CoversUnder _ st a v → SavedHere st v z) ∨ MadeBy st acts z →
        SavedHere (Kernel.join _ j fs sts).readMeasures (v.atJoin (siteActs st acts) b j i) z := fun z from_ =>
      ((performs_saved laws taken.run point.measured.wf.wellFormed from_ v left_ covered).kept wf joined sub keeps).kept
        joined (closed laws joined).1 (closed laws joined).2 fun _ _ => rfl
    rcases mem with mem | outer
    · have node := made_nodes laws ordered table ok (reached q listed within) at_ z mem
      rw [table q listed _ at_, edge] at mem
      obtain ⟨x, y, r⟩ := z
      obtain ⟨st', at', w, other⟩ := join_input mem (List.mem_of_getElem? selected)
      obtain rfl := Option.some.inj (look.symm.trans at')
      rcases other with other | other
      · exact (along _ ((made_origin other).imp_left fun old => ih.1 st look _ (.inl old))).of_same
          (closed laws joined).1 node (.inl ⟨rfl, rfl⟩)
      · exact (along _ ((made_origin other).imp_left fun old => ih.1 st look _ (.inl old))).of_same
          (closed laws joined).1 node (.inr ⟨rfl, rfl⟩)
    · exact along z (.inl (ih.1 st look z (.inr outer)))
  | invariant p q acts inv site st a b prior out loops listed edge look before taken _ _ _ _ ih =>
    obtain ⟨s, v, here, point, _⟩ := run_covered rules ordered sound before begun
    obtain rfl := Option.some.inj (look.symm.trans here)
    obtain ⟨_, next, _, _⟩ := point.acts rules taken
    have wf := next.measured.wf.wellFormed
    obtain ⟨quiet, after⟩ := FormsProof.invariant_quiet laws derive (siteActs st acts) inv site wf
    refine ⟨fun s at_ z mem w input cover => ?_, ih.2⟩
    have made := made_at ordered listed edge (raw := State.localInvariant derive (siteActs st acts) inv site)
      (derive := derive) (by
        change ((SiteSteps.siteAt c derive p).map (fun st => siteActs st acts)).map _ = _
        rw [look]
        rfl)
    obtain rfl := Option.some.inj (made.symm.trans at_)
    obtain ⟨v, left_, covered, keeps⟩ := input
    refine ((performs_saved laws taken.run point.measured.wf.wellFormed ?_ v left_ covered).kept wf after
      quiet.adds.nodes keeps).kept after (closed laws after).1 (closed laws after).2 fun _ _ => rfl
    rcases mem with mem | outer
    · rw [table q listed _ at_, edge] at mem
      exact (made_origin (saved_invariant look mem)).imp_left fun old => ih.1 st look z (.inl old)
    · exact .inl (ih.1 st look z (.inr outer))
  | returned p q acts info after st a a1 a2 b prior args out params result loops listed edge look before taken formed
      back res posts invs finish ih =>
    obtain ⟨s, v, here, point, _⟩ := run_covered rules ordered sound before begun
    obtain rfl := Option.some.inj (look.symm.trans here)
    obtain ⟨u, called, _, _⟩ := point.acts rules taken
    obtain ⟨done, passed, cuts⟩ := back u called.measured.input called.measured.covered
    obtain ⟨_, resumed, _, into⟩ := called.returned rules formed done passed res posts invs cuts
    obtain ⟨_, next, _, _⟩ := resumed.acts rules finish
    have wf := next.measured.wf.wellFormed
    refine ⟨fun s at_ z mem w input cover => ?_, ih.2⟩
    have made := made_at ordered listed edge
      (raw := siteActs (callContinuation _ (siteActs st acts) info) after) (derive := derive) (by
        change ((SiteSteps.siteAt c derive p).map (fun st => siteActs st acts)).map _ = _
        rw [look]
        rfl)
    obtain rfl := Option.some.inj (made.symm.trans at_)
    have through : ∀ z, (∀ v, prior v → CoversUnder _ st a v → SavedHere st v z) ∨ MadeBy st acts z →
        ∀ v, FromCall (siteActs st acts) info a1 a2 result.held args v →
          SavedHere (callContinuation _ (siteActs st acts) info) v z := by
      intro z from_ v input
      obtain ⟨⟨u, left_, covered, keeps⟩, _⟩ := input
      exact (performs_saved laws taken.run point.measured.wf.wellFormed from_ u left_ covered).kept
        called.measured.wf.wellFormed resumed.measured.wf.wellFormed into keeps
    refine (performs_saved laws finish.run resumed.measured.wf.wellFormed ?_ w input
      (FormsProof.covers_down laws wf cover)).kept wf (closed laws wf).1 (closed laws wf).2 fun _ _ => rfl
    rcases mem with mem | outer
    · rw [table q listed _ at_, edge] at mem
      exact (made_origin (saved_returned look mem)).imp_left fun mem v input _ =>
        through z ((made_origin mem).imp_left fun old => ih.1 st look z (.inl old)) v input
    · exact .inl fun v input _ => through z (.inl (ih.1 st look z (.inr outer))) v input
  | enter p q acts info st a b prior out loops listed edge look before taken formed _ _ _ ih =>
    obtain ⟨s, v, here, point, _⟩ := run_covered rules ordered sound before begun
    obtain rfl := Option.some.inj (look.symm.trans here)
    obtain ⟨u, next, _, _⟩ := point.acts rules taken
    have wf := next.measured.wf.wellFormed
    obtain ⟨_, _, _, _, more, after⟩ := headerExtends _ derive laws (siteActs st acts) info _ wf formed.formed
    have made := made_at ordered listed edge (raw := header _ derive (siteActs st acts) info) (derive := derive) (by
      change ((SiteSteps.siteAt c derive p).map (fun st => siteActs st acts)).map _ = _
      rw [look]
      rfl)
    have along : ∀ z, Carried available q loops z → ∀ v, out v → CoversUnder _ (siteActs st acts) b v →
        SavedHere (siteActs st acts) v z := by
      intro z mem
      refine performs_saved laws taken.run point.measured.wf.wellFormed ?_
      rcases mem with mem | outer
      · rw [table q listed _ made, edge] at mem
        exact (made_origin (saved_header look mem)).imp_left fun old => ih.1 st look z (.inl old)
      · exact .inl (ih.1 st look z (.inr outer))
    refine ⟨fun s at_ z mem w input cover => ?_, fun z mem =>
      (along z mem u next.measured.input next.measured.covered).1, ih.2⟩
    obtain rfl := Option.some.inj (made.symm.trans at_)
    obtain ⟨v, left_, covered, keeps, _⟩ := input
    have inside : Carried available q loops z := by
      rcases mem with mem | ⟨loop, mem, saved⟩
      · exact .inl mem
      · rcases List.mem_cons.mp mem with rfl | mem
        · exact .inl saved
        · exact .inr ⟨loop, mem, saved⟩
    exact ((along z inside v left_ covered).kept wf after more.1.1 keeps).kept after (closed laws after).1
      (closed laws after).2 fun _ _ => rfl
  | next p acts st a b prior out loop loops mem look before taken _ _ _ _ _ ih =>
    obtain ⟨s, v, here, point, open_⟩ := run_covered rules ordered sound before begun
    obtain rfl := Option.some.inj (look.symm.trans here)
    obtain ⟨_, next, _, sub⟩ := point.acts rules taken
    obtain ⟨_, _, _, _, _, _, entered, formed, found, inside, _, _⟩ := open_
    have wf := next.measured.wf.wellFormed
    obtain ⟨_, _, _, _, more, after⟩ := headerExtends _ derive laws loop.enter loop.info _ entered.wellFormed
      formed.formed
    obtain ⟨nodes, nested⟩ := ih.2
    refine ⟨fun s at_ z mem w input cover => ?_, nodes, nested⟩
    obtain rfl := Option.some.inj (found.symm.trans at_)
    obtain ⟨v, left_, covered, keeps, _⟩ := input
    have outer : Carried available loop.point loops z := by
      rcases mem with mem | ⟨other, mem, saved⟩
      · exact .inl mem
      · rcases List.mem_cons.mp mem with rfl | mem
        · exact .inl saved
        · exact .inr ⟨other, mem, saved⟩
    have around : ∃ l ∈ loop :: loops, z ∈ savedAt available l.point := by
      rcases outer with mem | ⟨other, mem, saved⟩
      · exact ⟨loop, List.mem_cons_self, mem⟩
      · exact ⟨other, List.mem_cons_of_mem _ mem, saved⟩
    have held := performs_saved laws taken.run point.measured.wf.wellFormed
      (.inl (ih.1 st look z (.inr around))) v left_ covered
    -- Its node is one of the state on entering the loop, whose values the visit keeps.
    have back : SavedHere loop.enter v z := by
      have node := nodes z outer
      refine ⟨node, ?_⟩
      obtain ⟨u, content⟩ := held.2
      obtain ⟨_, _, _, _, _, _, mem, _⟩ := node
      exact ⟨u, (content_sub v entered.wellFormed wf (fun n hn => sub n (inside n hn)) _ mem).symm.trans content⟩
    exact ((back.kept entered.wellFormed after more.1.1 keeps).kept after (closed laws after).1
      (closed laws after).2 fun _ _ => rfl)
  | leave p a prior loop loops _ ih =>
    refine ⟨fun s look z mem => ih.1 s look z ?_, ih.2.2⟩
    rcases mem with mem | ⟨other, mem, saved⟩
    · exact .inl mem
    · exact .inr ⟨other, List.mem_cons_of_mem _ mem, saved⟩
  | others p a b prior loops _ _ _ _ _ ih =>
    exact ⟨fun s look z mem v input _ => ih.1 s look z mem v input.1 (input.2 s look), ih.2⟩

/-- So at each arrival of a run the products saved there are those of what their
operands hold. -/
theorem run_valid (rules : SiteRules src) (ordered : SymCode.Ordered c)
    (sound : DerivesSound (siteStateSetting src) derive) (table : ProductTable c derive available)
    {region : SPt → Prop} (ok : TableFormed c derive region)
    (reached : ∀ q ∈ c.order, (∀ m, base = some m → m.region q) → region q)
    (begun : ∀ m, base = some m → SiteSteps.siteAt c derive m.point = some m.state ∧
      SitePoint row alive m.state m.at_ m.prior m.value)
    (start : ∀ m, base = some m → ∀ z ∈ savedAt available m.point, ∀ v, m.prior v →
      CoversUnder _ m.state m.at_ v → SavedHere m.state v z)
    {p : SPt} {a : ArrivalAt (siteStateSetting src)} {prior : SValuation → Prop} {loops : List (OpenLoop src)}
    (run : RunFrom c derive row alive id base p a prior loops) {s : SiteState src}
    (look : SiteSteps.siteAt c derive p = some s) {v : SValuation} (input : prior v) (cover : CoversUnder _ s a v) :
    ValidProducts (contentIndex (evalAll _ v s)) (savedAt available p) := by
  obtain ⟨t, _, here, point, _⟩ := run_covered rules ordered sound run begun
  obtain rfl := Option.some.inj (look.symm.trans here)
  exact valid_of_saved point.measured.wf.wellFormed fun z mem =>
    (run_products rules ordered sound table ok reached begun start run).1 s look z (.inl mem) v input cover

#print axioms made_nodes
#print axioms run_products
#print axioms run_valid

end Kernel.SiteProductProof
