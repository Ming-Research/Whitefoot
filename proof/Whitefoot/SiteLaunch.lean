module

public import Whitefoot.DescribeProof.Headers.Binder
public import Whitefoot.DescribeProof.SlotNames
public import Whitefoot.HeaderBatches
public import Whitefoot.SiteSeparation
public import Whitefoot.SiteRuns
public import Whitefoot.SafetyProof.MemberBinder
public import Whitefoot.SafetyProof.MemberGuard
public import Whitefoot.SafetyProof.MemberIteration
public import Whitefoot.SafetyProof.MemberPoints
public import Whitefoot.SafetyProof.PrefixInduction

/-! # The states members of one launch enter with [PAR-1, PAR-2]

Every statement of a run is entered with the state before the first, each in
its own code. The run before the launch is judged once, and the valuation it
ends with covers the entry of each statement.

Every iteration of a counted loop is entered from the state before the loop,
in one code. The valuation of the entering state is shared; each iteration
adds the value of its own binder and changes no content read before it. -/

@[expose] public section


namespace Kernel.SiteSteps

open StateProof StateProof.Extend QuotientProof

variable {src : Source}

/-! ## Two codes that agree up to a point -/

/-- The second code computes each of the points `ps` as the first does, from
the states of the first. -/
def TransfersAgree (c₁ : SrcCode (siteStateSetting src)) (derive₁ : SiteState src → Obligation → Bool)
    (c₂ : SrcCode (siteStateSetting src)) (derive₂ : SiteState src → Obligation → Bool) (ps : List SPt) : Prop :=
  ∀ q ∈ ps, q ∈ c₂.order ∧ (∀ d ∈ (SymCode.into c₂ q).deps, d ∈ (SymCode.into c₁ q).deps) ∧
    siteTransfer derive₁ (fun d => siteAt c₁ derive₁ d) (SymCode.into c₁ q) =
      siteTransfer derive₂ (fun d => siteAt c₁ derive₁ d) (SymCode.into c₂ q)

/-- Codes that agree up to a point have one state there, whatever they hold
after it. -/
theorem states_agree {c₁ c₂ : SrcCode (siteStateSetting src)} {derive₁ derive₂ : SiteState src → Obligation → Bool}
    (o₁ : SymCode.Ordered c₁) (o₂ : SymCode.Ordered c₂) {pre post : List SPt} {p : SPt}
    (cut : c₁.order = pre ++ p :: post) (agree : TransfersAgree c₁ derive₁ c₂ derive₂ (pre ++ [p])) :
    siteAt c₁ derive₁ p = siteAt c₂ derive₂ p := by
  generalize len : pre.length = n
  induction n using Nat.strongRecOn generalizing pre post p with
  | ind n ih =>
    have mem : p ∈ c₁.order := by
      rw [cut]
      exact List.mem_append_right _ List.mem_cons_self
    obtain ⟨there, deps, same⟩ := agree p (List.mem_append_right _ List.mem_cons_self)
    refine (SoloTable.at_point c₁ derive₁ o₁ mem).trans
      (same.trans ((SoloTable.transfer_eq derive₂ ?_).trans (SoloTable.at_point c₂ derive₂ o₂ there).symm))
    intro d hd
    have early : d ∈ pre := o₁.2.1 pre p post cut d (deps d hd)
    obtain ⟨before, after, eq⟩ := List.append_of_mem early
    refine ih before.length ?_ (pre := before) (post := after ++ p :: post) (p := d) ?_ ?_ rfl
    · rw [← len, eq, List.length_append, List.length_cons]
      omega
    · rw [cut, eq, List.append_assoc, List.cons_append]
    · intro q hq
      refine agree q (List.mem_append_left _ ?_)
      rw [eq]
      rcases List.mem_append.mp hq with first | last
      · exact List.mem_append_left _ first
      · obtain rfl := List.mem_singleton.mp last
        exact List.mem_append_right _ List.mem_cons_self

/-! ## The entries of the statements of a run -/

theorem statement_point (rules : SiteRules src) (prm : RowParams) (f : SourceFn)
    (outer : List SoloMember) (first here : SPos) (w : Withheld)
    {row : List RowEntry} {alive : String → Prop} {s : SiteState src}
    {a : ArrivalAt (siteStateSetting src)} {prior : SValuation → Prop} {v : SValuation}
    (point : SitePoint row alive s a prior v) :
    let code := withheldCode prm src f (outer ++ [.statement first here]) w
    SymCode.Ordered code →
    siteAt code (siteDerivationFor src code) { fn := f.name, pos := first } = some s →
    (first ≠ here → ({ fn := f.name, pos := here } : SPt) ∈ (soloCode prm src f outer).order ∧
      ∃ i, (soloCode prm src f outer).table.find? (·.1 == ({ fn := f.name, pos := here } : SPt)) =
        some ({ fn := f.name, pos := here }, i)) →
    ∃ start, siteAt code (siteDerivationFor src code) { fn := f.name, pos := here } = some start ∧
      CoversUnder (siteStateSetting src) start a v ∧ StoresFold a ∧ SitePoint row alive start a prior v := by
  intro code formed found edge
  by_cases eq : first = here
  · rw [← eq]
    exact ⟨s, found, point.measured.covered, point.measured.stores, point⟩
  · obtain ⟨present, made⟩ := edge eq
    have next := SoloTable.later prm src f outer w first here eq formed present made
    have closed := point.close rules
    refine ⟨s.readMeasures, next.trans ?_, closed.measured.covered, closed.measured.stores, closed⟩
    exact congrArg (Option.map State.readMeasures) found

/-- One valuation covers the arrival at a launch in the entry state of every
statement launched there, each in the code it is judged on. `base` is a code
in which the run before the launch is known, such as that of the first. -/
theorem statement_entries (rules : SiteRules src) {base : SrcCode (siteStateSetting src)}
    {derive : SiteState src → Obligation → Bool} (ordered : SymCode.Ordered base)
    (sound : DerivesSound (siteStateSetting src) derive) {row : List RowEntry} {alive : String → Prop} {id : ActId}
    (prm : RowParams) (f : SourceFn) (outer : List SoloMember) (first : SPos) {a : ArrivalAt (siteStateSetting src)}
    {prior : SValuation → Prop} {loops : List (OpenLoop src)}
    (run : SiteRun base derive row alive id { fn := f.name, pos := first } a prior loops) :
    ∃ v, ∀ (here : SPos) (w : Withheld),
      let code := withheldCode prm src f (outer ++ [.statement first here]) w
      SymCode.Ordered code →
      siteAt base derive { fn := f.name, pos := first } =
        siteAt code (siteDerivationFor src code) { fn := f.name, pos := first } →
      (first ≠ here → ({ fn := f.name, pos := here } : SPt) ∈ (soloCode prm src f outer).order ∧
        ∃ i, (soloCode prm src f outer).table.find? (·.1 == ({ fn := f.name, pos := here } : SPt)) =
          some ({ fn := f.name, pos := here }, i)) →
      ∃ start, siteAt code (siteDerivationFor src code) { fn := f.name, pos := here } = some start ∧
        CoversUnder (siteStateSetting src) start a v ∧ StoresFold a ∧ SitePoint row alive start a prior v := by
  obtain ⟨s, v, look, point, _⟩ := run_covered rules ordered sound run nofun
  refine ⟨v, ?_⟩
  intro here w code formed same edge
  have found : siteAt code (siteDerivationFor src code) { fn := f.name, pos := first } = some s :=
    same.symm.trans look
  exact statement_point rules prm f outer first here w point formed found edge

/-! ## The entries of the iterations of a counted loop -/

/-- The header an iteration is entered through by itself. -/
abbrev alone (info : HeaderInfo) : HeaderInfo := { info with writes := [], summaries := [], invariants := [] }

/-- The arrival with the counted binding of one iteration in place. -/
def launchedAt {σ : StateSetting} (a : ArrivalAt σ) (y : StrandId) (root : String) (z : Int) : ArrivalAt σ :=
  { a with
    store := a.store.setRoot (.binding (y,0) root) (some (.owned (.int 64 false z)))
    place := fun x => if x = root then some (.binding (y,0) root) else a.place x }

/-- Use the common valuation for every name except the private
counter, with the placement of this particular launch. -/
def launchedValue {σ : StateSetting} (v : SValuation) (a : ArrivalAt σ) (y : StrandId)
    (b : Counted) (z : Int) : SValuation :=
  ({ v with place := (launchedAt a y b.root z).place } : SValuation).supply
    [(b.value, some (.owned (.int 64 false z)))]

/-- The valuations of an iteration's entry extend one of the entering state. -/
def FromLaunch (enter : SiteState src) (a : ArrivalAt (siteStateSetting src)) (prior : SValuation → Prop)
    (w : SValuation) : Prop := ∃ v, prior v ∧ CoversUnder _ enter a v ∧ KeepsInputs enter v w

/-- What the entering state and the store hold of the loop's binder and
endpoints. -/
structure CountedRange (derive : SiteState src → Obligation → Bool) (enter : SiteState src)
    (a : ArrivalAt (siteStateSetting src)) (info : HeaderInfo) (b : Counted) (lower upper : Int) : Prop where
  formed : (alone info).formedIn enter [] = true
  counter : info.counted = some b
  ends : ∃ rl ru pl pu, enter.names.lookup b.lower = some rl ∧ enter.names.lookup b.upper = some ru ∧
    enter.versionType rl [] = some ((siteStateSetting src).int 64 false) ∧
    a.place rl = some pl ∧ a.place ru = some pu ∧
    a.store.get? pl = some (.owned (.int 64 false lower)) ∧ a.store.get? pu = some (.owned (.int 64 false upper))
  noEntry : enter.has (entryVerName b.root) = false
  free : ∀ n ∈ (header _ derive enter (alone info)).nodes, b.root ∉ n.placeRoots

private theorem has_mem {s : SiteState src} {n : SNode (siteStateSetting src)} {x : String}
    (none_ : s.has x = false) (mem : n ∈ s.nodes) : n.name ≠ x := by
  intro eq
  have there := has_of_mem mem
  rw [eq, none_] at there
  cases there

open StateProof.HeaderBinder StateProof.Growing StateProof.ValueActs in
/-- Every index of the range has an entry the member's own header covers. The
entering valuation is given, and keeps its values at every index. -/
theorem SitePoint.launched_value (rules : SiteRules src) {row : List RowEntry} {alive : String → Prop}
    {enter : SiteState src} {a : ArrivalAt (siteStateSetting src)} {prior : SValuation → Prop} {v : SValuation}
    (h : SitePoint row alive enter a prior v) {derive : SiteState src → Obligation → Bool} {info : HeaderInfo}
    {b : Counted} {lower upper : Int} (range : CountedRange derive enter a info b lower upper) {y : StrandId} {z : Int}
    (fresh : FreshPlacement enter a (.binding (y,0) b.root)) (low : lower ≤ z) (high : z < upper) (zero : 0 ≤ z)
    (bound : z < 2^64) :
    let w := launchedValue v a y b z
    SitePoint row alive (header _ derive enter (alone info)).readMeasures (launchedAt a y b.root z)
        (FromLaunch enter a prior) w ∧ KeepsInputs enter v w ∧
      ∀ n ∈ enter.nodes, n ∈ (header _ derive enter (alone info)).readMeasures.nodes := by
  obtain ⟨formed, counter, ⟨rl, ru, pl, pu, nameL, nameU, lowerTy, placeL, placeU, getL, getU⟩, noEntry, free⟩ := range
  have laws := rules.laws
  have wfE := h.measured.wf
  have hw := wfE.wellFormed
  have hc : (alone info).counted = some b := counter
  obtain ⟨k, hk⟩ : ∃ k : Nat, z = lower + k := ⟨(z - lower).toNat, by omega⟩
  subst hk
  obtain ⟨left, right, vl, vu, ty, ends⟩ := countedOk_of laws formed hc
  obtain rfl := Option.some.inj (ends.nameLower.symm.trans nameL)
  obtain rfl := Option.some.inj (ends.nameUpper.symm.trans nameU)
  obtain ⟨vl', ver, typed⟩ := HeaderSummary.version_of_type lowerTy
  obtain rfl := Option.some.inj (ver.symm.trans ends.verLower)
  obtain rfl := Option.some.inj (ends.tyLower.symm.trans typed)
  have initial : CoversUnder _ (headerSummaries enter (alone info)) a v := h.measured.covered
  obtain ⟨s, m, lo, hi, l, u, terms, read, unused, added, lowMem, lv, highMem, uv, _⟩ :=
    headerValues_counted laws derive hw formed hc ends initial placeL placeU getL getU
  have kept : Kept enter s := read.kept
  have ok := headerOk_of formed
  have made := headerValues_wf laws derive wfE ok
  have wf := made.2
  obtain ⟨⟨fv, _⟩, ⟨fr, _⟩, _⟩ := binder_new laws hw formed hc
  have localRoot : ∀ e ∈ s.known, e.1 ≠ b.root := by
    rw [kept.known]
    exact ok.binder b hc
  have absent : s.has (entryVerName b.root) = false := by
    cases test : s.has (entryVerName b.root) with
    | false => rfl
    | true => exact absurd (noEntry.symm.trans (kept.entry _ test)) Bool.false_ne_true
  have inside : ∀ n ∈ enter.nodes, n ∈ (headerValues _ derive enter (alone info)).nodes := made.1.nodes
  have free' : ∀ n ∈ (headerValues _ derive enter (alone info)).nodes, b.root ∉ n.placeRoots := free
  have unchanged : ∀ n ∈ s.nodes, b.root ∉ n.placeRoots := by
    intro n hn
    apply free' n
    rw [added.nodes]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hn)
  have freshS : FreshPlacement s a (.binding (y,0) b.root) := by
    intro r hr
    refine fresh r ?_
    rw [← kept.roots]
    exact hr
  let value : Held := .owned (.int 64 false (lower + k))
  let model : ArrivalAt (siteStateSetting src) := launchedAt a y b.root (lower + k)
  have away : ∀ x, x ≠ b.root → model.place x = a.place x := fun x ne => by simp [model, launchedAt, ne]
  have home : model.place b.root = some (.binding (y,0) b.root) := by simp [model, launchedAt]
  have installed : model.store.root? (.binding (y,0) b.root) = some value :=
    Store.root?_setRoot_self a.store (.binding (y,0) b.root) (some value)
  have reads : ReadsKept s (evalAll _ v s) a model (· == b.root) :=
    readsKept_fresh (a' := model) (h := some value) read.covers freshS rfl _
  have constants : ConstantsKept (siteRelSetting src) a.store model.store := by
    intro x _ _ _
    exact (Store.root?_setRoot_other a.store (r := .binding (y,0) b.root) (r' := .constant x)
      (some value) (by simp)).symm
  have covers := MemberEntry.independentBinder (child := model) (k := k) laws read.wf.wellFormed wf.wellFormed added
    unused.new (fresh_ne_entry fv) (fresh_ne_entry fr) localRoot absent lowMem highMem lv uv read.covers unchanged
    rfl rfl away constants reads home installed (MemberEntry.siteCounterTyped src _ zero bound) high
  let w : SValuation := ({ v with place := model.place } : SValuation).supply [(b.value, some value)]
  have valueNew : ∀ n ∈ enter.nodes, ([(b.value, some value)] : List (String × Option Held)).lookup n.name = none := by
    intro n hn
    have ne : (n.name == b.value) = false := beq_eq_false_iff_ne.mpr (has_mem (fresh_parts fv).1 hn)
    simp [List.lookup, ne]
  have same : evalAll _ w enter = evalAll _ v enter := by
    refine (evalAll_supply _ enter _ valueNew).trans ?_
    exact evalAll_place_fresh v model.place (root := b.root)
      (fun x ne => (away x ne).trans (congrFun h.measured.covered.2.1.symm x)) enter fun n hn => free' n (inside n hn)
  have keeps : KeepsInputs enter v w := by
    intro n _
    rw [same]
  have final : Measured (header _ derive enter (alone info)) model (FromLaunch enter a prior) w := by
    refine h.measured.advance wf inside
      (header_carried laws derive enter (alone info) (headerSummaries_made laws wfE ok).wf wf) keeps rfl constants
      ⟨v, h.measured.input, h.measured.covered, keeps⟩ covers ?_
    intro p hp
    exact h.measured.typed.inherited wfE wf inside keeps (p := p) (NoDemand.binder enter derive (alone info) p hp)
  have before : ReferentVersions.AtFormals enter v (ReferentVersions.ValueAt _ row alive model.store) := by
    intro r d formal
    obtain ⟨ver, ty, c, root, type, cap, was⟩ := h.values r d formal
    refine ⟨ver, ty, c, root, type, cap, was.kept ?_⟩
    obtain ⟨p, at_, agree⟩ := h.measured.covered.2.2.2.1 (r, ver) (mem_of_lookup _ root)
    dsimp only at at_ agree
    unfold RootAgreement at agree
    simp only [formal] at agree
    exact captureContents_same (fun q hq => get?_put_apart (h := some value)
        (rfl : a.store.put (.binding (y,0) b.root) (some value) = some model.store)
        (apart_of_covers (fresh _ (mem_of_lookup _ root) p at_) hq)) (formalAgreement_capture agree cap type).1
  have known : (headerValues _ derive enter (alone info)).known = enter.known := added.known.trans kept.known
  have values : ReferentVersions.AtFormals (header _ derive enter (alone info)) w
      (ReferentVersions.ValueAt _ row alive model.store) := by
    refine before.surviving hw wf.wellFormed inside ?_ keeps
    intro r d formal
    have old := (JoinCovered.formal_same hw wf.wellFormed known r).symm.trans formal
    have ne : r ≠ b.root := ok.binder b hc (r, d) (known_of_formal old)
    refine ⟨old, ?_⟩
    change (headerValues _ derive enter (alone info)).roots.lookup r = enter.roots.lookup r
    rw [added.roots, kept.roots, List.lookup_cons, beq_eq_false_iff_ne.mpr ne]
    exact RelSubst.lookup_filter_ne ne enter.roots
  have point : SitePoint row alive (header _ derive enter (alone info)) model (FromLaunch enter a prior) w :=
    ⟨final, (h.typed.took rfl).of_rows (RowsFrom.header derive enter (alone info)) wf.wellFormed inside, values⟩
  exact ⟨point.close rules, keeps,
    fun n hn => (readMeasures_more laws final.wf).quiet.adds.nodes n (inside n hn)⟩

/-- Forget the particular choice of valuation. -/
theorem SitePoint.launched (rules : SiteRules src) {row : List RowEntry} {alive : String → Prop}
    {enter : SiteState src} {a : ArrivalAt (siteStateSetting src)} {prior : SValuation → Prop} {v : SValuation}
    (h : SitePoint row alive enter a prior v) {derive : SiteState src → Obligation → Bool} {info : HeaderInfo}
    {b : Counted} {lower upper : Int} (range : CountedRange derive enter a info b lower upper) {y : StrandId} {z : Int}
    (fresh : FreshPlacement enter a (.binding (y,0) b.root)) (low : lower ≤ z) (high : z < upper) (zero : 0 ≤ z)
    (bound : z < 2^64) :
    ∃ w, SitePoint row alive (header _ derive enter (alone info)).readMeasures (launchedAt a y b.root z)
        (FromLaunch enter a prior) w ∧ KeepsInputs enter v w ∧
      ∀ n ∈ enter.nodes, n ∈ (header _ derive enter (alone info)).readMeasures.nodes := by
  exact ⟨launchedValue v a y b z, h.launched_value rules range fresh low high zero bound⟩

#print axioms SitePoint.launched_value

/-- One valuation covers the arrival at a counted loop, and each index of its
range enters its iteration under a valuation that keeps every value of it. The
code is the member's own, whose header has no edge from an earlier iteration. -/
theorem iteration_entries (rules : SiteRules src) {code : SrcCode (siteStateSetting src)}
    {derive : SiteState src → Obligation → Bool} (ordered : SymCode.Ordered code)
    (sound : DerivesSound (siteStateSetting src) derive) {row : List RowEntry} {alive : String → Prop} {id : ActId}
    {p e : SPt} {acts : List (Act (siteStateSetting src))} {info : HeaderInfo} {st : SiteState src}
    {a b : ArrivalAt (siteStateSetting src)} {prior out : SValuation → Prop} {loops : List (OpenLoop src)}
    (listed : p ∈ code.order) (into : SymCode.into code p = .header e acts (alone info))
    (look : siteAt code derive e = some st) (run : SiteRun code derive row alive id e a prior loops)
    (taken : SiteEdge row id st acts a b prior out) {n : Counted} {lower upper : Int}
    (range : CountedRange derive (siteActs st acts) b info n lower upper) :
    ∃ v start, siteAt code derive p = some start ∧ (siteActs st acts).WellFormed = true ∧
      CoversUnder _ (siteActs st acts) b v ∧
      ∀ (y : StrandId) (z : Int), FreshPlacement (siteActs st acts) b (.binding (y,0) n.root) →
        lower ≤ z → z < upper → 0 ≤ z → z < 2^64 →
        ∃ w, CoversUnder (siteStateSetting src) start (launchedAt b y n.root z) w ∧
          StoresFold (launchedAt b y n.root z) ∧ KeepsInputs (siteActs st acts) v w ∧
          SitePoint row alive start (launchedAt b y n.root z) (FromLaunch (siteActs st acts) b out) w ∧
          ∀ n ∈ (siteActs st acts).nodes, n ∈ start.nodes := by
  obtain ⟨s, u, here, point, _⟩ := run_covered rules ordered sound run nofun
  obtain rfl := Option.some.inj (look.symm.trans here)
  obtain ⟨v, entering, _, _⟩ := point.acts rules taken
  refine ⟨v, _, made_at ordered listed into (raw := header _ derive (siteActs st acts) (alone info)) ?_,
    entering.measured.wf.wellFormed, entering.measured.covered, fun y z fresh low high zero bound => ?_⟩
  · change ((siteAt code derive e).map (fun st => siteActs st acts)).map _ = _
    rw [look]
    rfl
  · obtain ⟨w, done, keeps, sub⟩ := entering.launched rules range fresh low high zero bound
    exact ⟨w, done.measured.covered, done.measured.stores, keeps, done, sub⟩

/-! ## Two members from one launch -/

/-- Every arrival of a member's own path is covered in the member's code, by
a valuation that keeps what the member began with. -/
theorem member_covered (rules : SiteRules src) {code : SrcCode (siteStateSetting src)}
    {derive : SiteState src → Obligation → Bool} (ordered : SymCode.Ordered code)
    (sound : DerivesSound (siteStateSetting src) derive) {row : List RowEntry} {alive : String → Prop} {id : ActId}
    {m : Entered src} (look : siteAt code derive m.point = some m.state)
    (enters : SitePoint row alive m.state m.at_ m.prior m.value) {p : SPt} {a : ArrivalAt (siteStateSetting src)}
    {prior : SValuation → Prop} {loops : List (OpenLoop src)}
    (run : RunFrom code derive row alive id (some m) p a prior loops) :
    ∃ s v, siteAt code derive p = some s ∧ SitePoint row alive s a prior v ∧
      (∀ n ∈ m.state.nodes, n ∈ s.nodes) ∧ KeepsInputs m.state m.value v := by
  obtain ⟨s, v, found, point, open_⟩ := run_covered rules ordered sound run fun k eq => by
    obtain rfl := Option.some.inj eq
    exact ⟨look, enters⟩
  obtain ⟨_, sub, keeps⟩ := open_.begun m rfl
  exact ⟨s, v, found, point, sub, keeps⟩

/-- What two members share. Each began with the nodes of `enter` and with the
values `v` gives them; at any two states later on their paths, each node of
`enter` has one content. The nodes only one member has are not compared. -/
theorem members_share {enter : SiteState src} {v : SValuation} (wf : enter.WellFormed = true)
    {m₁ m₂ : Entered src} {s₁ s₂ : SiteState src} {v₁ v₂ : SValuation}
    (wf₁ : m₁.state.WellFormed = true) (wf₂ : m₂.state.WellFormed = true)
    (ws₁ : s₁.WellFormed = true) (ws₂ : s₂.WellFormed = true)
    (in₁ : ∀ n ∈ enter.nodes, n ∈ m₁.state.nodes) (in₂ : ∀ n ∈ enter.nodes, n ∈ m₂.state.nodes)
    (from₁ : KeepsInputs enter v m₁.value) (from₂ : KeepsInputs enter v m₂.value)
    (sub₁ : ∀ n ∈ m₁.state.nodes, n ∈ s₁.nodes) (sub₂ : ∀ n ∈ m₂.state.nodes, n ∈ s₂.nodes)
    (kept₁ : KeepsInputs m₁.state m₁.value v₁) (kept₂ : KeepsInputs m₂.state m₂.value v₂) :
    ∀ n ∈ enter.nodes, contentIn (evalAll _ v₁ s₁) n.name = contentIn (evalAll _ v₂ s₂) n.name := by
  intro n hn
  have one := Identities.keeps_trans from₁ (Identities.keeps_down wf wf₁ in₁ kept₁) n hn
  have two := Identities.keeps_trans from₂ (Identities.keeps_down wf wf₂ in₂ kept₂) n hn
  have up₁ := content_sub v₁ wf ws₁ (fun n hn => sub₁ n (in₁ n hn)) n hn
  have up₂ := content_sub v₂ wf ws₂ (fun n hn => sub₂ n (in₂ n hn)) n hn
  exact up₁.trans (one.symm.trans (two.trans up₂.symm))

/-- Two iterations of one launch, each on its own path in the member's code.
At any two arrivals, one on each path, both states are covered and give one
content to each value computed before the loop. -/
theorem iterations_share (rules : SiteRules src) {code : SrcCode (siteStateSetting src)}
    {derive : SiteState src → Obligation → Bool} (ordered : SymCode.Ordered code)
    (sound : DerivesSound (siteStateSetting src) derive) {row : List RowEntry} {alive : String → Prop} {id : ActId}
    {p e : SPt} {acts : List (Act (siteStateSetting src))} {info : HeaderInfo} {st : SiteState src}
    {a b : ArrivalAt (siteStateSetting src)} {prior out : SValuation → Prop} {loops : List (OpenLoop src)}
    (listed : p ∈ code.order) (into : SymCode.into code p = .header e acts (alone info))
    (look : siteAt code derive e = some st) (run : SiteRun code derive row alive id e a prior loops)
    (taken : SiteEdge row id st acts a b prior out) {n : Counted} {lower upper : Int}
    (range : CountedRange derive (siteActs st acts) b info n lower upper) :
    ∀ (y₁ y₂ : StrandId) (z₁ z₂ : Int), FreshPlacement (siteActs st acts) b (.binding (y₁, 0) n.root) →
      FreshPlacement (siteActs st acts) b (.binding (y₂, 0) n.root) →
      lower ≤ z₁ → z₁ < upper → 0 ≤ z₁ → z₁ < 2 ^ 64 → lower ≤ z₂ → z₂ < upper → 0 ≤ z₂ → z₂ < 2 ^ 64 →
      ∃ m₁ m₂ : Entered src, m₁.point = p ∧ m₂.point = p ∧
        m₁.at_ = launchedAt b y₁ n.root z₁ ∧ m₂.at_ = launchedAt b y₂ n.root z₂ ∧
        ∀ {p₁ p₂ a₁ a₂ prior₁ prior₂ loops₁ loops₂},
          RunFrom code derive row alive (y₁, 0) (some m₁) p₁ a₁ prior₁ loops₁ →
          RunFrom code derive row alive (y₂, 0) (some m₂) p₂ a₂ prior₂ loops₂ →
          ∃ s₁ s₂ v₁ v₂, siteAt code derive p₁ = some s₁ ∧ siteAt code derive p₂ = some s₂ ∧
            CoversUnder (siteStateSetting src) s₁ a₁ v₁ ∧ CoversUnder (siteStateSetting src) s₂ a₂ v₂ ∧
            ∀ n ∈ (siteActs st acts).nodes,
              contentIn (evalAll _ v₁ s₁) n.name = contentIn (evalAll _ v₂ s₂) n.name := by
  obtain ⟨v, start, found, wf, _, each⟩ := iteration_entries rules ordered sound listed into look run taken range
  intro y₁ y₂ z₁ z₂ fresh₁ fresh₂ low₁ high₁ zero₁ bound₁ low₂ high₂ zero₂ bound₂
  obtain ⟨w₁, _, _, from₁, enters₁, in₁⟩ := each y₁ z₁ fresh₁ low₁ high₁ zero₁ bound₁
  obtain ⟨w₂, _, _, from₂, enters₂, in₂⟩ := each y₂ z₂ fresh₂ low₂ high₂ zero₂ bound₂
  let m₁ : Entered src := ⟨p, start, launchedAt b y₁ n.root z₁, FromLaunch (siteActs st acts) b out, w₁⟩
  let m₂ : Entered src := ⟨p, start, launchedAt b y₂ n.root z₂, FromLaunch (siteActs st acts) b out, w₂⟩
  refine ⟨m₁, m₂, rfl, rfl, rfl, rfl, ?_⟩
  intro p₁ p₂ a₁ a₂ prior₁ prior₂ loops₁ loops₂ run₁ run₂
  obtain ⟨s₁, v₁, found₁, point₁, sub₁, kept₁⟩ := member_covered (m := m₁) rules ordered sound found enters₁ run₁
  obtain ⟨s₂, v₂, found₂, point₂, sub₂, kept₂⟩ := member_covered (m := m₂) rules ordered sound found enters₂ run₂
  exact ⟨s₁, s₂, v₁, v₂, found₁, found₂, point₁.measured.covered, point₂.measured.covered,
    members_share (m₁ := m₁) (m₂ := m₂) wf enters₁.measured.wf.wellFormed enters₂.measured.wf.wellFormed
      point₁.measured.wf.wellFormed point₂.measured.wf.wellFormed in₁ in₂ from₁ from₂ sub₁ sub₂ kept₁ kept₂⟩

#print axioms run_covered
#print axioms member_covered
#print axioms members_share
#print axioms iterations_share
#print axioms statement_entries
#print axioms iteration_entries

end Kernel.SiteSteps

namespace Kernel.MemberEntry

/-- A common edge without a scaled step uses no products. On a scaled
edge the tables can use different products, but when both checks succeed
they publish the same fact in the same state. -/
private theorem checkedTransfer {src : Source} (a b : SrcCode (siteStateSetting src))
    (lookup : SPt → Option (SiteState src)) (edge : Into (siteStateSetting src) SPt)
    (checked : ∀ prev acts inv site, edge = .invariant prev acts inv site →
      (inv.certificate.getD []).any (fun | .scaled .. => true | _ => false) = true →
      ∀ st, lookup prev = some st →
        (owedAtInvariant inv).all (siteDerivationFor src a (siteActs st acts)) = true ∧
        (owedAtInvariant inv).all (siteDerivationFor src b (siteActs st acts)) = true) :
    siteTransfer (siteDerivationFor src a) lookup edge =
      siteTransfer (siteDerivationFor src b) lookup edge := by
  apply SiteWithdrawal.transfer_agrees
  · intro st o plain
    exact (SiteWithdrawal.site_plain a st plain).trans (SiteWithdrawal.site_plain b st plain).symm
  · intro prev acts inv site st steps edgeEq found cert
    cases scaled : steps.any (fun | .scaled .. => true | _ => false) with
    | false =>
      exact (unscaledGoal a _ inv scaled).trans (unscaledGoal b _ inv scaled).symm
    | true =>
      obtain ⟨left, right⟩ := checked prev acts inv site edgeEq (by rw [cert]; exact scaled) st found
      have mem : Obligation.holds .localInvariant inv.proofOffset (.rel inv.rel) (some steps) ∈
          owedAtInvariant inv := by
        simp [owedAtInvariant, cert]
      exact (List.all_eq_true.mp left _ mem).trans (List.all_eq_true.mp right _ mem).symm

/-- Agreement up to launch uses the two checkers only at scaled
invariants in the common prefix, with the first table's input to each. -/
theorem checkedEntry {src : Source} {a b : SrcCode (siteStateSetting src)}
    {pre post : List SPt} {p : SPt} (oa : SymCode.Ordered a) (ob : SymCode.Ordered b)
    (cut : a.order = pre ++ p :: post)
    (common : ∀ q ∈ pre ++ [p], q ∈ b.order ∧ SymCode.into a q = SymCode.into b q)
    (checked : ∀ q ∈ pre ++ [p], ∀ prev acts inv site, SymCode.into a q = .invariant prev acts inv site →
      (inv.certificate.getD []).any (fun | .scaled .. => true | _ => false) = true →
      ∀ st, SiteSteps.siteAt a (siteDerivationFor src a) prev = some st →
        (owedAtInvariant inv).all (siteDerivationFor src a (siteActs st acts)) = true ∧
        (owedAtInvariant inv).all (siteDerivationFor src b (siteActs st acts)) = true) :
    SiteSteps.siteAt a (siteDerivationFor src a) p = SiteSteps.siteAt b (siteDerivationFor src b) p := by
  apply SiteSteps.states_agree oa ob cut
  intro q mem
  obtain ⟨listed, same⟩ := common q mem
  refine ⟨listed, ?_, ?_⟩
  · rw [same]
    exact fun _ h => h
  · rw [← same]
    exact checkedTransfer a b _ _ (checked q mem)

#print axioms checkedEntry

/-- At a shared prefix without scaled steps, each member computes the
launch state by the same transfers, even when their later products differ. -/
theorem sharedEntry {src : Source} {a b : SrcCode (siteStateSetting src)}
    {pre post : List SPt} {p : SPt} (oa : SymCode.Ordered a) (ob : SymCode.Ordered b)
    (cut : a.order = pre ++ p :: post)
    (common : ∀ q ∈ pre ++ [p], q ∈ b.order ∧ SymCode.into a q = SymCode.into b q)
    (plain : ∀ q ∈ pre ++ [p], ∀ prev acts inv site, SymCode.into a q = .invariant prev acts inv site →
      (inv.certificate.getD []).any (fun | .scaled .. => true | _ => false) = false) :
    SiteSteps.siteAt a (siteDerivationFor src a) p = SiteSteps.siteAt b (siteDerivationFor src b) p := by
  apply checkedEntry oa ob cut common
  intro q mem prev acts inv site edge scaled
  exact (Bool.false_ne_true ((plain q mem prev acts inv site edge).symm.trans scaled)).elim

#print axioms sharedEntry

end Kernel.MemberEntry

namespace Kernel.MemberEntry

/-- A statement strictly after the first cannot redirect a point at or
before the launch in the enclosing order. -/
private theorem beforeRedirect {fn : String} {first here : SPos} {pre post : List SPt} {q : SPt}
    {order : List SPt} (once : order.Nodup)
    (cut : order = pre ++ { fn, pos := first } :: post)
    (entrance : SoloTable.Entrance fn order (.statement first here))
    (mem : q ∈ pre ++ [{ fn, pos := first }]) (ne : first ≠ here) : q ≠ { fn, pos := here } := by
  intro eq
  subst q
  rcases List.mem_append.mp mem with earlier | same
  · obtain ⟨l, r, splitAt⟩ := List.append_of_mem earlier
    have seen := (entrance ne).2 l (r ++ { fn, pos := first } :: post) (by
      rw [cut, splitAt, List.append_assoc, List.cons_append])
    rw [cut] at once
    exact (List.nodup_append.mp once).2.2 _ (by rw [splitAt]; exact List.mem_append_left _ seen)
      _ List.mem_cons_self rfl
  · exact ne (congrArg SPt.pos (List.mem_singleton.mp same)).symm

private theorem checkedAgreement {src : Source} (c : SrcCode (siteStateSetting src)) (fn : String)
    (first x y : SPos) {pre post : List SPt} (ordered : SymCode.Ordered c)
    (cut : c.order = pre ++ { fn, pos := first } :: post)
    (entrances : ∀ z ∈ [x, y], SoloTable.Entrance fn c.order (.statement first z))
    (outside : ∀ q ∈ pre ++ [{ fn, pos := first }], ∀ e acts h, SymCode.into c q = .header e acts h →
      ∀ z ∈ [x, y], (SoloMember.statement first z).holds fn q = false) :
    let a := enterAlone src fn c (.statement first x)
    let b := enterAlone src fn c (.statement first y)
    let p : SPt := { fn, pos := first }
    (∀ q ∈ pre ++ [p], ∀ prev acts inv site, SymCode.into c q = .invariant prev acts inv site →
      (inv.certificate.getD []).any (fun | .scaled .. => true | _ => false) = true →
      ∀ st, SiteSteps.siteAt a (siteDerivationFor src a) prev = some st →
        (owedAtInvariant inv).all (siteDerivationFor src a (siteActs st acts)) = true ∧
        (owedAtInvariant inv).all (siteDerivationFor src b (siteActs st acts)) = true) →
    SiteSteps.siteAt a (siteDerivationFor src a) p = SiteSteps.siteAt b (siteDerivationFor src b) p := by
  intro a b p checked
  have edge (z : SPos) (member : z ∈ [x, y]) (q : SPt) (mem : q ∈ pre ++ [p]) :
      SymCode.into (enterAlone src fn c (.statement first z)) q = SymCode.into c q :=
    (SiteWithdrawal.statement_before src fn c first z q
      (beforeRedirect ordered.1 cut (entrances z member) mem)
      (fun e acts h eq => outside q mem e acts h eq z member)).2
  have mx : x ∈ [x, y] := List.mem_cons_self
  have my : y ∈ [x, y] := List.mem_cons_of_mem _ List.mem_cons_self
  obtain ⟨ax, oa⟩ := SoloTable.enter_ordered ordered (entrances x mx)
  obtain ⟨by_, ob⟩ := SoloTable.enter_ordered ordered (entrances y my)
  refine checkedEntry oa ob (ax.trans cut) ?_ ?_
  · intro q mem
    refine ⟨?_, (edge x mx q mem).trans (edge y my q mem).symm⟩
    rw [by_, cut]
    rcases List.mem_append.mp mem with left | right
    · exact List.mem_append_left _ left
    · rw [List.mem_singleton.mp right]
      exact List.mem_append_right _ List.mem_cons_self
  · intro q mem prev acts inv site eq
    exact checked q mem prev acts inv site ((edge x mx q mem).symm.trans eq)

theorem statementAgreement {src : Source} (c : SrcCode (siteStateSetting src)) (fn : String)
    (first x y : SPos) {pre post : List SPt} (ordered : SymCode.Ordered c)
    (cut : c.order = pre ++ { fn, pos := first } :: post)
    (entrances : ∀ z ∈ [x, y], SoloTable.Entrance fn c.order (.statement first z))
    (outside : ∀ q ∈ pre ++ [{ fn, pos := first }], ∀ e acts h, SymCode.into c q = .header e acts h →
      ∀ z ∈ [x, y], (SoloMember.statement first z).holds fn q = false)
    (plain : ∀ q ∈ pre ++ [{ fn, pos := first }], ∀ prev acts inv site, SymCode.into c q = .invariant prev acts inv site →
      (inv.certificate.getD []).any (fun | .scaled .. => true | _ => false) = false) :
    let a := enterAlone src fn c (.statement first x)
    let b := enterAlone src fn c (.statement first y)
    let p : SPt := { fn, pos := first }
    SiteSteps.siteAt a (siteDerivationFor src a) p = SiteSteps.siteAt b (siteDerivationFor src b) p := by
  apply checkedAgreement c fn first x y ordered cut entrances outside
  intro q mem prev acts inv site eq scaled
  exact (Bool.false_ne_true ((plain q mem prev acts inv site eq).symm.trans scaled)).elim

#print axioms statementAgreement

end Kernel.MemberEntry

namespace Kernel.MemberEntry
open SiteSteps StateProof

private theorem orderedRow {src : Source} {c : SrcCode (siteStateSetting src)}
    (ordered : SymCode.Ordered c) {p : SPt} (mem : p ∈ c.order) :
    ∃ i, c.table.find? (·.1 == p) = some (p, i) := by
  cases found : c.table.find? (·.1 == p) with
  | some pair =>
    have hit := List.find?_some found
    have same : pair.1 = p := eq_of_beq hit
    exact ⟨pair.2, by rw [← same]⟩
  | none =>
    have self : SymCode.into c p = .step p [] := by
      change ((c.table.find? (·.1 == p)).map (·.2)).getD (.step p []) = _
      rw [found]
      rfl
    obtain ⟨l, r, cut⟩ := List.append_of_mem mem
    have before := ordered.2.1 l p r cut p (by rw [self]; exact List.mem_cons_self)
    have once : c.order.Nodup := ordered.1
    rw [cut] at once
    exact ((List.nodup_append.mp once).2.2 _ before _ List.mem_cons_self rfl).elim

theorem checkedSibling {src : Source} (rules : SiteRules src) (prm : RowParams) (f : SourceFn)
    (outer : List SoloMember) (first here : SPos) {pre post : List SPt}
    {row : List RowEntry} {alive : String → Prop} {s : SiteState src}
    {a : ArrivalAt (siteStateSetting src)} {prior : SValuation → Prop} {v : SValuation} :
    let c := soloCode prm src f outer
    let p : SPt := { fn := f.name, pos := first }
    let base := soloCode prm src f (outer ++ [.statement first first])
    let d := soloCode prm src f (outer ++ [.statement first here])
    SymCode.Ordered c → c.order = pre ++ p :: post →
    SoloTable.Entrance f.name c.order (.statement first here) →
    (∀ q ∈ pre ++ [p], ∀ e acts h, SymCode.into c q = .header e acts h →
      ∀ z ∈ [first, here], (SoloMember.statement first z).holds f.name q = false) →
    (∀ q ∈ pre ++ [p], ∀ prev acts inv site, SymCode.into c q = .invariant prev acts inv site →
      (inv.certificate.getD []).any (fun | .scaled .. => true | _ => false) = true →
      ∀ st, SiteSteps.siteAt base (siteDerivationFor src base) prev = some st →
        (owedAtInvariant inv).all (siteDerivationFor src base (siteActs st acts)) = true ∧
        (owedAtInvariant inv).all (siteDerivationFor src d (siteActs st acts)) = true) →
    SiteSteps.siteAt base (siteDerivationFor src base) p = some s → SitePoint row alive s a prior v →
    ∃ start, SiteSteps.siteAt d (siteDerivationFor src d) { fn := f.name, pos := here } = some start ∧
      CoversUnder (siteStateSetting src) start a v ∧ StoresFold a ∧ SitePoint row alive start a prior v := by
  intro c p base d ordered cut entrance outside checked look point
  have entrances : ∀ z ∈ [first, here], SoloTable.Entrance f.name c.order (.statement first z) := by
    intro z mem
    rcases List.mem_cons.mp mem with eq | last
    · subst z
      exact fun ne => (ne rfl).elim
    · rw [List.mem_singleton.mp last]
      exact entrance
  have same : SiteSteps.siteAt base (siteDerivationFor src base) p =
      SiteSteps.siteAt d (siteDerivationFor src d) p := by
    unfold base d at checked ⊢
    simp only [soloCode, List.foldl_append, List.foldl_cons, List.foldl_nil] at checked ⊢
    exact checkedAgreement c f.name first first here ordered cut entrances outside checked
  have formed : SymCode.Ordered d := by
    unfold d
    simp only [soloCode, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact (SoloTable.enter_ordered ordered entrance).2
  have usePoint := SiteSteps.statement_point rules prm f outer first here {} point
  have noDrop : withheldCode prm src f (outer ++ [.statement first here]) {} = d := by
    simp [withheldCode, SrcCode.withholding, d]
  rw [noDrop] at usePoint
  apply usePoint formed (same.symm.trans look)
  intro ne
  exact ⟨(entrance ne).1, orderedRow ordered (entrance ne).1⟩

theorem siblingPoint {src : Source} (rules : SiteRules src) (prm : RowParams) (f : SourceFn)
    (outer : List SoloMember) (first here : SPos) {pre post : List SPt}
    {row : List RowEntry} {alive : String → Prop} {s : SiteState src}
    {a : ArrivalAt (siteStateSetting src)} {prior : SValuation → Prop} {v : SValuation} :
    let c := soloCode prm src f outer
    let p : SPt := { fn := f.name, pos := first }
    let base := soloCode prm src f (outer ++ [.statement first first])
    let d := soloCode prm src f (outer ++ [.statement first here])
    SymCode.Ordered c → c.order = pre ++ p :: post →
    SoloTable.Entrance f.name c.order (.statement first here) →
    (∀ q ∈ pre ++ [p], ∀ e acts h, SymCode.into c q = .header e acts h →
      ∀ z ∈ [first, here], (SoloMember.statement first z).holds f.name q = false) →
    (∀ q ∈ pre ++ [p], ∀ prev acts inv site, SymCode.into c q = .invariant prev acts inv site →
      (inv.certificate.getD []).any (fun | .scaled .. => true | _ => false) = false) →
    SiteSteps.siteAt base (siteDerivationFor src base) p = some s → SitePoint row alive s a prior v →
    ∃ start, SiteSteps.siteAt d (siteDerivationFor src d) { fn := f.name, pos := here } = some start ∧
      CoversUnder (siteStateSetting src) start a v ∧ StoresFold a ∧ SitePoint row alive start a prior v := by
  intro c p base d ordered cut entrance outside plain look point
  refine checkedSibling rules prm f outer first here ordered cut entrance outside ?_ look point
  intro q mem prev acts inv site eq scaled
  exact (Bool.false_ne_true ((plain q mem prev acts inv site eq).symm.trans scaled)).elim

private theorem alongIncoming {src : Source} {c : SrcCode (siteStateSetting src)}
    (ordered : SymCode.Ordered c) {p q : SPt} (start : p ∈ c.order)
    (way : Relation.TransGen (fun a b : SPt => a ∈ (SymCode.into c b).incoming) p q) :
    q ∈ c.order ∧ ∀ pre post, c.order = pre ++ q :: post → p ∈ pre := by
  have one : ∀ {a b : SPt}, a ∈ c.order → a ∈ (SymCode.into c b).incoming →
      b ∈ c.order ∧ ∀ pre post, c.order = pre ++ b :: post → a ∈ pre := by
    intro a b mem dep
    refine ⟨ordered.2.2 b (.inr ⟨a, dep, mem⟩), fun pre post cut => ordered.2.1 pre b post cut a ?_⟩
    generalize SymCode.into c b = i at dep ⊢
    cases i with
    | join _ _ _ => exact List.mem_cons_of_mem _ dep
    | _ => exact dep
  induction way with
  | single edge => exact one start edge
  | @tail mid last _ edge ih =>
    obtain ⟨mem, before⟩ := one ih.1 edge
    refine ⟨mem, ?_⟩
    intro pre post cut
    obtain ⟨l, r, splitAt⟩ := List.append_of_mem (before pre post cut)
    have seen := ih.2 l (r ++ last :: post) (by
      rw [cut, splitAt, List.append_assoc, List.cons_append])
    rw [splitAt]
    exact List.mem_append_left _ seen

/-- The first state locates the launch cut. An incoming path from that
point puts each internal header strictly beyond the cut. -/
theorem routedSibling {src : Source} (rules : SiteRules src) (prm : RowParams) (f : SourceFn)
    (outer : List SoloMember) (first here : SPos)
    {row : List RowEntry} {alive : String → Prop} {s : SiteState src}
    {a : ArrivalAt (siteStateSetting src)} {prior : SValuation → Prop} {v : SValuation} :
    let c := soloCode prm src f outer
    let p : SPt := { fn := f.name, pos := first }
    let base := soloCode prm src f (outer ++ [.statement first first])
    let d := soloCode prm src f (outer ++ [.statement first here])
    let later := Relation.TransGen (fun a b : SPt => a ∈ (SymCode.into c b).incoming) p
    SymCode.Ordered c →
    (first ≠ here → later { fn := f.name, pos := here }) →
    (∀ q e acts h, SymCode.into c q = .header e acts h →
      ∀ z ∈ [first, here], (SoloMember.statement first z).holds f.name q = true → later q) →
    (∀ pre post, c.order = pre ++ p :: post →
      ∀ q ∈ pre ++ [p], ∀ prev acts inv site, SymCode.into c q = .invariant prev acts inv site →
      (inv.certificate.getD []).any (fun | .scaled .. => true | _ => false) = true →
      ∀ st, SiteSteps.siteAt base (siteDerivationFor src base) prev = some st →
        (owedAtInvariant inv).all (siteDerivationFor src base (siteActs st acts)) = true ∧
        (owedAtInvariant inv).all (siteDerivationFor src d (siteActs st acts)) = true) →
    SiteSteps.siteAt base (siteDerivationFor src base) p = some s → SitePoint row alive s a prior v →
    ∃ start, SiteSteps.siteAt d (siteDerivationFor src d) { fn := f.name, pos := here } = some start ∧
      CoversUnder (siteStateSetting src) start a v ∧ StoresFold a ∧ SitePoint row alive start a prior v := by
  intro c p base d later ordered path headers checked look point
  have initial : base.order = c.order ∧ SymCode.Ordered base := by
    unfold base
    simp only [soloCode, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact SoloTable.enter_ordered (fn := f.name) (m := .statement first first) ordered
      (fun ne => (ne rfl).elim)
  have listed : p ∈ c.order := by
    rw [← initial.1]
    exact (SoloTable.stated_at base (siteDerivationFor src base) initial.2.1 look).1
  obtain ⟨pre, post, cut⟩ := List.append_of_mem listed
  refine checkedSibling rules prm f outer first here ordered cut
    (fun ne => alongIncoming ordered listed (path ne)) ?_ (checked pre post cut) look point
  intro q mem e acts h eq z pick
  apply Bool.eq_false_iff.mpr
  intro inside
  have before := (alongIncoming ordered listed (headers q e acts h eq z pick inside)).2
  have once : c.order.Nodup := ordered.1
  rw [cut] at once
  have no : p ∉ pre := fun hp => (List.nodup_append.mp once).2.2 _ hp _ List.mem_cons_self rfl
  rcases List.mem_append.mp mem with priorMem | same
  · obtain ⟨l, r, splitAt⟩ := List.append_of_mem priorMem
    have seen := before l (r ++ p :: post) (by
      rw [cut, splitAt, List.append_assoc, List.cons_append])
    exact no (by rw [splitAt]; exact List.mem_append_left _ seen)
  · have samePoint : q = p := List.mem_singleton.mp same
    rw [samePoint] at before
    exact no (before pre post cut)

/-- Each redirected statement follows the first in the original function.
Iterations need no extra entrance condition, even with withheld facts. -/
theorem routedOrder (prm : RowParams) (src : Source) (f : SourceFn) (path : List SoloMember) (w : Withheld) :
    let c := siteSym prm src f
    SymCode.Ordered c →
    (∀ first here, SoloMember.statement first here ∈ path → first ≠ here →
      let p : SPt := { fn := f.name, pos := first }
      (∃ s, SiteSteps.siteAt c (siteDerivationFor src c) p = some s) ∧
      Relation.TransGen (fun a b : SPt => a ∈ (SymCode.into c b).incoming) p
        { fn := f.name, pos := here }) →
    SymCode.Ordered (withheldCode prm src f path w) := by
  intro c ordered routes
  apply SoloTable.ordered_path prm src f path w ordered
  intro m mem
  cases m with
  | iteration _ => exact True.intro
  | statement first here =>
    intro ne
    obtain ⟨⟨s, look⟩, way⟩ := routes first here mem ne
    exact alongIncoming ordered (SoloTable.stated_at c (siteDerivationFor src c) ordered.1 look).1 way

#print axioms routedOrder

#print axioms routedSibling
#print axioms checkedSibling
#print axioms siblingPoint

end Kernel.MemberEntry

namespace Kernel.MemberEntry
open CallProof SiteSteps StateProof

/-- The saved range and the strand issued by this launch determine the
private header's value and place. The point before binding is shared. -/
theorem indexedPointValue {R : Reader} {src : SourceProgram} {start : EntryStart} {received : start.Formed}
    {env : Env} {ms : Nat → Machine SourcePt} {p j : Nat} {st : Strand SourcePt}
    {g : Frame SourcePt} {es : Launch.Entries SourcePt} {cs : List Cell}
    {q : SourcePt} {y : StrandId} {k : MemberKey} {witness : Witness R}
    {run : RunTo (R.started src start received) env ms p}
    {L : MemberLaunch (R.started src start received) env ms p j st g es cs q y k}
    (values : BirthValues witness src start received run L)
    {site : SourceSite} (atSite : (R.code src).siteAt g.point = some site) (loop : site.form ≠ .run)
    {fn : SourceFn} (found : (R.code src).base.source.fn? site.fn = some fn)
    {e : SPt} {acts : List (Act (siteStateSetting (R.code src).base.source))} {h : HeaderInfo}
    (lookup : (siteSym (R.code src).base.params (R.code src).base.source fn).table.lookup
      {fn := fn.name, pos := site.first, tag := "header"} = some (.header e acts h))
    {lower upper : Int} {refs inside}
    (caller : g.point.caller = some (.launch (some (lower,upper)) refs inside))
    {row : List RowEntry} {alive : String → Prop} {prior : SValuation → Prop} {v : SValuation}
    {n : Counted} :
    let source := (R.code src).base.source
    let c := soloCode (R.code src).base.params source fn (site.outer ++ [.iteration site.first])
    let derive := siteDerivationFor source c
    SiteRules source → ∀ (enter : SiteState source) (a : ArrivalAt (siteStateSetting source)),
    SitePoint row alive enter a prior v → CountedRange derive enter a h n lower upper →
    (∀ r ∈ enter.roots, ∀ d, a.place r.1 = some d →
      ∃ i ≤ j, (ms i).store.rootExists d.root = true) →
    let z := lower + k.index
    (ms (j+1)).store.root? (.binding (y,0) n.root) = some (.owned (.int 64 false z)) ∧
    let w := launchedValue v a y n z
    SitePoint row alive (header _ derive enter (alone h)).readMeasures (launchedAt a y n.root z)
      (FromLaunch enter a prior) w ∧ KeepsInputs enter v w ∧
      ∀ node ∈ enter.nodes, node ∈ (header _ derive enter (alone h)).readMeasures.nodes := by
  intro source c derive rules enter a point range past z
  obtain ⟨actual, pi, lo, hi, saved, region, fnEq, pos, savedAt, installed, low, high, zero, bound⟩ :=
    values.iteration site atSite loop
  have same := Option.some.inj (fnEq.symm.trans found)
  subst actual
  rw [caller] at savedAt
  cases savedAt
  have counts : DescribeProof.RootTypes.Counts fn site.first h := siteCounts lookup
  have home := countedRoot counts range.counter pos
  refine ⟨?_, point.launched_value rules range (freshFromHistory run L past) low high zero bound⟩
  rw [home]
  exact installed

#print axioms indexedPointValue

theorem indexedPoint {R : Reader} {src : SourceProgram} {start : EntryStart} {received : start.Formed}
    {env : Env} {ms : Nat → Machine SourcePt} {p j : Nat} {st : Strand SourcePt}
    {g : Frame SourcePt} {es : Launch.Entries SourcePt} {cs : List Cell}
    {q : SourcePt} {y : StrandId} {k : MemberKey} {witness : Witness R}
    {run : RunTo (R.started src start received) env ms p}
    {L : MemberLaunch (R.started src start received) env ms p j st g es cs q y k}
    (values : BirthValues witness src start received run L)
    {site : SourceSite} (atSite : (R.code src).siteAt g.point = some site) (loop : site.form ≠ .run)
    {fn : SourceFn} (found : (R.code src).base.source.fn? site.fn = some fn)
    {e : SPt} {acts : List (Act (siteStateSetting (R.code src).base.source))} {h : HeaderInfo}
    (lookup : (siteSym (R.code src).base.params (R.code src).base.source fn).table.lookup
      {fn := fn.name, pos := site.first, tag := "header"} = some (.header e acts h))
    {lower upper : Int} {refs inside}
    (caller : g.point.caller = some (.launch (some (lower,upper)) refs inside))
    {row : List RowEntry} {alive : String → Prop} {prior : SValuation → Prop} {v : SValuation}
    {n : Counted} :
    let source := (R.code src).base.source
    let c := soloCode (R.code src).base.params source fn (site.outer ++ [.iteration site.first])
    let derive := siteDerivationFor source c
    SiteRules source → ∀ (enter : SiteState source) (a : ArrivalAt (siteStateSetting source)),
    SitePoint row alive enter a prior v → CountedRange derive enter a h n lower upper →
    (∀ r ∈ enter.roots, ∀ d, a.place r.1 = some d →
      ∃ i ≤ j, (ms i).store.rootExists d.root = true) →
    let z := lower + k.index
    (ms (j+1)).store.root? (.binding (y,0) n.root) = some (.owned (.int 64 false z)) ∧
    ∃ w, SitePoint row alive (header _ derive enter (alone h)).readMeasures (launchedAt a y n.root z)
      (FromLaunch enter a prior) w ∧ KeepsInputs enter v w ∧
      ∀ node ∈ enter.nodes, node ∈ (header _ derive enter (alone h)).readMeasures.nodes := by
  intro source c derive rules enter a point range past z
  obtain ⟨installed, launched⟩ :=
    indexedPointValue values atSite loop found lookup caller rules enter a point range past
  exact ⟨installed, launchedValue v a y n z, launched⟩

#print axioms indexedPoint

private theorem firstRow {σ : StateSetting} {p : SPt} {i : Into σ SPt} :
    ∀ {rows : List (SPt × Into σ SPt)}, rows.lookup p = some i →
      rows.find? (·.1 == p) = some (p, i)
  | [], h => by cases h
  | (q, x) :: rows, h => by
    rw [List.lookup_cons] at h
    rw [List.find?_cons]
    by_cases same : p = q
    · subst q
      simp only [beq_self_eq_true, Option.some.injEq] at h
      subst x
      simp
    · simp only [beq_eq_false_iff_ne.mpr same] at h
      simp only [beq_eq_false_iff_ne.mpr (Ne.symm same)]
      exact firstRow h

/-- The input of the selected private header supplies the valuation for
its acts. The child's binding extends that valuation without a back edge. -/
theorem batchHeader {R : Reader} {src : SourceProgram} {start : EntryStart} {received : start.Formed}
    {env : Env} {ms : Nat → Machine SourcePt} {p j : Nat} {st : Strand SourcePt}
    {g : Frame SourcePt} {es : Launch.Entries SourcePt} {cs : List Cell}
    {q : SourcePt} {y : StrandId} {k : MemberKey} {witness : Witness R}
    {run : RunTo (R.started src start received) env ms p}
    (L : MemberLaunch (R.started src start received) env ms p j st g es cs q y k)
    {site : SourceSite} (atSite : (R.code src).siteAt g.point = some site) (loop : site.form ≠ .run)
    {fn : SourceFn} (found : (R.code src).base.source.fn? site.fn = some fn)
    {e : SPt} {acts : List (Act (siteStateSetting (R.code src).base.source))} {h : HeaderInfo}
    (lookup : (siteSym (R.code src).base.params (R.code src).base.source fn).table.lookup
      {fn := fn.name, pos := site.first, tag := "header"} = some (.header e acts h))
    {lower upper : Int} {refs inside}
    (caller : g.point.caller = some (.launch (some (lower,upper)) refs inside))
    {row : List RowEntry} {alive : String → Prop} {id : ActId} {prior out : SValuation → Prop} {v : SValuation}
    {n : Counted} :
    let source := (R.code src).base.source
    let c := soloCode (R.code src).base.params source fn (site.outer ++ [.iteration site.first])
    let derive := siteDerivationFor source c
    let pt : SPt := { fn := fn.name, pos := site.first, tag := "header" }
    SiteRules source → SymCode.Ordered c →
    ∀ (s : SiteState source) (a b : ArrivalAt (siteStateSetting source)),
    SiteSteps.siteAt c derive e = some s → SitePoint row alive s a prior v →
    SiteSteps.SiteEdge row id s acts a b prior out →
    CountedRange derive (siteActs s acts) b h n lower upper →
    (∀ r ∈ (siteActs s acts).roots, ∀ d, b.place r.1 = some d →
      ∃ i ≤ j, (ms i).store.rootExists d.root = true) →
    SymCode.nextInputs c pt = [] ∧
    ∃ initial u, SiteSteps.siteAt c derive pt = some initial ∧
      SitePoint row alive (siteActs s acts) b out u ∧ KeepsInputs s v u ∧
      ∀ (child : StrandId) (key : MemberKey)
        (birth : MemberLaunch (R.started src start received) env ms p j st g es cs q child key),
        BirthValues witness src start received run birth →
        let z := lower + key.index
        let w := launchedValue u b child n z
        (ms (j+1)).store.root? (.binding (child,0) n.root) = some (.owned (.int 64 false z)) ∧
        SitePoint row alive initial (launchedAt b child n.root z) (FromLaunch (siteActs s acts) b out) w ∧
        KeepsInputs (siteActs s acts) u w ∧ ∀ node ∈ s.nodes, node ∈ initial.nodes := by
  intro source c derive pt rules ordered s a b look point edge range past
  obtain ⟨_, _, _, _, table, empty⟩ := launchedHeader L atSite loop found lookup
  have into : SymCode.into c pt = .header e acts (alone h) := by
    change ((c.table.find? (·.1 == pt)).map (·.2)).getD (.step pt []) = _
    have rowAt : c.table.lookup pt = some (.header e acts (alone h)) := table
    rw [firstRow rowAt]
    rfl
  have listed : pt ∈ c.order := by
    apply ordered.2.2
    refine Or.inr ⟨e, ?_, (SoloTable.stated_at c derive ordered.1 look).1⟩
    rw [into]
    exact List.mem_cons_self
  have entry : SiteSteps.siteAt c derive pt =
      some (header _ derive (siteActs s acts) (alone h)).readMeasures := by
    apply made_at ordered listed into (raw := header _ derive (siteActs s acts) (alone h))
    change ((SiteSteps.siteAt c derive e).map (fun t => siteActs t acts)).map _ = _
    rw [look]
    rfl
  obtain ⟨u, entered, kept, nodes⟩ := point.acts rules edge
  refine ⟨?_, _, u, entry, entered, kept, ?_⟩
  · change (c.nexts.lookup pt).getD [] = []
    have none_ : c.nexts.lookup pt = none := empty
    rw [none_]
    rfl
  · intro child key birth values
    obtain ⟨installed, launched, extends_, more⟩ :=
      indexedPointValue values atSite loop found lookup caller rules _ _ entered range past
    exact ⟨installed, launched, extends_, fun node mem => more node (nodes node mem)⟩

#print axioms batchHeader

theorem indexedHeader {R : Reader} {src : SourceProgram} {start : EntryStart} {received : start.Formed}
    {env : Env} {ms : Nat → Machine SourcePt} {p j : Nat} {st : Strand SourcePt}
    {g : Frame SourcePt} {es : Launch.Entries SourcePt} {cs : List Cell}
    {q : SourcePt} {y : StrandId} {k : MemberKey} {witness : Witness R}
    {run : RunTo (R.started src start received) env ms p}
    {L : MemberLaunch (R.started src start received) env ms p j st g es cs q y k}
    (values : BirthValues witness src start received run L)
    {site : SourceSite} (atSite : (R.code src).siteAt g.point = some site) (loop : site.form ≠ .run)
    {fn : SourceFn} (found : (R.code src).base.source.fn? site.fn = some fn)
    {e : SPt} {acts : List (Act (siteStateSetting (R.code src).base.source))} {h : HeaderInfo}
    (lookup : (siteSym (R.code src).base.params (R.code src).base.source fn).table.lookup
      {fn := fn.name, pos := site.first, tag := "header"} = some (.header e acts h))
    {lower upper : Int} {refs inside}
    (caller : g.point.caller = some (.launch (some (lower,upper)) refs inside))
    {row : List RowEntry} {alive : String → Prop} {id : ActId} {prior out : SValuation → Prop} {v : SValuation}
    {n : Counted} :
    let source := (R.code src).base.source
    let c := soloCode (R.code src).base.params source fn (site.outer ++ [.iteration site.first])
    let derive := siteDerivationFor source c
    let pt : SPt := { fn := fn.name, pos := site.first, tag := "header" }
    SiteRules source → SymCode.Ordered c →
    ∀ (s : SiteState source) (a b : ArrivalAt (siteStateSetting source)),
    SiteSteps.siteAt c derive e = some s → SitePoint row alive s a prior v →
    SiteSteps.SiteEdge row id s acts a b prior out →
    CountedRange derive (siteActs s acts) b h n lower upper →
    (∀ r ∈ (siteActs s acts).roots, ∀ d, b.place r.1 = some d →
      ∃ i ≤ j, (ms i).store.rootExists d.root = true) →
    let z := lower + k.index
    SymCode.nextInputs c pt = [] ∧
    (ms (j+1)).store.root? (.binding (y,0) n.root) = some (.owned (.int 64 false z)) ∧
    ∃ start u w, SiteSteps.siteAt c derive pt = some start ∧
      SitePoint row alive (siteActs s acts) b out u ∧ KeepsInputs s v u ∧
      SitePoint row alive start (launchedAt b y n.root z) (FromLaunch (siteActs s acts) b out) w ∧
      KeepsInputs (siteActs s acts) u w ∧ ∀ node ∈ s.nodes, node ∈ start.nodes := by
  intro source c derive pt rules ordered s a b look point edge range past z
  obtain ⟨none_, initial, u, entry, entered, kept, each⟩ :=
    batchHeader (witness := witness) (run := run) L atSite loop found lookup caller rules ordered
      s a b look point edge range past
  obtain ⟨installed, launched, keeps, more⟩ := each y k L values
  exact ⟨none_, installed, initial, u, launchedValue u b y n z, entry, entered, kept, launched, keeps, more⟩

#print axioms indexedHeader

private theorem declarationFormed {src : Source} {s : SiteState src}
    {a b : ArrivalAt (siteStateSetting src)} {prior out : SValuation → Prop}
    {pre rest : List (Act (siteStateSetting src))} {x root value ver : String}
    (run : Performs s (pre ++ .declare x root value ver :: rest) a b prior out) :
    (Act.declare x root value ver).formedIn (siteActs s pre) = true := by
  induction pre generalizing s a prior with
  | nil =>
    cases run with
    | cons _ _ _ _ _ _ _ _ formed => exact formed
    | known _ _ _ _ _ _ _ _ _ _ formed => exact formed
  | cons act pre ih =>
    cases run with
    | cons _ _ _ _ _ _ _ _ _ _ _ _ tail => exact ih tail
    | known _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ tail => exact ih tail

private theorem siteLeaving {src : Source} (gone : List String) (st : SiteState src) :
    siteActs st (gone.map Act.leave) = st.applyAll (DescribeProof.RootTypes.leaving gone) := by
  induction gone generalizing st with
  | nil => rfl
  | cons g gone ih => exact ih (st.leave g)

/-- The last declaration on the entering edge installs the binder. Its
version is fresh and the scope exits leave that version in place. -/
theorem declaredCounter {src : Source} {s : SiteState src} {a b : ArrivalAt (siteStateSetting src)}
    {prior out : SValuation → Prop} {pre : List (Act (siteStateSetting src))}
    {x root value ver : String} {gone : List String} (kept : root ∉ gone)
    (run : Performs s (pre ++ .declare x root value ver :: gone.map Act.leave) a b prior out) :
    let enter := siteActs s (pre ++ .declare x root value ver :: gone.map Act.leave)
    enter.rootVer root = some ver ∧ enter.has (entryVerName root) = false ∧
      ∀ node ∈ enter.nodes, root ∉ node.placeRoots := by
  intro enter
  let t := siteActs s pre
  have formed := declarationFormed run
  simp only [Act.formedIn, Bool.and_eq_true] at formed
  obtain ⟨⟨fresh, placed⟩, val⟩ := formed
  obtain ⟨_, absent, off⟩ := placementFresh_parts placed
  obtain ⟨ty, _, _, roots, nodes⟩ := DescribeProof.Headers.declare_leaves
    (x := x) (root := root) (v := value) (Extend.fresh_name fresh).new val
  let d := t.declare x root value ver
  have eq : enter = d.applyAll (DescribeProof.RootTypes.leaving gone) := by
    unfold enter siteActs
    rw [List.foldl_append]
    exact siteLeaving gone d
  obtain ⟨same, stays⟩ := DescribeProof.Headers.leaving_keeps gone d
  rw [eq, (stays root kept).1]
  have more : (d.applyAll (DescribeProof.RootTypes.leaving gone)).nodes =
      ⟨ver, .ver (.value (t.canon value)), ty⟩ :: t.nodes := same.trans nodes
  refine ⟨?_, ?_, ?_⟩
  · unfold State.rootVer d t
    rw [roots, List.lookup_cons, beq_self_eq_true]
  · unfold State.has State.node?
    rw [more, List.find?_cons]
    simp only [beq_eq_false_iff_ne.mpr (ValueActs.fresh_ne_entry fresh root)]
    exact absent
  · intro node mem
    rw [more] at mem
    rcases List.mem_cons.mp mem with rfl | old
    · exact nofun
    · exact off node old

#print axioms declaredCounter

/-- The two saved words must be read through the preheader names.
Coverage types the lower ordinary root, and formation gives both endpoints
the same type. The binder can already hold the lower endpoint. -/
theorem rangeFromReads {src : Source} (rules : SiteRules src) {row : List RowEntry} {alive : String → Prop}
    {s : SiteState src} {a : ArrivalAt (siteStateSetting src)} {prior : SValuation → Prop} {v : SValuation}
    (point : SitePoint row alive s a prior v) (derive : SiteState src → Obligation → Bool)
    {h : HeaderInfo} {n : Counted} (formed : (alone h).formedIn s [] = true)
    (counter : h.counted = some n) {lo hi : Int}
    (lower : ((s.names.lookup n.lower).bind a.place).bind a.store.get? = some (.owned (.int 64 false lo)))
    (upper : ((s.names.lookup n.upper).bind a.place).bind a.store.get? = some (.owned (.int 64 false hi)))
    (noEntry : s.has (entryVerName n.root) = false)
    (free : ∀ node ∈ (header _ derive s (alone h)).nodes, n.root ∉ node.placeRoots) :
    CountedRange derive s a h n lo hi := by
  obtain ⟨rl, ru, vl, vu, ty, ends⟩ :=
    HeaderBinder.countedOk_of rules.laws formed (b := n) counter
  rw [ends.nameLower, Option.bind_some] at lower
  rw [ends.nameUpper, Option.bind_some] at upper
  obtain ⟨pl, placedL, getL⟩ := Option.bind_eq_some_iff.mp lower
  obtain ⟨pu, placedU, getU⟩ := Option.bind_eq_some_iff.mp upper
  obtain ⟨p, atRoot, agrees⟩ := point.measured.covered.2.2.2.1 (rl, vl) (mem_of_lookup _ ends.verLower)
  have same : p = pl := Option.some.inj (atRoot.symm.trans placedL)
  subst p
  change RootAgreement s _ _ _ rl vl pl at agrees
  rw [RootAgreement, formal?_of_name ends.nameLower] at agrees
  have held := agrees.2.1 _ _ getL ends.tyLower
  have word : ty = (siteStateSetting src).int 64 false :=
    ChapterInput.int_type (I := siteInput src) (ty := ty) (b := 64) (s := false) (z := lo)
      (Bool.and_eq_true_iff.mp held).2
  have typed : s.versionType rl [] = some ((siteStateSetting src).int 64 false) := by
    apply DescribeProof.RootTypes.rootTyOf_versionType point.measured.wf
    rw [State.rootTyOf, ends.verLower, Option.bind_some, ends.tyLower, word]
  refine ⟨formed, counter, ⟨rl, ru, pl, pu, ends.nameLower, ends.nameUpper, typed,
    placedL, placedU, getL, getU⟩, noEntry, free⟩

#print axioms rangeFromReads

end Kernel.MemberEntry

namespace Kernel.MemberEntry
open SiteSteps StateProof

private theorem addNodeRoots {σ : StateSetting} (s : State σ) (name : String) (kind : NodeKind)
    (ty : σ.Ty) (empty : (⟨name, kind, ty⟩ : SNode σ).placeRoots = []) :
    (s.addNode name kind ty).nodeRoots = s.nodeRoots := by
  unfold State.addNode
  split
  · rfl
  · simp only [State.nodeRoots, List.flatMap_cons, empty, List.nil_append]

/-- Endpoint reads name whole versions. The private header has no
summaries or carried writes and both binder nodes use values alone. -/
theorem privateRoots {src : Source} (rules : SiteRules src) {s : SiteState src} (wf : Extend.WF s)
    (derive : SiteState src → Obligation → Bool) (h : HeaderInfo) :
    (header _ derive s (alone h)).nodeRoots = s.nodeRoots := by
  change (headerValues _ derive s (alone h)).nodeRoots = s.nodeRoots
  unfold headerValues
  rw [show headerSummaries s (alone h) = s from rfl]
  dsimp only
  split
  · rename_i n _
    have same := (Extend.valuesFor_empty rules.laws wf [n.lower, n.upper]).places
    generalize s.valuesFor [n.lower, n.upper] (fun _ => none) (some []) = read at same ⊢
    split
    · split
      · rename_i ty _
        have own (t : (siteStateSetting src).Ty) :
            (read.1.addValue n.value .own t).nodeRoots = s.nodeRoots := by
          rw [State.nodeRoots, addValue_nodes]
          exact (addNodeRoots read.1 n.value (.val .own) t rfl).trans same
        split
        · rw [State.nodeRoots, addFact_nodes, addFact_nodes]
          exact (addNodeRoots (read.1.addValue n.value .own ty) n.ver (.ver (.value n.value)) ty rfl).trans (own ty)
        · rw [State.nodeRoots, addFact_nodes]
          exact (addNodeRoots (read.1.addValue n.value .own ty) n.ver (.ver (.value n.value)) ty rfl).trans (own ty)
      · exact same
    · exact same
  · rfl

theorem declaredRange {src : Source} (rules : SiteRules src) {row : List RowEntry} {alive : String → Prop}
    {s : SiteState src} {a b : ArrivalAt (siteStateSetting src)} {prior out : SValuation → Prop}
    {v : SValuation} (derive : SiteState src → Obligation → Bool) {h : HeaderInfo} {n : Counted}
    {pre : List (Act (siteStateSetting src))} {value ver : String} {gone : List String}
    (counter : h.counted = some n) (kept : n.root ∉ gone) {lo hi : Int} :
    let acts := pre ++ .declare n.name n.root value ver :: gone.map Act.leave
    let enter := siteActs s acts
    Performs s acts a b prior out → SitePoint row alive enter b out v →
    (alone h).formedIn enter [] = true →
    ((enter.names.lookup n.lower).bind b.place).bind b.store.get? = some (.owned (.int 64 false lo)) →
    ((enter.names.lookup n.upper).bind b.place).bind b.store.get? = some (.owned (.int 64 false hi)) →
    CountedRange derive enter b h n lo hi := by
  intro acts enter run point formed lower upper
  obtain ⟨_, absent, off⟩ := declaredCounter kept run
  refine rangeFromReads rules point derive formed counter lower upper absent ?_
  intro node mem used
  have priorRoot : n.root ∈ enter.nodeRoots := by
    rw [← privateRoots rules point.measured.wf derive h]
    exact List.mem_flatMap.mpr ⟨node, mem, used⟩
  obtain ⟨old, listed, usedBefore⟩ := List.mem_flatMap.mp priorRoot
  exact off old listed usedBefore

#print axioms privateRoots
#print axioms declaredRange

end Kernel.MemberEntry

namespace Kernel.MemberEntry
open SiteSteps DescribeProof.Formed DescribeProof.RootTypes

private theorem tableBinds {σ : StateSetting} {src : Source} {prm : RowParams}
    {sp : SourceStateParams σ} {bound : List (String × Owned)} {fn : SourceFn}
    (reads : StateReading src prm sp bound) (member : fn ∈ src.fns)
    {hs : List (SPt × HeaderInfo)} {y e : SPt} {acts : List (Act σ)} {h : HeaderInfo} {n : Counted}
    (mem : (y, .header e acts h) ∈ (buildFn prm sp src fn hs).table)
    (counts : DescribeProof.RootTypes.Counts fn y.pos h) (counter : h.counted = some n) :
    ∃ edge : SymEdge σ, e = SPt.of edge.src ∧ acts = edge.acts ∧ Binds n.name n.root y.pos edge := by
  cases entry : sp.entry fn with
  | none =>
    unfold buildFn at mem
    rw [entry] at mem
    cases mem
  | some sig =>
    obtain ⟨q, part, _, found, rfl, rfl, rfl, _⟩ := header_part entry mem
    obtain ⟨_, _, _, _, _, shape0, _, _, own⟩ := headerPart_whole found
    obtain ⟨edge, he, enters, headed, _, _, _, shape, _⟩ := headerPart_shape _ _ _ _ _ found
    have same := (List.cons.inj (shape0.symm.trans shape : (_ :: _ : List _) = _ :: _)).1
    simp only [Prod.mk.injEq, Into.header.injEq] at same
    obtain ⟨_, at_, made, _⟩ := same
    obtain ⟨s0, x, hs0, kind, one, root, _, name⟩ := counts n counter
    rw [own]
    dsimp only
    rw [at_, made, root, name]
    unfold entersOwn at enters
    rw [Bool.and_eq_true] at enters
    have here : edge.src.pos = q := eq_of_beq enters.1
    have zero : edge.src.phase = 0 := eq_of_beq enters.2
    subst here
    change stmtAt fn.body edge.src.pos = some s0 at hs0
    have binds := binder_bound reads member hs0 kind one zero (edge_at prm sp src fn (live_edge he).1).1
      (fun none_ => by rw [none_] at headed; cases headed)
    have last : (chainOf fn (sp.localInvariant fn) edge).2.2.1 = (SPt.of edge.src, edge.acts) := by
      rw [chainOf_none fn _ edge binds.1, binds.2.1]
      rfl
    exact ⟨edge, by rw [last], by rw [last], binds⟩

/-- Use the certificates read from the source to identify the entering
edge. The table lookup is still the one used by the member judgment. -/
theorem siteBinds {src : Source} {prm : RowParams} {bound : List (String × Owned)} {fn : SourceFn}
    (reads : SiteReads src prm bound) (member : fn ∈ src.fns)
    {y e : SPt} {acts : List (Act (siteStateSetting src))} {h : HeaderInfo} {n : Counted}
    (lookup : (siteSym prm src fn).table.lookup y = some (.header e acts h))
    (counter : h.counted = some n) :
    ∃ edge : SymEdge (siteStateSetting src), e = SPt.of edge.src ∧ acts = edge.acts ∧
      DescribeProof.RootTypes.Binds n.name n.root y.pos edge :=
  by
    change StateReading src prm (siteSourceParams src prm) bound at reads
    have counts := siteCounts lookup
    have mem := DescribeProof.RootTypes.lookup_mem lookup
    rw [← (siteSym_source prm src fn).1] at mem
    unfold settledFn at mem
    dsimp only at mem
    split at mem
    · exact tableBinds reads member mem counts counter
    · split at mem <;> exact tableBinds reads member mem counts counter

theorem siteRange {src : Source} {prm : RowParams} {bound : List (String × Owned)} {fn : SourceFn}
    (reads : SiteReads src prm bound) (member : fn ∈ src.fns)
    {y e : SPt} {acts : List (Act (siteStateSetting src))} {h : HeaderInfo} {n : Counted}
    (lookup : (siteSym prm src fn).table.lookup y = some (.header e acts h))
    (counter : h.counted = some n) (rules : SiteRules src)
    {row : List RowEntry} {alive : String → Prop} {id : ActId} {prior out : SValuation → Prop}
    {s : SiteState src} {a b : ArrivalAt (siteStateSetting src)} {v : SValuation} {lo hi : Int}
    (derive : SiteState src → Obligation → Bool)
    (point : SitePoint row alive s a prior v) (edge : SiteSteps.SiteEdge row id s acts a b prior out) :
    let enter := siteActs s acts
    (alone h).formedIn enter [] = true →
    ((enter.names.lookup n.lower).bind b.place).bind b.store.get? = some (.owned (.int 64 false lo)) →
    ((enter.names.lookup n.upper).bind b.place).bind b.store.get? = some (.owned (.int 64 false hi)) →
    CountedRange derive enter b h n lo hi :=
  by
    obtain ⟨actual, _, rfl, _, _, pre, l, u, v1, v2, ver, gone, shape, kept, _, _⟩ :=
      siteBinds reads member lookup counter
    have suffix : actual.acts =
        (pre ++ [.declare "#lower" (hiddenName "lower" y.pos) l v1,
          .declare "#upper" (hiddenName "upper" y.pos) u v2]) ++
          .declare n.name n.root l ver :: gone.map Act.leave := by
      rw [shape]
      simp only [List.append_assoc, List.cons_append, List.nil_append, leaving]
    obtain ⟨_, entered, _, _⟩ := point.acts rules edge
    have run := edge.run
    rw [suffix] at run entered ⊢
    exact declaredRange rules derive counter kept run entered

#print axioms siteBinds
#print axioms siteRange

end Kernel.MemberEntry

namespace Kernel.MemberEntry
open CallProof SiteSteps StateProof

/-- Removing back edges drops checks on later versions, keeping all
checks on the entering state, including the counted endpoints. -/
private theorem withoutNexts {σ : StateSetting} {s : State σ} {nexts : List (State σ)}
    {h : HeaderInfo} {n : Counted} (counter : h.counted = some n)
    (formed : h.formedIn s nexts = true) : h.formedIn s [] = true := by
  simp only [HeaderInfo.formedIn, counter, Bool.and_eq_true] at formed ⊢
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨batch, fresh⟩, known⟩, ends⟩, base⟩, _⟩, writes⟩, sums⟩, targets⟩,
    range⟩, nodes⟩, _⟩, _⟩, params⟩ := formed
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨batch, fresh⟩, known⟩, ends⟩, base⟩, rfl⟩, writes⟩, sums⟩, targets⟩,
    ?_⟩, nodes⟩, rfl⟩, rfl⟩, ?_⟩
  · refine ⟨range.1, ?_⟩
    have ok := range.2
    split at ok
    · exact Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mp ok).1, rfl⟩
    · cases ok
  · refine List.all_eq_true.mpr fun pair mem => ?_
    have all := List.all_eq_true.mp params pair mem
    refine List.all_eq_true.mpr fun x belongs => ?_
    have ok := List.all_eq_true.mp all x belongs
    exact Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mp ok).1, rfl⟩

/-- Apply the starter's formation evidence at the private header and
read its range on the actual entering edge of this member. -/
private theorem privateFormation {prm : RowParams} {src : Source} {fn : SourceFn}
    {path : List SoloMember} {m : SoloMember} {B : SPt → Prop} {pt e : SPt}
    {acts : List (Act (siteStateSetting src))} {h : HeaderInfo} {n : Counted} {s : SiteState src}
    (launch : SiteEdges.LaunchFormed prm src fn path m B) (before : B pt)
    (ordered : SymCode.Ordered (soloCode prm src fn path))
    (look : SiteSteps.siteAt (soloCode prm src fn path) (SiteEdges.siteJudge prm src fn path) e = some s)
    (table : (soloCode prm src fn path).table.lookup pt = some (.header e acts (alone h)))
    (counter : h.counted = some n) :
    SymCode.into (soloCode prm src fn path) pt = .header e acts (alone h) ∧
    EdgeFormed s acts ∧ (alone h).formedIn (siteActs s acts) [] = true := by
  let c := soloCode prm src fn path
  let derive := SiteEdges.siteJudge prm src fn path
  have into : SymCode.into c pt = .header e acts (alone h) := by
    change ((c.table.find? (·.1 == pt)).map (·.2)).getD (.step pt []) = _
    have rowAt : c.table.lookup pt = some (.header e acts (alone h)) := table
    rw [firstRow rowAt]
    rfl
  have listed : pt ∈ c.order := by
    apply ordered.2.2
    refine Or.inr ⟨e, ?_, (SoloTable.stated_at c derive ordered.1 look).1⟩
    rw [into]
    exact List.mem_cons_self
  have checked : SiteEdges.PointFormed (SiteSteps.siteAt c derive) B (SymCode.into c pt) :=
    launch.before pt listed before
  rw [into] at checked
  obtain ⟨steps, _, formed⟩ := checked.2 s look
  exact ⟨into, steps, withoutNexts (h := alone h) (n := n) counter formed⟩

private theorem coveredHeader {R : Reader} {src : SourceProgram} {start : EntryStart} {received : start.Formed}
    {env : Env} {ms : Nat → Machine SourcePt} {p j : Nat} {st : Strand SourcePt}
    {g : Frame SourcePt} {es : Launch.Entries SourcePt} {cs : List Cell}
    {q : SourcePt} {y : StrandId} {k : MemberKey} {witness : Witness R}
    {run : RunTo (R.started src start received) env ms p}
    {L : MemberLaunch (R.started src start received) env ms p j st g es cs q y k}
    (values : BirthValues witness src start received run L)
    {site : SourceSite} (atSite : (R.code src).siteAt g.point = some site) (loop : site.form ≠ .run)
    {fn : SourceFn} (found : (R.code src).base.source.fn? site.fn = some fn)
    {e : SPt} {acts : List (Act (siteStateSetting (R.code src).base.source))} {h : HeaderInfo}
    (lookup : (siteSym (R.code src).base.params (R.code src).base.source fn).table.lookup
      {fn := fn.name, pos := site.first, tag := "header"} = some (.header e acts h))
    {lower upper : Int} {refs inside}
    (caller : g.point.caller = some (.launch (some (lower,upper)) refs inside))
    {row : List RowEntry} {alive : String → Prop} {id : ActId} {prior out : SValuation → Prop} {v : SValuation}
    {n : Counted} (counter : h.counted = some n) {bound : List (String × Owned)} {B : SPt → Prop} :
    let source := (R.code src).base.source
    let c := soloCode (R.code src).base.params source fn (site.outer ++ [.iteration site.first])
    let derive := siteDerivationFor source c
    let pt : SPt := { fn := fn.name, pos := site.first, tag := "header" }
    SiteReads source (R.code src).base.params bound →
    SiteEdges.LaunchFormed (R.code src).base.params source fn (site.outer ++ [.iteration site.first])
      (.iteration site.first) B → B pt →
    SiteRules source → SymCode.Ordered c →
    ∀ (s : SiteState source) (a b : ArrivalAt (siteStateSetting source)),
    SiteSteps.siteAt c derive e = some s → SitePoint row alive s a prior v →
    SiteSteps.SiteEdge row id s acts a b prior out →
    (EdgeFormed s acts → ∀ u, SitePoint row alive (siteActs s acts) b out u →
      (((siteActs s acts).names.lookup n.lower).bind b.place).bind b.store.get? =
        some (.owned (.int 64 false lower)) ∧
      (((siteActs s acts).names.lookup n.upper).bind b.place).bind b.store.get? =
        some (.owned (.int 64 false upper))) →
    (∀ r ∈ (siteActs s acts).roots, ∀ d, b.place r.1 = some d →
      ∃ i ≤ j, (ms i).store.rootExists d.root = true) →
    let z := lower + k.index
    SymCode.nextInputs c pt = [] ∧
    (ms (j+1)).store.root? (.binding (y,0) n.root) = some (.owned (.int 64 false z)) ∧
    ∃ start u w, SiteSteps.siteAt c derive pt = some start ∧
      SitePoint row alive (siteActs s acts) b out u ∧ KeepsInputs s v u ∧
      SitePoint row alive start (launchedAt b y n.root z) (FromLaunch (siteActs s acts) b out) w ∧
      KeepsInputs (siteActs s acts) u w ∧ ∀ node ∈ s.nodes, node ∈ start.nodes := by
  intro source c derive pt reads launch before rules ordered s a b look point edge endpoints past
  obtain ⟨_, _, _, _, table, _⟩ := launchedHeader L atSite loop found lookup
  obtain ⟨_, steps, clean⟩ := privateFormation (h := h) launch before ordered look table counter
  obtain ⟨u, entered, _, _⟩ := point.acts rules edge
  obtain ⟨lo, hi⟩ := endpoints steps u entered
  have member : fn ∈ source.fns := List.mem_of_find?_eq_some found
  have range := siteRange reads member lookup counter rules derive point edge clean lo hi
  exact indexedHeader values atSite loop found lookup caller rules ordered s a b look point edge range past

theorem readHeader {R : Reader} {src : SourceProgram} {start : EntryStart} {received : start.Formed}
    {env : Env} {ms : Nat → Machine SourcePt} {p j : Nat} {st : Strand SourcePt}
    {g : Frame SourcePt} {es : Launch.Entries SourcePt} {cs : List Cell}
    {q : SourcePt} {y : StrandId} {k : MemberKey} {witness : Witness R}
    {run : RunTo (R.started src start received) env ms p}
    {L : MemberLaunch (R.started src start received) env ms p j st g es cs q y k}
    (values : BirthValues witness src start received run L)
    {site : SourceSite} (atSite : (R.code src).siteAt g.point = some site) (loop : site.form ≠ .run)
    {fn : SourceFn} (found : (R.code src).base.source.fn? site.fn = some fn)
    {e : SPt} {acts : List (Act (siteStateSetting (R.code src).base.source))} {h : HeaderInfo}
    (lookup : (siteSym (R.code src).base.params (R.code src).base.source fn).table.lookup
      {fn := fn.name, pos := site.first, tag := "header"} = some (.header e acts h))
    {lower upper : Int} {refs inside}
    (caller : g.point.caller = some (.launch (some (lower,upper)) refs inside))
    {row : List RowEntry} {alive : String → Prop} {id : ActId} {prior out : SValuation → Prop} {v : SValuation}
    {n : Counted} (counter : h.counted = some n) {bound : List (String × Owned)} {B : SPt → Prop} :
    let source := (R.code src).base.source
    let c := soloCode (R.code src).base.params source fn (site.outer ++ [.iteration site.first])
    let derive := siteDerivationFor source c
    let pt : SPt := { fn := fn.name, pos := site.first, tag := "header" }
    SiteReads source (R.code src).base.params bound →
    SiteEdges.LaunchFormed (R.code src).base.params source fn (site.outer ++ [.iteration site.first])
      (.iteration site.first) B → B pt →
    SiteRules source → SymCode.Ordered c →
    ∀ (s : SiteState source) (a b : ArrivalAt (siteStateSetting source)),
    SiteSteps.siteAt c derive e = some s → SitePoint row alive s a prior v →
    SiteSteps.SiteEdge row id s acts a b prior out →
    (((siteActs s acts).names.lookup n.lower).bind b.place).bind b.store.get? =
      some (.owned (.int 64 false lower)) →
    (((siteActs s acts).names.lookup n.upper).bind b.place).bind b.store.get? =
      some (.owned (.int 64 false upper)) →
    (∀ r ∈ (siteActs s acts).roots, ∀ d, b.place r.1 = some d →
      ∃ i ≤ j, (ms i).store.rootExists d.root = true) →
    let z := lower + k.index
    SymCode.nextInputs c pt = [] ∧
    (ms (j+1)).store.root? (.binding (y,0) n.root) = some (.owned (.int 64 false z)) ∧
    ∃ start u w, SiteSteps.siteAt c derive pt = some start ∧
      SitePoint row alive (siteActs s acts) b out u ∧ KeepsInputs s v u ∧
      SitePoint row alive start (launchedAt b y n.root z) (FromLaunch (siteActs s acts) b out) w ∧
      KeepsInputs (siteActs s acts) u w ∧ ∀ node ∈ s.nodes, node ∈ start.nodes := by
  intro source c derive pt reads launch before rules ordered s a b look point edge lo hi
  exact coveredHeader values atSite loop found lookup caller counter reads launch before rules ordered
    s a b look point edge (fun _ _ _ => ⟨lo, hi⟩)

#print axioms readHeader

end Kernel.MemberEntry

namespace Kernel.MemberEntry
open SiteSteps StateProof DescribeProof.RootTypes

/-- The two versions refer to the same value node. Only names, roots and
nodes are transported from ordinary actions. Coverage stays at the site. -/
theorem binderRead {src : Source} {prm : RowParams} {bound : List (String × Owned)} {fn : SourceFn}
    (reads : SiteReads src prm bound) (member : fn ∈ src.fns)
    {y e : SPt} {acts : List (Act (siteStateSetting src))} {h : HeaderInfo} {n : Counted}
    (lookup : (siteSym prm src fn).table.lookup y = some (.header e acts h))
    (counter : h.counted = some n) {s : SiteState src}
    (edge : EdgeFormed s acts) (named : StateProof.SourceEdges.Batch acts)
    {a : ArrivalAt (siteStateSetting src)} {v : SValuation} {prior : SValuation → Prop}
    {row : List RowEntry} {alive : String → Prop}
    (point : SitePoint row alive (siteActs s acts) a prior v) :
    ((siteActs s acts).names.lookup n.lower).bind (fun r => (a.place r).bind a.store.get?) =
      (a.place n.root).bind a.store.get? ∧
    (siteActs s acts).names.lookup "#upper" = some (hiddenName "upper" y.pos) := by
  obtain ⟨actual, _, rfl, binds⟩ := siteBinds reads member lookup counter
  obtain ⟨s0, x, atLoop, _, one, root, lower, name⟩ := siteCounts lookup n counter
  have word : Word x := by
    refine in_word (k := 0) reads member atLoop x ?_
    have bare := stmt_same (stmt_bare_at reads member atLoop)
    have same : bindsIn s0 0 = bindsIn s0.stmt 0 := by
      unfold bindsIn
      rw [bare]
    rw [same, one]
    exact List.mem_cons_self
  rw [root, name] at binds
  obtain ⟨formed, differ⟩ := SiteEdges.edge_differ edge named (.refl _)
  obtain ⟨l, v1, v3, t1, t3, nameL, rootL, nameX, rootX, nodeL, nodeX, nameU, _⟩ :=
    DescribeProof.Headers.Binds.together word binds formed
  rw [← differ.names] at nameL nameX nameU
  rw [← differ.rootVer] at rootL rootX
  rw [← differ.nodes] at nodeL nodeX
  have covers := point.measured.covered
  obtain ⟨pl, placeL, storeL, _⟩ := HeaderBinder.plain_agrees covers (formal?_of_name nameL) rootL
  obtain ⟨px, placeX, storeX, _⟩ := HeaderBinder.plain_agrees covers (formal?_of_name nameX) rootX
  refine ⟨?_, nameU⟩
  simp only [lower, nameL, Option.bind_some, root, placeL, placeX]
  have wf := point.measured.wf.wellFormed
  exact storeL.trans ((Growing.node_content wf v nodeL).trans
    ((Growing.node_content wf v nodeX).symm.trans storeX.symm))

#print axioms binderRead

end Kernel.MemberEntry

namespace Kernel.MemberEntry
open CallProof SiteSteps StateProof

/-- The reads are of the binder and the upper capture, as in the loop
header row. Recover both symbolic endpoint reads on the same arrival. -/
theorem machineHeader {R : Reader} {src : SourceProgram} {start : EntryStart} {received : start.Formed}
    {env : Env} {ms : Nat → Machine SourcePt} {p j : Nat} {st : Strand SourcePt}
    {g : Frame SourcePt} {es : Launch.Entries SourcePt} {cs : List Cell}
    {q : SourcePt} {y : StrandId} {k : MemberKey} {witness : Witness R}
    {run : RunTo (R.started src start received) env ms p}
    {L : MemberLaunch (R.started src start received) env ms p j st g es cs q y k}
    (values : BirthValues witness src start received run L)
    {site : SourceSite} (atSite : (R.code src).siteAt g.point = some site) (loop : site.form ≠ .run)
    {fn : SourceFn} (found : (R.code src).base.source.fn? site.fn = some fn)
    {e : SPt} {acts : List (Act (siteStateSetting (R.code src).base.source))} {h : HeaderInfo}
    (lookup : (siteSym (R.code src).base.params (R.code src).base.source fn).table.lookup
      {fn := fn.name, pos := site.first, tag := "header"} = some (.header e acts h))
    {lower upper : Int} {refs inside}
    (caller : g.point.caller = some (.launch (some (lower,upper)) refs inside))
    {row : List RowEntry} {alive : String → Prop} {id : ActId} {prior out : SValuation → Prop} {v : SValuation}
    {n : Counted} (counter : h.counted = some n) {bound : List (String × Owned)} {B : SPt → Prop} :
    let source := (R.code src).base.source
    let c := soloCode (R.code src).base.params source fn (site.outer ++ [.iteration site.first])
    let derive := siteDerivationFor source c
    let pt : SPt := { fn := fn.name, pos := site.first, tag := "header" }
    SiteReads source (R.code src).base.params bound →
    SiteEdges.LaunchFormed (R.code src).base.params source fn (site.outer ++ [.iteration site.first])
      (.iteration site.first) B → B pt →
    SiteRules source → SymCode.Ordered c →
    ∀ (s : SiteState source) (a b : ArrivalAt (siteStateSetting source)),
    SiteSteps.siteAt c derive e = some s → SitePoint row alive s a prior v →
    SiteSteps.SiteEdge row id s acts a b prior out →
    (b.place n.root).bind b.store.get? =
      some (.owned (.int 64 false lower)) →
    (b.place (hiddenName "upper" site.first)).bind b.store.get? =
      some (.owned (.int 64 false upper)) →
    (∀ r ∈ (siteActs s acts).roots, ∀ d, b.place r.1 = some d →
      ∃ i ≤ j, (ms i).store.rootExists d.root = true) →
    let z := lower + k.index
    SymCode.nextInputs c pt = [] ∧
    (ms (j+1)).store.root? (.binding (y,0) n.root) = some (.owned (.int 64 false z)) ∧
    ∃ start u w, SiteSteps.siteAt c derive pt = some start ∧
      SitePoint row alive (siteActs s acts) b out u ∧ KeepsInputs s v u ∧
      SitePoint row alive start (launchedAt b y n.root z) (FromLaunch (siteActs s acts) b out) w ∧
      KeepsInputs (siteActs s acts) u w ∧ ∀ node ∈ s.nodes, node ∈ start.nodes := by
  intro source c derive pt reads launch before rules ordered s a b look point edge lo hi past
  refine coveredHeader values atSite loop found lookup caller counter reads launch before rules ordered
    s a b look point edge ?_ past
  intro steps u entered
  have member : fn ∈ source.fns := List.mem_of_find?_eq_some found
  have named : SourceEdges.Batch acts :=
    (SiteEdges.site_named (R.code src).base.params source fn).table
      (pt, .header e acts h) (DescribeProof.RootTypes.lookup_mem lookup) (e, acts) List.mem_cons_self
  obtain ⟨same, upperName⟩ := binderRead reads member lookup counter steps named entered
  constructor
  · rw [Option.bind_assoc]
    exact same.trans lo
  · rw [siteUpper lookup counter, upperName, Option.bind_some]
    exact hi

#print axioms machineHeader

end Kernel.MemberEntry

namespace Kernel.MemberEntry
open CallProof SiteSteps StateProof

/-- The starter and site execution agree on the guard store and placements.
The actual guard supplies the values, including those of the saved references. -/
theorem guardHeader {R : Reader} {src : SourceProgram} {start : EntryStart} {received : start.Formed}
    {env : Env} {ms : Nat → Machine SourcePt} {p j : Nat} {st : Strand SourcePt}
    {g : Frame SourcePt} {es : Launch.Entries SourcePt} {cs : List Cell}
    {q : SourcePt} {y : StrandId} {k : MemberKey} {witness : Witness R}
    {run : RunTo (R.started src start received) env ms p}
    {L : MemberLaunch (R.started src start received) env ms p j st g es cs q y k}
    (values : BirthValues witness src start received run L)
    {ty : SourceTyping} (inputs : CalleeRows.Inputs (R.started src start received) ty)
    {site : SourceSite} (atSite : (R.code src).siteAt g.point = some site) (loop : site.form ≠ .run)
    {fn : SourceFn} (found : (R.code src).base.source.fn? site.fn = some fn)
    {e : SPt} {acts : List (Act (siteStateSetting (R.code src).base.source))} {h : HeaderInfo}
    (lookup : (siteSym (R.code src).base.params (R.code src).base.source fn).table.lookup
      {fn := fn.name, pos := site.first, tag := "header"} = some (.header e acts h))
    {lower upper : Int} {refs inside}
    (caller : g.point.caller = some (.launch (some (lower,upper)) refs inside))
    {row : List RowEntry} {alive : String → Prop} {id : ActId} {prior out : SValuation → Prop} {v : SValuation}
    {n : Counted} (counter : h.counted = some n) {bound : List (String × Owned)} {B : SPt → Prop} :
    let source := (R.code src).base.source
    let c := soloCode (R.code src).base.params source fn (site.outer ++ [.iteration site.first])
    let derive := siteDerivationFor source c
    let pt : SPt := { fn := fn.name, pos := site.first, tag := "header" }
    SiteReads source (R.code src).base.params bound →
    SiteEdges.LaunchFormed (R.code src).base.params source fn (site.outer ++ [.iteration site.first])
      (.iteration site.first) B → B pt →
    SiteRules source → SymCode.Ordered c →
    ∀ (s : SiteState source) (a b : ArrivalAt (siteStateSetting source)),
    SiteSteps.siteAt c derive e = some s → SitePoint row alive s a prior v →
    SiteSteps.SiteEdge row id s acts a b prior out →
    ∀ (i : Fin j) (parent : Strand SourcePt),
    (ms i.val).strand? st.id = some parent → parent ≠ st →
    (∀ l, i.val < l → l < j → (ms l).strand? st.id = some st) →
    b.store = (ms i.val).store →
    (∀ x ∈ [n.root, hiddenName "upper" site.first], b.place x =
      some (parent.reached (Place.binding (homeIn inside g.act x) x))) →
    (∀ r ∈ (siteActs s acts).roots, ∀ d, b.place r.1 = some d →
      ∃ i ≤ j, (ms i).store.rootExists d.root = true) →
    let z := lower + k.index
    (∀ x v, (x,v) ∈ refs → b.store.get?
      (parent.reached (Place.binding (homeIn inside g.act x) x)) = some v) ∧
    SymCode.nextInputs c pt = [] ∧
    (ms (j+1)).store.root? (.binding (y,0) n.root) = some (.owned (.int 64 false z)) ∧
    ∃ start u w, SiteSteps.siteAt c derive pt = some start ∧
      SitePoint row alive (siteActs s acts) b out u ∧ KeepsInputs s v u ∧
      SitePoint row alive start (launchedAt b y n.root z) (FromLaunch (siteActs s acts) b out) w ∧
      KeepsInputs (siteActs s acts) u w ∧ ∀ node ∈ s.nodes, node ∈ start.nodes := by
  intro source c derive pt reads launch before rules ordered s a b look point edge i parent here
    changed stable store placed past
  obtain ⟨_, lo, hi, _, _, saved⟩ :=
    guardReadsAt inputs run L atSite loop found lookup counter caller here changed stable
  refine ⟨?_, machineHeader values atSite loop found lookup caller counter reads launch before rules ordered
    s a b look point edge ?_ ?_ past⟩
  · rw [store]
    exact saved
  · rw [placed _ List.mem_cons_self, Option.bind_some, store]
    exact lo
  · rw [placed _ (List.mem_cons_of_mem _ List.mem_cons_self), Option.bind_some, store]
    exact hi

#print axioms guardHeader

private theorem ownedRoot {entry : Store} {p : Place} {test : Owned → Bool}
    (held : (ownedAt entry p).any test = true) : (entry.root? p.root).isSome = true := by
  cases root : entry.root? p.root with
  | none =>
    have missing : entry.get? p = none := FrameStep.get?_of_root?_none root
    simp [ownedAt, missing] at held
  | some => rfl

/-- An empty range has no element whose read can witness its root. -/
theorem formalEntryRoot {σ : StateSetting} {s : State σ} {d : FormalReads} {memo : List (String × Option Held)}
    {entry now : Store} {root ver : String} {p : Place}
    (agrees : formalAgreement s d memo entry now root ver p = true) :
    (entry.root? p.root).isSome = true ∨
    ∃ base keys, contentIn memo d.capture = some (.range base [] keys) ∧ p = base.toPlace := by
  unfold formalAgreement at agrees
  cases capture : contentIn memo d.capture with
  | none => rw [capture] at agrees; cases agrees
  | some c =>
    cases ht : s.tyOf (entryVerName root) with
    | none => simp [capture, ht] at agrees
    | some ty =>
      cases hv : s.tyOf ver with
      | none => simp [capture, ht, hv] at agrees
      | some current =>
        simp only [capture, ht, hv, Bool.and_eq_true] at agrees
        have typed := agrees.1.1.1.1.2
        cases c with
        | owned => cases typed
        | ref =>
          simp only [captureTyped, Bool.and_eq_true] at typed
          exact .inl (ownedRoot typed.2)
        | range base es keys =>
          simp only [captureTyped, Bool.and_eq_true, beq_iff_eq] at typed
          have placed : p = base.toPlace := typed.1.1.1.2
          cases es with
          | nil => exact .inr ⟨base, keys, rfl, placed⟩
          | cons q qs =>
            have all := typed.2
            cases el : σ.element ty with
            | none => rw [el] at all; cases all
            | some t =>
              rw [el] at all
              have one := List.all_eq_true.mp (show (q :: qs).all (fun z => base.covers z &&
                (ownedAt entry z).any (fun w => typedHeld σ (.owned w) t)) = true from all)
                q List.mem_cons_self
              obtain ⟨under, word⟩ := Bool.and_eq_true_iff.mp one
              have same : q.root = base.toPlace.root := beq_iff_eq.mp (Bool.and_eq_true_iff.mp under).1
              rw [placed, ← same]
              exact .inl (ownedRoot word)

/-- Check only the remaining binding placements at the guard. -/
theorem guardPlacements {code : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt}
    {p j : Nat} {st : Strand SourcePt} {g : Frame SourcePt} {es : Launch.Entries SourcePt}
    {cs : List Cell} {q : SourcePt} {y : StrandId} {k : MemberKey} {ty : SourceTyping}
    (inputs : CalleeRows.Inputs code ty) (run : RunTo code env ms p)
    (L : MemberLaunch code env ms p j st g es cs q y k)
    {site : SourceSite} (atSite : code.code.siteAt g.point = some site) (loop : site.form ≠ .run)
    {fn : SourceFn} (found : code.code.base.source.fn? site.fn = some fn)
    {e : SPt} {acts : List (Act (siteStateSetting code.code.base.source))} {h : HeaderInfo}
    (lookup : (siteSym code.code.base.params code.code.base.source fn).table.lookup
      {fn := fn.name, pos := site.first, tag := "header"} = some (.header e acts h))
    {n : Counted} (counter : h.counted = some n) {lo hi : Int} {refs inside}
    (caller : g.point.caller = some (.launch (some (lo,hi)) refs inside))
    {i : Fin j} {parent : Strand SourcePt} (here : (ms i.val).strand? st.id = some parent)
    (changed : parent ≠ st) (stable : ∀ l, i.val < l → l < j → (ms l).strand? st.id = some st)
    {src : Source} {row : List RowEntry} {alive : String → Prop} {s : SiteState src}
    {b : ArrivalAt (siteStateSetting src)} {prior : SValuation → Prop} {v : SValuation}
    (point : SitePoint row alive s b prior v) (store : b.store = (ms i.val).store)
    {t : Nat} (earlier : t ≤ i.val) (entry : b.entry = (ms t).store)
    (ordinary : ∀ r ∈ s.roots, s.formal? r.1 = none → ∀ p, b.place r.1 = some p →
      ∀ act name, p.root = .binding act name → b.store.root? p.root = none →
      ∃ x, p.root = (parent.reached (Place.binding (homeIn inside g.act x) x)).root)
    (empty : ∀ r ∈ s.roots, ∀ d, s.formal? r.1 = some d → ∀ base keys,
      contentIn (evalAll _ v s) d.capture = some (.range base [] keys) →
      ∀ act name, base.root = .binding act name →
      ∃ l ≤ t, ∃ x, ((ms l).store.root? (.binding act x)).isSome = true) :
    ∀ r ∈ s.roots, ∀ p, b.place r.1 = some p →
      ∃ l ≤ j, (ms l).store.rootExists p.root = true := by
  intro r mem p placed
  apply guardPast inputs run L atSite loop found lookup counter caller here changed stable p
  intro act name root
  cases formal : s.formal? r.1 with
  | none =>
    cases word : b.store.root? p.root with
    | none => exact .inl (ordinary r mem formal p placed act name root word)
    | some =>
      right
      refine ⟨i.val, Nat.le_refl _, name, ?_⟩
      rw [← store, ← root, word]
      rfl
  | some d =>
    obtain ⟨q, loc, agree⟩ := point.measured.covered.2.2.2.1 r mem
    obtain rfl := Option.some.inj (loc.symm.trans placed)
    simp only [RootAgreement, formal] at agree
    right
    rcases formalEntryRoot agree with held | ⟨base, keys, cap, eq⟩
    · exact ⟨t, earlier, name, by rw [← entry, ← root]; exact held⟩
    · obtain ⟨l, le, x, word⟩ := empty r mem d formal base keys cap act name (by rw [eq] at root; exact root)
      exact ⟨l, Nat.le_trans le earlier, x, word⟩

#print axioms formalEntryRoot
#print axioms guardPlacements

private theorem headerCapture {src : Source} {row : List RowEntry} {alive : String → Prop}
    {s : SiteState src} {b : ArrivalAt (siteStateSetting src)} {prior : SValuation → Prop}
    {v : SValuation} {h : HeaderInfo} (rules : SiteRules src)
    (point : SitePoint row alive s b prior v) (formed : h.formedIn s [] = true)
    {r : String × String} (mem : r ∈ s.roots) {d : FormalReads} (formal : s.formal? r.1 = some d) :
    b.capture d = contentIn (evalAll _ v s) d.capture := by
  have cover := point.measured.covered
  obtain ⟨_, _, agree⟩ := cover.2.2.2.1 r mem
  simp only [RootAgreement, formal] at agree
  obtain ⟨_, _, parts⟩ := Iterations.formalParts_of rules.laws agree
  rw [Iterations.formal?_known point.measured.wf.wellFormed] at formal
  simp only [HeaderInfo.formedIn, Bool.and_eq_true] at formed
  have params := List.all_eq_true.mp formed.2 (r.1, d) (mem_of_lookup _ formal)
  have head := List.all_eq_true.mp params d.parameter List.mem_cons_self
  have both := (Bool.and_eq_true_iff.mp head).1
  obtain ⟨present, plain⟩ := Bool.and_eq_true_iff.mp both
  obtain ⟨ver, root⟩ := Option.isSome_iff_exists.mp present
  have binding : (d.parameter, ver) ∈ s.roots := mem_of_lookup _ root
  have original := Iterations.entry_held cover binding (Option.isNone_iff_eq_none.mp plain)
    (Iterations.has_of_content parts.parameter)
  exact original.symm.trans (parts.parameter.trans parts.capture.symm)

/-- Empty ranges must come from the actual parameter at entry. -/
theorem enteredPlacements {code : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt}
    {p j : Nat} {st : Strand SourcePt} {g : Frame SourcePt} {es : Launch.Entries SourcePt}
    {cs : List Cell} {q : SourcePt} {y : StrandId} {k : MemberKey} {ty : SourceTyping}
    (inputs : CalleeRows.Inputs code ty) (run : RunTo code env ms p)
    (L : MemberLaunch code env ms p j st g es cs q y k)
    {site : SourceSite} (atSite : code.code.siteAt g.point = some site) (loop : site.form ≠ .run)
    {fn : SourceFn} (found : code.code.base.source.fn? site.fn = some fn)
    {e : SPt} {acts : List (Act (siteStateSetting code.code.base.source))} {h : HeaderInfo}
    (lookup : (siteSym code.code.base.params code.code.base.source fn).table.lookup
      {fn := fn.name, pos := site.first, tag := "header"} = some (.header e acts h))
    {n : Counted} (counter : h.counted = some n) {lo hi : Int} {refs inside}
    (caller : g.point.caller = some (.launch (some (lo,hi)) refs inside))
    {i : Fin j} {parent : Strand SourcePt} (here : (ms i.val).strand? st.id = some parent)
    (changed : parent ≠ st) (stable : ∀ l, i.val < l → l < j → (ms l).strand? st.id = some st)
    {row : List RowEntry} {alive : String → Prop} {s : SiteState code.code.base.source}
    {b : ArrivalAt (siteStateSetting code.code.base.source)} {prior : SValuation → Prop} {v : SValuation}
    {a : ArrivalAt (siteStateSetting code.code.base.source)} {id : ActId} {out : SValuation → Prop}
    (rules : SiteRules code.code.base.source) (point : SitePoint row alive s a prior v)
    (edge : SiteSteps.SiteEdge row id s acts a b prior out)
    (formed : (alone h).formedIn (siteActs s acts) [] = true)
    (store : b.store = (ms i.val).store)
    {t : Nat} (earlier : t ≤ i.val) (entry : b.entry = (ms t).store)
    (ordinary : ∀ r ∈ (siteActs s acts).roots, (siteActs s acts).formal? r.1 = none → ∀ p, b.place r.1 = some p →
      ∀ act name, p.root = .binding act name → b.store.root? p.root = none →
      ∃ x, p.root = (parent.reached (Place.binding (homeIn inside g.act x) x)).root)
    (empty : ∀ r ∈ (siteActs s acts).roots, ∀ d, (siteActs s acts).formal? r.1 = some d → ∀ base keys,
      b.capture d = some (.range base [] keys) →
      ∀ act name, base.root = .binding act name →
      ∃ l ≤ t, ∃ x, ((ms l).store.root? (.binding act x)).isSome = true) :
    ∀ r ∈ (siteActs s acts).roots, ∀ p, b.place r.1 = some p →
      ∃ l ≤ j, (ms l).store.rootExists p.root = true := by
  obtain ⟨_, entered, _, _⟩ := point.acts rules edge
  apply guardPlacements inputs run L atSite loop found lookup counter caller here changed stable
    entered store earlier entry ordinary
  intro r mem d formal base keys capture
  exact empty r mem d formal base keys ((headerCapture rules entered formed mem formal).trans capture)

#print axioms enteredPlacements

private theorem batchFromReads {R : Reader} {src : SourceProgram} {start : EntryStart} {received : start.Formed}
    {env : Env} {ms : Nat → Machine SourcePt} {p j : Nat} {st : Strand SourcePt}
    {g : Frame SourcePt} {es : Launch.Entries SourcePt} {cs : List Cell}
    {q : SourcePt} {y : StrandId} {k : MemberKey} {witness : Witness R}
    {run : RunTo (R.started src start received) env ms p}
    (L : MemberLaunch (R.started src start received) env ms p j st g es cs q y k)
    {site : SourceSite} (atSite : (R.code src).siteAt g.point = some site) (loop : site.form ≠ .run)
    {fn : SourceFn} (found : (R.code src).base.source.fn? site.fn = some fn)
    {e : SPt} {acts : List (Act (siteStateSetting (R.code src).base.source))} {h : HeaderInfo}
    (lookup : (siteSym (R.code src).base.params (R.code src).base.source fn).table.lookup
      {fn := fn.name, pos := site.first, tag := "header"} = some (.header e acts h))
    {lower upper : Int} {refs inside}
    (caller : g.point.caller = some (.launch (some (lower,upper)) refs inside))
    {row : List RowEntry} {alive : String → Prop} {id : ActId} {prior out : SValuation → Prop} {v : SValuation}
    {n : Counted} (counter : h.counted = some n) {bound : List (String × Owned)} {B : SPt → Prop} :
    let source := (R.code src).base.source
    let c := soloCode (R.code src).base.params source fn (site.outer ++ [.iteration site.first])
    let derive := siteDerivationFor source c
    let pt : SPt := { fn := fn.name, pos := site.first, tag := "header" }
    SiteReads source (R.code src).base.params bound →
    SiteEdges.LaunchFormed (R.code src).base.params source fn (site.outer ++ [.iteration site.first])
      (.iteration site.first) B → B pt →
    SiteRules source → SymCode.Ordered (soloCode (R.code src).base.params source fn site.outer) →
    ∀ (s : SiteState source) (a b : ArrivalAt (siteStateSetting source)),
    SiteSteps.siteAt c derive e = some s → SitePoint row alive s a prior v →
    SiteSteps.SiteEdge row id s acts a b prior out →
    (b.place n.root).bind b.store.get? = some (.owned (.int 64 false lower)) →
    (b.place (hiddenName "upper" site.first)).bind b.store.get? = some (.owned (.int 64 false upper)) →
    ((alone h).formedIn (siteActs s acts) [] = true →
      ∀ u, SitePoint row alive (siteActs s acts) b out u →
      ∀ r ∈ (siteActs s acts).roots, ∀ d, b.place r.1 = some d →
        ∃ l ≤ j, (ms l).store.rootExists d.root = true) →
    SymCode.into c pt = .header e acts (alone h) ∧
    (∀ pi, posInfo fn site.first = some pi → n.root = loopBinder pi.stmt site.first) ∧
    (∀ lo hi saved owner, g.point.caller = some (.launch (some (lo,hi)) saved owner) →
      CountedRange derive (siteActs s acts) b h n lo hi) ∧
    (∀ child key, MemberLaunch (R.started src start received) env ms p j st g es cs q child key →
      FreshPlacement (siteActs s acts) b (.binding (child,0) n.root)) ∧
    SymCode.nextInputs c pt = [] ∧
    ∃ initial u, SiteSteps.siteAt c derive pt = some initial ∧
      SitePoint row alive (siteActs s acts) b out u ∧ KeepsInputs s v u ∧
      ∀ (child : StrandId) (key : MemberKey)
        (birth : MemberLaunch (R.started src start received) env ms p j st g es cs q child key),
        BirthValues witness src start received run birth →
        let z := lower + key.index
        let w := launchedValue u b child n z
        (ms (j+1)).store.root? (.binding (child,0) n.root) = some (.owned (.int 64 false z)) ∧
        SitePoint row alive initial (launchedAt b child n.root z) (FromLaunch (siteActs s acts) b out) w ∧
        KeepsInputs (siteActs s acts) u w ∧ ∀ node ∈ s.nodes, node ∈ initial.nodes := by
  intro source c derive pt reads launch before rules outer s a b look point edge lo hi history
  have ordered : SymCode.Ordered c := by
    simp only [c, soloCode, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact (SoloTable.enter_ordered (src := source) (fn := fn.name) (m := .iteration site.first)
      outer trivial).2
  obtain ⟨_, _, _, _, table, _⟩ := launchedHeader L atSite loop found lookup
  obtain ⟨into, steps, formed⟩ := privateFormation (h := h) launch before ordered look table counter
  have member : fn ∈ source.fns := List.mem_of_find?_eq_some found
  have named : SourceEdges.Batch acts :=
    (SiteEdges.site_named (R.code src).base.params source fn).table
      (pt, .header e acts h) (DescribeProof.RootTypes.lookup_mem lookup) (e, acts) List.mem_cons_self
  obtain ⟨_, entered, _, _⟩ := point.acts rules edge
  obtain ⟨same, upperName⟩ := binderRead reads member lookup counter steps named entered
  have range : CountedRange derive (siteActs s acts) b h n lower upper := by
    refine siteRange reads member lookup counter rules derive point edge formed ?_ ?_
    · rw [Option.bind_assoc]
      exact same.trans lo
    · rw [siteUpper lookup counter, upperName, Option.bind_some]
      exact hi
  have past := history formed _ entered
  refine ⟨into, fun _ pos => countedRoot (siteCounts lookup) counter pos, ?_,
    fun _ _ birth => freshFromHistory run birth past,
    batchHeader (witness := witness) (run := run) L atSite loop found lookup caller rules ordered
      s a b look point edge range past⟩
  · intro l u xs owner eq
    rw [caller] at eq
    cases eq
    exact range

/-- Enter an independent iteration using the outer order and the physical
guard history. Formation supplies the parameter roots even for empty ranges. -/
theorem placedBatch {R : Reader} {src : SourceProgram} {start : EntryStart} {received : start.Formed}
    {env : Env} {ms : Nat → Machine SourcePt} {p j : Nat} {st : Strand SourcePt}
    {g : Frame SourcePt} {es : Launch.Entries SourcePt} {cs : List Cell}
    {q : SourcePt} {y : StrandId} {k : MemberKey} {witness : Witness R}
    {run : RunTo (R.started src start received) env ms p}
    (L : MemberLaunch (R.started src start received) env ms p j st g es cs q y k)
    {ty : SourceTyping} (inputs : CalleeRows.Inputs (R.started src start received) ty)
    {site : SourceSite} (atSite : (R.code src).siteAt g.point = some site) (loop : site.form ≠ .run)
    {fn : SourceFn} (found : (R.code src).base.source.fn? site.fn = some fn)
    {e : SPt} {acts : List (Act (siteStateSetting (R.code src).base.source))} {h : HeaderInfo}
    (lookup : (siteSym (R.code src).base.params (R.code src).base.source fn).table.lookup
      {fn := fn.name, pos := site.first, tag := "header"} = some (.header e acts h))
    {lower upper : Int} {refs inside}
    (caller : g.point.caller = some (.launch (some (lower,upper)) refs inside))
    {row : List RowEntry} {alive : String → Prop} {id : ActId} {prior out : SValuation → Prop} {v : SValuation}
    {n : Counted} (counter : h.counted = some n) {bound : List (String × Owned)} {B : SPt → Prop} :
    let source := (R.code src).base.source
    let c := soloCode (R.code src).base.params source fn (site.outer ++ [.iteration site.first])
    let derive := siteDerivationFor source c
    let pt : SPt := { fn := fn.name, pos := site.first, tag := "header" }
    SiteReads source (R.code src).base.params bound →
    SiteEdges.LaunchFormed (R.code src).base.params source fn (site.outer ++ [.iteration site.first])
      (.iteration site.first) B → B pt →
    SiteRules source → SymCode.Ordered (soloCode (R.code src).base.params source fn site.outer) →
    ∀ (s : SiteState source) (a b : ArrivalAt (siteStateSetting source)),
    SiteSteps.siteAt c derive e = some s → SitePoint row alive s a prior v →
    SiteSteps.SiteEdge row id s acts a b prior out →
    ∀ (i : Fin j) (parent : Strand SourcePt),
    (ms i.val).strand? st.id = some parent → parent ≠ st →
    (∀ l, i.val < l → l < j → (ms l).strand? st.id = some st) →
    b.store = (ms i.val).store →
    (∀ x ∈ [n.root, hiddenName "upper" site.first], b.place x =
      some (parent.reached (Place.binding (homeIn inside g.act x) x))) →
    ∀ t ≤ i.val, b.entry = (ms t).store →
    (∀ r ∈ (siteActs s acts).roots, (siteActs s acts).formal? r.1 = none → ∀ p, b.place r.1 = some p →
      ∀ act name, p.root = .binding act name → b.store.root? p.root = none →
      ∃ x, p.root = (parent.reached (Place.binding (homeIn inside g.act x) x)).root) →
    (∀ r ∈ (siteActs s acts).roots, ∀ d, (siteActs s acts).formal? r.1 = some d → ∀ base keys,
      b.capture d = some (.range base [] keys) →
      ∀ act name, base.root = .binding act name →
      ∃ l ≤ t, ∃ x, ((ms l).store.root? (.binding act x)).isSome = true) →
    (∀ x v, (x,v) ∈ refs → b.store.get?
      (parent.reached (Place.binding (homeIn inside g.act x) x)) = some v) ∧
    SymCode.into c pt = .header e acts (alone h) ∧
    (∀ pi, posInfo fn site.first = some pi → n.root = loopBinder pi.stmt site.first) ∧
    (∀ lo hi saved owner, g.point.caller = some (.launch (some (lo,hi)) saved owner) →
      CountedRange derive (siteActs s acts) b h n lo hi) ∧
    (∀ child key, MemberLaunch (R.started src start received) env ms p j st g es cs q child key →
      FreshPlacement (siteActs s acts) b (.binding (child,0) n.root)) ∧
    SymCode.nextInputs c pt = [] ∧
    ∃ initial u, SiteSteps.siteAt c derive pt = some initial ∧
      SitePoint row alive (siteActs s acts) b out u ∧ KeepsInputs s v u ∧
      ∀ (child : StrandId) (key : MemberKey)
        (birth : MemberLaunch (R.started src start received) env ms p j st g es cs q child key),
        BirthValues witness src start received run birth →
        let z := lower + key.index
        let w := launchedValue u b child n z
        (ms (j+1)).store.root? (.binding (child,0) n.root) = some (.owned (.int 64 false z)) ∧
        SitePoint row alive initial (launchedAt b child n.root z) (FromLaunch (siteActs s acts) b out) w ∧
        KeepsInputs (siteActs s acts) u w ∧ ∀ node ∈ s.nodes, node ∈ initial.nodes := by
  intro source c derive pt reads launch before rules outer s a b look point edge i parent here
    changed stable store placed t earlier entry ordinary empty
  obtain ⟨_, lo, hi, _, _, saved⟩ :=
    guardReadsAt inputs run L atSite loop found lookup counter caller here changed stable
  refine ⟨?_, batchFromReads (witness := witness) (run := run) L atSite loop found lookup caller counter
    reads launch before rules outer s a b look point edge ?_ ?_ ?_⟩
  · rw [store]
    exact saved
  · rw [placed _ List.mem_cons_self, Option.bind_some, store]
    exact lo
  · rw [placed _ (List.mem_cons_of_mem _ List.mem_cons_self), Option.bind_some, store]
    exact hi
  · intro formed _ _
    exact enteredPlacements inputs run L atSite loop found lookup counter caller here changed stable
      rules point edge formed store earlier entry ordinary empty

#print axioms placedBatch

/-- Specialize the shared header to the member selected by the caller. -/
theorem placedHeader {R : Reader} {src : SourceProgram} {start : EntryStart} {received : start.Formed}
    {env : Env} {ms : Nat → Machine SourcePt} {p j : Nat} {st : Strand SourcePt}
    {g : Frame SourcePt} {es : Launch.Entries SourcePt} {cs : List Cell}
    {q : SourcePt} {y : StrandId} {k : MemberKey} {witness : Witness R}
    {run : RunTo (R.started src start received) env ms p}
    {L : MemberLaunch (R.started src start received) env ms p j st g es cs q y k}
    (values : BirthValues witness src start received run L)
    {ty : SourceTyping} (inputs : CalleeRows.Inputs (R.started src start received) ty)
    {site : SourceSite} (atSite : (R.code src).siteAt g.point = some site) (loop : site.form ≠ .run)
    {fn : SourceFn} (found : (R.code src).base.source.fn? site.fn = some fn)
    {e : SPt} {acts : List (Act (siteStateSetting (R.code src).base.source))} {h : HeaderInfo}
    (lookup : (siteSym (R.code src).base.params (R.code src).base.source fn).table.lookup
      {fn := fn.name, pos := site.first, tag := "header"} = some (.header e acts h))
    {lower upper : Int} {refs inside}
    (caller : g.point.caller = some (.launch (some (lower,upper)) refs inside))
    {row : List RowEntry} {alive : String → Prop} {id : ActId} {prior out : SValuation → Prop} {v : SValuation}
    {n : Counted} (counter : h.counted = some n) {bound : List (String × Owned)} {B : SPt → Prop} :
    let source := (R.code src).base.source
    let c := soloCode (R.code src).base.params source fn (site.outer ++ [.iteration site.first])
    let derive := siteDerivationFor source c
    let pt : SPt := { fn := fn.name, pos := site.first, tag := "header" }
    SiteReads source (R.code src).base.params bound →
    SiteEdges.LaunchFormed (R.code src).base.params source fn (site.outer ++ [.iteration site.first])
      (.iteration site.first) B → B pt →
    SiteRules source → SymCode.Ordered (soloCode (R.code src).base.params source fn site.outer) →
    ∀ (s : SiteState source) (a b : ArrivalAt (siteStateSetting source)),
    SiteSteps.siteAt c derive e = some s → SitePoint row alive s a prior v →
    SiteSteps.SiteEdge row id s acts a b prior out →
    ∀ (i : Fin j) (parent : Strand SourcePt),
    (ms i.val).strand? st.id = some parent → parent ≠ st →
    (∀ l, i.val < l → l < j → (ms l).strand? st.id = some st) →
    b.store = (ms i.val).store →
    (∀ x ∈ [n.root, hiddenName "upper" site.first], b.place x =
      some (parent.reached (Place.binding (homeIn inside g.act x) x))) →
    ∀ t ≤ i.val, b.entry = (ms t).store →
    (∀ r ∈ (siteActs s acts).roots, (siteActs s acts).formal? r.1 = none → ∀ p, b.place r.1 = some p →
      ∀ act name, p.root = .binding act name → b.store.root? p.root = none →
      ∃ x, p.root = (parent.reached (Place.binding (homeIn inside g.act x) x)).root) →
    (∀ r ∈ (siteActs s acts).roots, ∀ d, (siteActs s acts).formal? r.1 = some d → ∀ base keys,
      b.capture d = some (.range base [] keys) →
      ∀ act name, base.root = .binding act name →
      ∃ l ≤ t, ∃ x, ((ms l).store.root? (.binding act x)).isSome = true) →
    let z := lower + k.index
    (∀ x v, (x,v) ∈ refs → b.store.get?
      (parent.reached (Place.binding (homeIn inside g.act x) x)) = some v) ∧
    SymCode.nextInputs c pt = [] ∧
    (ms (j+1)).store.root? (.binding (y,0) n.root) = some (.owned (.int 64 false z)) ∧
    ∃ start u w, SiteSteps.siteAt c derive pt = some start ∧
      SitePoint row alive (siteActs s acts) b out u ∧ KeepsInputs s v u ∧
      SitePoint row alive start (launchedAt b y n.root z) (FromLaunch (siteActs s acts) b out) w ∧
      KeepsInputs (siteActs s acts) u w ∧ ∀ node ∈ s.nodes, node ∈ start.nodes := by
  intro source c derive pt reads launch before rules outer s a b look point edge i parent here
    changed stable store placed t earlier entry ordinary empty z
  obtain ⟨saved, _, _, _, _, none_, initial, u, stated, entered, kept, each⟩ :=
    placedBatch (witness := witness) (run := run) L inputs atSite loop found lookup caller counter
      reads launch before rules outer s a b look point edge i parent here changed stable store placed
      t earlier entry ordinary empty
  obtain ⟨installed, launched, keeps, more⟩ := each y k L values
  exact ⟨saved, none_, installed, initial, u, launchedValue u b y n z, stated, entered, kept, launched, keeps, more⟩

#print axioms placedHeader

/-- Transfer a guard word when the physical home still holds its read.
No other binding or strand has to be unchanged. -/
theorem launchWord {code : Started SiteCode} {env : Env} {m : Machine SourcePt}
    {g : Frame SourcePt} {parent : Strand SourcePt} {before : Store} {x : String} {z : Int}
    (history : Machine SourcePt → Ledger) (plain : openingKey g.act (.binding g.act x) = false)
    (read : before.get? (parent.reached (Place.binding (homeIn g.point.inside g.act x) x)) =
      some (.owned (.int 64 false z)))
    (kept : m.store.root? (.binding (homeIn g.point.inside g.act x) x) =
      before.get? (parent.reached (Place.binding (homeIn g.point.inside g.act x) x))) :
    (siteLaunchStore code env m g history).get? (Place.binding g.act x) = some (.owned (.int 64 false z)) := by
  change (siteLaunchStore code env m g history).root? (.binding g.act x) = _
  rw [siteBinding history x plain, kept, read]
  rfl

private theorem launchPast {code : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt}
    {p j : Nat} {st : Strand SourcePt} {g : Frame SourcePt} {es : Launch.Entries SourcePt}
    {cs : List Cell} {q : SourcePt} {y : StrandId} {k : MemberKey} {ty : SourceTyping}
    (inputs : CalleeRows.Inputs code ty) (run : RunTo code env ms p)
    (L : MemberLaunch code env ms p j st g es cs q y k) (history : Machine SourcePt → Ledger)
    {src : Source} {row : List RowEntry} {alive : String → Prop} {s : SiteState src}
    {b : ArrivalAt (siteStateSetting src)} {prior : SValuation → Prop} {v : SValuation}
    {h : HeaderInfo} (rules : SiteRules src) (point : SitePoint row alive s b prior v)
    (formed : h.formedIn s [] = true)
    (store : b.store = siteLaunchStore code env (ms j) g history)
    {t : Nat} (earlier : t ≤ j) (entry : b.entry = (ms t).store)
    (ordinary : ∀ r ∈ s.roots, s.formal? r.1 = none → ∀ d, b.place r.1 = some d →
      ∀ act name, d.root = .binding act name → b.store.root? d.root = none →
      act = g.act ∨ act = homeIn g.point.inside g.act name)
    (empty : ∀ r ∈ s.roots, ∀ d, s.formal? r.1 = some d → ∀ base keys,
      b.capture d = some (.range base [] keys) → ∀ act name, base.root = .binding act name →
      act ≠ g.act → act ≠ homeIn g.point.inside g.act name → b.store.root? base.root = none →
      ∃ l ≤ t, ∃ x, ((ms l).store.root? (.binding act x)).isSome = true) :
    ∀ r ∈ s.roots, ∀ d, b.place r.1 = some d →
      ∃ l ≤ j, (ms l).store.rootExists d.root = true := by
  intro r mem d placed
  by_cases live : (ms j).store.rootExists d.root = true
  · exact ⟨j, Nat.le_refl _, live⟩
  cases root : d.root with
  | binding act name =>
    have absent : ¬ (act = g.act ∨ act = homeIn g.point.inside g.act name ∨
        (b.store.root? d.root).isSome = true) := by
      intro present
      apply live
      apply siteRootLive inputs run L history
      intro a x same
      obtain ⟨rfl, rfl⟩ := Root.binding.inj (root.symm.trans same)
      rw [store] at present
      exact present
    have gone : b.store.root? d.root = none := by
      cases word : b.store.root? d.root with
      | none => rfl
      | some => exact (absent (.inr (.inr (by rw [word]; rfl)))).elim
    have foreign : act ≠ g.act := fun eq => absent (.inl eq)
    have outside : act ≠ homeIn g.point.inside g.act name := fun eq => absent (.inr (.inl eq))
    cases formal : s.formal? r.1 with
    | none =>
      exact ((ordinary r mem formal d placed act name root gone).elim foreign outside).elim
    | some param =>
      obtain ⟨q, loc, agree⟩ := point.measured.covered.2.2.2.1 r mem
      have same := Option.some.inj (loc.symm.trans placed)
      subst q
      simp only [RootAgreement, formal] at agree
      have past : ∃ l ≤ t, ∃ x, ((ms l).store.root? (.binding act x)).isSome = true := by
        rcases formalEntryRoot agree with held | ⟨base, keys, cap, eq⟩
        · exact ⟨t, Nat.le_refl _, name, by rw [← entry, ← root]; exact held⟩
        · have captured := (headerCapture rules point formed mem formal).trans cap
          rw [eq] at root gone
          exact empty r mem param formal base keys captured act name root foreign outside gone
      obtain ⟨l, le, x, word⟩ := past
      have bound := Nat.le_trans le earlier
      have reach := run.started (Nat.le_trans bound (Nat.le_of_lt L.begins.lt))
      have active := (FrameStep.inv_reaches reach (FrameStep.inv_start code)).bound act x word
      exact ⟨l, bound, List.contains_iff_mem.mpr active⟩
  | _ => exact ⟨j, Nat.le_refl _, rfl⟩

/-- Freshness at the launch store, whose binding names may differ from
the physical guard store. Only missing foreign bindings need a source. -/
theorem launchFresh {code : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt}
    {p j : Nat} {st : Strand SourcePt} {g : Frame SourcePt} {es : Launch.Entries SourcePt}
    {cs : List Cell} {q : SourcePt} {y : StrandId} {k : MemberKey} {ty : SourceTyping}
    (inputs : CalleeRows.Inputs code ty) (run : RunTo code env ms p)
    (L : MemberLaunch code env ms p j st g es cs q y k) (history : Machine SourcePt → Ledger)
    {src : Source} {row : List RowEntry} {alive : String → Prop} {s : SiteState src}
    {b : ArrivalAt (siteStateSetting src)} {prior : SValuation → Prop} {v : SValuation}
    {h : HeaderInfo} (rules : SiteRules src) (point : SitePoint row alive s b prior v)
    (formed : h.formedIn s [] = true)
    (store : b.store = siteLaunchStore code env (ms j) g history)
    {t : Nat} (earlier : t ≤ j) (entry : b.entry = (ms t).store)
    (ordinary : ∀ r ∈ s.roots, s.formal? r.1 = none → ∀ d, b.place r.1 = some d →
      ∀ act name, d.root = .binding act name → b.store.root? d.root = none →
      act = g.act ∨ act = homeIn g.point.inside g.act name)
    (empty : ∀ r ∈ s.roots, ∀ d, s.formal? r.1 = some d → ∀ base keys,
      b.capture d = some (.range base [] keys) → ∀ act name, base.root = .binding act name →
      act ≠ g.act → act ≠ homeIn g.point.inside g.act name → b.store.root? base.root = none →
      ∃ l ≤ t, ∃ x, ((ms l).store.root? (.binding act x)).isSome = true) :
    ∀ name, FreshPlacement s b (.binding (y,0) name) := by
  intro binder
  apply freshFromHistory run L
  exact launchPast inputs run L history rules point formed store earlier entry ordinary empty

#print axioms launchWord
#print axioms launchFresh

/-- Recover the counted batch in the launch namespace. The starter may
have read its arguments before other strands changed unrelated words. -/
theorem siteBatch {R : Reader} {src : SourceProgram} {start : EntryStart} {received : start.Formed}
    {env : Env} {ms : Nat → Machine SourcePt} {p j : Nat} {st : Strand SourcePt}
    {g : Frame SourcePt} {es : Launch.Entries SourcePt} {cs : List Cell}
    {q : SourcePt} {y : StrandId} {k : MemberKey} {witness : Witness R}
    {run : RunTo (R.started src start received) env ms p}
    (L : MemberLaunch (R.started src start received) env ms p j st g es cs q y k)
    {ty : SourceTyping} (inputs : CalleeRows.Inputs (R.started src start received) ty)
    {site : SourceSite} (atSite : (R.code src).siteAt g.point = some site) (loop : site.form ≠ .run)
    {fn : SourceFn} (found : (R.code src).base.source.fn? site.fn = some fn)
    {e : SPt} {acts : List (Act (siteStateSetting (R.code src).base.source))} {h : HeaderInfo}
    (lookup : (siteSym (R.code src).base.params (R.code src).base.source fn).table.lookup
      {fn := fn.name, pos := site.first, tag := "header"} = some (.header e acts h))
    {lower upper : Int} {refs inside}
    (caller : g.point.caller = some (.launch (some (lower,upper)) refs inside))
    {row : List RowEntry} {alive : String → Prop} {id : ActId} {prior out : SValuation → Prop} {v : SValuation}
    {n : Counted} (counter : h.counted = some n) {bound : List (String × Owned)} {B : SPt → Prop} :
    let source := (R.code src).base.source
    let c := soloCode (R.code src).base.params source fn (site.outer ++ [.iteration site.first])
    let derive := siteDerivationFor source c
    let pt : SPt := { fn := fn.name, pos := site.first, tag := "header" }
    SiteReads source (R.code src).base.params bound →
    SiteEdges.LaunchFormed (R.code src).base.params source fn (site.outer ++ [.iteration site.first])
      (.iteration site.first) B → B pt →
    SiteRules source → SymCode.Ordered (soloCode (R.code src).base.params source fn site.outer) →
    ∀ (s : SiteState source) (a b : ArrivalAt (siteStateSetting source)),
    SiteSteps.siteAt c derive e = some s → SitePoint row alive s a prior v →
    SiteSteps.SiteEdge row id s acts a b prior out →
    ∀ (i : Fin j) (parent : Strand SourcePt),
    (ms i.val).strand? st.id = some parent → parent ≠ st →
    (∀ l, i.val < l → l < j → (ms l).strand? st.id = some st) →
    ∀ history : Machine SourcePt → Ledger,
    b.store = siteLaunchStore (R.started src start received) env (ms j) g history →
    (∀ x ∈ [n.root, hiddenName "upper" site.first], b.place x = some (Place.binding g.act x)) →
    (∀ x ∈ [n.root, hiddenName "upper" site.first],
      let place := Place.binding (homeIn inside g.act x) x
      (ms i.val).store.get? (parent.reached place) = (ms j).store.get? place) →
    ∀ t ≤ j, b.entry = (ms t).store →
    (∀ r ∈ (siteActs s acts).roots, (siteActs s acts).formal? r.1 = none → ∀ d, b.place r.1 = some d →
      ∀ act name, d.root = .binding act name → b.store.root? d.root = none →
      act = g.act ∨ act = homeIn g.point.inside g.act name) →
    (∀ r ∈ (siteActs s acts).roots, ∀ d, (siteActs s acts).formal? r.1 = some d → ∀ base keys,
      b.capture d = some (.range base [] keys) → ∀ act name, base.root = .binding act name →
      act ≠ g.act → act ≠ homeIn g.point.inside g.act name → b.store.root? base.root = none →
      ∃ l ≤ t, ∃ x, ((ms l).store.root? (.binding act x)).isSome = true) →
    (∀ x v, (x,v) ∈ refs → (ms i.val).store.get?
      (parent.reached (Place.binding (homeIn inside g.act x) x)) = some v) ∧
    SymCode.into c pt = .header e acts (alone h) ∧
    (∀ pi, posInfo fn site.first = some pi → n.root = loopBinder pi.stmt site.first) ∧
    (∀ lo hi saved owner, g.point.caller = some (.launch (some (lo,hi)) saved owner) →
      CountedRange derive (siteActs s acts) b h n lo hi) ∧
    (∀ child key, MemberLaunch (R.started src start received) env ms p j st g es cs q child key →
      FreshPlacement (siteActs s acts) b (.binding (child,0) n.root)) ∧
    SymCode.nextInputs c pt = [] ∧
    ∃ initial u, SiteSteps.siteAt c derive pt = some initial ∧
      SitePoint row alive (siteActs s acts) b out u ∧ KeepsInputs s v u ∧
      ∀ (child : StrandId) (key : MemberKey)
        (birth : MemberLaunch (R.started src start received) env ms p j st g es cs q child key),
        BirthValues witness src start received run birth →
        let z := lower + key.index
        let w := launchedValue u b child n z
        (ms (j+1)).store.root? (.binding (child,0) n.root) = some (.owned (.int 64 false z)) ∧
        SitePoint row alive initial (launchedAt b child n.root z) (FromLaunch (siteActs s acts) b out) w ∧
        KeepsInputs (siteActs s acts) u w ∧ ∀ node ∈ s.nodes, node ∈ initial.nodes := by
  intro source c derive pt reads launch before rules outer s a b look point edge i parent here
    changed stable history store placed kept t earlier entry ordinary empty
  obtain ⟨_, lo, hi, _, _, saved⟩ :=
    guardReadsAt inputs run L atSite loop found lookup counter caller here changed stable
  obtain ⟨pi, pos, _⟩ := launchedHeader L atSite loop found lookup
  have owner : g.point.inside = inside := by simp [SourcePt.inside, caller]
  have transfer : ∀ x ∈ [n.root, hiddenName "upper" site.first], ∀ z,
      (ms i.val).store.get? (parent.reached (Place.binding (homeIn inside g.act x) x)) =
        some (.owned (.int 64 false z)) →
      (b.place x).bind b.store.get? = some (.owned (.int 64 false z)) := by
    intro x mem z read
    have plain : openingKey g.act (.binding g.act x) = false := by
      rcases List.mem_cons.mp mem with rfl | last
      · rw [countedRoot (siteCounts lookup) counter pos]
        simp [openingKey, loopBinder, binder_unopened]
      · obtain rfl := List.mem_singleton.mp last
        simp [openingKey, hiddenName, binder_unopened]
    rw [placed x mem, Option.bind_some, store]
    have same := kept x mem
    dsimp only at same
    rw [← owner] at read same
    exact launchWord history plain read same.symm
  exact ⟨saved, batchFromReads (witness := witness) (run := run) L atSite loop found lookup caller counter
    reads launch before rules outer s a b look point edge
    (transfer _ List.mem_cons_self _ lo)
    (transfer _ (List.mem_cons_of_mem _ List.mem_cons_self) _ hi)
    (fun formed _ entered => launchPast inputs run L history rules entered formed store earlier entry ordinary empty)⟩

#print axioms siteBatch

/-- Recover the guard turn and the whole batch from the strict predecessors. -/
theorem siteBatchFromPast {R : Reader} {src : SourceProgram} {start : EntryStart} {received : start.Formed}
    {env : Env} {ms : Nat → Machine SourcePt} {p j : Nat} {st : Strand SourcePt}
    {g : Frame SourcePt} {es : Launch.Entries SourcePt} {cs : List Cell}
    {q : SourcePt} {y : StrandId} {k : MemberKey} {witness : Witness R}
    {run : RunTo (R.started src start received) env ms p}
    (L : MemberLaunch (R.started src start received) env ms p j st g es cs q y k)
    {ty : SourceTyping} (inputs : CalleeRows.Inputs (R.started src start received) ty)
    {site : SourceSite} (atSite : (R.code src).siteAt g.point = some site) (loop : site.form ≠ .run)
    {fn : SourceFn} (found : (R.code src).base.source.fn? site.fn = some fn)
    {e : SPt} {acts : List (Act (siteStateSetting (R.code src).base.source))} {h : HeaderInfo}
    (lookup : (siteSym (R.code src).base.params (R.code src).base.source fn).table.lookup
      {fn := fn.name, pos := site.first, tag := "header"} = some (.header e acts h))
    {lower upper : Int} {refs inside}
    (caller : g.point.caller = some (.launch (some (lower,upper)) refs inside))
    {row : List RowEntry} {alive : String → Prop} {id : ActId} {prior out : SValuation → Prop} {v : SValuation}
    {n : Counted} (counter : h.counted = some n) {bound : List (String × Owned)} {B : SPt → Prop} :
    let source := (R.code src).base.source
    let c := soloCode (R.code src).base.params source fn (site.outer ++ [.iteration site.first])
    let derive := siteDerivationFor source c
    let pt : SPt := { fn := fn.name, pos := site.first, tag := "header" }
    SiteReads source (R.code src).base.params bound →
    SiteEdges.LaunchFormed (R.code src).base.params source fn (site.outer ++ [.iteration site.first])
      (.iteration site.first) B → B pt →
    SiteRules source → SymCode.Ordered (soloCode (R.code src).base.params source fn site.outer) →
    ∀ (s : SiteState source) (a b : ArrivalAt (siteStateSetting source)),
    SiteSteps.siteAt c derive e = some s → SitePoint row alive s a prior v →
    SiteSteps.SiteEdge row id s acts a b prior out →
    PrefixInduction.Before (R.started src start received) env (fun m => ¬ Race m.trace) (ms p) →
    ∀ history : Machine SourcePt → Ledger,
    b.store = siteLaunchStore (R.started src start received) env (ms j) g history →
    (∀ x ∈ [n.root, hiddenName "upper" site.first], b.place x = some (Place.binding g.act x)) →
    ∀ t ≤ j, b.entry = (ms t).store →
    (∀ r ∈ (siteActs s acts).roots, (siteActs s acts).formal? r.1 = none → ∀ d, b.place r.1 = some d →
      ∀ act name, d.root = .binding act name → b.store.root? d.root = none →
      act = g.act ∨ act = homeIn g.point.inside g.act name) →
    (∀ r ∈ (siteActs s acts).roots, ∀ d, (siteActs s acts).formal? r.1 = some d → ∀ base keys,
      b.capture d = some (.range base [] keys) → ∀ act name, base.root = .binding act name →
      act ≠ g.act → act ≠ homeIn g.point.inside g.act name → b.store.root? base.root = none →
      ∃ l ≤ t, ∃ x, ((ms l).store.root? (.binding act x)).isSome = true) →
    ∃ i : Fin j, ∃ parent : Strand SourcePt,
    (ms i.val).strand? st.id = some parent ∧ parent ≠ st ∧
    stepBy (R.started src start received) env (ms i.val) st.id = some (ms (i.val+1)) ∧
    (∀ l, i.val < l → l < j → (ms l).strand? st.id = some st) ∧
    (∀ x v, (x,v) ∈ refs → (ms i.val).store.get?
      (parent.reached (Place.binding (homeIn inside g.act x) x)) = some v) ∧
    SymCode.into c pt = .header e acts (alone h) ∧
    (∀ pi, posInfo fn site.first = some pi → n.root = loopBinder pi.stmt site.first) ∧
    (∀ lo hi saved owner, g.point.caller = some (.launch (some (lo,hi)) saved owner) →
      CountedRange derive (siteActs s acts) b h n lo hi) ∧
    (∀ child key, MemberLaunch (R.started src start received) env ms p j st g es cs q child key →
      FreshPlacement (siteActs s acts) b (.binding (child,0) n.root)) ∧
    SymCode.nextInputs c pt = [] ∧
    ∃ initial u, SiteSteps.siteAt c derive pt = some initial ∧
      SitePoint row alive (siteActs s acts) b out u ∧ KeepsInputs s v u ∧
      ∀ (child : StrandId) (key : MemberKey)
        (birth : MemberLaunch (R.started src start received) env ms p j st g es cs q child key),
        BirthValues witness src start received run birth →
        let z := lower + key.index
        let w := launchedValue u b child n z
        (ms (j+1)).store.root? (.binding (child,0) n.root) = some (.owned (.int 64 false z)) ∧
        SitePoint row alive initial (launchedAt b child n.root z) (FromLaunch (siteActs s acts) b out) w ∧
        KeepsInputs (siteActs s acts) u w ∧ ∀ node ∈ s.nodes, node ∈ initial.nodes := by
  intro source c derive pt reads launch before rules outer s a b look point edge past
    history store placed t earlier entry ordinary empty
  have free : ¬ Race (ms j).trace :=
    past _ _ (.strand st.id) (run.started (Nat.le_of_lt L.begins.lt))
      L.begins.begins.step (run.reaches L.begins.lt (Nat.le_refl _))
  obtain ⟨i, parent, here, step, stable, _⟩ :=
    MemberEntry.guardReads inputs run L atSite loop found lookup counter caller
  have changed : parent ≠ st := by
    have after : (ms (i.val+1)).strand? st.id = some st := by
      rcases Nat.eq_or_lt_of_le (show i.val + 1 ≤ j from i.isLt) with eq | lt
      · rw [eq]
        obtain ⟨_, _, _, ready⟩ := L.running
        exact ready.lookup
      exact stable _ (Nat.lt_succ_self _) lt
    have lt := Nat.lt_trans i.isLt L.begins.lt
    rcases StrandSteps.ownCount (run.started (Nat.le_of_lt lt)) step here with
      ended | ⟨other, selected, inc⟩
    · obtain ⟨_, later⟩ := run.2 (i.val+1) (Nat.lt_of_le_of_lt i.isLt L.begins.lt)
      rw [LateSteps.goingBefore later] at ended
      cases ended
    obtain rfl := Option.some.inj (selected.symm.trans after)
    intro same
    rw [same] at inc
    omega
  have kept := stableEndpoints inputs run L atSite loop found lookup counter caller here changed stable reads free
  exact ⟨i, parent, here, changed, step, stable,
    siteBatch (witness := witness) (run := run) L inputs atSite loop found lookup caller counter
      reads launch before rules outer s a b look point edge i parent here changed stable history
      store placed kept t earlier entry ordinary empty⟩

#print axioms siteBatchFromPast

end Kernel.MemberEntry
