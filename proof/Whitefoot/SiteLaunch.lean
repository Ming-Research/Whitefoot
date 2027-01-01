module

public import Whitefoot.SiteRuns
public import Whitefoot.SafetyProof.MemberBinder
public import Whitefoot.SafetyProof.MemberIteration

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

/-- Codes that agree up to a point have one state there, where both have one, whatever they
hold after it. -/
theorem states_agree {c₁ c₂ : SrcCode (siteStateSetting src)} {derive₁ derive₂ : SiteState src → Obligation → Bool}
    (o₁ : c₁.order.Nodup) (o₂ : c₂.order.Nodup) {pre post : List SPt} {p : SPt}
    (cut : c₁.order = pre ++ p :: post) (agree : TransfersAgree c₁ derive₁ c₂ derive₂ (pre ++ [p]))
    {s₁ s₂ : SiteState src} (look₁ : siteAt c₁ derive₁ p = some s₁) (look₂ : siteAt c₂ derive₂ p = some s₂) :
    s₁ = s₂ := by
  generalize len : pre.length = n
  induction n using Nat.strongRecOn generalizing pre post p s₁ s₂ with
  | ind n ih =>
    obtain ⟨_, deps, same⟩ := agree p (List.mem_append_right _ List.mem_cons_self)
    obtain ⟨_, made₁, early₁⟩ := SoloTable.stated_at c₁ derive₁ o₁ look₁
    obtain ⟨there, made₂, early₂⟩ := SoloTable.stated_at c₂ derive₂ o₂ look₂
    obtain ⟨_, _, cut₂⟩ := List.append_of_mem there
    refine Option.some.inj (made₁.symm.trans (same.trans ((SoloTable.transfer_eq derive₂ ?_).trans made₂)))
    intro d hd
    obtain ⟨early, t₁, at₁⟩ := early₁ pre post cut d (deps d hd)
    obtain ⟨_, t₂, at₂⟩ := early₂ _ _ cut₂ d hd
    obtain ⟨before, after, eq⟩ := List.append_of_mem early
    have one := ih before.length (by rw [← len, eq, List.length_append, List.length_cons]; omega) (pre := before)
      (post := after ++ p :: post) (p := d) (by rw [cut, eq, List.append_assoc, List.cons_append]) (by
        intro q hq
        refine agree q (List.mem_append_left _ ?_)
        rw [eq]
        rcases List.mem_append.mp hq with first | last
        · exact List.mem_append_left _ first
        · obtain rfl := List.mem_singleton.mp last
          exact List.mem_append_right _ List.mem_cons_self) at₁ at₂ rfl
    exact (at₁.trans (congrArg some one)).trans at₂.symm

/-! ## The entries of the statements of a run -/

/-- One valuation covers the arrival at a launch in the entry state of every
statement launched there, each in the code it is judged on. `base` is a code
in which the run before the launch is known, such as that of the first. -/
theorem statement_entries (rules : SiteRules src) {base : SrcCode (siteStateSetting src)}
    {derive : SiteState src → Obligation → Bool} (once : base.order.Nodup)
    (checks : RunChecks base derive) {row : List RowEntry} {alive : String → Prop} {id : ActId}
    (prm : RowParams) (f : SourceFn) (outer : List SoloMember) (first : SPos) {a : ArrivalAt (siteStateSetting src)}
    {prior : SValuation → Prop} {loops : List (OpenLoop src)}
    (run : SiteRun base derive row alive id { fn := f.name, pos := first } a prior loops) :
    ∀ s, siteAt base derive { fn := f.name, pos := first } = some s →
    ∃ v, ∀ (here : SPos) (w : Withheld),
      let code := withheldCode prm src f (outer ++ [.statement first here]) w
      code.order.Nodup →
      siteAt base derive { fn := f.name, pos := first } =
        siteAt code (siteDerivationFor src code) { fn := f.name, pos := first } →
      (first ≠ here → ({ fn := f.name, pos := here } : SPt) ∈ (soloCode prm src f outer).order ∧
        ∃ i, (soloCode prm src f outer).table.find? (·.1 == ({ fn := f.name, pos := here } : SPt)) =
          some ({ fn := f.name, pos := here }, i)) →
      ∀ start, siteAt code (siteDerivationFor src code) { fn := f.name, pos := here } = some start →
        CoversUnder (siteStateSetting src) start a v ∧ StoresFold a ∧ SitePoint row alive start a prior v := by
  intro s look
  obtain ⟨v, point, _⟩ := run_covered_at rules once checks run nofun s look
  refine ⟨v, ?_⟩
  intro here w code formed same edge start stated
  have found : siteAt code (siteDerivationFor src code) { fn := f.name, pos := first } = some s :=
    same.symm.trans look
  by_cases eq : first = here
  · rw [← eq] at stated
    obtain rfl := Option.some.inj (found.symm.trans stated)
    exact ⟨point.measured.covered, point.measured.stores, point⟩
  · obtain ⟨present, made⟩ := edge eq
    obtain ⟨t, at_, rfl⟩ := SoloTable.later_stated prm src f outer w first here eq formed present made stated
    obtain rfl := Option.some.inj (found.symm.trans at_)
    have closed := point.close rules
    exact ⟨closed.measured.covered, closed.measured.stores, closed⟩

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
theorem iteration_entries_from_value (rules : SiteRules src) {code : SrcCode (siteStateSetting src)}
    {derive : SiteState src → Obligation → Bool} (once : code.order.Nodup)
    (checks : RunChecks code derive) {row : List RowEntry} {alive : String → Prop} {id : ActId}
    {p e : SPt} {acts : List (Act (siteStateSetting src))} {info : HeaderInfo} {st : SiteState src}
    {a b : ArrivalAt (siteStateSetting src)} {prior out : SValuation → Prop} {loops : List (OpenLoop src)}
    {start : SiteState src} (stated : siteAt code derive p = some start)
    (into : SymCode.into code p = .header e acts (alone info))
    (look : siteAt code derive e = some st) {base : Option (Entered src)}
    (run : RunFrom code derive row alive id base e a prior loops)
    (begun : ∀ m, base = some m → siteAt code derive m.point = some m.state ∧
      SitePoint row alive m.state m.at_ m.prior m.value)
    (taken : SiteEdge row id st acts a b prior out) {n : Counted} {lower upper : Int}
    (range : CountedRange derive (siteActs st acts) b info n lower upper) :
    ∃ v, (siteActs st acts).WellFormed = true ∧
      CoversUnder _ (siteActs st acts) b v ∧
      Visited code derive row alive base loops (siteActs st acts) v ∧
      ∀ (y : StrandId) (z : Int), FreshPlacement (siteActs st acts) b (.binding (y,0) n.root) →
        lower ≤ z → z < upper → 0 ≤ z → z < 2^64 →
        let w := launchedValue v b y n z
        CoversUnder (siteStateSetting src) start (launchedAt b y n.root z) w ∧
          StoresFold (launchedAt b y n.root z) ∧ KeepsInputs (siteActs st acts) v w ∧
          SitePoint row alive start (launchedAt b y n.root z) (FromLaunch (siteActs st acts) b out) w ∧
          ∀ n ∈ (siteActs st acts).nodes, n ∈ start.nodes := by
  obtain ⟨u, point, visits⟩ := run_covered_at rules once checks run begun st look
  obtain ⟨v, entering, kept, sub⟩ := point.acts rules taken
  obtain rfl := made_at once stated into (raw := header _ derive (siteActs st acts) (alone info)) (by
    change ((siteAt code derive e).map (fun st => siteActs st acts)).map _ = _
    rw [look]
    rfl)
  refine ⟨v, entering.measured.wf.wellFormed, entering.measured.covered,
    visits.onward point.measured.wf.wellFormed sub kept, fun y z fresh low high zero bound => ?_⟩
  obtain ⟨done, keeps, sub⟩ := entering.launched_value rules range fresh low high zero bound
  exact ⟨done.measured.covered, done.measured.stores, keeps, done, sub⟩

#print axioms iteration_entries_from_value

/-- The existential interface for clients that only need preservation
of the entering nodes. -/
theorem iteration_entries_from (rules : SiteRules src) {code : SrcCode (siteStateSetting src)}
    {derive : SiteState src → Obligation → Bool} (once : code.order.Nodup)
    (checks : RunChecks code derive) {row : List RowEntry} {alive : String → Prop} {id : ActId}
    {p e : SPt} {acts : List (Act (siteStateSetting src))} {info : HeaderInfo} {st : SiteState src}
    {a b : ArrivalAt (siteStateSetting src)} {prior out : SValuation → Prop} {loops : List (OpenLoop src)}
    {start : SiteState src} (stated : siteAt code derive p = some start)
    (into : SymCode.into code p = .header e acts (alone info))
    (look : siteAt code derive e = some st) {base : Option (Entered src)}
    (run : RunFrom code derive row alive id base e a prior loops)
    (begun : ∀ m, base = some m → siteAt code derive m.point = some m.state ∧
      SitePoint row alive m.state m.at_ m.prior m.value)
    (taken : SiteEdge row id st acts a b prior out) {n : Counted} {lower upper : Int}
    (range : CountedRange derive (siteActs st acts) b info n lower upper) :
    ∃ v, (siteActs st acts).WellFormed = true ∧
      CoversUnder _ (siteActs st acts) b v ∧
      Visited code derive row alive base loops (siteActs st acts) v ∧
      ∀ (y : StrandId) (z : Int), FreshPlacement (siteActs st acts) b (.binding (y,0) n.root) →
        lower ≤ z → z < upper → 0 ≤ z → z < 2^64 →
        ∃ w, CoversUnder (siteStateSetting src) start (launchedAt b y n.root z) w ∧
          StoresFold (launchedAt b y n.root z) ∧ KeepsInputs (siteActs st acts) v w ∧
          SitePoint row alive start (launchedAt b y n.root z) (FromLaunch (siteActs st acts) b out) w ∧
          ∀ n ∈ (siteActs st acts).nodes, n ∈ start.nodes := by
  obtain ⟨v, wf, cover, visits, each⟩ :=
    iteration_entries_from_value rules once checks stated into look run begun taken range
  exact ⟨v, wf, cover, visits, fun y z fresh low high zero bound =>
    ⟨launchedValue v b y n z, each y z fresh low high zero bound⟩⟩

/-- Launch from a run that began at the function entry. -/
theorem iteration_entries (rules : SiteRules src) {code : SrcCode (siteStateSetting src)}
    {derive : SiteState src → Obligation → Bool} (once : code.order.Nodup)
    (checks : RunChecks code derive) {row : List RowEntry} {alive : String → Prop} {id : ActId}
    {p e : SPt} {acts : List (Act (siteStateSetting src))} {info : HeaderInfo} {st : SiteState src}
    {a b : ArrivalAt (siteStateSetting src)} {prior out : SValuation → Prop} {loops : List (OpenLoop src)}
    {start : SiteState src} (stated : siteAt code derive p = some start)
    (into : SymCode.into code p = .header e acts (alone info))
    (look : siteAt code derive e = some st) (run : SiteRun code derive row alive id e a prior loops)
    (taken : SiteEdge row id st acts a b prior out) {n : Counted} {lower upper : Int}
    (range : CountedRange derive (siteActs st acts) b info n lower upper) :
    ∃ v, (siteActs st acts).WellFormed = true ∧
      CoversUnder _ (siteActs st acts) b v ∧
      ∀ (y : StrandId) (z : Int), FreshPlacement (siteActs st acts) b (.binding (y,0) n.root) →
        lower ≤ z → z < upper → 0 ≤ z → z < 2^64 →
        ∃ w, CoversUnder (siteStateSetting src) start (launchedAt b y n.root z) w ∧
          StoresFold (launchedAt b y n.root z) ∧ KeepsInputs (siteActs st acts) v w ∧
          SitePoint row alive start (launchedAt b y n.root z) (FromLaunch (siteActs st acts) b out) w ∧
          ∀ n ∈ (siteActs st acts).nodes, n ∈ start.nodes := by
  obtain ⟨v, wf, cover, _, each⟩ :=
    iteration_entries_from rules once checks stated into look run nofun taken range
  exact ⟨v, wf, cover, each⟩

#print axioms iteration_entries_from

/-! ## Two members from one launch -/

/-- Every arrival of a member's own path is covered in the member's code, by
a valuation that keeps what the member began with. -/
theorem member_covered (rules : SiteRules src) {code : SrcCode (siteStateSetting src)}
    {derive : SiteState src → Obligation → Bool} (once : code.order.Nodup)
    (checks : RunChecks code derive) {row : List RowEntry} {alive : String → Prop} {id : ActId}
    {m : Entered src} (look : siteAt code derive m.point = some m.state)
    (enters : SitePoint row alive m.state m.at_ m.prior m.value) {p : SPt} {a : ArrivalAt (siteStateSetting src)}
    {prior : SValuation → Prop} {loops : List (OpenLoop src)}
    (run : RunFrom code derive row alive id (some m) p a prior loops) {s : SiteState src}
    (stated : siteAt code derive p = some s) :
    ∃ v, SitePoint row alive s a prior v ∧
      (∀ n ∈ m.state.nodes, n ∈ s.nodes) ∧ KeepsInputs m.state m.value v := by
  obtain ⟨v, point, open_⟩ := run_covered_at rules once checks run (fun k eq => by
    obtain rfl := Option.some.inj eq
    exact ⟨look, enters⟩) s stated
  obtain ⟨_, sub, keeps⟩ := open_.begun m rfl
  exact ⟨v, point, sub, keeps⟩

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
content to each value computed before the loop. `region` holds of the points the
iterations stay at. -/
theorem iterations_share (rules : SiteRules src) {code : SrcCode (siteStateSetting src)}
    {derive : SiteState src → Obligation → Bool} (once : code.order.Nodup)
    (checks : RunChecks code derive) {row : List RowEntry} {alive : String → Prop} {id : ActId}
    {p e : SPt} {acts : List (Act (siteStateSetting src))} {info : HeaderInfo} {st : SiteState src}
    {a b : ArrivalAt (siteStateSetting src)} {prior out : SValuation → Prop} {loops : List (OpenLoop src)}
    {start : SiteState src} (stated : siteAt code derive p = some start)
    (into : SymCode.into code p = .header e acts (alone info))
    (look : siteAt code derive e = some st) (run : SiteRun code derive row alive id e a prior loops)
    (taken : SiteEdge row id st acts a b prior out) {n : Counted} {lower upper : Int}
    (range : CountedRange derive (siteActs st acts) b info n lower upper) (region : SPt → Prop) :
    ∀ (y₁ y₂ : StrandId) (z₁ z₂ : Int), FreshPlacement (siteActs st acts) b (.binding (y₁, 0) n.root) →
      FreshPlacement (siteActs st acts) b (.binding (y₂, 0) n.root) →
      lower ≤ z₁ → z₁ < upper → 0 ≤ z₁ → z₁ < 2 ^ 64 → lower ≤ z₂ → z₂ < upper → 0 ≤ z₂ → z₂ < 2 ^ 64 →
      ∃ m₁ m₂ : Entered src, m₁.point = p ∧ m₂.point = p ∧ m₁.region = region ∧ m₂.region = region ∧
        m₁.at_ = launchedAt b y₁ n.root z₁ ∧ m₂.at_ = launchedAt b y₂ n.root z₂ ∧
        ∀ {p₁ p₂ a₁ a₂ prior₁ prior₂ loops₁ loops₂},
          RunFrom code derive row alive (y₁, 0) (some m₁) p₁ a₁ prior₁ loops₁ →
          RunFrom code derive row alive (y₂, 0) (some m₂) p₂ a₂ prior₂ loops₂ →
          ∀ s₁ s₂, siteAt code derive p₁ = some s₁ → siteAt code derive p₂ = some s₂ → ∃ v₁ v₂,
            CoversUnder (siteStateSetting src) s₁ a₁ v₁ ∧ CoversUnder (siteStateSetting src) s₂ a₂ v₂ ∧
            ∀ n ∈ (siteActs st acts).nodes,
              contentIn (evalAll _ v₁ s₁) n.name = contentIn (evalAll _ v₂ s₂) n.name := by
  obtain ⟨v, wf, _, each⟩ := iteration_entries rules once checks stated into look run taken range
  intro y₁ y₂ z₁ z₂ fresh₁ fresh₂ low₁ high₁ zero₁ bound₁ low₂ high₂ zero₂ bound₂
  obtain ⟨w₁, _, _, from₁, enters₁, in₁⟩ := each y₁ z₁ fresh₁ low₁ high₁ zero₁ bound₁
  obtain ⟨w₂, _, _, from₂, enters₂, in₂⟩ := each y₂ z₂ fresh₂ low₂ high₂ zero₂ bound₂
  let m₁ : Entered src := ⟨p, start, launchedAt b y₁ n.root z₁, FromLaunch (siteActs st acts) b out, w₁, region⟩
  let m₂ : Entered src := ⟨p, start, launchedAt b y₂ n.root z₂, FromLaunch (siteActs st acts) b out, w₂, region⟩
  refine ⟨m₁, m₂, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro p₁ p₂ a₁ a₂ prior₁ prior₂ loops₁ loops₂ run₁ run₂ s₁ s₂ found₁ found₂
  obtain ⟨v₁, point₁, sub₁, kept₁⟩ := member_covered (m := m₁) rules once checks stated enters₁ run₁ found₁
  obtain ⟨v₂, point₂, sub₂, kept₂⟩ := member_covered (m := m₂) rules once checks stated enters₂ run₂ found₂
  exact ⟨v₁, v₂, point₁.measured.covered, point₂.measured.covered,
    members_share (m₁ := m₁) (m₂ := m₂) wf enters₁.measured.wf.wellFormed enters₂.measured.wf.wellFormed
      point₁.measured.wf.wellFormed point₂.measured.wf.wellFormed in₁ in₂ from₁ from₂ sub₁ sub₂ kept₁ kept₂⟩

#print axioms run_covered
#print axioms member_covered
#print axioms members_share
#print axioms iterations_share
#print axioms statement_entries
#print axioms iteration_entries

end Kernel.SiteSteps
