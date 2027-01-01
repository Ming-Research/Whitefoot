module

public import Whitefoot.DescribeProof.ReferentVersions.EntryKept
public import Whitefoot.DescribeProof.ReferentVersions.FrameRows
public import Whitefoot.DescribeProof.ReferentVersions.OwnWrites
public import Whitefoot.DescribeProof.ReferentVersions.Origins

/-!
# The row of an activation at its symbolic cuts (#2199)

The declaration of a function lists the regions its parameters are written
at (`EntryRegionsListed`), and every state of the function knows the
parameters by that declaration. So the row chapter 9 checks at the entry
node serves each state of the function, a loop header that no machine
stands at included (`FnRow.selected`). An activation keeps the arguments it
was given at both their names, the places of its parameters and the
separation of its written entries (`RowStart`), across acts and calls. A
write of the activation then only has to bring the value it writes
(`RowStart.support`).
-/

@[expose] public section


namespace Kernel.ReferentVersions

open StateProof DescribeProof DescribeProof.FormalsApart

/-! ## The row of a function -/

/-- The cut row of a function's body, checked at the function's entry. -/
def FnRow (R : Reader) (w : Witness R) (src : SourceProgram) (g : SourceFn) (body : Body R.BodyTy) : Prop :=
  ∃ i j fn b n o, w.nodeOf.node (entryOf g) = some (i, j) ∧ (R.bodies src)[i]? = some body ∧
    viewAt (R.functions src) (R.nodeStates src) w.views i j = some (fn, b, n, o) ∧
    (letI := R.bodyTypes src; o.sameRow fn.boundary.row body.row = true)

section Function

variable {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram} {env : Env} {start : EntryStart}
  {received : start.Formed} {g : SourceFn} {body : Body R.BodyTy}

theorem FnRow.unique {other : Body R.BodyTy} (one : FnRow R w src g body) (two : FnRow R w src g other) :
    other = body := by
  obtain ⟨i, j, _, _, _, _, node, code, _⟩ := one
  obtain ⟨i', j', _, _, _, _, node', code', _⟩ := two
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (node.symm.trans node'))
  exact Option.some.inj (code'.symm.trans code)

/-- The correspondence at the entry node alone, independent of a run. -/
def EntryRowsListed (w : Witness R) (src : SourceProgram) : Prop :=
  letI := R.bodyTypes src
  RegionReads.EntryRegionsListed (R.setting src) (R.cells src)
    ((R.source src).fns.filterMap fun g => ((R.stateParams src).entry g).map fun sig => (entryOf g, sig))
    w.nodeOf.node (R.bodies src) (R.functions src) (R.nodeStates src) w.views

/-- What a state on the way through a list of acts knows of the parameters. -/
theorem known_along_source
    (accepts : R.Accepts src) (reads : R.Reads src) (laws : StateLaws (R.setting src)) (hg : g ∈ (R.source src).fns)
    {p : SPt} {st : State (R.setting src)} {pre post : List (Act (R.setting src))}
    (listed : (p, some st, pre ++ post) ∈ (R.symbolic src).transfers (R.derives src)) (name : p.fn = g.name) :
    Extend.WF (st.applyAll pre) ∧ (st.applyAll pre).known = knownOf R src g := by
  obtain ⟨wf, good⟩ := KnownReferents.good_along (G := KnownReferents.sourceFixes (R.stateParams src)) accepts
    reads laws (KnownReferents.source_sound accepts reads laws)
    (KnownReferents.source_walks R src accepts reads laws) hg p st (pre ++ post) pre post listed name rfl
  exact ⟨wf, good.known⟩

theorem known_along_static (h : StaticPremises w permits src env start received) (hg : g ∈ (R.source src).fns)
    {p : SPt} {st : State (R.setting src)} {pre post : List (Act (R.setting src))}
    (listed : (p, some st, pre ++ post) ∈ (R.symbolic src).transfers (R.derives src)) (name : p.fn = g.name) :
    Extend.WF (st.applyAll pre) ∧ (st.applyAll pre).known = knownOf R src g :=
  known_along_source h.accepts h.reads h.laws hg listed name

theorem known_along (h : DescribePremises w permits src env start received) (hg : g ∈ (R.source src).fns)
    {p : SPt} {st : State (R.setting src)} {pre post : List (Act (R.setting src))}
    (listed : (p, some st, pre ++ post) ∈ (R.symbolic src).transfers (R.derives src)) (name : p.fn = g.name) :
    Extend.WF (st.applyAll pre) ∧ (st.applyAll pre).known = knownOf R src g :=
  known_along_static h.static hg listed name

/-- The parameter of the declaration whose referent a transfer prefix has the
version of, with the type the source fixes for it. -/
theorem referent_fixed_source
    (accepts : R.Accepts src) (reads : R.Reads src) (laws : StateLaws (R.setting src))
    (hg : g ∈ (R.source src).fns) {p : SPt} {st : State (R.setting src)} {pre post : List (Act (R.setting src))}
    (listed : (p, some st, pre ++ post) ∈ (R.symbolic src).transfers (R.derives src)) (name : p.fn = g.name)
    {r ver : String} {d : FormalReads} {ty : (R.setting src).Ty}
    (formal : (st.applyAll pre).formal? r = some d) (root : (st.applyAll pre).rootVer r = some ver)
    (type : (st.applyAll pre).tyOf ver = some ty) :
    ∃ sig x xty, (R.stateParams src).entry g = some sig ∧ (x, xty, true) ∈ sig.params ∧
      (R.setting src).referent xty = some ty ∧ d = formalReads (R.setting src) sig x ∧
      ∀ rootTy pageTy, RootTypes.MapGiven (R.params src) (R.stateParams src) (R.source src) g rootTy pageTy →
        rootTy x = some xty := by
  obtain ⟨wf, known⟩ := known_along_source accepts reads laws hg listed name
  have mem := formal
  rw [KnownReferents.formal_known wf, known] at mem
  have mem := StateProof.mem_of_lookup _ mem
  obtain ⟨sig, entry, _⟩ := reads.entry g hg
  have formed := EntryRows.entry_formed accepts reads hg entry
  have names := KnownReferents.known_param reads hg entry formed _ mem
  have here : knownOf R src g = (entryRoots (R.setting src) sig).known :=
    (KnownReferents.source_entry reads hg entry).known
  rw [here] at mem
  obtain ⟨x, xty, rty, param, referent, rfl⟩ := EntryArguments.known_param formed mem
  obtain ⟨_, typed⟩ := (RootTypes.coded R src accepts reads laws hg).along p st _ pre post listed name rfl
  have want := typed r ty (RootTypes.rootTyOf_some root type)
  obtain ⟨t, fixed, refers⟩ := want.referent x (List.mem_append_left _ names.1) names.2
  obtain ⟨rootTy, pageTy, map⟩ := RootTypes.map_read reads hg
  have one : rootTy x = some t := fixed rootTy pageTy map.toMapGiven
  obtain ⟨u, given, two⟩ := map.given (some xty, rootTy x) (by
    unfold typeEquations
    refine List.mem_append_left _ (List.mem_append_left _ (List.mem_map.2 ⟨(x, xty, true), ?_, rfl⟩))
    rw [entry]
    exact param)
  have given : some xty = some u := given
  have two : rootTy x = some u := two
  obtain rfl : t = xty := Option.some.inj ((one.symm.trans two).trans given.symm)
  obtain rfl : ty = rty := Option.some.inj (refers.symm.trans referent)
  exact ⟨sig, x, _, entry, param, referent, rfl, fixed⟩

theorem referent_fixed (h : StaticPremises w permits src env start received)
    (hg : g ∈ (R.source src).fns) {p : SPt} {st : State (R.setting src)} {pre post : List (Act (R.setting src))}
    (listed : (p, some st, pre ++ post) ∈ (R.symbolic src).transfers (R.derives src)) (name : p.fn = g.name)
    {r ver : String} {d : FormalReads} {ty : (R.setting src).Ty}
    (formal : (st.applyAll pre).formal? r = some d) (root : (st.applyAll pre).rootVer r = some ver)
    (type : (st.applyAll pre).tyOf ver = some ty) :
    ∃ sig x xty, (R.stateParams src).entry g = some sig ∧ (x, xty, true) ∈ sig.params ∧
      (R.setting src).referent xty = some ty ∧ d = formalReads (R.setting src) sig x ∧
      ∀ rootTy pageTy, RootTypes.MapGiven (R.params src) (R.stateParams src) (R.source src) g rootTy pageTy →
        rootTy x = some xty :=
  referent_fixed_source h.accepts h.reads h.laws hg listed name formal root type

/-- Read the entry declaration at the referent type of a transfer prefix. -/
theorem listed_at_entry_of_regions
    (accepts : R.Accepts src) (reads : R.Reads src) (laws : StateLaws (R.setting src))
    (ends : RegionReads.AllSelectionsEnd (R.setting src) ((R.symbolic src).transfers (R.derives src)))
    (entries : EntryRowsListed w src)
    (hg : g ∈ (R.source src).fns) {p : SPt} {st : State (R.setting src)} {pre post : List (Act (R.setting src))}
    (listed : (p, some st, pre ++ post) ∈ (R.symbolic src).transfers (R.derives src)) (name : p.fn = g.name)
    {i j : Nat} {fn : Fn R.BodyTy R.Clause} {b : BodyView R.BodyTy} {n : Nat} {o : OverlapAt R.BodyTy}
    (node : w.nodeOf.node (entryOf g) = some (i, j)) (code : (R.bodies src)[i]? = some body)
    (view : viewAt (R.functions src) (R.nodeStates src) w.views i j = some (fn, b, n, o))
    {r ver : String} {d : FormalReads} {ty : (R.setting src).Ty}
    (formal : (st.applyAll pre).formal? r = some d) (root : (st.applyAll pre).rootVer r = some ver)
    (type : (st.applyAll pre).tyOf ver = some ty) :
    letI := R.bodyTypes src
    ∃ t, (d.parameter, t, BindMode.ref) ∈ body.params ∧ RegionReads.EntryListed (R.setting src) (R.cells src) fn.boundary o d ty t := by
  letI := R.bodyTypes src
  obtain ⟨sig, x, t, entry, param, referent, rfl, _⟩ := referent_fixed_source accepts reads laws hg listed name formal root type
  obtain ⟨_, member, region'⟩ := entries (entryOf g) sig
    (List.mem_filterMap.2 ⟨g, hg, by simp only [entry, Option.map_some]⟩) i j node body fn b n o code view
    x t ty param referent (ends p st pre post listed r _ formal)
  exact ⟨_, member, region'⟩

theorem listed_at_entry (h : StaticPremises w permits src env start received)
    (hg : g ∈ (R.source src).fns) {p : SPt} {st : State (R.setting src)} {pre post : List (Act (R.setting src))}
    (listed : (p, some st, pre ++ post) ∈ (R.symbolic src).transfers (R.derives src)) (name : p.fn = g.name)
    {i j : Nat} {fn : Fn R.BodyTy R.Clause} {b : BodyView R.BodyTy} {n : Nat} {o : OverlapAt R.BodyTy}
    (node : w.nodeOf.node (entryOf g) = some (i, j)) (code : (R.bodies src)[i]? = some body)
    (view : viewAt (R.functions src) (R.nodeStates src) w.views i j = some (fn, b, n, o))
    {r ver : String} {d : FormalReads} {ty : (R.setting src).Ty}
    (formal : (st.applyAll pre).formal? r = some d) (root : (st.applyAll pre).rootVer r = some ver)
    (type : (st.applyAll pre).tyOf ver = some ty) :
    letI := R.bodyTypes src
    ∃ t, (d.parameter, t, BindMode.ref) ∈ body.params ∧ RegionReads.EntryListed (R.setting src) (R.cells src) fn.boundary o d ty t :=
  listed_at_entry_of_regions h.accepts h.reads h.laws h.ends h.entries hg listed name node code view formal root type

/-- The type ownership declares a parameter with is the one of its referent. -/
theorem owned_referent (h : DescribePremises w permits src env start received)
    (free : RaceFreeRuns (R.started src start received) env) (row : FnRow R w src g body)
    (hg : g ∈ (R.source src).fns) {p : SPt} {st : State (R.setting src)} {pre post : List (Act (R.setting src))}
    (listed : (p, some st, pre ++ post) ∈ (R.symbolic src).transfers (R.derives src)) (name : p.fn = g.name)
    {r ver : String} {d : FormalReads} {ty : (R.setting src).Ty} {b : R.BodyTy}
    (formal : (st.applyAll pre).formal? r = some d) (root : (st.applyAll pre).rootVer r = some ver)
    (type : (st.applyAll pre).tyOf ver = some ty) (param : (d.parameter, b, BindMode.ref) ∈ body.params) :
    R.ownType src ty = some b := by
  letI := R.bodyTypes src
  obtain ⟨i, j, _, _, _, _, node, code, _⟩ := row
  obtain ⟨sig, x, xty, _, _, referent, rfl, fixed⟩ := referent_fixed h.static hg listed name formal root type
  obtain ⟨rootTy, pageTy, pages, given, each⟩ :=
    h.bindings g hg (entryOf g) i j body (Formed.entry_point g).1 node code
  have own : ((R.setting src).referent xty).bind (R.ownType src) = some b :=
    each x xty b .ref (fixed rootTy pageTy ⟨pages, given⟩)
      (StructuralRow.param_decl (boundNames_nodup (h.ownership.realizes free h.unlaunched).2.1 (List.mem_of_getElem? code)) param)
  rw [referent] at own
  exact own

/-- Each written region of a state of the function is under an entry of the
row checked at the function's entry. The type a state has for a referent is
the one the declaration gives, since the source fixes it. -/
theorem FnRow.selected_of_regions (row : FnRow R w src g body)
    (accepts : R.Accepts src) (reads : R.Reads src) (laws : StateLaws (R.setting src))
    (ends : RegionReads.AllSelectionsEnd (R.setting src) ((R.symbolic src).transfers (R.derives src)))
    (entries : EntryRowsListed w src)
    (hg : g ∈ (R.source src).fns) {p : SPt} {st : State (R.setting src)} {pre post : List (Act (R.setting src))}
    (listed : (p, some st, pre ++ post) ∈ (R.symbolic src).transfers (R.derives src)) (name : p.fn = g.name) :
    RowsSelected (R.setting src) (st.applyAll pre) body.row := by
  letI := R.bodyTypes src
  obtain ⟨i, j, fn, b, n, o, node, code, view, same⟩ := row
  intro r d ver ty formal root type region member _ _ _ held eval
  obtain ⟨_, _, region'⟩ := listed_at_entry_of_regions accepts reads laws ends entries hg listed name node code view formal root type
  exact signature_entry same region' held member eval

theorem FnRow.selected_static (row : FnRow R w src g body) (h : StaticPremises w permits src env start received)
    (hg : g ∈ (R.source src).fns) {p : SPt} {st : State (R.setting src)} {pre post : List (Act (R.setting src))}
    (listed : (p, some st, pre ++ post) ∈ (R.symbolic src).transfers (R.derives src)) (name : p.fn = g.name) :
    RowsSelected (R.setting src) (st.applyAll pre) body.row :=
  row.selected_of_regions h.accepts h.reads h.laws h.ends h.entries hg listed name

/-- The entry of the row for one written region at any positions, with the way it goes in
the type of an ordinary parameter. -/
theorem FnRow.written_routes (row : FnRow R w src g body) (h : StaticPremises w permits src env start received)
    (hg : g ∈ (R.source src).fns) {p : SPt} {st : State (R.setting src)} {pre post : List (Act (R.setting src))}
    (listed : (p, some st, pre ++ post) ∈ (R.symbolic src).transfers (R.derives src)) (name : p.fn = g.name)
    {r ver : String} {d : FormalReads} {ty : (R.setting src).Ty}
    (formal : (st.applyAll pre).formal? r = some d) (root : (st.applyAll pre).rootVer r = some ver)
    (type : (st.applyAll pre).tyOf ver = some ty) {region : RowRegion} (member : region ∈ d.writes)
    {store : Store} {z : Place} {c : Held} (held : captureTyped (R.setting src) ty d.mode store z c = true)
    (eval : Term → Option Int) :
    ∃ t, (d.parameter, t, BindMode.ref) ∈ body.params ∧
      ∃ e ∈ body.row, e.cat = .writes ∧ e.path.param = d.parameter ∧
        CutSelects (R.setting src) ty c (region.region eval) e.path ∧
        CutSelects (R.setting src) ty c (region.reached.region eval) e.path ∧
        (d.mode = none →
          RegionReads.Seen (R.setting src) (R.cells src) (RegionReads.Shaped (R.cells src)) (fun _ => some 0) (fun _ => 0)
            ty (region.region eval) (e.path.steps.map (RowStep.toStepR (Ty := R.BodyTy))) ∧
          ∃ ts, RegionReads.PathTyped (R.cells src) t ts ∧ e.path.steps.map (RowStep.toStepR (Ty := R.BodyTy)) <+: ts) := by
  letI := R.bodyTypes src
  obtain ⟨i, j, fn, b, n, o, node, code, view, same⟩ := row
  obtain ⟨t, param, region'⟩ := listed_at_entry h hg listed name node code view formal root type
  obtain ⟨e, mem, cat, named, cut, reached, route⟩ := signature_route same region' held member eval
  refine ⟨t, param, e, mem, cat, named, cut, reached, fun mode => ?_⟩
  obtain ⟨seen, ts, typed, pre, _⟩ := route mode
  exact ⟨seen, ts, typed, pre⟩

/-- The entry of the row for one written region, with the way it goes in the type of an
ordinary parameter. -/
theorem FnRow.written_route (row : FnRow R w src g body) (h : StaticPremises w permits src env start received)
    (hg : g ∈ (R.source src).fns) {p : SPt} {st : State (R.setting src)} {pre post : List (Act (R.setting src))}
    (listed : (p, some st, pre ++ post) ∈ (R.symbolic src).transfers (R.derives src)) (name : p.fn = g.name)
    {r ver : String} {d : FormalReads} {ty : (R.setting src).Ty}
    (formal : (st.applyAll pre).formal? r = some d) (root : (st.applyAll pre).rootVer r = some ver)
    (type : (st.applyAll pre).tyOf ver = some ty) {region : RowRegion} (member : region ∈ d.writes)
    {store : Store} {z : Place} {c : Held} (held : captureTyped (R.setting src) ty d.mode store z c = true) :
    ∃ e ∈ body.row, e.cat = .writes ∧ e.path.param = d.parameter ∧
      CutSelects (R.setting src) ty c (region.region fun _ => none) e.path ∧
      (d.mode = none → ∃ t, (d.parameter, t, BindMode.ref) ∈ body.params ∧
        RegionReads.Seen (R.setting src) (R.cells src) (RegionReads.Shaped (R.cells src)) (fun _ => some 0) (fun _ => 0) ty
          (region.region fun _ => none) (e.path.steps.map (RowStep.toStepR (Ty := R.BodyTy))) ∧
        ∃ ts, RegionReads.PathTyped (R.cells src) t ts ∧ e.path.steps.map (RowStep.toStepR (Ty := R.BodyTy)) <+: ts) := by
  obtain ⟨t, param, e, mem, cat, named, cut, _, route⟩ :=
    row.written_routes h hg listed name formal root type member held fun _ => none
  exact ⟨e, mem, cat, named, cut, fun mode => ⟨t, param, route mode⟩⟩

theorem FnRow.selected (row : FnRow R w src g body) (h : DescribePremises w permits src env start received)
    (hg : g ∈ (R.source src).fns) {p : SPt} {st : State (R.setting src)} {pre post : List (Act (R.setting src))}
    (listed : (p, some st, pre ++ post) ∈ (R.symbolic src).transfers (R.derives src)) (name : p.fn = g.name) :
    RowsSelected (R.setting src) (st.applyAll pre) body.row :=
  row.selected_static h.static hg listed name

end Function

/-! ## Where a list of acts begins -/

/-- What an activation holds of its parameters at an arrival: the copies
chapter 9 compares are the captures the state reads, the state's roots are
apart, the places its row writes under different parameters are, and no write under one
parameter lies strictly above an element another was given. -/
structure RowStart {σ : StateSetting} {α : Type} (known : List (String × FormalReads)) (body : Body α) (act : ActId)
    (st : State σ) (a : ArrivalAt σ) : Prop where
  wf : Extend.WF st
  knows : st.known = known
  entries : HasEntries known st
  saved : ∀ r d, known.lookup r = some d →
    a.entry.root? (.binding act (entryName d.parameter)) = a.capture d
  separate : Separate st a
  apart : ParameterWritesApart a.entry body act
  elements : ElementsKept a.entry body act

section Start

variable {σ : StateSetting} {α : Type} {known : List (String × FormalReads)} {body : Body α} {act : ActId}
  {st : State σ} {a b : ArrivalAt σ}

theorem RowStart.formal (S : RowStart known body act st a) {r : String} {d : FormalReads}
    (formal : st.formal? r = some d) : known.lookup r = some d := by
  rw [KnownReferents.formal_known S.wf, S.knows] at formal
  exact formal

/-- Another arrival in the same state that keeps the entry store and the
places holds the same of the parameters. -/
theorem RowStart.moved (S : RowStart known body act st a) (entry : b.entry = a.entry) (place : b.place = a.place) :
    RowStart known body act st b := by
  refine ⟨S.wf, S.knows, S.entries, fun r d found => ?_, S.separate.along (.refl st) place, by
    rw [entry]
    exact S.apart, by
    rw [entry]
    exact S.elements⟩
  unfold ArrivalAt.capture
  rw [entry, place]
  exact S.saved r d found

theorem RowStart.acts (S : RowStart known body act st a) (laws : StateLaws σ) {acts : List (Act σ)}
    {prior out : SValuation → Prop} (formed : st.actsFormed acts = true) (after : (st.applyAll acts).known = known)
    (taken : ActsTaken σ st acts a b prior out) (some_ : ∃ v, out v) :
    RowStart known body act (st.applyAll acts) b := by
  obtain ⟨_, entry, place⟩ := unplaced_kept taken some_
  refine ⟨RootTypes.applyAll_wf laws S.wf formed, after, S.entries.kept (RootTypes.keeps_acts laws S.wf formed).nodes,
    fun r d found => ?_, (acts_apart laws taken S.wf.wellFormed formed some_).2 S.separate, by
      rw [entry]
      exact S.apart, by
      rw [entry]
      exact S.elements⟩
  unfold ArrivalAt.capture
  rw [entry, place _ (unplaced_entries laws S.wf formed S.entries _ (StateProof.mem_of_lookup _ found))]
  exact S.saved r d found

theorem RowStart.called (S : RowStart known body act st a) (laws : StateLaws σ) {info : CallInfo σ}
    (formed : info.formedIn st = true) (entry : b.entry = a.entry) (place : b.place = a.place) :
    RowStart known body act (callContinuation σ st info) b := by
  have grown := Extend.callContinuation_wf laws S.wf formed
  have from_ := RootsMade.call_from laws S.wf.wellFormed formed
  have M := S.moved entry place
  exact ⟨grown.2, from_.known.trans S.knows, S.entries.kept grown.1.kept, M.saved, S.separate.along from_ place,
    M.apart, M.elements⟩

/-- The comparisons of a write and of a call made at this state. -/
theorem RowStart.rows (S : RowStart known body act st a) (laws : StateLaws σ)
    (selected : RowsSelected σ st body.row) {v : SValuation} (cover : CoversUnder σ st a v)
    (rooted : st.formalsRooted = true) : CutRows st a a.entry body act ∧ ReachedRows st a body :=
  selected.at_cut laws cover rooted fun r d formal => S.saved r d (S.formal formal)

theorem RowStart.support (S : RowStart known body act st a) (laws : StateLaws σ) {acts : List (Act σ)}
    {prior : SValuation → Prop} (formed : st.actsFormed acts = true)
    (along : ∀ pre post, acts = pre ++ post →
      (st.applyAll pre).known = known ∧ RowsSelected σ (st.applyAll pre) body.row)
    (fills : FillsAt st acts a prior) : ActsSupport body.row act st acts a prior := by
  refine ⟨S.separate, α, body, a.entry, rfl, S.apart, ?_⟩
  intro pre action post eq writes c d inputs taken x batch given fresh cover _ one _ _
  have filled := fills pre action post eq writes c d inputs taken x batch given fresh cover one
  obtain ⟨stays, selected⟩ := along pre (action :: post) eq
  rw [eq, FormsProof.actsFormed_append, Bool.and_eq_true] at formed
  have ready := (Bool.and_eq_true_iff.mp (show (action.formedIn (st.applyAll pre) &&
    ((st.applyAll pre).perform action).actsFormed post) = true from formed.2)).1
  have rooted : (st.applyAll pre).formalsRooted = true := by
    cases action with
    | write =>
      simp only [Act.formedIn, Bool.and_eq_true] at ready
      exact ready.2
    | through =>
      simp only [Act.formedIn, Bool.and_eq_true] at ready
      exact ready.1.2
    | _ => cases writes
  obtain ⟨_, entry, _⟩ := unplaced_kept taken ⟨x, given⟩
  have rows := ((S.acts laws formed.1 stays taken ⟨x, given⟩).rows laws selected cover rooted).1
  rw [entry] at rows
  exact ⟨rows, filled⟩

end Start

/-! ## The starts of an activation -/

section Source

variable {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram} {env : Env} {start : EntryStart}
  {received : start.Formed} {m : Machine SourcePt} {prior : List (Machine SourcePt)} {s : StrandId} {act : ActId}
  {p : SPt} {a : ArrivalAt (R.setting src)} {inputs : SValuation → Prop} {g : SourceFn}

/-- Use the entry copies and separation of the installation found on
this trace. All four facts refer to the same store and reading activation. -/
theorem traced_start_of_entry (know : RunsKnown R src) (accepts : R.Accepts src)
    (ex : Execution (R.started src start received) env (m :: prior))
    {ms : List (Machine SourcePt)} (trace : R.Traced src s act ms p a inputs) (within : ms <:+ m :: prior)
    (hg : g ∈ (R.source src).fns) (name : p.fn = g.name)
    (installed : ∀ m0 prior0 f e, BeganWith R src s act (m :: prior) p a m0 prior0 f e →
      ∃ body, FnRow R w src g body ∧ EntryRecords.OutsideRefs m0.store act ∧
        ParameterWritesApart m0.store body act ∧ ElementsKept m0.store body act ∧
        ∀ r d, (knownOf R src g).lookup r = some d → m0.store.root? (.binding act (entryName d.parameter)) =
          m0.store.root? (.binding act d.parameter)) :
    ∃ body, FnRow R w src g body ∧ ∀ st, R.stateAt src p = some st → RowStart (knownOf R src g) body act st a := by
  obtain ⟨⟨m0, prior0, f, e, began⟩, places⟩ := traced_places know accepts ex trace within
  obtain ⟨body, row, outside, apart, elements, saved⟩ := installed m0 prior0 f e began
  rw [← began.entry] at outside apart elements
  refine ⟨body, row, fun st state => ?_⟩
  obtain ⟨wf, known⟩ := known_state accepts know.reads know.laws state hg name
  refine ⟨wf, known, entries_there accepts know.reads know.laws state g hg name,
    ?_, traced_apart know trace outside st state, apart, elements⟩
  intro r d found
  unfold ArrivalAt.capture
  rw [places g hg name _ (StateProof.mem_of_lookup _ found), began.entry]
  exact saved r d found

theorem traced_start (h : DescribePremises w permits src env start received) (covered : RunsCovered)
    (free : RaceFreeRuns (R.started src start received) env) (so : DescribedSoFar (R := R) src env start received m prior)
    {ms : List (Machine SourcePt)} (trace : R.Traced src s act ms p a inputs) (within : ms <:+ m :: prior)
    (hg : g ∈ (R.source src).fns) (name : p.fn = g.name) :
    ∃ body, FnRow R w src g body ∧ ∀ st, R.stateAt src p = some st → RowStart (knownOf R src g) body act st a := by
  letI := R.bodyTypes src
  have know := runsKnown covered acceptedCodeFormed h.static
  apply traced_start_of_entry know h.accepts so.execution trace within hg name
  intro m0 prior0 f e began
  obtain ⟨point, own, reach, i, j, body, fn, b, n, o, K, saved⟩ := began_row h covered free so began hg name
  obtain ⟨_, ⟨apart, elements⟩, same⟩ := frame_rows h free reach began.ready K
  have so0 : DescribedSoFar (R := R) src env start received m0 prior0 := by
    rcases List.suffix_cons_iff.1 began.sub with eq | sub
    · obtain ⟨rfl, rfl⟩ := List.cons.inj eq
      exact so
    · exact soFar_before so sub
  have outside := EntryRecords.reading_outside (h.lands free so0.execution)
    (EntryRows.noTransfer_before (h.lands free so0.execution) covered so0) so0.execution began.ready
  rw [began.read, began.act_] at outside
  rw [own] at apart elements
  have node : w.nodeOf.node (entryOf g) = some (i, j) := by
    rw [← point]
    exact K.node
  exact ⟨body, ⟨i, j, fn, b, n, o, node, K.code, K.view, same⟩, outside, apart, elements, saved⟩

theorem standing_start (h : DescribePremises w permits src env start received) (covered : RunsCovered)
    (free : RaceFreeRuns (R.started src start received) env) (so : DescribedSoFar (R := R) src env start received m prior)
    (stands : R.Standing src m prior s act p a inputs) (hg : g ∈ (R.source src).fns) (name : p.fn = g.name) :
    ∃ body, FnRow R w src g body ∧ ∀ st, R.stateAt src p = some st → RowStart (knownOf R src g) body act st a := by
  obtain ⟨a0, trace, moved⟩ := stands
  obtain ⟨body, row, begins⟩ := traced_start h covered free so trace (List.suffix_refl _) hg name
  refine ⟨body, row, fun st state => ?_⟩
  rcases moved with rfl | ⟨_, _, _, _, _, settles, _⟩
  · exact begins st state
  · exact (begins st state).moved settles.1 settles.2.1

/-- Both origins of a transfer keep the activation's row: the call a row
evaluates in place writes no place and moves no parameter. -/
theorem origin_start (h : DescribePremises w permits src env start received) (covered : RunsCovered)
    (free : RaceFreeRuns (R.started src start received) env) (so : DescribedSoFar (R := R) src env start received m prior)
    {st : State (R.setting src)} (origin : Origin R src m prior s act p st a inputs) (some_ : ∃ v, inputs v)
    (hg : g ∈ (R.source src).fns) (name : p.fn = g.name) :
    ∃ body, FnRow R w src g body ∧ RowStart (knownOf R src g) body act st a := by
  rcases origin with ⟨state, stands⟩ | ⟨f, rfl, rfl, edge⟩
  · obtain ⟨body, row, begins⟩ := standing_start h covered free so stands hg name
    exact ⟨body, row, begins st state⟩
  cases edge with
  | point _ _ state stands =>
    obtain ⟨body, row, begins⟩ := standing_start h covered free so stands hg name
    exact ⟨body, row, begins st state⟩
  | called q before after info S held args a1 targs own r into state stands taken =>
    obtain ⟨body, row, begins⟩ := standing_start h covered free so stands hg name
    obtain ⟨edge, formed, call⟩ := call_transfer h.accepts h.reads into state
    obtain ⟨_, ⟨v, given, _⟩, _⟩ := some_
    have known := (known_along (post := []) h hg (by rw [List.append_nil]; exact edge) name).2
    exact ⟨body, row, ((begins S state).acts h.laws formed known taken ⟨v, given⟩).called h.laws call rfl rfl⟩

/-- The written values are all that is left to show of a listed transfer
from either origin. -/
theorem listed_support (h : DescribePremises w permits src env start received) {body : Body R.BodyTy}
    (row : FnRow R w src g body) {st : State (R.setting src)} (S : RowStart (knownOf R src g) body act st a)
    (hg : g ∈ (R.source src).fns) (name : p.fn = g.name) {acts : List (Act (R.setting src))}
    (listed : (p, some st, acts) ∈ (R.symbolic src).transfers (R.derives src))
    (fills : FillsAt st acts a inputs) : ActsSupport body.row act st acts a inputs :=
  S.support h.laws (transfers_formed R src h.accepts h.reads _ _ _ listed) (fun pre post eq => by
    rw [eq] at listed
    exact ⟨(known_along h hg listed name).2, row.selected h hg listed name⟩) fills

end Source

end Kernel.ReferentVersions
