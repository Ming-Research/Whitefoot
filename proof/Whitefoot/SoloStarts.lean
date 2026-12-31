module

import all Init.Data.String.Defs
public import Whitefoot.SiteWithdrawal
public import Whitefoot.QuotientRows
public import Whitefoot.SoloArgumentNames
public import Whitefoot.DescribeProof.Returns.Signature
public import Whitefoot.DescribeProof.InPlaceCalls
public import Whitefoot.DescribeProof.CallEdges
public import Whitefoot.DescribeProof.StartEdges
public import Whitefoot.DescribeProof.Forms.Coded
public import Whitefoot.StateProof.Call
public import Whitefoot.StateProof.CallWrites
public import Whitefoot.StateProof.Extend
public import Whitefoot.StateProof.ReadMap

/-! # Started calls in a solo member [WAIT-3, PAR-1]

A start's argument list survives withholding unchanged. Recover the
source edge that produced it to rule out a row in that list. -/

@[expose] public section


namespace Kernel.SiteWithdrawal

open DescribeProof.Formed

private theorem built {σ : StateSetting} (prm : RowParams) (sp : SourceStateParams σ)
    (src : Source) (f : SourceFn) (settled : List (SPt × HeaderInfo))
    {p : SPt} {acts : List (Act σ)} {info : CallInfo σ}
    (listed : (p, acts, info) ∈ (buildFn prm sp src f settled).starts) :
    ArgumentActs acts := by
  obtain ⟨e, live, _, started⟩ := DescribeProof.CallEdges.starts_edge listed
  obtain ⟨caller, rd, fuel, t, launch, result, site, h⟩ :=
    (start_edge (live_at prm sp src f live).1 started).read
  unfold startCall at h
  obtain ⟨⟨g, args⟩, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨decl, _, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨before, call⟩, made, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  unfold callInfoOf at made
  exact (call_evaluates (atoms_evaluate rd fuel) made).1

private theorem site_arguments (prm : RowParams) (src : Source) (f : SourceFn)
    {p : SPt} {acts : List (Act (siteStateSetting src))} {info : CallInfo (siteStateSetting src)}
    (listed : (p, acts, info) ∈ (siteSym prm src f).starts) : ArgumentActs acts := by
  let sp := siteStateParams src prm
  have same : ∃ hs, (siteSym prm src f).starts = (buildFn prm sp src f hs).starts := by
    change ∃ hs, (settledFn prm sp src (stepBound f) f).starts = (buildFn prm sp src f hs).starts
    unfold settledFn
    dsimp only
    split
    · exact ⟨[], rfl⟩
    · split
      · exact ⟨_, rfl⟩
      · exact ⟨[], rfl⟩
  obtain ⟨hs, eq⟩ := same
  rw [eq] at listed
  exact built prm sp src f hs listed

theorem atomic_site (prm : RowParams) (src : Source) (f : SourceFn) :
    AtomicStarts (siteSym prm src f) := by
  intro p acts info listed n r args ty mem
  have impossible : false = true := site_arguments prm src f listed (.row n r args ty) mem
  cases impossible

private theorem enter_starts {src : Source} (fn : String) (c : SrcCode (siteStateSetting src))
    (m : SoloMember) : (enterAlone src fn c m).starts = c.starts := by
  have original : (m.code fn c).starts = c.starts := by
    cases m with
    | iteration => rfl
    | statement => simp only [SoloMember.code]; split <;> rfl
  refine SoloTable.enterAlone_cases (fun k => k.starts = c.starts) original fun d => ?_
  unfold SrcCode.without
  split <;> exact original

private theorem solo_starts (prm : RowParams) (src : Source) (f : SourceFn) (path : List SoloMember) :
    (soloCode prm src f path).starts = (siteSym prm src f).starts := by
  have keep (ms : List SoloMember) (c : SrcCode (siteStateSetting src)) :
      (ms.foldl (enterAlone src f.name) c).starts = c.starts := by
    induction ms generalizing c with
    | nil => rfl
    | cons m rest ih => rw [List.foldl_cons, ih, enter_starts]
  exact keep path (siteSym prm src f)

theorem atomic_solo (prm : RowParams) (src : Source) (f : SourceFn) (path : List SoloMember) :
    AtomicStarts (soloCode prm src f path) := by
  unfold AtomicStarts
  rw [solo_starts]
  exact atomic_site prm src f

theorem stable_solo (prm : RowParams) (src : Source) (f : SourceFn) (path : List SoloMember)
    (m : SoloMember) :
    let c := soloCode prm src f path
    let more := m.refuses src f.name c (m.withheld src f.name c)
    more.rows = [] ∧ more.calls = [] :=
  stable_of_atoms m f.name _ (atomic_solo prm src f path)

#print axioms stable_solo

private theorem projected_formed {σ : StateSetting} {st : State σ} {info : CallInfo σ}
    (formed : info.formedIn st = true) : info.withoutPosts.formedIn st = true := by
  simp only [CallInfo.formedIn, Bool.and_eq_true] at formed ⊢
  refine ⟨?_, ?_, formed.2.2⟩
  · have args := formed.1
    simp only [CallInfo.withoutPosts, CallInfo.argumentsFormed, Bool.and_eq_true] at args ⊢
    obtain ⟨⟨⟨⟨⟨⟨before, _⟩, site⟩, fresh⟩, own⟩, aliases⟩, nodes⟩ := args
    exact ⟨⟨⟨⟨⟨⟨before, rfl⟩, site⟩, fresh⟩, own⟩, aliases⟩, nodes⟩
  · unfold CallInfo.clausesFormed
    rw [Bool.and_eq_true]
    refine ⟨rfl, List.all_eq_true.mpr ?_⟩
    rintro ⟨x, c, k⟩ member
    have none := info.withoutPosts_carried
    unfold CallInfo.carriedPosts at none
    rw [List.map_eq_nil_iff, List.filter_eq_nil_iff] at none
    have absent : ¬ (k == PlaceKind.postcondition) = true := none _ member
    simp only [bne, Bool.eq_false_iff.mpr absent, Bool.not_false, Bool.true_or]

/-- Compare the arguments in the projected signature. The row, operands
and writes are unchanged. No read of a dropped clause is needed. -/
theorem return_without_posts {σ : StateSetting} {st : State σ} {info : CallInfo σ}
    {a b : ArrivalAt σ} {v : SValuation} {args : List (RootEntry σ.toRelSetting)}
    {result : RootEntry σ.toRelSetting} (laws : StateLaws σ) (wf : st.WellFormed = true)
    (formed : info.formedIn st = true) (cover : CoversUnder σ st a v)
    (returned : CallReturned σ st info.withoutPosts v a b args result)
    (passed : ReturnArgs σ st info v args) (typed : ResultEntry σ info result) :
    ∃ w, CoversUnder σ (callContinuation σ st info.withoutPosts) b w ∧ KeepsInputs st v w ∧
      contentIn (evalAll σ w (callContinuation σ st info.withoutPosts)) info.result = some result.held ∧
      CallInputs st info b w := by
  refine StateProof.callContinuationCovered_of readMapMeans callWritesCovered
    (StateProof.callReadMapAgrees_of transfersExtend tableReads)
    σ st info.withoutPosts a b v args result laws wf (projected_formed formed) cover returned
    passed typed ?_ ?_
  · intro e member
    change e ∈ ([] : List Ensures) at member
    cases member
  · intro s member
    rw [info.withoutPosts_carried] at member
    cases member

#print axioms return_without_posts

private theorem carried_kind (σ : StateSetting) (x : String) (k : PlaceKind)
    (ps : List (String × σ.Carried × PlaceKind)) :
    ps.filterMap (carriedAt σ x k) =
      (ps.filter (·.2.2 == k)).filterMap (carriedAt σ x k) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    by_cases h : (p.2.2 == k) = true
    · rw [List.filter_cons_of_pos (p := fun q : String × σ.Carried × PlaceKind => q.2.2 == k) h, List.filterMap_cons, List.filterMap_cons, ih]
    · have none : carriedAt σ x k p = none := by
        unfold carriedAt
        split
        · rename_i both
          exact (h ((Bool.and_eq_true _ _).mp both).2).elim
        · rfl
      rw [List.filter_cons_of_neg (p := fun q : String × σ.Carried × PlaceKind => q.2.2 == k) h, List.filterMap_cons, none]
      exact ih

/-- The written guarantees and the result and written-referent invariants
disappear together. All arguments used to interpret requirements stay. -/
theorem retained_formal {σ : StateSetting} (info : CallInfo σ) (x : String) :
    formalReads σ info.withoutPosts.sig x =
      { formalReads σ info.sig x with postconditions := [] } := by
  have req : (formalReads σ info.withoutPosts.sig x).requirements =
      (formalReads σ info.sig x).requirements := by
    rw [formalReads_requirements, formalReads_requirements]
    unfold clauseReads
    simp only [CallInfo.sig]
    rw [carried_kind σ x .requirement (invariantPositions σ.toRelSetting info.withoutPosts.ctx),
      info.withoutPosts_requirements, ← carried_kind]
    rfl
  have post : (formalReads σ info.withoutPosts.sig x).postconditions = [] := by
    have gone := info.withoutPosts_carried
    unfold CallInfo.carriedPosts at gone
    rw [List.map_eq_nil_iff] at gone
    rw [formalReads_postconditions]
    unfold clauseReads
    simp only [CallInfo.sig]
    rw [carried_kind, gone]
    rfl
  generalize eq : formalReads σ info.withoutPosts.sig x = d at req post ⊢
  have base : d = { formalReads σ info.sig x with
      requirements := d.requirements, postconditions := d.postconditions } := by
    subst d
    rfl
  rw [req, post] at base
  exact base

theorem retained_regions {σ : StateSetting} (info : CallInfo σ) (x : String)
    (eval : Term → Option Int) (entry : Bool) :
    ((formalReads σ info.withoutPosts.sig x).regions σ eval entry).Sublist
      ((formalReads σ info.sig x).regions σ eval entry) := by
  rw [retained_formal]
  simp only [FormalReads.regions, List.filter_nil, List.map_nil, List.append_nil]
  exact List.sublist_append_left _ _

#print axioms retained_regions

def Retained (a b : Option (List ComparedPart)) : Prop :=
  ∀ refs, b = some refs → ∃ kept, a = some kept ∧ kept.Sublist refs

private theorem same_input {α : Type} {input : Option α}
    {f g : α → Option (List ComparedPart)}
    (next : ∀ x, Retained (f x) (g x)) :
    Retained (input >>= f) (input >>= g) := by
  cases input with
  | none => intro refs h; cases h
  | some x => exact next x

private theorem groups_retained {α β : Type} (xs : List α)
    (f g : α → β) (l r : β → Option (List ComparedPart))
    (one : ∀ x, Retained (l (f x)) (r (g x))) :
    ∀ groups, (xs.map g).mapM r = some groups →
      ∃ kept, (xs.map f).mapM l = some kept ∧ kept.flatten.Sublist groups.flatten := by
  induction xs with
  | nil =>
    intro groups h
    cases h
    exact ⟨[], rfl, List.Sublist.refl _⟩
  | cons x xs ih =>
    intro groups h
    rw [List.map_cons, List.mapM_cons] at h
    obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨as, has, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    obtain ⟨b, hb, sub⟩ := one x a ha
    obtain ⟨bs, hbs, rest⟩ := ih as has
    refine ⟨b :: bs, ?_, ?_⟩
    · rw [List.map_cons, List.mapM_cons, hb, hbs]
      rfl
    · rw [List.flatten_cons, List.flatten_cons]
      exact sub.append rest

private theorem resolve_groups {α β : Type} (xs : List α)
    (f g : α → β) (l r : β → Option (List ComparedPart))
    (one : ∀ x, Retained (l (f x)) (r (g x))) :
    Retained (do let gs ← (xs.map f).mapM l; return gs.flatten)
      (do let gs ← (xs.map g).mapM r; return gs.flatten) := by
  intro refs found
  obtain ⟨groups, made, eq⟩ := Option.bind_eq_some_iff.mp found
  cases eq
  obtain ⟨kept, hk, sub⟩ := groups_retained xs f g l r one groups made
  exact ⟨kept.flatten, Option.bind_eq_some_iff.mpr ⟨kept, hk, rfl⟩, sub⟩

private theorem paths_retained (rows : List (List ComparedPart))
    (locate : ObservationPath → Option (List ComparedPart))
    {xs ys : List ObservationPath} (order : xs.Sublist ys) :
    Retained (do let cs ← xs.mapM locate; return (rows ++ cs).flatten)
      (do let cs ← ys.mapM locate; return (rows ++ cs).flatten) := by
  have walk : ∀ cs, ys.mapM locate = some cs →
      ∃ ds, xs.mapM locate = some ds ∧ ds.flatten.Sublist cs.flatten := by
    induction order with
    | slnil =>
      intro cs h
      exact ⟨cs, h, List.Sublist.refl _⟩
    | cons x _ ih =>
      intro cs h
      rw [List.mapM_cons] at h
      obtain ⟨a, _, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨as, has, h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      obtain ⟨ds, hd, sub⟩ := ih as has
      refine ⟨ds, hd, ?_⟩
      rw [List.flatten_cons]
      exact sub.trans (List.sublist_append_right _ _)
    | cons_cons x _ ih =>
      intro cs h
      rw [List.mapM_cons] at h
      obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨as, has, h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      obtain ⟨ds, hd, sub⟩ := ih as has
      refine ⟨a :: ds, ?_, ?_⟩
      · rw [List.mapM_cons, ha, hd]
        rfl
      · rw [List.flatten_cons, List.flatten_cons]
        exact (List.Sublist.refl _).append sub
  intro refs found
  obtain ⟨cs, hc, eq⟩ := Option.bind_eq_some_iff.mp found
  cases eq
  obtain ⟨ds, hd, sub⟩ := walk cs hc
  refine ⟨(rows ++ ds).flatten, ?_, ?_⟩
  · rw [hd]
    rfl
  · rw [List.flatten_append, List.flatten_append]
    exact (List.Sublist.refl _).append sub

/-- Resolve both comparisons in the store of the passed arguments.
Each formal loses only its trailing contract observations. -/
theorem retained_parts {σ : StateSetting} (info : CallInfo σ) {decl : EntrySig σ}
    (formed : decl.formed = true) (same : info.sig.params = decl.params)
    (s : Store) (args : List (RootEntry σ.toRelSetting)) :
    ∀ refs, comparisonParts σ info.sig s args = some refs →
      ∃ kept, comparisonParts σ info.withoutPosts.sig s args = some kept ∧ kept.Sublist refs := by
  obtain ⟨old, left⟩ := DescribeProof.Returns.comparison_inputs formed same
  obtain ⟨new, right⟩ := DescribeProof.Returns.comparison_inputs
    (other := info.withoutPosts.sig) formed same
  change Retained (comparisonParts σ info.withoutPosts.sig s args)
    (comparisonParts σ info.sig s args)
  unfold comparisonParts
  dsimp only
  rw [old.known, new.known, left, right]
  apply resolve_groups
  intro p
  dsimp only
  rw [retained_formal]
  apply same_input
  intro e
  apply same_input
  intro ty
  apply same_input
  intro rows
  apply paths_retained
  simp only [FormalReads.regions, List.filter_nil, List.map_nil, List.append_nil]
  exact List.sublist_append_left _ _

#print axioms retained_parts

/-- Keep the order of the comparison, including the entire suffix of
by-value accesses. No symmetry of compatibility is needed. -/
theorem separated_retained {small large : List ComparedPart}
    (keep : small.Sublist large) (values : List ComparedPart)
    (checked : ComparedPart.separated (large ++ values) = true) :
    ComparedPart.separated (small ++ values) = true := by
  induction keep with
  | slnil => exact checked
  | cons x _ ih =>
    rw [List.cons_append, ComparedPart.separated, Bool.and_eq_true] at checked
    exact ih checked.2
  | cons_cons x tail ih =>
    rw [List.cons_append, ComparedPart.separated, Bool.and_eq_true] at checked ⊢
    exact ⟨List.all_eq_true.mpr fun y mem =>
      List.all_eq_true.mp checked.1 y ((tail.append_right values).subset mem), ih checked.2⟩

/-- Use the actual argument places in the rewritten state. Only the
reference observations may shrink when the guarantees are withheld. -/
theorem compared_without_posts {σ : StateSetting} {st : State σ} {info : CallInfo σ}
    {v : SValuation} {s : Store} {params : List (RootEntry σ.toRelSetting)}
    {values : List ComparedPart}
    (places : (info.valueAccesses.mapM fun e =>
      (placeUnder σ st v e.root e.path).map fun p =>
        ({ argument := e.argument, place := p, writes := e.consumes } : ComparedPart)) = some values)
    (checked : comparedApart σ info.sig s params values = true)
    {decl : EntrySig σ} (formed : decl.formed = true) (same : info.sig.params = decl.params) :
    callCompared σ st info.withoutPosts v s params = true := by
  unfold comparedApart at checked
  obtain ⟨refs, found, apart⟩ := (Option.any_eq_true _ _).mp checked
  obtain ⟨kept, resolved, order⟩ := retained_parts info formed same s params refs found
  unfold callCompared
  apply (Option.any_eq_true _ _).mpr
  refine ⟨values, places, ?_⟩
  unfold comparedApart
  exact (Option.any_eq_true _ _).mpr ⟨kept, resolved, separated_retained order values apart⟩

#print axioms compared_without_posts

/-- Compare a declared source call using the callee's installed parameters.
The caller and callee can use different bindings. Only the passed referents
and named constants must agree across the installation. -/
theorem compared_from_installation {R : Reader} {src : SourceProgram}
    (accepts : R.Accepts src) (reads : R.Reads src)
    {g : SourceFn} (hg : g ∈ (R.source src).fns) {sig : EntrySig (R.setting src)}
    (entry : (R.stateParams src).entry g = some sig)
    (clauses : ∀ d, (R.stateParams src).declared g.name = some d → ParameterClausesAgree sig d)
    {before : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
    (given : DescribeProof.CallEdges.Given (R.stateParams src) before info) (callee : info.callee = g.name)
    {st : State (R.setting src)} {v : SValuation} {params : List (RootEntry (R.setting src).toRelSetting)}
    {a : ArrivalAt (R.setting src)} (args : ReturnArgs (R.setting src) st info v params)
    (arrived : EntryFrame.Arrived params sig a) {s : Store}
    (held : ∀ e ∈ params, FramesAlike.HeldAgree s a.store e.held)
    (constants : ConstantsKept (R.setting src).toRelSetting s a.store)
    (apart : comparedApart (R.setting src) sig a.entry (entryFrame (R.setting src) sig a).roots = true) :
    callCompared (R.setting src) st info.withoutPosts v s params = true := by
  have entered := DescribeProof.EntryRows.entered_signature accepts reads hg entry given callee
  have checked := DescribeProof.Returns.compared_at_entry entered args arrived apart
  refine compared_without_posts (values := []) ?_ ?_ entered.formed entered.same
  · rw [DescribeProof.InPlaceCalls.accesses_none given]
    rfl
  · unfold comparedApart at checked ⊢
    rw [DescribeProof.Returns.declared_comparison reads hg entry clauses given callee entered,
      DescribeProof.Returns.comparison_same sig held constants]
    exact checked

#print axioms compared_from_installation

/-- Neither kind of entry obligation carries written steps. The site
therefore checks both with the row selector on the bound argument view. -/
theorem site_call_sound {src : Source} (c : SrcCode (siteStateSetting src))
    {st : SiteState src} {info : CallInfo (siteStateSetting src)}
    (laws : StateLaws (siteStateSetting src)) (published : QuotientProof.Published st.facts) :
    CallViewSound st info (siteDerivationFor src c) := by
  unfold CallViewSound
  intro V facts o member fr v proved model reads sources constants
  have selected : rowDerives V o = true := by
    unfold CallInfo.owed at member
    rcases List.mem_append.mp member with req | inv
    · unfold owedAtCall at req
      obtain ⟨⟨clause, i⟩, _, rfl⟩ := List.mem_map.mp req
      exact proved
    · unfold invariantsOwedAtCall at inv
      obtain ⟨⟨clause, i⟩, _, rfl⟩ := List.mem_map.mp inv
      exact proved
  have origin : QuotientProof.Published V.facts := by rw [facts]; exact published
  exact QuotientProof.row_sound laws origin selected model reads sources constants

/-- The lookup is at the state after the argument acts. The same
valuation supplies the actual operands and the caller's coverage. -/
theorem site_entry {src : Source} (c : SrcCode (siteStateSetting src))
    {st : SiteState src} {info : CallInfo (siteStateSetting src)}
    {a : ArrivalAt (siteStateSetting src)} {v : SValuation}
    {sig : EntrySig (siteStateSetting src)} {params : List (RootEntry (siteStateSetting src).toRelSetting)}
    {callee : RelFrame (siteStateSetting src).toRelSetting}
    (laws : StateLaws (siteStateSetting src)) (read : EntryFrame.Read (siteStateSetting src))
    (published : QuotientProof.Published st.facts) (wf : st.WellFormed = true)
    (cover : CoversUnder (siteStateSetting src) st a v) (folds : StoresFold a)
    (stand : ∀ x, ((siteStateSetting src).constant x).isSome = true →
      (a.store.get? ⟨.constant x, []⟩).isSome = true)
    (apart : st.bindingsApart (st.names.map (·.1)) = true)
    (formed : info.argumentsFormed st = true) (entered : EntryFrame.Entered sig info)
    (checked : callRejection (siteDerivationFor src c) (some st) [] info = none)
    (handed : EntryFrame.Handed st info v a params callee) :
    ∀ clause ∈ entryClauses (siteStateSetting src) sig,
      Holds (siteStateSetting src).toRelSetting callee clause :=
  EntryFrame.handed_holds_at laws read (site_call_sound c laws published) wf cover folds
    stand apart formed entered checked handed

#print axioms site_entry

open DescribeProof.InPlaceCalls in
/-- A row supplied with owned operands has no reference argument to compare.
Use the operation's type rule and the history immediately after the row.
For a linked operation the result must still agree with its table cells. -/
theorem in_place_without_posts {R : Reader} {src : SourceProgram} {st : State (R.setting src)}
    {before : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
    {a : ArrivalAt (R.setting src)} {v : SValuation} {params : List (RootEntry (R.setting src).toRelSetting)}
    {m : Machine SourcePt} {s : StrandId} {f : Frame SourcePt} {events : List RowEvent}
    {targs : List String} {ws : List Owned} {r : Owned}
    (reads : R.Reads src) (laws : StateLaws (R.setting src)) (wf : st.WellFormed = true)
    (cover : CoversUnder (R.setting src) st a v) (folds : StoresFold a)
    (formed : info.formedIn st = true) (given : DescribeProof.CallEdges.Given (R.stateParams src) before info)
    (args : ReturnArgs (R.setting src) st info v params) (helds : params.map (·.held) = ws.map Held.owned)
    (here : CalledInPlace R src m s f info.callee targs a.store events r)
    (ran : (R.params src).operation info.callee targs ws = .ok r)
    (requirements : ∀ op, (R.setting src).rowOp info.callee = some op →
      ∀ clause ∈ entryClauses (R.setting src) info.sig,
        Holds (R.setting src).toRelSetting
          { entry := a.store, now := a.store, history := R.history src (m.afterRow s a.store events).trace,
            roots := params } clause) :
    let b := { a with history := R.history src (m.afterRow s a.store events).trace }
    ∃ w, CoversUnder (R.setting src) (callContinuation (R.setting src) st info.withoutPosts) b w ∧
      FromCall st info.withoutPosts a b (.owned r) (· = v) w ∧ CallInputs st info b w := by
  intro b
  let result : RootEntry (R.setting src).toRelSetting :=
    { name := info.contract.result, root := .binding f.readAct info.contract.result,
      held := .owned r, ty := info.resultTy }
  obtain ⟨absent, d, declared, _, typed⟩ := called_gives reads here
  obtain ⟨_, found, contract, ctx, resultTy⟩ := given.contract
  cases declared.symm.trans found
  have tys : params.map (·.ty) = d.ctx.params.map (·.2) := by
    have same := congrArg (List.map Prod.snd) (args.1.trans (by rw [ctx]))
    rw [List.map_map] at same
    exact same
  have resultTyped : (R.setting src).typed r d.resultTy = true := by
    refine typed ws r ?_ ran
    rw [← tys]
    exact operands_typed helds fun e he => (args.2.2 e he).1
  have entry : ResultEntry (R.setting src) info result :=
    ⟨rfl, rfl, r, rfl, by rw [resultTy]; exact resultTyped⟩
  have executed : rowExecuted (R.setting src) info.callee params result a.store a.store = true := by
    cases linked : (R.setting src).rowOp info.callee with
    | none => simp only [rowExecuted, linked, Option.all_none]
    | some op =>
      have sigEq : info.sig = d.sig info.callee := by
        unfold CallInfo.sig DeclaredFn.sig
        rw [contract, ctx]
      have localFacts := requirements op linked
      rw [sigEq] at localFacts
      have inputs : info.argumentsFormed st = true := by
        unfold CallInfo.formedIn at formed
        exact (Bool.and_eq_true_iff.mp formed).1
      exact (supplied_of_entry reads.rows folds inputs declared absent contract ctx resultTy
        args helds ran resultTyped result.root b.history localFacts).2.2.2
  have returned : CallReturned (R.setting src) st info.withoutPosts v a b params result := by
    have projected := projected_formed formed
    unfold CallInfo.formedIn at projected
    have none_ : info.valueAccesses = [] := accesses_none given
    refine returned_values (info := info.withoutPosts) (history := b.history) laws wf cover folds
      (Bool.and_eq_true_iff.mp projected).1 none_ args (values_owned helds) executed ?_
    intro clause tag mem
    rw [info.withoutPosts_clauses] at mem
    cases mem
  obtain ⟨w, covered, kept, value, inputs⟩ :=
    return_without_posts laws wf formed cover returned args entry
  exact ⟨w, covered, ⟨⟨v, rfl, cover, kept⟩, value, inputs⟩, inputs⟩

#print axioms in_place_without_posts

/-- Use the final round for this member, keeping the program point and
argument prefix of its lookup. -/
theorem solo_call_checked (prm : RowParams) (src : Source) (f : SourceFn) (path : List SoloMember)
    (m : SoloMember) {p : SPt} (inside : m.holds f.name p = true)
    {before : List (Act (siteStateSetting src))} {info : CallInfo (siteStateSetting src)} {st : SiteState src} :
    let w := m.withheld src f.name (soloCode prm src f path)
    let code := withheldCode prm src f path w
    (p, before, info) ∈ code.owedCalls → p ∉ w.calls →
    (siteStatesOf code (siteDerivationFor src code)).lookup p = some st →
    callRejection (siteDerivationFor src code) (some (siteActs st before)) [] info = none := by
  intro w code owed retained lookup
  exact retained_call (stable_solo prm src f path m).2 inside owed retained lookup

private theorem argument_rows {src : Source} (s : SiteState src)
    (a : Act (siteStateSetting src)) (arg : argumentAct a = true) :
    QuotientProof.RowsFrom s (siteAct s a) := by
  cases a with
  | lit => exact QuotientProof.RowsFrom.value _ _ _ _
  | read => exact QuotientProof.RowsFrom.place _ _ _ _
  | readThrough => exact QuotientProof.RowsFrom.readThrough _ _ _ _
  | measureAt x root path m =>
    exact (QuotientProof.RowsFrom.measured s (s.measuredName x) root path m).trans
      (QuotientProof.RowsFrom.measure _ x (s.measuredName x) m)
  | measureThrough x ref path m =>
    exact (QuotientProof.RowsFrom.measuredThrough s (s.measuredName x) ref path m).trans
      (QuotientProof.RowsFrom.measure _ x (s.measuredName x) m)
  | lengthOf => exact QuotientProof.RowsFrom.addSame _ _ _ _
  | form name root path ty extent =>
    cases extent with
    | some e => cases arg
    | none =>
      change QuotientProof.RowsFrom s (s.formRef name root path ty none)
      unfold State.formRef
      cases s.rootVer root with
      | some => exact QuotientProof.RowsFrom.value _ _ _ _
      | none => exact QuotientProof.RowsFrom.refl _
  | formRange name len root path ty sel e =>
    change QuotientProof.RowsFrom s (s.formRange name len root path ty sel (s.canonTerm e))
    unfold State.formRange
    cases s.rootVer root with
    | none => exact QuotientProof.RowsFrom.refl _
    | some => exact QuotientProof.RowsFrom.range _ _ _ _ _ _
  | refPart => exact QuotientProof.RowsFrom.value _ _ _ _
  | own => exact QuotientProof.RowsFrom.value _ _ _ _
  | slice => exact QuotientProof.RowsFrom.range _ _ _ _ _ _
  | entries => exact QuotientProof.RowsFrom.range _ _ _ _ _ _
  | write => exact QuotientProof.RowsFrom.write _ _ _ _ _
  | _ => cases arg

/-- Argument evaluation may add type, formation and measure facts. Any
operation row in its output was already present before the first act. -/
theorem arguments_rows {src : Source} {acts : List (Act (siteStateSetting src))}
    (s : SiteState src) (eval : ArgumentActs acts) :
    QuotientProof.RowsFrom s (siteActs s acts) := by
  induction acts generalizing s with
  | nil => exact QuotientProof.RowsFrom.refl _
  | cons a rest ih =>
    exact (argument_rows s a (eval a List.mem_cons_self)).trans
      (ih (siteAct s a) (fun b hb => eval b (List.mem_cons_of_mem _ hb)))

theorem start_rows (prm : RowParams) (src : Source) (f : SourceFn) (path : List SoloMember)
    (w : Withheld) (p : SPt) (st : SiteState src)
    {before : List (Act (siteStateSetting src))} {info : CallInfo (siteStateSetting src)}
    (start : (p, before, info) ∈ (withheldCode prm src f path w).starts) :
    QuotientProof.RowsFrom st (siteActs st before) := by
  unfold withheldCode at start
  rw [starts_eq, solo_starts] at start
  exact arguments_rows st (site_arguments prm src f start)

private theorem transfer_publication {σ : StateSetting} {st t : State σ}
    (rows : QuotientProof.RowsFrom st t) (published : QuotientProof.Published st.facts) :
    QuotientProof.Published t.facts := by
  intro g mem c x q found
  exact published g (rows g mem (QuotientProof.recognized found).1) c x q found

/-- Statement and list edges separate position and phase with a dot.
This remains true for any caller-supplied tag. -/
theorem phase_marked (pt : SourcePt) (tag : String) :
    SoloArgumentNames.Marked s!"{pt.pos}.{pt.phase} {tag}" := by
  unfold SoloArgumentNames.Marked
  simp only [String.toList_append, List.mem_append, show toString "." = "." from rfl,
    show ".".toList = ['.'] by decide, List.mem_singleton, or_true, true_or]

theorem phase_name (pt : SourcePt) (tag : String) :
    s!"{pt.pos}.{pt.phase} {tag}" ≠ "%quotient bound" :=
  (phase_marked pt tag).ne

/-- Argument acts take the ordinary transfer, so the remaining formation
check is at the site state reached after the entire argument prefix. -/
private theorem formed_after_arguments {src : Source} (st : SiteState src)
    (laws : StateLaws (siteStateSetting src)) (wf : st.WellFormed = true)
    (before : List (Act (siteStateSetting src))) (last : Act (siteStateSetting src))
    (args : ArgumentActs before) (formed : st.actsFormed (before ++ [last]) = true) :
    (siteActs st before).WellFormed = true ∧ last.formedIn (siteActs st before) = true := by
  induction before generalizing st with
  | nil =>
    change (last.formedIn st && true) = true at formed
    exact ⟨wf, (Bool.and_eq_true_iff.mp formed).1⟩
  | cons a rest ih =>
    have allowed := args a List.mem_cons_self
    have same : siteAct st a = st.perform a := by
      cases a <;> first | rfl | cases allowed
    change (a.formedIn st && (st.perform a).actsFormed (rest ++ [last])) = true at formed
    obtain ⟨one, more⟩ := Bool.and_eq_true_iff.mp formed
    have next := (StateProof.ValueActs.perform_wf transfersExtend laws wf one).2
    change (siteActs (siteAct st a) rest).WellFormed = true ∧
      last.formedIn (siteActs (siteAct st a) rest) = true
    rw [same]
    exact ih _ next (fun b h => args b (List.mem_cons_of_mem _ h)) more

/-- Recover both operand walks and the operation from the source expression.
Both walks preserve the input exclusion of the quotient binder. -/
theorem published_infix (prm : RowParams) (src : Source) (pt : SourcePt) (tag : String)
    (rd : ActReads (siteStateSetting src)) (fuel : Nat) (e a op b : Tree) (st : SiteState src)
    (acts : List (Act (siteStateSetting src))) (x : String)
    (kids : e.kids = [a, .node "infix_tail" [op, b]])
    (key : String.join (op.tokens.map (·.text)) ∈ ["/", "%", "/checked", "%checked"])
    (made : exprActs prm (siteStateParams src prm) src rd (siteStateSetting src).truth fuel
      s!"{pt.pos}.{pt.phase} {tag}" e = some (acts, x))
    (laws : StateLaws (siteStateSetting src)) (wf : st.WellFormed = true)
    (formed : st.actsFormed acts = true)
    (free : st.has "%quotient bound" = false)
    (prior : QuotientProof.Published st.facts) :
    QuotientProof.Published (siteActs st acts).facts := by
  let name := s!"{pt.pos}.{pt.phase} {tag}"
  let r := rowKeyOf (String.join (op.tokens.map (·.text))) []
  have spelling : (rowKeyParts r).1 ∈ ["/", "%", "ishr", "/checked", "%checked"] := by
    unfold r
    simp only [List.mem_cons, List.not_mem_nil, or_false] at key
    rcases key with h | h | h | h <;> rw [h] <;> decide +kernel
  simp only [exprActs, kids] at made
  obtain ⟨⟨as, left⟩, one, made⟩ := Option.bind_eq_some_iff.mp made
  obtain ⟨⟨bs, right⟩, two, made⟩ := Option.bind_eq_some_iff.mp made
  obtain ⟨ty, _, made⟩ := Option.bind_eq_some_iff.mp made
  cases Option.some.inj made
  have args : ArgumentActs (as ++ bs) :=
    argument_append ((argument_walks rd fuel).atom _ _ _ one)
      ((argument_walks rd fuel).atom _ _ _ two)
  let here := siteActs st (as ++ bs)
  obtain ⟨well, row⟩ := formed_after_arguments st laws wf (as ++ bs)
    (.row name r [left, right] ty) args formed
  have marked := phase_marked pt tag
  have walks := SoloArgumentNames.named_walks rd fuel
  have names : SoloArgumentNames.Named (as ++ bs) :=
    SoloArgumentNames.named_append (walks.atom _ (marked.more " lhs") _ _ one)
      (walks.atom _ (marked.more " rhs") _ _ two)
  have stillFree := SoloArgumentNames.preserve st free names
  have old : QuotientProof.Published here.facts :=
    transfer_publication (arguments_rows st args) prior
  unfold siteActs
  rw [List.foldl_append]
  intro f hit c var q found
  by_cases mem : f ∈ here.facts
  · exact old f mem c var q found
  exact QuotientProof.published_formed_binary here name r left right ty well stillFree
    (phase_name pt tag) row spelling hit mem f List.mem_cons_self c var q found

#print axioms published_infix

/-- One numbered operand of a call, evaluated. -/
private theorem numbered_operand {src : Source} (rd : ActReads (siteStateSetting src)) (fuel : Nat) (pt : SourcePt)
    (tag : String) (atom : Tree) (i : Nat) :
    Gives (atomActs rd s!"{s!"{pt.pos}.{pt.phase} {tag}"} operand {i}" fuel atom) fun pair =>
      ArgumentActs pair.1 ∧ SoloArgumentNames.Named pair.1 := by
  intro pair hit
  have marked : SoloArgumentNames.Marked s!"{s!"{pt.pos}.{pt.phase} {tag}"} operand {i}" :=
    ((phase_marked pt tag).more " operand ").more (toString i)
  exact ⟨(argument_walks rd fuel).atom _ atom pair hit,
    (SoloArgumentNames.named_walks rd fuel).atom _ marked atom pair hit⟩

/-- The acts of a call that is an operation are those of its operands and the
operation, where each numbered operand's acts have the two properties. -/
private theorem operation_named (prm : RowParams) (src : Source) (name row : String)
    (rd : ActReads (siteStateSetting src)) (fuel : Nat) (e : Tree) (ck : List Tree)
    (acts : List (Act (siteStateSetting src))) (x : String) (kids : e.kids = [.node "call" ck])
    (target : resolveCall prm src (.node "call" ck) = .operation row)
    (each : ∀ (atom : Tree) (i : Nat), Gives (atomActs rd s!"{name} operand {i}" fuel atom) fun pair =>
      ArgumentActs pair.1 ∧ SoloArgumentNames.Named pair.1)
    (made : exprActs prm (siteStateParams src prm) src rd (siteStateSetting src).truth fuel name e =
      some (acts, x)) :
    ∃ before args ty, acts = before ++ [.row name (rowKeyOf row (callTargs ck)) args ty] ∧
      ArgumentActs before ∧ SoloArgumentNames.Named before := by
  have all := gives_mapM (f := fun ((a, i) : Tree × Nat) => atomActs rd s!"{name} operand {i}" fuel a)
    (P := fun pair => ArgumentActs pair.1 ∧ SoloArgumentNames.Named pair.1)
    ((callArgs ck).map (·.2)).zipIdx (fun p _ => each p.1 p.2)
  simp only [exprActs, kids, target] at made
  split at made
  · cases made
  obtain ⟨parts, evaluated, made⟩ := Option.bind_eq_some_iff.mp made
  obtain ⟨ty, _, made⟩ := Option.bind_eq_some_iff.mp made
  cases Option.some.inj made
  have all := all parts evaluated
  refine ⟨_, _, ty, rfl, argument_flat (fun p mem => (all p mem).1), fun a mem => ?_⟩
  obtain ⟨p, hp, ha⟩ := List.mem_flatMap.mp mem
  exact (all p hp).2 a ha

/-- At a point of the source, these names keep the position separator. -/
private theorem operation_acts (prm : RowParams) (src : Source) (pt : SourcePt) (tag row : String)
    (rd : ActReads (siteStateSetting src)) (fuel : Nat) (e : Tree) (ck : List Tree)
    (acts : List (Act (siteStateSetting src))) (x : String) (kids : e.kids = [.node "call" ck])
    (target : resolveCall prm src (.node "call" ck) = .operation row)
    (made : exprActs prm (siteStateParams src prm) src rd (siteStateSetting src).truth fuel
      s!"{pt.pos}.{pt.phase} {tag}" e = some (acts, x)) :
    ∃ before args ty, acts = before ++ [.row s!"{pt.pos}.{pt.phase} {tag}" (rowKeyOf row (callTargs ck)) args ty] ∧
      ArgumentActs before ∧ SoloArgumentNames.Named before :=
  operation_named prm src _ row rd fuel e ck acts x kids target (numbered_operand rd fuel pt tag) made

/-- Shifts use the call syntax. Preserve the position separator through
each numbered operand, including any nested offset or reference walk. -/
theorem published_shift (prm : RowParams) (src : Source) (pt : SourcePt) (tag : String)
    (rd : ActReads (siteStateSetting src)) (fuel : Nat) (e : Tree) (ck : List Tree) (st : SiteState src)
    (acts : List (Act (siteStateSetting src))) (x : String)
    (kids : e.kids = [.node "call" ck])
    (target : resolveCall prm src (.node "call" ck) = .operation "ishr")
    (made : exprActs prm (siteStateParams src prm) src rd (siteStateSetting src).truth fuel
      s!"{pt.pos}.{pt.phase} {tag}" e = some (acts, x))
    (laws : StateLaws (siteStateSetting src)) (wf : st.WellFormed = true)
    (formed : st.actsFormed acts = true)
    (free : st.has "%quotient bound" = false)
    (prior : QuotientProof.Published st.facts) :
    QuotientProof.Published (siteActs st acts).facts := by
  obtain ⟨before, operands, ty, rfl, args, names⟩ :=
    operation_acts prm src pt tag "ishr" rd fuel e ck acts x kids target made
  have named := phase_name pt tag
  generalize s!"{pt.pos}.{pt.phase} {tag}" = name at formed named ⊢
  obtain ⟨well, row⟩ := formed_after_arguments st laws wf before
    (.row name (rowKeyOf "ishr" (callTargs ck)) operands ty) args formed
  have stillFree := SoloArgumentNames.preserve st free names
  have old := transfer_publication (arguments_rows st args) prior
  have last := QuotientProof.published_shift_row (siteActs st before) name (callTargs ck)
    operands ty well stillFree named row old
  unfold siteActs at last ⊢
  rw [List.foldl_append]
  exact last

#print axioms published_shift

/-- Restrict the substitution premise to structural paths ending at this
lookup. An inactive join arm can still contribute such a path. -/
def CallFamilies {src : Source} (code : SrcCode (siteStateSetting src))
    (p : SPt) (st t : SiteState src) : Prop :=
  ∀ fact ∈ t.facts, ∀ g extra,
    QuotientProof.RowPath code (siteDerivationFor src code) code.order p st fact g extra →
    QuotientProof.Published [g]

private theorem call_publication {src : Source} (code : SrcCode (siteStateSetting src))
    {p : SPt} {st t : SiteState src}
    (lookup : (siteStatesOf code (siteDerivationFor src code)).lookup p = some st)
    (rows : QuotientProof.RowsFrom st t)
    (initial : CallFamilies code p st t) :
    QuotientProof.Published t.facts := by
  intro fact mem c x q selected
  obtain ⟨g, extra, path, family⟩ :=
    QuotientProof.family_path code _ lookup rows mem selected
  exact initial fact mem g extra path g List.mem_cons_self c x q family

/-- The obligation belongs to the start, even when delivery is at a join.
Use its lookup for both the check and the bounds on inherited families. -/
theorem retained_start (prm : RowParams) (src : Source) (f : SourceFn) (path : List SoloMember)
    (m : SoloMember) {p : SPt} (inside : m.holds f.name p = true)
    {before : List (Act (siteStateSetting src))} {info : CallInfo (siteStateSetting src)} {st : SiteState src} :
    let w := m.withheld src f.name (soloCode prm src f path)
    let code := withheldCode prm src f path w
    (p, before, info) ∈ code.starts → p ∉ w.calls →
    (siteStatesOf code (siteDerivationFor src code)).lookup p = some st →
    CallFamilies code p st (siteActs st before) →
    callRejection (siteDerivationFor src code) (some (siteActs st before)) [] info = none ∧
      QuotientProof.Published (siteActs st before).facts := by
  intro w code start kept lookup initial
  have owed : (p, before, info) ∈ code.owedCalls := List.mem_append.mpr (.inr start)
  exact ⟨solo_call_checked prm src f path m inside owed kept lookup,
    call_publication code lookup (start_rows prm src f path w p st start) initial⟩

#print axioms retained_start

theorem published_arguments {src : Source} {prm : RowParams} {st : SiteState src}
    {before : List (Act (siteStateSetting src))} {info : CallInfo (siteStateSetting src)}
    (given : DescribeProof.CallEdges.Given (siteStateParams src prm) before info)
    (published : QuotientProof.Published st.facts) :
    QuotientProof.Published (siteActs st before).facts :=
  transfer_publication (arguments_rows st given.evaluated.1) published

#print axioms published_arguments

open DescribeProof.InPlaceCalls in
/-- At a surviving value-only call the actual arguments form the entry
frame. Use the same store, operands and row history for the requirements
and for the table result and guarantees. -/
theorem retained_operation (prm : RowParams) (src : Source) (f : SourceFn) (path : List SoloMember)
    (m : SoloMember) (pt : SourcePt) (inside : m.holds f.name (SPt.of pt) = true)
    (rows : RowsRead src prm (siteStateParams src prm)) (mem : f ∈ src.fns)
    {stmt e : Tree} {scope : List (String × String)} {fuel : Nat} {ck : List Tree}
    {dc : DeclaredCall (siteStateSetting src)}
    (readStmt : statementRead prm src f pt = some (stmt, scope, fuel))
    (first : (rowExprs stmt).head? = some e)
    (decl : declaredCall? prm (siteStateParams src prm) src pt.fn e = some dc)
    (runs : dc.endsRow = false) (kids : e.kids = [.node "call" ck])
    {before : List (Act (siteStateSetting src))} {info : CallInfo (siteStateSetting src)}
    (given : DescribeProof.CallEdges.Given (siteStateParams src prm) before info)
    (callee : info.callee = dc.callee)
    {st : SiteState src} {v : SValuation} {a : ArrivalAt (siteStateSetting src)}
    {params : List (RootEntry (siteStateSetting src).toRelSetting)}
    {ws : List Owned} {r : Owned} (helds : params.map (·.held) = ws.map Held.owned)
    (ran : prm.operation info.callee (callTargs ck) ws = .ok r)
    (trace : (siteStateSetting src).History) (root : Root)
    (laws : StateLaws (siteStateSetting src)) (read : EntryFrame.Read (siteStateSetting src))
    (folds : StoresFold a)
    (stand : ∀ x, ((siteStateSetting src).constant x).isSome = true →
      (a.store.get? ⟨.constant x, []⟩).isSome = true) :
    let w := m.withheld src f.name (soloCode prm src f path)
    let code := withheldCode prm src f path w
    let here := siteActs st before
    let result : RootEntry (siteStateSetting src).toRelSetting :=
      { name := info.contract.result, root, held := .owned r, ty := info.resultTy }
    let frame := returnFrame (siteStateSetting src) params result a.store a.store trace
    (SPt.of pt, before, info) ∈ code.owedCalls → SPt.of pt ∉ w.calls →
    (siteStatesOf code (siteDerivationFor src code)).lookup (SPt.of pt) = some st →
    here.WellFormed = true → CoversUnder (siteStateSetting src) here a v →
    CallFamilies code (SPt.of pt) st here → here.bindingsApart (here.names.map (·.1)) = true →
    info.argumentsFormed here = true → ReturnArgs (siteStateSetting src) here info v params →
    ResultEntry (siteStateSetting src) info result ∧
    PostconditionsAtReturn (siteStateSetting src) info frame ∧
    InvariantsAtReturn (siteStateSetting src) info frame ∧
    rowExecuted (siteStateSetting src) info.callee params result a.store a.store = true := by
  intro w code here result frame owed kept lookup wf cover initial apart formed args
  have checked := solo_call_checked prm src f path m inside owed kept lookup
  obtain ⟨absent, signature, _, typed⟩ := rows.inPlace f mem pt stmt scope fuel e dc ck
    readStmt first decl runs kids
  rw [← callee] at absent signature typed
  have declared := DescribeProof.CallEdges.declared_of decl
  rw [← callee] at declared
  obtain ⟨_, found, contract, ctx, resultTy⟩ := given.contract
  cases declared.symm.trans found
  have entered : EntryFrame.Entered (dc.decl.sig info.callee) info := by
    refine ⟨signature, ?_, congrArg (·.params) contract, congrArg (·.requires) contract,
      fun x c h => by rw [ctx]; exact h⟩
    unfold DeclaredFn.sig
    dsimp only
    rw [List.map_map, ctx]
    exact List.map_id _
  have herePublished := call_publication code lookup (arguments_rows st given.evaluated.1) initial
  have holds := site_entry code laws read herePublished wf cover folds stand apart formed entered checked
    (handed_values (a := a) formed args (values_owned helds) result trace)
  have tys : params.map (·.ty) = dc.decl.ctx.params.map (·.2) := by
    have same := congrArg (List.map Prod.snd) (args.1.trans (by rw [ctx]))
    rw [List.map_map] at same
    exact same
  have resultTyped := typed ws r (by
    rw [← tys]
    exact operands_typed helds fun e he => (args.2.2 e he).1) ran
  exact supplied_of_entry rows folds formed declared absent contract ctx resultTy args helds ran
    resultTyped root trace holds

#print axioms retained_operation

end Kernel.SiteWithdrawal
