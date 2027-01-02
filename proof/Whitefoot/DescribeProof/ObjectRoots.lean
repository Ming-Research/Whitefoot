module

public import Whitefoot.DescribeProof.ClauseReads.Invariants
public import Whitefoot.DescribeProof.ClauseReads.RootsSites
public import Whitefoot.DescribeProof.Forms.Formals
public import Whitefoot.DescribeProof.Forms.Start
public import Whitefoot.DescribeProof.LeftStates
public import Whitefoot.DescribeProof.Others.Edges
public import Whitefoot.DescribeProof.RootTypes.Proved

/-!
# The root of an atomic statement's object, from its first act to its last (#2011)

An atomic statement's first edge gives the state a root for the statement's
object (`symEdges_opens`), and each edge that completes the statement lets that
root leave before it does anything else (`symEdges_seven_root`,
`symEdges_twelve_root`). In between the root is no reference parameter's
(`own_state`), and the type its version has is the one the source gives the
statement's binding a reference to (`root_typed`), so it is the type the first
edge gave it [SHARE-2, STATE-3].
-/

@[expose] public section


namespace Kernel
namespace FormsProof

/-! ## What a state knows -/

section Known

open DescribeProof.Formed DescribeProof.RootTypes StateProof StateProof.Extend StateProof.Growing

variable {σ : StateSetting}

/-- What holds of each path a function's entry records holds of each a state
knows. -/
theorem states_known (laws : StateLaws σ) {c : SrcCode σ} {derives : State σ → Obligation → Bool}
    (formed : CodeFormed σ c derives) (wf : ∀ p st, stateAt c derives p = some st → st.WellFormed = true)
    (Q : String × FormalReads → Prop)
    (entry : ∀ p sig, SymCode.into c p = .entry sig → ∀ x ∈ sig.params, Q (referentName x.1, formalReads σ sig x.1)) :
    ∀ p st, stateAt c derives p = some st → ∀ e ∈ st.known, Q e := by
  have there : ∀ {p st}, stateAt c derives p = some st → WF st := fun h => wellFormed_iff.1 (wf _ _ h)
  have acts : ∀ {acts : List (Act σ)} {st : State σ}, WF st → st.actsFormed acts = true →
      (∀ e ∈ st.known, Q e) → ∀ e ∈ (st.applyAll acts).known, Q e := by
    intro acts
    induction acts with
    | nil => exact fun _ _ h => h
    | cons act acts ih =>
      intro st w formed h
      have formed : (act.formedIn st && (st.perform act).actsFormed acts) = true := formed
      obtain ⟨one, rest⟩ := Bool.and_eq_true_iff.1 formed
      exact ih (DescribeProof.RootTypes.perform_wf laws w one) rest fun e mem =>
        h e (perform_known laws w one e mem)
  have same : ∀ {st T : State σ}, (∀ e ∈ st.known, Q e) → T.known = st.known → ∀ e ∈ T.known, Q e :=
    fun h eq e mem => h e (by rw [← eq]; exact mem)
  refine states_induction formed (fun _ st => ∀ e ∈ st.known, Q e)
    (fun _ st h => same h (readMeasures_kept st).known) ?_ ?_ ?_ ?_ ?_ ?_
  · intro p _ sig into good e mem
    rw [(entry_quiet laws good).known, (entryRoots_shape good).known] at mem
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 mem
    exact entry p sig into x (List.mem_reverse.1 (List.mem_filter.1 hx).1)
  · intro _ _ _ _ _ _ at_ h good
    exact acts (there at_) good h
  · intro _ _ j _ _ fs sts _ _ h good _
    exact same h ((JoinStages.join_whole_grows j fs sts).known.trans (join_known (JoinStages.joinFormed_parts good)))
  · intro _ _ _ _ _ _ _ _ at_ known good made
    have w := DescribeProof.RootTypes.applyAll_wf laws (there at_) good
    exact same (acts (there at_) good known)
      ((readMeasures_kept _).known.symm.trans (header_made laws derives w.wellFormed made).known)
  · intro _ _ _ _ info _ _ _ at_ known good called rest
    have w := DescribeProof.RootTypes.applyAll_wf laws (there at_) good
    have quiet := callContinuation_quiet laws w called
    exact acts quiet.2 rest (same (acts (there at_) good known) (quiet.1.known.trans
      (CallReads.callValued_versions w.wellFormed info (callFormed_of called).formed.nodes).known))
  · intro _ _ _ _ inv site _ _ at_ known good
    have w := DescribeProof.RootTypes.applyAll_wf laws (there at_) good
    exact same (acts (there at_) good known) (DescribeProof.RootTypes.invariant_quiet laws derives w inv site).1.known

end Known

end FormsProof

namespace DescribeProof
namespace ObjectRoots

open StateProof StateProof.Growing
open AtomicPoints (rootOf)
open _root_.Kernel.DescribeProof.Formed (table_cases passChain_kinds chainOf_kinds headerPart_whole joined_form headerPt)

/-! ## The root is no reference parameter's -/

section Program

/-- The entry a function's part of the code has is the function's own. -/
theorem entry_own {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {f : SourceFn}
    {settled : List (SPt × HeaderInfo)} {sig s : EntrySig σ} (entry : sp.entry f = some sig) {y : SPt}
    (mem : (y, .entry s) ∈ (buildFn prm sp src f settled).table) : s = sig := by
  rcases table_cases entry mem with ⟨_, eq⟩ | mem | ⟨_, _, _, eq⟩ | edge | ⟨q, part, hq, found, mem⟩ |
    ⟨t, r, found, eq⟩ | ⟨e, _, ⟨_, _, _, _, eq⟩ | ⟨_, _, _, eq⟩⟩
  · cases eq
    rfl
  · unfold Formed.entryChain at mem
    obtain ⟨_, _, _, _, eq⟩ := passChain_kinds (σ := σ) f (sp.localInvariant f) _ "entry" _ _ _ mem
    cases eq
  · cases eq
  · rcases Formed.edge_row entry edge with ⟨_, _, _, _, _, _, eq⟩ | ⟨_, _, _, _, eq⟩ | ⟨_, _, _, eq⟩ <;> cases eq
  · obtain ⟨_, _, _, _, _, shape, _⟩ := headerPart_whole found
    rw [shape] at mem
    rcases List.mem_append.1 mem with mem | mem
    · rcases List.mem_cons.1 mem with same | mem
      · cases same
      · obtain ⟨_, _, _, _, eq⟩ := passChain_kinds (σ := σ) f (sp.localInvariant f) (headerPt f q) "header" _ _ _ mem
        cases eq
    · cases List.mem_singleton.1 mem
  · rcases joined_form found with ⟨_, _, is⟩ | ⟨_, _, _, is⟩ <;> rw [eq] at is <;> cases is
  · cases eq
  · cases eq

variable {R : Reader} {src : SourceProgram}

/-- What a state of the program's code knows, it knows of parameters of the
program's functions. -/
theorem states_params (accepts : R.Accepts src) (reads : R.Reads src) (laws : StateLaws (R.setting src)) :
    ∀ p st, R.stateAt src p = some st → ∀ e ∈ st.known, ∃ f ∈ (R.source src).fns, e.2.parameter ∈ f.params := by
  refine FormsProof.states_known laws (acceptedCodeFormed R src accepts reads)
    (Formed.accepted_wellFormed R src accepts reads laws)
    (fun e => ∃ f ∈ (R.source src).fns, e.2.parameter ∈ f.params) fun p sig into x hx => ?_
  have mem := into_mem into fun _ _ e => by cases e
  rw [Formed.symbolic_table] at mem
  obtain ⟨f, hf, mem⟩ := List.mem_flatMap.1 mem
  obtain ⟨settled, own, entry, table, _⟩ := Formed.part_built R src reads f hf
  rw [table] at mem
  obtain rfl := entry_own entry mem
  obtain ⟨sig', entry', _, names, _⟩ := reads.entry f hf
  obtain rfl := Option.some.inj (entry.symm.trans entry')
  exact ⟨f, hf, by rw [← names]; exact List.mem_map.2 ⟨x, hx, rfl⟩⟩

/-- The root of an atomic statement's object is no reference parameter's
referent. -/
theorem own_state (accepts : R.Accepts src) (reads : R.Reads src) (laws : StateLaws (R.setting src)) {p : SPt}
    {st : State (R.setting src)} (state : R.stateAt src p = some st) (b : SPos) (x : String) :
    st.formal? (rootOf b x) = none := by
  cases formal : st.formal? (rootOf b x) with
  | none => rfl
  | some d =>
    exfalso
    have name := (FormsProof.states_referents laws (acceptedCodeFormed R src accepts reads)
      (Formed.accepted_wellFormed R src accepts reads laws) p st state).named formal
    rw [formal?_eq] at formal
    split at formal
    · cases formal
    · obtain ⟨f, hf, param⟩ := states_params accepts reads laws p st state _ (StateProof.mem_of_lookup _ formal)
      have name := congrArg referentBinding name
      rw [show rootOf b x = referentName (binderName x (b ++ [0])) from rfl, referentBinding_referentName,
        referentBinding_referentName] at name
      exact RootTypes.param_binder reads hf param x (b ++ [0]) (Option.some.inj name).symm

end Program

/-! ## The edges -/

section Edges

variable {σ : StateSetting} {f : SourceFn} {pt : SourcePt}

/-- An edge that passes nothing and whose acts let the root `r` leave the
state. -/
structure LetsRoot (r : String) (e : SymEdge σ) : Prop where
  passed : e.passed = []
  acts : ∃ pre post, e.acts = RootTypes.leaving pre ++ .leave r :: RootTypes.leaving post

theorem mkEdge_root {established : List String} {k : Nat} {p : SPos} {ph : Nat} {bs : List (String × String)}
    {owns : List (String × String)} :
    ∀ e ∈ mkEdge (σ := σ) f pt established k (some ((p, ph), []))
      (bs.map fun b => .leave (referentName b.2)) none owns, ∀ b ∈ bs, LetsRoot (referentName b.2) e := by
  intro e he b mem
  obtain ⟨left, eq, h⟩ := (AtomicPoints.mkEdge_lets (bs := bs) e he b mem).acts
  obtain ⟨pre, post, rfl⟩ := List.append_of_mem h
  refine ⟨?_, pre, post, by rw [eq]; simp [RootTypes.leaving]⟩
  unfold mkEdge at he
  obtain ⟨⟨⟨pos, phase⟩, passed⟩, at_, he⟩ := List.mem_map.1 he
  obtain ⟨r', found, goes⟩ := Option.map_eq_some_iff.1 (Option.mem_toList.1 at_)
  obtain rfl := Option.some.inj found
  dsimp only at he
  subst he
  show passed = []
  unfold throughCompletion at goes
  split at goes
  · exact (Prod.mk.inj goes).2.symm
  · exact (Prod.mk.inj goes).2.symm

theorem stmtEdges_twelve_root {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {s : Tree} {rd : ActReads σ}
    {fuel : Nat} (twelve : pt.phase = 12) : ∀ e ∈ stmtEdges prm sp src f pt s rd fuel, ∃ b t,
      atomicAround f.body pt.pos = some b ∧ stmtAt f.body b = some t ∧
        ∀ x target, (x, target) ∈ atomicTargets t.stmt → LetsRoot (rootOf b x) e := by
  obtain ⟨name, pos, ph, caller⟩ := pt
  dsimp only at twelve ⊢
  subst twelve
  intro e he
  have early : (leavePhase 0 ≤ 12) = False := eq_false (by decide)
  simp only [stmtEdges, early, ↓reduceIte] at he
  split at he
  · rename_i b bs found
    obtain ⟨c, around, found⟩ := Option.bind_eq_some_iff.1 found
    obtain ⟨t, stands, same⟩ := Option.map_eq_some_iff.1 found
    refine ⟨c, t, around, stands, fun x target targets => ?_⟩
    apply mkEdge_root (bs := b :: bs) e he (x, binderName x (c ++ [0]))
    rw [← same]
    exact List.mem_map.2 ⟨(x, target), targets, rfl⟩
  · cases he

/-- The completion of a statement on its way out of an atomic statement's block
lets the root of that statement's object leave first. -/
theorem symEdges_twelve_root {prm : RowParams} {sp : SourceStateParams σ} {src : Source} (twelve : pt.phase = 12) :
    ∀ e ∈ symEdgesOf prm sp src f pt, ∃ b t,
      atomicAround f.body pt.pos = some b ∧ stmtAt f.body b = some t ∧
        ∀ x target, (x, target) ∈ atomicTargets t.stmt → LetsRoot (rootOf b x) e := by
  intro e he
  unfold symEdgesOf at he
  split at he
  · cases he
  · rename_i s0 at'
    have listed : listStage? prm src f.name s0.stmt pt.phase = none := by
      rw [twelve]
      simp [listStage?]
    dsimp only at he
    rw [listed] at he
    dsimp only at he
    split at he
    · exact stmtEdges_twelve_root twelve e he
    · rw [twelve] at he
      have no : ((12 : Nat) == 0) = false := rfl
      have no' : ((12 : Nat) == afterPartMove) = false := rfl
      simp only [no, no', Bool.false_eq_true, ↓reduceIte] at he
      exact stmtEdges_twelve_root twelve e he

/-- The end of an atomic statement's block lets the root of its object leave
first. -/
theorem symEdges_seven_root {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {s0 : Tree}
    (stands : stmtAt f.body pt.pos = some s0) (seven : pt.phase = 7) (kind : s0.stmt.prod = "atomic_stmt") :
    ∀ e ∈ symEdgesOf prm sp src f pt, ∀ x target, (x, target) ∈ atomicTargets s0.stmt →
      LetsRoot (rootOf pt.pos x) e := by
  intro e he
  have listed : listStage? prm src f.name s0.stmt pt.phase = none := by simp [listStage_eq, kind]
  simp only [symEdgesOf, stands, listed, statementMove_none (Opening.whole_atomic kind)] at he
  obtain ⟨name, pos, ph, caller⟩ := pt
  dsimp only at seven he ⊢
  subst seven
  have test : testKind? s0.stmt = none := by simp [testKind?, valueForm?, kind]
  have early : (leavePhase 0 ≤ 7) = False := eq_false (by decide)
  simp only [stmtEdges, early, test, kind, Option.getD_none, ↓reduceIte] at he
  split at he
  · rename_i b bs bound
    intro x target targets
    apply mkEdge_root (bs := b :: bs) e he (x, binderName x (pos ++ [0]))
    rw [← bound]
    exact List.mem_map.2 ⟨(x, target), targets, rfl⟩
  · cases he

private theorem opens_part {sp : SourceStateParams σ} {rd : ActReads σ} {tag : Nat → String → String}
    {x binder : String} {target : Tree} :
    ∀ (l : List ((Tree × String × String) × Nat)) {acts : List (Act σ)}, stateBinds sp rd tag l = some acts →
      (target, x, binder) ∈ l.map Prod.fst →
      ∃ pre v ty site more, Formed.Plain pre ∧ acts = pre ++ .atomic (referentName binder) v ty site :: more
  | [], _, _, mem => by cases mem
  | ((t, y, name), i) :: rest, _, h, mem => by
    rw [stateBinds] at h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
    dsimp only at h
    obtain ⟨more, hr, h⟩ := Option.bind_eq_some_iff.1 h
    obtain rfl := Option.some.inj h
    rw [List.map_cons] at mem
    rcases List.mem_cons.mp mem with same | mem
    · change (target, x, binder) = (t, y, name) at same
      cases same
      exact ⟨[], _, _, _, _, Formed.plain_nil, rfl⟩
    · obtain ⟨pre, v, ty, site, tail, plain, rfl⟩ := opens_part rest hr mem
      refine ⟨_ :: _ :: _ :: pre, v, ty, site, tail, ?_, rfl⟩
      exact Formed.plain_cons rfl (Formed.plain_cons rfl (Formed.plain_cons rfl plain))

/-- The edge of an atomic statement's first row gives the state the root of the
statement's object, by an act before which no root leaves. -/
theorem symEdges_opens {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {s0 : Tree}
    (stands : stmtAt f.body pt.pos = some s0) (phase : pt.phase = 0) (kind : s0.stmt.prod = "atomic_stmt")
    {x : String} {target : Tree} (targets : (x, target) ∈ atomicTargets s0.stmt) :
    ∀ e ∈ symEdgesOf prm sp src f pt, ∃ xs v ty site ys,
      Formed.Plain xs ∧ e.acts = xs ++ .atomic (rootOf pt.pos x) v ty site :: ys := by
  intro e he
  have listed : listStage? prm src f.name s0.stmt pt.phase = none := by simp [listStage_eq, kind]
  simp only [symEdgesOf, stands, listed, statementMove_none (Opening.whole_atomic kind)] at he
  obtain ⟨name, pos, ph, caller⟩ := pt
  dsimp only at phase stands he ⊢
  subst phase
  have test : testKind? s0.stmt = none := by simp [testKind?, valueForm?, kind]
  have early : (leavePhase 0 ≤ 0) = False := eq_false (by decide)
  simp only [stmtEdges, early, test, kind, Option.getD_none, ↓reduceIte] at he
  split at he
  · rename_i b bs handles binds gs entry _ read made guard_ enters
    obtain ⟨_, _, _, _, _, left, none_, _⟩ := AtomicPoints.mkEdge_is he
    have quiet := RootTypes.reads_rootless _ read
    obtain ⟨pre, v, ty, site, tail, plain, eq⟩ := opens_part (x := x) (target := target)
      (binder := binderName x (pos ++ [0])) _ made (by
        rw [List.zipIdx_map_fst, atomicBindings, List.zip_map']
        exact List.mem_map.mpr ⟨(x, target), targets, rfl⟩)
    refine ⟨handles ++ pre, v, ty, site, tail ++ gs ++ RootTypes.leaving left, Formed.plain_append quiet.plain plain,
      (none_ rfl).2.trans ?_⟩
    rw [eq]
    simp [rootOf, Opening.openedAt]
  · cases he

end Edges

/-! ## The type -/

section Types

variable {R : Reader} {src : SourceProgram}

/-- One type for the state of an atomic statement's object: what the source
gives the statement's binding a reference to. Each map of the types of the
function's bindings that meets the source's equations gives it. -/
def StateTy (R : Reader) (src : SourceProgram) (f : SourceFn) (b : SPos) (x : String) (ty : (R.setting src).Ty) :
    Prop :=
  ∀ rootTy pageTy, RootTypes.MapGiven (R.params src) (R.stateParams src) (R.source src) f rootTy pageTy →
    (rootTy (binderName x (b ++ [0]))).bind (R.setting src).referent = some ty

theorem StateTy.one (reads : R.Reads src) {f : SourceFn} (hf : f ∈ (R.source src).fns) {b : SPos} {x : String}
    {t u : (R.setting src).Ty} (h : StateTy R src f b x t) (h' : StateTy R src f b x u) : t = u := by
  obtain ⟨rootTy, pageTy, map⟩ := RootTypes.map_read reads hf
  exact Option.some.inj ((h rootTy pageTy map.toMapGiven).symm.trans (h' rootTy pageTy map.toMapGiven))

/-- The binding of an atomic statement is one of its function's. -/
theorem binder_bound {f : SourceFn} {b : SPos} {t target : Tree} {x : String} (here : b ∈ fnPositions f)
    (stands : stmtAt f.body b = some t) (kind : t.stmt.prod = "atomic_stmt")
    (targets : (x, target) ∈ atomicTargets t.stmt) : binderName x (b ++ [0]) ∈ bindingRoots f := by
  obtain ⟨blk, hb⟩ := RootTypes.atomic_block kind
  refine RootTypes.introduced_root (e := (x, binderName x (b ++ [0]))) here stands (.inr ⟨0, ?_, ?_, rfl⟩)
  · exact (List.getElem?_eq_some_iff.1 hb).1
  · unfold bindsIn
    dsimp only
    rw [kind]
    exact List.mem_map.2 ⟨(x, target), targets, rfl⟩

/-- Part of the way along a transfer, the root of an atomic statement's object has
the statement's one state type. -/
theorem root_typed (accepts : R.Accepts src) (reads : R.Reads src) (laws : StateLaws (R.setting src)) {f : SourceFn}
    (hf : f ∈ (R.source src).fns) {b : SPos} {t target : Tree} {x : String} (here : b ∈ fnPositions f)
    (stands : stmtAt f.body b = some t) (kind : t.stmt.prod = "atomic_stmt")
    (targets : (x, target) ∈ atomicTargets t.stmt) {p : SPt} (named : p.fn = f.name) {st : State (R.setting src)}
    {pre post : List (Act (R.setting src))}
    (transfer : (p, some st, pre ++ post) ∈ (R.symbolic src).transfers (R.derives src)) {ver : String}
    (at_ : (st.applyAll pre).rootVer (rootOf b x) = some ver) {ty : (R.setting src).Ty}
    (type : (st.applyAll pre).tyOf ver = some ty) : StateTy R src f b x ty := by
  intro rootTy pageTy map
  have roots := RootTypes.sourceRootsTyped R src accepts reads laws f hf rootTy pageTy map.pages map.given p st _ pre post
    transfer named rfl
  exact (roots.referents _ (binder_bound here stands kind targets) _ (.inl rfl) ver at_).symm.trans type

/-- The act that opens the root of an atomic statement's object gives it the
statement's one state type. -/
theorem act_typed (accepts : R.Accepts src) (reads : R.Reads src) (laws : StateLaws (R.setting src)) {f : SourceFn}
    (hf : f ∈ (R.source src).fns) {b : SPos} {t target : Tree} {x : String} (here : b ∈ fnPositions f)
    (stands : stmtAt f.body b = some t) (kind : t.stmt.prod = "atomic_stmt")
    (targets : (x, target) ∈ atomicTargets t.stmt) {p : SPt} (named : p.fn = f.name) {st : State (R.setting src)}
    {pre post : List (Act (R.setting src))} {v site : String}
    {ty : (R.setting src).Ty}
    (transfer : (p, some st, pre ++ .atomic (rootOf b x) v ty site :: post) ∈
      (R.symbolic src).transfers (R.derives src)) : StateTy R src f b x ty := by
  have formed := transfers_formed R src accepts reads _ _ _ transfer
  have wf : Extend.WF st :=
    ((RootTypes.coded R src accepts reads laws hf).along p st _ [] _ transfer named rfl).1
  have split : pre ++ .atomic (rootOf b x) v ty site :: post = (pre ++ [.atomic (rootOf b x) v ty site]) ++ post := by
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  obtain ⟨before, after⟩ := RootTypes.formed_append (xs := pre) formed
  have one : (Act.atomic (σ := R.setting src) (rootOf b x) v ty site).formedIn (st.applyAll pre) = true :=
    (Bool.and_eq_true_iff.1 after).1
  have w := RootTypes.applyAll_wf laws wf before
  have rooted : (st.applyAll (pre ++ [.atomic (rootOf b x) v ty site])).rootTyOf (rootOf b x) = some ty := by
    rw [RootTypes.applyAll_append]
    show ((st.applyAll pre).atomicEntry (rootOf b x) v ty site).rootTyOf (rootOf b x) = some ty
    simp only [Act.formedIn, Bool.and_eq_true] at one
    rw [RootTypes.rootTyOf_atomic laws w (Extend.fresh_name one.1.1.1.1) (Option.isNone_iff_eq_none.1 one.1.2), ite_eq_left rfl]
  obtain ⟨ver, at_, type⟩ := RootTypes.rootTyOf_ver rooted
  rw [split] at transfer
  exact root_typed accepts reads laws hf here stands kind targets named transfer at_ type

end Types

end ObjectRoots
end DescribeProof
end Kernel
