module

public import Whitefoot.DescribeProof.CalleeEnds.Transport
public import Whitefoot.DescribeProof.Returns.Compared
public import Whitefoot.SuppliedConditions

/-!
# What a supplied declaration promises (part L8, #2189)

The supplied flag excludes generated postconditions even for a result
whose type carries invariants. A close includes its handed-back state's
invariants in the contract the caller reads. They remain separate from
the postconditions the trusted result meets.
-/

@[expose] public section


namespace Kernel.DescribeProof.CalleeEnds

open ClauseReads FramesAlike StateProof

theorem no_carried_posts {σ : StateSetting} {info : CallInfo σ} (flag : info.ctx.supplied = true) :
    info.carriedPosts = [] := by
  unfold CallInfo.carriedPosts
  rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
  intro p hp
  unfold invariantPositions at hp
  simp only [flag, ↓reduceIte, List.append_nil] at hp
  split at hp
  · cases hp
  obtain ⟨⟨x, ty⟩, _, mem⟩ := List.mem_flatMap.1 hp
  obtain ⟨_, _, rfl⟩ := List.mem_map.1 mem
  intro bad
  cases bad

/-- A library definition reads the arguments from its own bindings. The
caller reads references from their saved entry bindings, even when a
parameter has been rebound. A joined call has no reference arguments. -/
theorem supplied_arguments {R : Reader} {src : SourceProgram} {prior : List (Machine SourcePt)}
    (valid : SuppliedReferencesValid R src prior)
    {s : StrandId} {under : Strand SourcePt} {n atEnd : Machine SourcePt} {later : List (Machine SourcePt)}
    {h : Frame SourcePt} {rs : List Owned} (ret : FrameReturns R src prior s under n later h rs atEnd)
    {sig : EntrySig (R.setting src)} {ty written} {q p : SPt} {before after : List (Act (R.setting src))}
    {info : CallInfo (R.setting src)} (into : SymCode.into (R.symbolic src) q = .continuation p before info after)
    (marked : (R.layout src).supplied h.point = some info.callee)
    (decl : R.declaration src info.callee = some (sig, ty, written))
    (entered : EntryFrame.Entered sig info)
    {st : State (R.setting src)} (formed : info.formedIn st = true)
    {v : SValuation} {params : List (RootEntry (R.setting src).toRelSetting)}
    (args : ReturnArgs (R.setting src) st info v params)
    {a a1 a2 : ArrivalAt (R.setting src)} (arrived : EntryFrame.Arrived params sig a)
    (placed : ∀ e ∈ params, a.place e.name = some (Place.binding h.act e.name))
    (atEntry : ParametersAtEntry h.act params)
    (old : ∀ e ∈ params, HeldAgree a.store a1.store e.held)
    (history : ∀ e ∈ params, ((R.setting src).referent e.ty).isSome = true →
      a2.history = R.history src atEnd.trace)
    (now : ∀ e ∈ params, info.readsThrough e.name → HeldAgree a2.store atEnd.store e.held) :
    SameArguments info (entryFrame (R.setting src) sig a).roots params a.store atEnd.store
      a1.store a2.store (R.history src n.trace) a2.history := by
  rw [Returns.entry_roots entered args arrived]
  refine ⟨?_, args.2.1, ?_, ?_⟩
  · rw [List.map_map]
    exact args.2.1
  · rw [List.map_map]
    rfl
  · intro d hd
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hd
    refine ⟨e, he, rfl, rfl, rfl, fun ref through => ?_⟩
    have refers := argument_ref args he ref
    obtain ⟨flag, listed⟩ := entered.listed args he
    have isRef : flag = true := ((params_apart entered.formed).2.2 _ listed).2.symm.trans refers
    rw [isRef] at listed
    obtain ⟨left, right⟩ := valid s under n later h rs atEnd ret _ sig ty written marked decl
      q p before info after into rfl e.name e.ty listed through
    refine ⟨?_, old e he, fun y hy => (now e he through y hy).symm⟩
    change (R.setting src).refValid (R.history src n.trace) (Returns.installed a e) =
      (R.setting src).refValid a2.history e.root
    rw [history e he refers, atEntry e he ((parameter_held formed args he).2 refers)]
    unfold Returns.installed
    rw [placed e he]
    exact left.trans right.symm

theorem supplied_result {R : Reader} {src : SourceProgram} (laws : StateLaws (R.setting src))
    (reads : R.Reads src) {t : CallTarget} {sig : EntrySig (R.setting src)} {ty written d}
    (decl : DeclarationAgrees R src t sig ty written d) {info : CallInfo (R.setting src)}
    (contract : info.contract = d.contract) (ctx : info.ctx = d.ctx) (resultTy : info.resultTy = d.resultTy)
    (shape : ReturnShape info)
    {xs params : List (RootEntry (R.setting src).toRelSetting)}
    {result : RootEntry (R.setting src).toRelSetting}
    (named : result.name = info.contract.result ∧ result.ty = info.resultTy)
    {root : Root} {before after : Store} {hist : (R.setting src).History}
    (meets : ResultMeets (R.setting src) sig ty xs root before after hist result.held)
    {a1 a2 : ArrivalAt (R.setting src)} {st : State (R.setting src)} {v : SValuation}
    (args : ReturnArgs (R.setting src) st info v params)
    (counts : ReturnCounts (R.setting src) info
      (returnFrame (R.setting src) params result a1.store a2.store a2.history))
    (same : SameArguments info xs params before after a1.store a2.store hist a2.history)
    (first : ConstantsKept (R.setting src).toRelSetting before a1.store)
    (last : ConstantsKept (R.setting src).toRelSetting after a2.store)
    (close : t.closes = true → ∀ e ∈ Prelude.closedInvariants (R.setting src) ty,
      ExitHolds (R.setting src).toRelSetting
        (returnFrame (R.setting src) params result a1.store a2.store a2.history)
        info.contract.result (returnClause (R.setting src) info.contract
          (returnFrame (R.setting src) params result a1.store a2.store a2.history)
          (e.atResult info.contract.result))) :
    ResultGiven R src info a1 a2 params result := by
  have promised := contract.trans decl.contract
  have name : info.contract.result = sig.contract.result := by
    have sameName := congrArg Contract.result promised
    exact sameName
  have typeEq := resultTy.trans decl.result.1
  obtain ⟨⟨w, hw⟩, typed, holds⟩ := meets
  refine ⟨⟨named.1, named.2, w, hw, ?_⟩, ?_, ?_⟩
  · rw [hw] at typed
    rw [typeEq]
    exact typed_of_typedHeld typed
  · intro e he
    have mem : e.atResult info.contract.result ∈ info.returnClauses :=
      List.mem_append_left _ (List.mem_map.2 ⟨e, he, rfl⟩)
    rw [promised, Contract.promising] at he
    rcases List.mem_append.1 he with written | extra
    · let r : RootEntry (R.setting src).toRelSetting := ⟨sig.contract.result, root, result.held, ty⟩
      have like := same.like (r := r) (t := result) first last name.symm named.1 rfl (named.2.trans typeEq).symm
      have outside : info.contract.result ∉ info.ctx.params.map (·.1) := by
        rw [← args.1, List.map_map]
        exact (List.nodup_cons.1 args.2.1).1
      have retained := retained_of_counts rfl counts
      refine exitHolds_like like trivial _ (fun _ _ => trivial)
        (remaining_parameter laws (fun x u k hk => (reads.constants x u k hk).1) shape outside retained mem) ?_
      unfold returnClause
      rw [← counts_like like info.contract rfl, name, promised]
      exact holds e written
    · split at extra
      · next closing => exact close closing e extra
      · cases extra
  · intro s hs
    rw [no_carried_posts (info := info) (by rw [ctx, decl.supplied])] at hs
    cases hs

end Kernel.DescribeProof.CalleeEnds
