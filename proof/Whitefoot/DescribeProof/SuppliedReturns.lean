module

public import Whitefoot.DescribeProof.ClauseReads.Host
public import Whitefoot.DescribeProof.ClauseReads.PassedTyped
public import Whitefoot.DescribeProof.InPlaceReturns
public import Whitefoot.DescribeProof.ReturnEntry
public import Whitefoot.DescribeProof.SuppliedReferences

/-!
# Reading the postconditions of supplied calls

The actual row determines whether a source body or a library definition ran.
For a library definition, recover the entry of the frame that returned. The
reference in the caller's clause is the argument bound there. Its selection
has typed contents both at the call and after the last row.
-/

@[expose] public section


namespace Kernel
namespace ClauseReads

open DescribeProof DescribeProof.EntryRows StateProof

theorem passed_of_capture {σ : StateSetting} (laws : StateLaws σ)
    (counts : ∀ z : Int, inRange 64 false z = true → σ.typed (.int 64 false z) (σ.int 64 false) = true)
    {a b : Store} {history : σ.History} {early : Bool} {e : RootEntry σ.toRelSetting}
    (valid : σ.refValid history e.root = true) {rty : σ.Ty} (referent : σ.referent e.ty = some rty)
    {mode : Option RangeMode} {q : Place}
    (cap : captureTyped σ rty mode (if early then a else b) q e.held = true)
    (counted : e.held.counted) : PassedThere σ a b history early e := by
  refine ⟨valid, rty, referent, ?_⟩
  cases held : e.held with
  | owned => rw [held] at cap; cases cap
  | ref p ks =>
    rw [held] at cap
    simp only [captureTyped, Bool.and_eq_true, Option.any_eq_true] at cap
    obtain ⟨⟨-, at_⟩, w, hw, ht⟩ := cap
    rw [beq_iff_eq.1 at_] at hw
    exact .inl ⟨p, ks, w, rfl, hw, typed_of_typedHeld ht⟩
  | range b es ks =>
    rw [held] at cap counted
    simp only [captureTyped, Bool.and_eq_true, Option.any_eq_true, List.all_eq_true] at cap
    obtain ⟨⟨⟨-, apart⟩, -⟩, el, hel, each⟩ := cap
    exact .inr ⟨b, es, ks, rfl, placesApart_nodup apart, fun p hp => (each p hp).1,
      ⟨el, hel, fun p hp => (each p hp).2⟩, count_held counts laws counted⟩

theorem passed_at_body : RowsPassArguments → EntryArgumentsApart →
    BeforeReads fun R src _ _ _ prior => PassedAtReturn R src (fun _ _ => True) prior := by
  intro passes apart covered formed typed others rows ways references R w permits src env start received h free m prior so
    s act made earlier g strand store events entry passed dests resume row q before after info st a1 a2 inputs args
    params v into _ state traced given hv cov ret k rs atEnd ends atEntry history same c tag hs u hu early sel physical e he name refers
  have code := formed R src h.accepts h.reads
  have lands := h.lands free so.execution
  by_cases inside : R.InSource src entry
  · exact passed_at_return lands code so.execution
      s act made earlier g strand store events entry passed dests resume row q before after info st a1 a2 inputs args
      params v into (.inl inside) state traced given hv cov ret k rs atEnd ends atEntry history same c tag hs u hu early sel physical e he name refers
  obtain ⟨under, n, later, below, callers, returns, lt, frames, waits⟩ := ends.returns
  obtain ⟨next, f, sub, ready, rfl, eq, initial, fresh, bound, _⟩ := returned_entry h free inside so row returns lt frames waits
  have finalAct := eq.symm.trans initial
  have entryHistory := history next (sub.trans returns.before)
  rw [contractHistory, ite_eq_left finalAct] at entryHistory
  rw [← finalAct] at atEntry
  have madeSo := soFar_before so row.before
  have nextSo := soFar_before so (sub.trans returns.before)
  have lastSo := soFar_before so returns.before
  have plain := Others.ready_plain (h.runsAt free (newest_reached madeSo.execution)) row.ready
  have five := (InPlaceCalls.row_at_call lands covered so row (by intros _ _ bad; cases bad)
    ⟨q, before, info, after, into⟩).1
  obtain ⟨declared, owed⟩ := InPlaceCalls.continuation_given h.accepts h.reads into five
  have enters : Entering (.call f.point passed dests resume) f.point passed := .inl ⟨_, _, rfl⟩
  obtain ⟨pt, at_, names, _⟩ := owed_row h.accepts h.reads plain state owed row.row enters.passes
  have point : f.point = pt := enters.unique at_
  subst pt
  rw [← row.own] at traced
  have gives := passes covered formed typed others rows R w permits src env start received h free made earlier madeSo
    (so.before _ row.before) s g strand row.ready row.running st before info inputs state owed traced store events
    _ f.point passed row.row enters a1 args given
  have transfer := owed_transfer h.reads owed state
  obtain ⟨well, folds, someValue⟩ := transfer_covers covered R src h.accepts h.reads h.laws h.sound
    (post := []) (by rw [List.append_nil]; exact transfer) state (traced_run traced) given.1
  have handed : EntryRows.PassedTo R src made earlier s g strand store events (.call f.point passed dests resume) f.point
      passed st before info inputs a1 args :=
    ⟨row.ready, row.running, row.row, enters, names, state, traced, owed, declared, given, well, folds, someValue⟩
  obtain ⟨_, _, firstSt, sig, _, _, _, _, _, signed, found, run⟩ := supplied_entry h free nextSo.execution
    (references covered formed ways R w permits src env start received h free made earlier madeSo)
    (apart passes covered formed typed others rows ways references R w permits src env start received h free
      next (made :: earlier) nextSo) bound handed gives ready fresh inside
  obtain ⟨flag, mem⟩ := signed.entered.listed ret he
  have flagEq : ((R.setting src).referent e.ty).isSome = flag := ((params_apart signed.entered.formed).2.2 _ mem).2
  rw [← flagEq, refers] at mem
  obtain ⟨rty, referent⟩ := Option.isSome_iff_exists.1 refers
  have reads : info.readsThrough e.name := ⟨c, tag, hs, u, hu, name.symm, (by rw [sel]; rfl), physical⟩
  have ref := (parameter_held (continuation_formed code into state) ret he).2 refers
  obtain ⟨params', ret', passed'⟩ := handed.arguments hv cov
  obtain ⟨e', he', name', held⟩ := parameter_same ret ret' he ref fun e₂ he₂ eq =>
    (parameter_held (continuation_formed code into state) ret' he₂).2 (by rw [(Prod.mk.inj eq).2]; exact refers)
  have arg : (e.name, e.held) ∈ passed := by rw [← name', ← held]; exact passed' e' he'
  have copies : ∃ z ts, (e.name, z) ∈ passed ∧ (entryName e.name, z) ∈ passed ∧ z.targets = some ts := by
    rcases handed.binds h.accepts h.reads plain with ⟨fd, hfd, at_⟩ | ⟨_, _, target, kind, binds⟩
    · refine absurd ?_ inside
      show ((R.source src).fn? f.point.fn).isSome = true
      rw [at_, (Formed.entry_point fd).1]
      exact Option.isSome_iff_exists.2 ⟨fd, Formed.found_fn h.reads hfd⟩
    obtain ⟨_, _, _, _, decl, _, agrees⟩ := h.declarations _ _ _ target
    rw [← Option.some.inj (run.first.symm.trans (agrees.entered _ kind).2.1)] at decl
    cases decl.symm.trans run.declared
    exact binds_references binds agrees.params.1 agrees.modes mem
  obtain ⟨z, ts, hz, copy, targets⟩ := copies
  have root : next.store.root? (.binding f.act e.name) = some e.held := by
    rw [bound.stored]
    exact bindArgs_lookup _ _ _ bound.distinct arg
  obtain rfl : z = e.held := Option.some.inj ((bindArgs_lookup store f.act passed bound.distinct hz).symm.trans
    (bindArgs_lookup store f.act passed bound.distinct arg))
  have counted := (h.lands free nextSo.execution).countedAt (Place.binding f.act e.name) e.held root
  have keeps := h.keeps next s firstSt f _ _ _ _ run q _ before info after into rfl e.name e.ty e.held mem reads root
  obtain ⟨owned, _⟩ := (h.runsAt free (newest_reached nextSo.execution)).owned
  obtain ⟨_, live, _, _, _, rest, stack⟩ := run.began
  have own := (ExitHistory.frame_ids owned live (List.mem_of_find?_eq_some found) f
    (by rw [stack]; exact List.mem_cons_self)).trans (ExitOthers.strand_id found)
  have running : RunningFrom (R.code src) env (R.startOf src start) n s under k := by
    refine ⟨reaches_started.1 (newest_reached lastSo.execution), returns.ready.1, returns.running, ?_⟩
    obtain ⟨_, _, at_, _, pending, mode, stack⟩ := returns.ready
    cases at_.symm.trans returns.running
    exact ⟨pending, mode, stack⟩
  have installation := FrameSlot.ordinary_installation lastSo.execution sub found run.began.2.2.2.1
    run.began.2.2.2.2.2 returns.running running.2.2.2.1 running.2.2.2.2.2 eq.symm fresh
  obtain ⟨_, valid, final⟩ := SuppliedReferences.kept_at_return h free lastSo.execution returns
    running installation.same own bound arg copy targets keeps
  obtain ⟨_, each⟩ := EntryFrame.given (owed_formed h.accepts owed state) ret
  obtain ⟨y, one⟩ := each e he
  rcases one.kind with ⟨no, _⟩ | ⟨_, refs, _⟩
  · rw [no] at referent
    cases referent
  obtain ⟨_, typedAt, kept⟩ := gives.references v hv cov e.name y e.held e.ty rty refs one.content one.type referent
  obtain ⟨p, capture⟩ := typedAt sig signed.signature
  refine passed_of_capture (mode := sig.ranges.lookup e.name) (q := p) h.laws h.reads.counts
    (by rw [entryHistory, atEntry e he ref]; exact valid) referent ?_ counted
  cases early with
  | true => exact EntryFrame.captured_agree (fun x hx => (kept x hx).symm) capture
  | false =>
    have entryCap := EntryFrame.captured_agree (s2 := next.store) (fun x hx =>
      bound.kept (EntryFrame.captured_present capture x hx).choose_spec) capture
    exact EntryFrame.captured_agree (fun x hx => (same e he reads x hx).symm) (final rty p referent entryCap)

end ClauseReads

/-- Every selected read at a supplied return is available, including the
two histories used for the definition's own references. -/
theorem suppliedReturnsReadThere : SuppliedReturnsReadThere := by
  intro passes apart _ covered formed typed others rows ways references R w permits src env start received h free m prior so
  exact ⟨ClauseReads.returnReads_of_passed h.reads h.laws (formed R src h.accepts h.reads) so.execution so.calls
    (ClauseReads.hostReadsValues h free so.execution _)
    (ClauseReads.passed_at_body passes apart covered formed typed others rows ways references R w permits src env start
      received h free m prior so) (fun _ _ _ => trivial),
    suppliedReferencesValid passes apart covered formed typed others rows ways references R w permits src env start
      received h free m prior so⟩

end Kernel
