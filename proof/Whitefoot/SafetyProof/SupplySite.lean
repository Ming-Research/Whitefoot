import Whitefoot.DescribeProof.EntryArguments

/-! A supplied instance may be called more than once by the same function. -/

namespace Kernel.SuppliedOrigin
open DescribeProof

/-- Both lookups are indexed by the issuing point, including its phase.
The token selects the instance. The symbolic point selects the acts. -/
structure Occurrence {σ : StateSetting} (prm : RowParams) (src : Source)
    (calls : List (SPt × List (Act σ) × CallInfo σ)) (p : SourcePt)
    (offset : Nat) (path : List String) (target : CallTarget) (entry : SourcePt)
    (before : List (Act σ)) (info : CallInfo σ) : Prop where
  token : EntryCalls.AtToken prm src p offset path
  lookup : prm.target p.fn offset = some target
  kind : target.kind = .supplied entry
  named : target.name = info.callee
  listed : (SPt.of p, before, info) ∈ calls

/-- One caller row fixes the control, the argument order and the store
and events used by the local evaluation proof. -/
structure Issue (R : Reader) (src : SourceProgram) (p : SourcePt) (act : ActId)
    (reach : StrandReach) (store : Store) (ctl : Control SourcePt) (entry : SourcePt) where
  offset : Nat
  path : List String
  target : CallTarget
  before : List (Act (R.setting src))
  info : CallInfo (R.setting src)
  args : List (String × Held)
  out : Store
  events : List RowEvent
  ran : execRow reach (Code.rowAt (R.code src) p act) store [] = .ok out events ctl
  enters : EntryRows.Entering ctl entry args
  binds : target.Binds args
  site : Occurrence (R.params src) (R.source src) (R.symbolic src).owedCalls
    p offset path target entry before info
  given : CallEdges.Given (R.stateParams src) before info

theorem Issue.distinct {R : Reader} {src : SourceProgram} {p entry : SourcePt} {act : ActId}
    {reach : StrandReach} {store : Store} {ctl : Control SourcePt}
    (i : Issue R src p act reach store ctl entry) (decls : DeclarationsAgree R src) :
    (i.args.map (·.1)).Nodup :=
  EntryRows.target_distinct decls i.site.lookup i.binds

/-- For a plain caller, recover the token from the row that actually
ran. The declaration at this token and the declaration read from the
listed call must label the very same supplied entry. -/
theorem ordinarySite {R : Reader} {src : SourceProgram} (accepts : R.Accepts src)
    (reads : R.Reads src) (decls : DeclarationsAgree R src)
    {p entry : SourcePt} (plain : p.caller = none) (outside : ¬ R.InSource src entry)
    {st : State (R.setting src)} (state : R.stateAt src (SPt.of p) = some st)
    {before : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
    (listed : (SPt.of p, before, info) ∈ (R.symbolic src).owedCalls)
    {act : ActId} {reach : StrandReach} {store store' : Store} {events : List RowEvent}
    {ctl : Control SourcePt} {args : List (String × Held)}
    (ran : execRow reach (Code.rowAt (R.code src) p act) store [] = .ok store' events ctl)
    (enters : EntryRows.Entering ctl entry args) :
    CallEdges.Given (R.stateParams src) before info ∧
      ∃ offset path target, Occurrence (R.params src) (R.source src) (R.symbolic src).owedCalls
        p offset path target entry before info ∧ target.Binds args := by
  obtain ⟨offset, path, target, token, lookup, kind, binds⟩ :=
    EntryArguments.supplied_token accepts reads plain outside state ran enters
  obtain ⟨other, entered, names, given, _⟩ :=
    EntryRows.owed_row accepts reads plain state listed ran enters.passes
  have eq : other = entry := entered.unique enters
  subst other
  refine ⟨given, offset, path, target, ⟨token, lookup, kind, ?_, listed⟩, binds⟩
  rcases names with ⟨g, mem, at_, _⟩ | ⟨_, _, there, supplied, named⟩
  · exfalso
    apply outside
    show ((R.source src).fn? entry.fn).isSome = true
    rw [at_, (Formed.entry_point g).1]
    exact Option.isSome_iff_exists.2 ⟨g, Formed.found_fn reads mem⟩
  · obtain ⟨_, _, _, _, _, _, actual⟩ := decls _ _ _ lookup
    obtain ⟨_, _, _, _, _, _, listed_⟩ := decls _ _ _ there
    exact (Option.some.inj ((actual.entered _ kind).2.1.symm.trans
      (listed_.entered _ supplied).2.1)).trans named

theorem ordinaryIssue {R : Reader} {src : SourceProgram} (accepts : R.Accepts src)
    (reads : R.Reads src) (decls : DeclarationsAgree R src)
    {p entry : SourcePt} (plain : p.caller = none) (outside : ¬ R.InSource src entry)
    {st : State (R.setting src)} (state : R.stateAt src (SPt.of p) = some st)
    {before : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
    (listed : (SPt.of p, before, info) ∈ (R.symbolic src).owedCalls)
    {act : ActId} {reach : StrandReach} {store store' : Store} {events : List RowEvent}
    {ctl : Control SourcePt} {args : List (String × Held)}
    (ran : execRow reach (Code.rowAt (R.code src) p act) store [] = .ok store' events ctl)
    (enters : EntryRows.Entering ctl entry args) :
    ∃ i : Issue R src p act reach store ctl entry,
      i.before = before ∧ i.info = info ∧ i.args = args ∧ i.out = store' ∧ i.events = events := by
  obtain ⟨given, offset, path, target, site, binds⟩ :=
    ordinarySite accepts reads decls plain outside state listed ran enters
  exact ⟨⟨offset, path, target, before, info, args, store', events, ran, enters, binds, site, given⟩,
    rfl, rfl, rfl, rfl, rfl⟩

end Kernel.SuppliedOrigin
