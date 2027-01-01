module

public import Whitefoot.DescribeProof.EntryArguments
public import Whitefoot.ArgumentPaths

/-! A supplied instance may be called more than once by the same function. -/

@[expose] public section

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

/-- Read the installation off the issuing row itself. The new frame shows
which activation the control numbered. No other strand's control and no
property of the callee's first row is used, so members may overlap. -/
theorem bindsArguments {C : Type} [Code C SourcePt] {c : C} {env : Env} {m n : Machine SourcePt}
    {s : StrandId} {x y : Strand SourcePt} {g f : Frame SourcePt} {act : ActId} {ctl : Control SourcePt}
    {out : Store} {events : List RowEvent} {entry : SourcePt} {args : List (String × Held)}
    (edge : BeginsAt c env m s x g n act) (mem : y ∈ n.strands) (live : f ∈ y.frames) (same : f.act = act)
    (ran : execRow x.reach (Code.rowAt c g.point g.act) m.store [] = .ok out events ctl)
    (enters : EntryRows.Entering ctl entry args) (distinct : (args.map (·.1)).Nodup) :
    EntryRows.Bound n out f.act args := by
  obtain ⟨reach, _, look, owes, mode, callers, frames⟩ := edge.running
  obtain ⟨record, roots, bounds⟩ := PlaceFrame.reached reach
  have old : x ∈ m.strands := List.mem_of_find?_eq_some look
  have top : g ∈ x.frames := by rw [frames]; exact List.mem_cons_self
  have below : ∀ h ∈ callers, h ∈ x.frames := by
    intro h hh
    rw [frames]
    exact List.mem_cons_of_mem _ hh
  have missing : ∀ a, a ∉ m.store.acts → ∀ z, out.root? (.binding a z) = none := by
    intro a no z
    refine PlaceFrame.missing (RootsExist.row roots ran) ?_
    simp [Store.rootExists, (PlaceFrame.rowFrame ran).1, no]
  have plain : ctl.endsWindow = false := by
    rcases enters with ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ <;> rfl
  obtain ⟨m₂, e, raw, done⟩ := ReplaySteps.rowNextOfPlain edge.step look owes mode frames ran plain
  have mem₂ : y ∈ m₂.strands := by rw [done] at mem; exact mem
  have stores : n.store = m₂.store :=
    (congrArg Machine.store done).trans rfl
  have traces : n.trace = m₂.trace :=
    (congrArg Machine.trace done).trans rfl
  have record₂ : (ReplaySteps.rowMachine m x.id out events).record = true := afterRow_record record _ _ _
  rcases enters with ⟨dests, resume, rfl⟩ | ⟨dest, next, walk, rfl⟩ | ⟨rel, rfl⟩
  · have hs := Strands.call_strands raw
    have stored := call_store raw
    rw [ReplaySteps.rowMachine_strands] at hs
    rw [ReplaySteps.rowMachine_store, ReplaySteps.rowMachine_counts] at stored
    rw [ReplaySteps.rowMachine_counts] at hs
    have names : f.act = (g.origin, (m.counts g.origin).acts) := by
      rw [hs] at mem₂
      rcases HostCalls.mem_setL mem₂ with rfl | ⟨before, _⟩
      · rcases List.mem_cons.1 live with rfl | rest
        · rfl
        · rcases List.mem_cons.1 rest with rfl | rest
          · exact (edge.fresh x old g top same).elim
          · exact (edge.fresh x old f (below f rest) same).elim
      · exact (edge.fresh y before f live same).elim
    rw [names]
    refine ⟨stores.trans stored, distinct, missing _ fun h => Nat.lt_irrefl _ (bounds.number _ h), ?_⟩
    intro z v ts given refers
    have now := call_valid raw record₂ given refers
    rw [ReplaySteps.rowMachine_counts] at now
    rw [traces]
    exact now
  · obtain ⟨stored, hs⟩ := start_grown raw
    rw [ReplaySteps.rowMachine_strands] at hs
    rw [ReplaySteps.rowMachine_store, ReplaySteps.rowMachine_counts] at stored
    rw [ReplaySteps.rowMachine_counts] at hs
    have names : f.act = (g.origin ++ [(m.counts g.origin).started], 0) := by
      rw [hs] at mem₂
      rcases HostCalls.mem_setL mem₂ with rfl | ⟨before, _⟩
      · rcases List.mem_cons.1 live with rfl | rest
        · exact (edge.fresh x old g top same).elim
        · exact (edge.fresh x old f (below f rest) same).elim
      · rcases List.mem_append.1 before with before | new
        · exact (edge.fresh y before f live same).elim
        · obtain rfl := List.mem_singleton.1 new
          obtain rfl := List.mem_singleton.1 live
          rfl
    rw [names]
    refine ⟨stores.trans stored, distinct, missing _ fun h => Nat.lt_irrefl _ (bounds.child _ _ h), ?_⟩
    intro z v ts given refers
    have now := start_valid raw record₂ given refers
    rw [ReplaySteps.rowMachine_counts] at now
    rw [traces]
    exact now
  · have hs := Strands.tail_strands raw
    have stored := Strands.tail_store raw
    rw [ReplaySteps.rowMachine_strands] at hs
    rw [ReplaySteps.rowMachine_store, ReplaySteps.rowMachine_counts] at stored
    rw [ReplaySteps.rowMachine_counts] at hs
    have names : f.act = (g.origin, (m.counts g.origin).acts) := by
      rw [hs] at mem₂
      rcases HostCalls.mem_setL mem₂ with rfl | ⟨before, _⟩
      · rcases List.mem_cons.1 live with rfl | rest
        · rfl
        · exact (edge.fresh x old f (below f rest) same).elim
      · exact (edge.fresh y before f live same).elim
    rw [names]
    refine ⟨stores.trans stored, distinct, missing _ fun h => Nat.lt_irrefl _ (bounds.number _ h), ?_⟩
    intro z v ts given refers
    have now := transfer_valid raw record₂ given refers
    rw [ReplaySteps.rowMachine_counts] at now
    rw [traces]
    exact now

/-- The same row gives the issue's own argument list its store and names. -/
theorem Issue.bound {R : Reader} {src : SourceProgram} {start : EntryStart} {received : start.Formed}
    {env : Env} {m n : Machine SourcePt} {s : StrandId} {x y : Strand SourcePt}
    {g f : Frame SourcePt} {act : ActId} {ctl : Control SourcePt}
    (edge : BeginsAt (R.started src start received) env m s x g n act)
    (mem : y ∈ n.strands) (live : f ∈ y.frames) (same : f.act = act)
    (i : Issue R src g.point g.act x.reach m.store ctl f.point) (decls : DeclarationsAgree R src) :
    EntryRows.Bound n i.out f.act i.args :=
  bindsArguments edge mem live same i.ran i.enters (i.distinct decls)

/-- The arguments a judged row evaluated are among those its control passes. -/
theorem givenParams {R : Reader} {src : SourceProgram} {m : Machine SourcePt} {s : StrandId}
    {f : Frame SourcePt} {st : State (R.setting src)} {before : List (Act (R.setting src))}
    {info : CallInfo (R.setting src)} {a a1 : ArrivalAt (R.setting src)} {inputs values : SValuation → Prop}
    {store : Store} {events : List RowEvent} {ctl : Control SourcePt} {entry : SourcePt}
    {args : List (String × Held)} (enters : EntryRows.Entering ctl entry args)
    (taken : ArgumentsGiven R src m s f st before info a inputs store events ctl a1 values)
    {v : SValuation} (hv : values v) (cov : CoversUnder (R.setting src) (st.applyAll before) a1 v) :
    ∃ params, ReturnArgs (R.setting src) (st.applyAll before) info v params ∧
      ∀ e ∈ params, (e.name, e.held) ∈ args := by
  have passed := taken.2.2.2.2.2
  rcases enters with ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ <;> exact passed v hv cov

end Kernel.SuppliedOrigin
