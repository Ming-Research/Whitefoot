import Whitefoot.EntryReturnStatements

/-!
# An unused declaration at the name of a source function (#2162)

In a source-only program, the table of supplied declarations can give a
second signature to a source function. No target uses that table, and the
machine executes no supplied or host row. The probe changes only this table.
It is conditional on a reader of the source program meeting the premises.
-/

namespace PassedSignatures
open Kernel

def shadow (R : Reader) (fn x : String) : Reader :=
  { R with declaration := fun src name =>
      if name = fn then
        ((R.stateParams src).declared fn).map fun d =>
          ({ d.sig fn with ranges := [(x, .contiguous)] }, d.resultTy, [])
      else R.declaration src name }

variable {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram} {env : Env}
  {start : EntryStart} {received : start.Formed}

def copied (w : Witness R) (fn x : String) : Witness (shadow R fn x) :=
  ⟨w.nodeOf, w.views, w.inMember, w.memberEnd, w.ownVal, w.callVal, w.targets, w.variantOf, w.okTag,
    w.errTag, w.types, w.atLaunch⟩

structure SourceOnly (R : Reader) (src : SourceProgram) (env : Env) (start : EntryStart) : Prop where
  targets : ∀ caller offset, (R.params src).target caller offset = none
  points : ∀ p, (R.layout src).supplied p = none
  host : ∀ m s st f store events fn args waits dest writes next,
    RunningFrom (R.code src) env (R.startOf src start) m s st f →
    execRow st.reach (Code.rowAt (R.code src) f.point f.act) m.store [] ≠
      .ok store events (.host fn args waits dest writes next)

theorem premises (h : DescribePremises w permits src env start received) (only : SourceOnly R src env start)
    (fn x : String) : DescribePremises (copied w fn x) permits src env start received where
  accepts := ⟨h.accepts.binds, h.accepts.records, h.accepts.modules, h.accepts.ownership, h.accepts.calls,
    h.accepts.complete, h.accepts.headers, h.accepts.requirements, h.accepts.states, h.accepts.contexts,
    h.accepts.certificates⟩
  reads := h.reads
  types := h.types
  bindings := h.bindings
  base := {
    entry := h.base.entry
    host := ⟨h.base.host.histories, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ run row =>
      (only.host _ _ _ _ _ _ _ _ _ _ _ _ run row).elim, h.base.host.inputs, h.base.host.status⟩
    supplied := h.base.supplied
    definitions := by
      intro _ _ _ _ _ _ f _ _ _ _ _ _ _ first
      exact (Option.noConfusion ((only.points f.point).symm.trans first))
    choice := h.base.choice }
  laws := h.laws
  sound := h.sound
  validity := h.validity
  ownership := ⟨h.ownership.views, h.ownership.realizes, h.ownership.holds, h.ownership.counted,
    h.ownership.constants, h.ownership.attempts, h.ownership.headers, h.ownership.named, h.ownership.invariantReads,
    h.ownership.certifiedSteps, h.ownership.states, h.ownership.results, h.ownership.owners, h.ownership.copies,
    h.ownership.handles, h.ownership.quiet, h.ownership.walks, h.ownership.starts, h.ownership.edges,
    h.ownership.waits, h.ownership.contents, h.ownership.types, h.ownership.literals⟩
  calls := ⟨h.calls.realizes, h.calls.structural, h.calls.members, h.calls.cells⟩
  contexts := ⟨h.contexts.own7, h.contexts.facts, h.contexts.apart, h.contexts.spared, h.contexts.covered,
    h.contexts.places, h.contexts.waits, h.contexts.counted, h.contexts.sites, h.contexts.views, h.contexts.cells,
    h.contexts.names, h.contexts.reduces⟩
  rows := ⟨h.rows.formed, h.rows.typed, h.rows.references, h.rows.modeled, h.rows.texts, h.rows.once⟩
  callsRead := h.callsRead
  compared := h.compared
  paths := h.paths
  summaries := h.summaries
  callees := ⟨h.callees.functions, h.callees.calls⟩
  typed := h.typed
  entryReads := h.entryReads
  apart := h.apart
  ranges := h.ranges
  own := h.own
  writes := h.writes
  callWrites := h.callWrites
  regions := h.regions
  ends := h.ends
  entries := h.entries
  entered := h.entered
  runs := h.runs
  declarations := by
    intro caller offset t target
    exact Option.noConfusion ((only.targets caller offset).symm.trans target)
  hostArguments := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ run row =>
    (only.host _ _ _ _ _ _ _ _ _ _ _ _ run row).elim
  tableRows := by
    intro _ _ _ f _ _ _ _ _ _ _ _ run
    exact Option.noConfusion ((only.points f.point).symm.trans run.first)
  closes := by
    intro _ _ _ f _ _ _ _ _ _ _ _ _ run
    exact Option.noConfusion ((only.points f.point).symm.trans run.first)

/-- At an ordinary place argument the second signature makes the conclusion
false, independently of what the store holds. -/
theorem fails {st : State (R.setting src)} {before : List (Act (R.setting src))}
    {info : CallInfo (R.setting src)} {a a1 : ArrivalAt (R.setting src)} {inputs values : SValuation → Prop}
    {store : Store} {args : List (String × Held)} {x r : String} {ty rty : (R.setting src).Ty}
    {d : DeclaredFn (R.setting src)} {v : SValuation} {p : Place} {ks : List Place}
    (declared : (R.stateParams src).declared info.callee = some d)
    (hv : values v) (cover : CoversUnder (R.setting src) (st.applyAll before) a1 v)
    (lookup : info.refs.lookup x = some r)
    (content : contentIn (evalAll (R.setting src) v (st.applyAll before)) ((st.applyAll before).canon r) =
      some (.ref p ks))
    (type : (st.applyAll before).tyOf ((st.applyAll before).canon r) = some ty)
    (referent : (R.setting src).referent ty = some rty) :
    ¬ ArgumentsPassed (shadow R info.callee x) src st before info a inputs store args a1 values := by
  intro passed
  let sig := { d.sig info.callee with ranges := [(x, RangeMode.contiguous)] }
  have other : (shadow R info.callee x).SignatureOf src info.callee sig := by
    right
    exact ⟨d.resultTy, [], by simp [shadow, declared, sig]⟩
  obtain ⟨q, capture⟩ := (passed.references v hv cover x r _ ty rty lookup content type referent).2.1 sig other
  simp [sig, captureTyped] at capture

end PassedSignatures
