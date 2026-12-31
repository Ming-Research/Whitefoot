module

public import Whitefoot.DescribeProof.HeldReferences.Numbers
public import Whitefoot.DescribeProof.WaysKept.BodyReferent
public import Whitefoot.DescribeProof.WaysKept.HostReferent

/-!
# What one return keeps of a caller's reference (#2136)

At the end of the arguments the caller's reference is settled in an aligned set of
places, which has each place that a written argument names (`written`). A return of
the call leaves a reference that is still valid its target, and what it refers to
its type. How the call ended tells which proof gives it: a host's writes
(`host_settled_target`, `host_referent`), the end of a body (`body_settled_target`,
`body_referent`), or a call that passes no reference (`return_cases`).
-/

@[expose] public section


namespace Kernel.WaysKept

open DescribeProof DescribeProof.Formed StateProof.Extend
open DescribeProof.HeldReferences (Aligned)

variable {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram} {env : Env} {start : EntryStart}
  {received : start.Formed}

/-- **A call keeps the target of a caller's reference that is still valid, and the type
of what it refers to.** -/
theorem return_target (h : DescribePremises w permits src env start received)
    (covered : StepStaysCovered) (formed : AcceptedCodeFormed)
    (free : RaceFreeRuns (R.started src start received) env)
    {m : Machine SourcePt} {ms : List (Machine SourcePt)}
    (ex : Execution (R.started src start received) env (m :: ms))
    (direct : ∀ k l, (k :: l) <:+ ms → CallWrites.Direct (R.started src start received) env k)
    {s : StrandId} {act : ActId} {p q : SPt} {a a1 a2 : ArrivalAt (R.setting src)}
    {inputs args : SValuation → Prop} (ended : R.CallEnded src s act (m :: ms) p q a a1 args a2)
    {before after : List (Act (R.setting src))} {info : CallInfo (R.setting src)} {st : State (R.setting src)}
    (into : SymCode.into (R.symbolic src) q = .continuation p before info after)
    (state : R.stateAt src p = some st) (taken : ActsTaken (R.setting src) st before a a1 inputs args)
    {v : SValuation} (admits : args v) (covers : CoversUnder (R.setting src) (st.applyAll before) a1 v)
    {params : List (RootEntry (R.setting src).toRelSetting)} {result : RootEntry (R.setting src).toRelSetting}
    (returned : CallReturned (R.setting src) (st.applyAll before) info v a1 a2 params result)
    {root ver : String} {held : Held} (mem : (root, ver) ∈ (st.applyAll before).roots)
    (place : a1.place root = some (.binding act root)) (holds : a1.store.get? (.binding act root) = some held)
    (valid1 : (R.setting src).refValid a1.history (.binding act root) = true)
    (valid2 : (R.setting src).refValid a2.history (.binding act root) = true)
    {tg : RefTarget} {ty : (R.setting src).Ty} {A : Place → (R.setting src).Ty → Prop}
    (aligned : Aligned (R.setting src) a1.store A)
    (written : ∀ arg t rty, (R.setting src).referent t = some rty →
      ∀ d, WritesPlace (R.setting src) (st.applyAll before) info v a1.store arg t d →
      ∀ p tp, (p, tp) ∈ arg.typedPlaces rty → A p tp)
    (placed : WalkPlaced (st.applyAll before) v a1.store A tg held)
    (tables : tg.entriesLength = true → TablesKept a1.store a2.store held)
    (hit : targetAt (R.setting src) (st.applyAll before) v a1.store tg held ty = true) :
    targetAt (R.setting src) (st.applyAll before) v a2.store tg held ty = true := by
  have know := FormalsApart.runsKnown covered formed h.static
  have heads := return_heads h covered formed free ex ended into state taken admits covers returned mem place holds
    valid1 valid2
  rcases return_cases h covered formed free ex ended into state taken admits covers returned
    mem place holds valid1 valid2 with host | ⟨_, ⟨targets, typed⟩ | body⟩
  · exact host_settled_target h know free ex into state taken admits covers returned mem place holds valid1 valid2
      host heads aligned placed tables hit written
  · exact targets tg ty hit
  obtain ⟨now, prior, made, earlier, g, strand, store, events, entry, passed, dests, resume, top, rs, atEnd, within,
    row, rfl, rfl, ends, leaves, actual, kept⟩ := body
  have ex' := execution_suffix (m :: ms) now prior ex within
  have under : prior <:+ ms := List.suffix_of_suffix_length_le ((List.suffix_cons now prior).trans within)
    (List.suffix_cons m ms) (Nat.le_of_succ_le_succ within.length_le)
  have direct' : ∀ k l, (k :: l) <:+ prior → CallWrites.Direct (R.started src start received) env k :=
    fun k l sub => direct k l (sub.trans under)
  exact body_settled_target h know free ex' direct' row ends leaves actual kept into state taken admits covers returned
    mem place holds valid1 valid2 heads aligned written placed tables hit

/-- Restore the type from the selected number in the returned store. -/
theorem return_number (h : DescribePremises w permits src env start received)
    (covered : StepStaysCovered) (formed : AcceptedCodeFormed)
    (free : RaceFreeRuns (R.started src start received) env)
    {m : Machine SourcePt} {ms : List (Machine SourcePt)}
    (ex : Execution (R.started src start received) env (m :: ms))
    (direct : ∀ k l, (k :: l) <:+ ms → CallWrites.Direct (R.started src start received) env k)
    {s : StrandId} {act : ActId} {p q : SPt} {a a1 a2 : ArrivalAt (R.setting src)}
    {inputs args : SValuation → Prop} (ended : R.CallEnded src s act (m :: ms) p q a a1 args a2)
    {before after : List (Act (R.setting src))} {info : CallInfo (R.setting src)} {st : State (R.setting src)}
    (into : SymCode.into (R.symbolic src) q = .continuation p before info after)
    (state : R.stateAt src p = some st) (taken : ActsTaken (R.setting src) st before a a1 inputs args)
    {v : SValuation} (admits : args v) (covers : CoversUnder (R.setting src) (st.applyAll before) a1 v)
    {params : List (RootEntry (R.setting src).toRelSetting)} {result : RootEntry (R.setting src).toRelSetting}
    (returned : CallReturned (R.setting src) (st.applyAll before) info v a1 a2 params result)
    {root ver : String} {addr : Place} {keys : List Place} (mem : (root, ver) ∈ (st.applyAll before).roots)
    (place : a1.place root = some (.binding act root)) (holds : a1.store.get? (.binding act root) = some (.ref addr keys))
    (valid1 : (R.setting src).refValid a1.history (.binding act root) = true)
    (valid2 : (R.setting src).refValid a2.history (.binding act root) = true)
    {tg : RefTarget} {ty : (R.setting src).Ty} {A : Place → (R.setting src).Ty → Prop}
    (aligned : Aligned (R.setting src) a1.store A)
    (written : ∀ arg t rty, (R.setting src).referent t = some rty →
      ∀ d, WritesPlace (R.setting src) (st.applyAll before) info v a1.store arg t d →
      ∀ p tp, (p, tp) ∈ arg.typedPlaces rty → A p tp)
    (placed : WalkPlaced (st.applyAll before) v a1.store A tg (.ref addr keys))
    (tables : TablesKept a1.store a2.store (.ref addr keys))
    (mark : tg.entriesLength = true) (other : tg.capture ≠ .plain)
    (hit : targetAt (R.setting src) (st.applyAll before) v a1.store tg (.ref addr keys) ty = true) :
    targetAt (R.setting src) (st.applyAll before) v a2.store tg (.ref addr keys) ty = true ∧
      ReferentThere (R.setting src) a2.store ty (.ref addr keys) := by
  have now := return_target h covered formed free ex direct ended into state taken admits covers returned
    mem place holds valid1 valid2 aligned written placed (fun _ => tables) hit
  exact ⟨now, DescribeProof.HeldReferences.length_typed h.laws mark other now⟩

/-- The ordinary reference also keeps its referent type. -/
theorem return_keeps (h : DescribePremises w permits src env start received)
    (covered : StepStaysCovered) (formed : AcceptedCodeFormed)
    (free : RaceFreeRuns (R.started src start received) env)
    {m : Machine SourcePt} {ms : List (Machine SourcePt)}
    (ex : Execution (R.started src start received) env (m :: ms))
    (direct : ∀ k l, (k :: l) <:+ ms → CallWrites.Direct (R.started src start received) env k)
    {s : StrandId} {act : ActId} {p q : SPt} {a a1 a2 : ArrivalAt (R.setting src)}
    {inputs args : SValuation → Prop} (ended : R.CallEnded src s act (m :: ms) p q a a1 args a2)
    {before after : List (Act (R.setting src))} {info : CallInfo (R.setting src)} {st : State (R.setting src)}
    (into : SymCode.into (R.symbolic src) q = .continuation p before info after)
    (state : R.stateAt src p = some st) (taken : ActsTaken (R.setting src) st before a a1 inputs args)
    {v : SValuation} (admits : args v) (covers : CoversUnder (R.setting src) (st.applyAll before) a1 v)
    {params : List (RootEntry (R.setting src).toRelSetting)} {result : RootEntry (R.setting src).toRelSetting}
    (returned : CallReturned (R.setting src) (st.applyAll before) info v a1 a2 params result)
    {root ver : String} {held : Held} (mem : (root, ver) ∈ (st.applyAll before).roots)
    (place : a1.place root = some (.binding act root)) (holds : a1.store.get? (.binding act root) = some held)
    (valid1 : (R.setting src).refValid a1.history (.binding act root) = true)
    (valid2 : (R.setting src).refValid a2.history (.binding act root) = true)
    {tg : RefTarget} {ty : (R.setting src).Ty} {A : Place → (R.setting src).Ty → Prop}
    (aligned : Aligned (R.setting src) a1.store A)
    (written : ∀ arg t rty, (R.setting src).referent t = some rty →
      ∀ d, WritesPlace (R.setting src) (st.applyAll before) info v a1.store arg t d →
      ∀ p tp, (p, tp) ∈ arg.typedPlaces rty → A p tp)
    (settled : DescribeProof.HeldReferences.Settled (R.setting src) (st.applyAll before) v a1.store A tg held ty) :
    targetAt (R.setting src) (st.applyAll before) v a2.store tg held ty = true ∧
      (ReferentThere (R.setting src) a1.store ty held → ReferentThere (R.setting src) a2.store ty held) := by
  have know := FormalsApart.runsKnown covered formed h.static
  have heads := return_heads h covered formed free ex ended into state taken admits covers returned mem place holds
    valid1 valid2
  rcases return_cases h covered formed free ex ended into state taken admits covers returned
    mem place holds valid1 valid2 with host | ⟨_, ⟨targets, typed⟩ | body⟩
  · exact ⟨host_settled_target h know free ex into state taken admits covers returned mem place holds valid1 valid2
        host heads aligned (walkPlaced_of_settled settled) (fun mark => by cases mark.symm.trans settled.fixed.noLength) settled.at_ written,
      host_referent h know free ex into state taken admits covers returned mem place holds valid1 valid2 host aligned
        settled written⟩
  · exact ⟨targets tg ty settled.at_, typed ty⟩
  obtain ⟨now, prior, made, earlier, g, strand, store, events, entry, passed, dests, resume, top, rs, atEnd, within,
    row, rfl, rfl, ends, leaves, actual, kept⟩ := body
  have ex' := execution_suffix (m :: ms) now prior ex within
  have under : prior <:+ ms := List.suffix_of_suffix_length_le ((List.suffix_cons now prior).trans within)
    (List.suffix_cons m ms) (Nat.le_of_succ_le_succ within.length_le)
  have direct' : ∀ k l, (k :: l) <:+ prior → CallWrites.Direct (R.started src start received) env k :=
    fun k l sub => direct k l (sub.trans under)
  exact ⟨body_settled_target h know free ex' direct' row ends leaves actual kept into state taken admits covers returned
      mem place holds valid1 valid2 heads aligned written (walkPlaced_of_settled settled)
      (fun mark => by cases mark.symm.trans settled.fixed.noLength) settled.at_,
    body_referent h know free ex' direct' row ends leaves actual kept into state taken admits covers returned
      mem place holds valid1 valid2 heads aligned written settled⟩

end Kernel.WaysKept
