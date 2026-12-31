module

public import Whitefoot.DescribeProof.MeasureCuts
public import Whitefoot.DescribeProof.ReferentVersions.Trace
public import Whitefoot.DescribeProof.EntryWay

/-! # Version reads on a prefix of an activation -/

@[expose] public section


namespace Kernel
open ReferentVersions

namespace StateProof

variable {σ : StateSetting} {st : State σ} {v : SValuation} {a b : ArrivalAt σ}
  {row : List RowEntry} {alive : String → Prop}

theorem raw_bases (laws : StateLaws σ) (cover : CoversUnder σ st a v)
    (values : AtFormals st v (ValueAt σ row alive a.store)) :
    MeasureBases row alive st v := by
  intro r tracked
  apply FormsProof.read_version_typed cover
  intro d formal ver ty root type
  obtain ⟨name, t, _, found, entry, _, value⟩ := values.current laws cover formal
  obtain rfl := Option.some.inj (found.symm.trans root)
  obtain rfl := Option.some.inj (entry.symm.trans type)
  rw [Iterations.projection_mode formal]
  exact value.base (tracked d formal)

/-- The node type in the measure obligation is the type of this very read.
This also applies before the check for a supported measure succeeds. -/
theorem raw_measure_read (laws : StateLaws σ) (wf : st.WellFormed = true)
    {r ver : String} (base : VersionTyped st v r) {ty : σ.Ty}
    (root : st.rootVer r = some ver) (type : st.tyOf ver = some ty)
    (plain : st.projectionOf r = none) {path : SPath} {n : SNode σ}
    (member : n ∈ st.nodes) (read : Bounds.ReadsAt st ver path n.name)
    {x : Owned} (content : contentIn (evalAll σ v st) n.name = some (.owned x)) :
    σ.typed x n.ty = true := by
  have base := base ver ty root type
  rw [plain] at base
  obtain ⟨target, hold, typed⟩ := reads_at_typed laws wf read type base content
  obtain ⟨m, mem, name, rfl, _⟩ := hold.node
  have unique := (wf_parts wf).1
  have eq := tyOf_of_mem unique mem
  rw [name, tyOf_of_mem unique member] at eq
  rw [Option.some.inj eq]
  exact (Bool.and_eq_true_iff.mp typed).2

/-- Use the same output for the store edits and for the next selection.
Only the acts already taken contribute edit obligations. -/
theorem acts_version_inputs {acts : List (Act σ)} {prior out : SValuation → Prop} {id : ActId}
    (laws : StateLaws σ) (taken : ActsTaken σ st acts a b prior out)
    (wf : st.WellFormed = true) (formed : st.actsFormed acts = true)
    (input : prior v) (cover : CoversUnder σ st a v)
    (start : ValuesUnder row alive st a prior) (support : ActsSupport row id st acts a prior) :
    ∃ w, out w ∧ KeepsInputs st v w ∧ ActInputs σ st acts a b v w ∧
      (st.applyAll acts).WellFormed = true ∧ CoversUnder σ (st.applyAll acts) b w ∧
      AtFormals (st.applyAll acts) w (ValueAt σ row alive b.store) ∧
      MeasureBases row alive (st.applyAll acts) w := by
  obtain ⟨w, done, kept, ⟨well, raw⟩, steps⟩ := acts_inputs laws taken wf formed input cover
  have values := support.apply laws wf formed taken start w done raw
  exact ⟨w, done, kept, steps, well, raw, values, raw_bases laws raw values⟩

/-- A step of another strand keeps the values at the same valuation,
the parameters' complete versions included. -/
theorem untouched_bases (laws : StateLaws σ) (wf : st.WellFormed = true) (cover : CoversUnder σ st a v)
    (before : AtFormals st v (ValueAt σ row alive a.store)) (carried : CarriedHold σ st v a.entry a.store a.history)
    (entry : b.entry = a.entry) (place : b.place = a.place) (took : b.took = a.took)
    (away : Untouched σ st v a b) :
    CoversUnder σ st b v ∧ AtFormals st v (ValueAt σ row alive b.store) ∧
      MeasureBases row alive st v := by
  obtain ⟨after, _⟩ := untouched_inputs laws wf cover carried entry place took away
  have values := values_untouched before away
  exact ⟨after, values, raw_bases laws after values⟩

end StateProof

namespace DescribeProof

open StateProof ReadyArrivalsProof

variable {R : Reader} {src : SourceProgram} {s : StrandId} {id : ActId} {p : SPt}
  {a : ArrivalAt (R.setting src)} {inputs : SValuation → Prop}

private theorem entry_of_trace {ms : List (Machine SourcePt)}
    (trace : R.Traced src s id ms p a inputs) :
    ∃ history q sig first, history <:+ ms ∧ SymCode.into (R.symbolic src) q = .entry sig ∧
      EntryArrival (R.setting src) sig first ∧ R.AtMachine src history id first ∧
      R.BeginsAt src s id history q first := by
  induction trace with
  | entry ms p sig a into arrival at_ began =>
    exact ⟨ms, p, sig, a, List.suffix_refl _, into, arrival, at_, began⟩
  | along _ _ _ _ _ _ _ _ _ _ ih => exact ih
  | returned _ _ _ _ _ _ _ _ _ _ _ _ _ ih => exact ih
  | settles _ _ _ _ _ _ _ _ _ _ _ ih => exact ih
  | later m ms _ _ _ _ ih =>
    obtain ⟨history, q, sig, first, sub, rest⟩ := ih
    exact ⟨history, q, sig, first, sub.trans (List.suffix_cons m ms), rest⟩

/-- Recover the entry of this strand and activation, even when the next step
of the newest machine will be its first overlapping launch. -/
theorem traced_entry_inputs {env : Env} {start : EntryStart} {received : start.Formed}
    {m : Machine SourcePt} {prior : List (Machine SourcePt)}
    (laws : StateLaws (R.setting src)) (ex : Execution (R.started src start received) env (m :: prior))
    (none_ : NoneTaken m) (trace : R.Traced src s id (m :: prior) p a inputs) :
    ∃ n earlier f q sig, (n :: earlier) <:+ (m :: prior) ∧
      Execution (R.started src start received) env (n :: earlier) ∧ NoneTaken n ∧
      Ready n s f ∧ Reader.Arrives (n :: earlier) s f ∧ R.lastPoint src earlier s f = none ∧
      f.readAct = id ∧ SymCode.into (R.symbolic src) q = .entry sig ∧
      let σ := R.setting src
      let first := R.reading src n earlier s f
      let roots := entryRoots σ sig
      let pair := roots.valuesFor (entryNames σ sig) roots.rootVer (some (entryUses σ sig))
      let initial := entryValuation σ sig first
      let w := initial.supply (pair.2.batch σ (pointFrame σ roots initial first))
      EntryArrival σ sig first ∧ KeepsInputs roots initial w ∧
      CoversUnder σ (stateAtEntry σ sig) first w ∧
      PointValues.SingleBases (stateAtEntry σ sig) w ∧ (∀ r, VersionTyped (stateAtEntry σ sig) w r) ∧
      ∀ row alive, AtFormals (stateAtEntry σ sig) w (ValueAt σ row alive first.store) := by
  obtain ⟨history, q, sig, first, sub, into, entry, _, n, earlier, f, _, _, atEntry,
    ready, arrives, last, act, rfl, _⟩ := entry_of_trace trace
  have pre := atEntry.trans sub
  refine ⟨n, earlier, f, q, sig, pre, execution_suffix _ _ _ ex pre,
    noneTaken_suffix _ _ _ _ ex none_ pre, ready, arrives, last, act, into, ?_⟩
  obtain ⟨keep, _, raw, _⟩ := entry_inputs laws entry
  have like := raw_entry_state laws entry.1
  have values := values_entry (row := []) (alive := fun _ => True) laws entry like raw
  have bases := raw_bases laws raw values
  have all := fun r => bases r (fun _ _ => .inl trivial)
  exact ⟨entry, keep, raw, single_bases_of_read_base (fun r _ x t _ => all r x t),
    all, fun _ _ => values_entry laws entry like raw⟩

end DescribeProof
end Kernel
