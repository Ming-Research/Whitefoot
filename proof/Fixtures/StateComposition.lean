import Whitefoot.DescribeProof.EntryArrivals
import Whitefoot.DescribeProof.ClauseReads.Entry
import Whitefoot.ObligationProblem.DerivesProof
import Whitefoot.StateProof.Header.Inside
import Whitefoot.StateProof.Header.Lists
import Whitefoot.StateProof.Header.Listed
import Whitefoot.StateProof.Components

open Kernel

example : ValueActsCovered := provedValueActsCovered
example : EdgeActsCovered := provedEdgeActsCovered
example : EntryCovered := provedEntryCovered
example : JoinBoundsHold := provedJoinBoundsHold
example : JoinKeepsCovered := provedJoinKeepsCovered
example : HeaderCoversEveryIteration := provedHeaderCoversEveryIteration
example : CallReadMapAgrees := provedCallReadMapAgrees
example : CallContinuationCovered := provedCallContinuationCovered
example : LocalInvariantHolds := provedLocalInvariantHolds
example : UninhabitedBodyDerivesAll := provedUninhabitedBodyDerivesAll

#print axioms provedValueActsCovered
#print axioms provedEdgeActsCovered
#print axioms provedEntryCovered
#print axioms provedJoinBoundsHold
#print axioms provedJoinKeepsCovered
#print axioms provedHeaderCoversEveryIteration
#print axioms provedCallReadMapAgrees
#print axioms provedCallContinuationCovered
#print axioms provedLocalInvariantHolds
#print axioms provedUninhabitedBodyDerivesAll

namespace StateComposition

-- Both machines come from the same execution. No coverage hypothesis is
-- needed to identify the declaration's value in either store.
theorem constants {R : Reader} {src : SourceProgram} {start : EntryStart} {received : start.Formed}
    {env : Env} {ms : List (Machine SourcePt)} (reads : R.Reads src)
    (ex : Execution (R.started src start received) env ms)
    {e m : Machine SourcePt} (he : e ∈ ms) (hm : m ∈ ms)
    (f : RelFrame (R.setting src).toRelSetting) (entry : f.entry = e.store) (now : f.now = m.store) :
    ConstantsKept (R.setting src).toRelSetting e.store m.store ∧
    ConstantsInStore (R.setting src).toRelSetting f := by
  have both : ∀ x ty k, (R.setting src).constant x = some (ty, k) →
      ∃ w, e.store.get? ⟨.constant x, []⟩ = some (.owned w) ∧
        m.store.get? ⟨.constant x, []⟩ = some (.owned w) ∧
        ∀ z, k = some z → ∃ b s, w = .int b s z := by
    intro x ty k hk
    obtain ⟨w, present, h⟩ := DescribeProof.EntryRows.constant_there
      (env := env) (received := received) reads hk
    exact ⟨w, present e (ClauseReads.reaches_of_mem ex he), present m (ClauseReads.reaches_of_mem ex hm), h⟩
  constructor
  · intro x ty k hk
    obtain ⟨_, a, b, -⟩ := both x ty k hk
    exact a.trans b.symm
  · intro x ty k hk
    obtain ⟨w, a, b, value⟩ := both x ty k hk
    rw [entry, now, a, b]
    refine ⟨rfl, ?_⟩
    intro z h hz eq
    cases eq
    obtain ⟨bits, signed, rfl⟩ := value z hz
    exact ⟨bits, signed, rfl⟩

example (σ : StateSetting) (laws : StateLaws σ) (st : State σ) (o : Obligation)
    (f : RelFrame σ.toRelSetting) (v : SValuation)
    (yes : ObligationProblem.derives st o = true) (models : ModelsUnder σ st f v)
    (held : frameReads σ f o.rootReads = true) (sources : FrameSources σ st v f o.readUses)
    (folded : ConstantsInStore σ.toRelSetting f) : ObligationHolds σ.toRelSetting f o :=
  stateDerivationSound σ laws st o f v yes models held sources folded

open StateProof.HeaderPlaces

-- A selected direct consume on the listed version chain cannot be
-- explained by a list of proper parts, even if a later write refills it.
theorem consumed {σ : StateSetting} {st entering input : State σ} {nexts : List (State σ)}
    {h : HeaderInfo} {r old now prior : String} {known : String → Option Differing}
    {d : Differing} {pj : Option String}
    (kept : h.keptByNexts entering nexts = true) (next : input ∈ nexts)
    (first : entering.rootVer r = some old) (last : input.rootVer r = some now)
    (plain : st.projectionOf r = none)
    (listed : (st.writeVersion r prior [] .consumed).differing σ r pj (h.placesOf r) known = some d)
    (ordinary : h.summaries.any (·.1 == r) = false) (counter : h.counted.map (·.root) ≠ some r) :
    h.writes.any (fun w => w.1 == r && w.2.whole) = true := by
  apply Classical.byContradiction
  intro no
  have off := Bool.eq_false_iff.2 no
  have part : h.takesPart r = true := by simp [HeaderInfo.takesPart, ordinary, counter, off]
  have ok := (backedge_listed kept next part first last).1
  have parts : PartsOnly (h.placesOf r) := by
    intro c hc
    refine ⟨Bool.eq_false_iff.2 ?_, Bool.eq_false_iff.2 (List.any_eq_false.1 ok c hc)⟩
    intro whole
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hc
    obtain ⟨mem, name⟩ := List.mem_filter.1 hx
    exact List.any_eq_false.1 off x mem (Bool.and_eq_true_iff.2 ⟨name, whole⟩)
  exact parts.no_root ((direct_out listed).2 plain) (by simp)

end StateComposition
