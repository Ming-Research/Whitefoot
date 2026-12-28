import Whitefoot.DescribeProof.Forms.SlotValues
import Whitefoot.DescribeProof.Forms.Start
import Whitefoot.DescribeProof.RootTypes.Proved

/-!
# The result held between two rows (#2124)

At phase 1 the machine can read the result of a call or of making a
handle. Recover the producing edge from the code at the current point.
In particular a join cannot have merged this name with another result.
-/

namespace Kernel.FormsProof

open DescribeProof
open DescribeProof.Formed (liveEdges live_edge edge_at)
open DescribeProof.RootTypes (chainOf_none chainOf_some takenName evalPhase)

namespace SlotOrigin

variable {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {fn : SourceFn}
  {settled : List (SPt × HeaderInfo)} {sig : EntrySig σ} {code : SrcCode σ}
  {derives : State σ → Obligation → Bool} {pt : SourcePt} {x : String}

/-- A result supplied on this edge, before or after the leaves of a part move. -/
def SuppliesWith (B : Held → Prop) (x : String) (e : SymEdge σ) : Prop :=
  e.passed = [] ∧ ((∃ c, e.call = some c ∧ c.info.result = x) ∨
    ((∀ h, B h) ∧ e.call = none ∧ ∃ ty, Act.own x ty ∈ e.acts))

abbrev Supplies (x : String) (e : SymEdge σ) := SuppliesWith (fun _ => True) x e

variable {B : Held → Prop}

/-- With no intervening header or invariant the last step starts at the
source itself or at the separate point for the call's continuation. -/
theorem supplied (P : RootTypes.Placed prm sp src fn settled code derives) (entry : sp.entry fn = some sig)
    {e : SymEdge σ} (he : e ∈ liveEdges prm sp src fn) (gives : SuppliesWith B x e) :
    SlotOrigin B code x (.step (chainOf fn (sp.localInvariant fn) e).2.2.1.1
      (chainOf fn (sp.localInvariant fn) e).2.2.1.2) := by
  rcases gives with ⟨passed, ⟨c, called, name⟩ | ⟨all, none_, ty, mem⟩⟩
  · obtain ⟨keep, _, shape⟩ := chainOf_some fn (sp.localInvariant fn) e called
    have listed : (e.callPoint, Into.continuation (SPt.of e.src) e.acts c.info (c.after.partition keep).2) ∈
        (buildFn prm sp src fn settled).table := by
      rw [Formed.buildFn_table _ _ _ fn settled entry]
      refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
        (List.mem_flatMap.2 ⟨_, List.mem_map.2 ⟨e, he, rfl⟩, ?_⟩))))
      rw [shape, passed]
      exact List.mem_cons_self
    have into : SymCode.into code e.callPoint =
        .continuation (SPt.of e.src) e.acts c.info (c.after.partition keep).2 := P.into _ listed
    rw [shape, passed]
    apply SlotOrigin.step
    change SlotOrigin B code x (SymCode.into code e.callPoint)
    rw [into]
    exact .result name
  · rw [chainOf_none fn _ e none_, passed]
    exact .made all mem

/-- The predecessor is determined by the point, including whether a
part move delayed evaluation to the second row. -/
theorem at_unique (P : RootTypes.Placed prm sp src fn settled code derives) (entry : sp.entry fn = some sig)
    (caller : pt.caller = none) (later : pt.phase ≠ 0) (producer : Nat) {i : Into σ SPt}
    (mem : (SPt.of pt, i) ∈ (buildFn prm sp src fn settled).table)
    (back : ∀ e ∈ liveEdges prm sp src fn, e.dst = pt →
      e.src.pos = pt.pos ∧ e.src.phase = producer ∧ SuppliesWith B x e) :
    SlotOrigin B code x (SymCode.into code (SPt.of pt)) := by
  have into : SymCode.into code (SPt.of pt) = i := P.into _ mem
  rw [into]
  rcases Formed.machine_entry prm sp src fn settled entry caller mem with
    first | ⟨_, _, _, _, e, he, dst, headed, _⟩ | ⟨r, found, same, _⟩
  · rw [first, Formed.entry_phase] at later
    exact (later rfl).elim
  · rw [(back e he dst).2.2.1] at headed
    cases headed
  · rcases RootTypes.joined_shape prm sp src fn found with ⟨e, he, dst, _, shape⟩ |
        ⟨_, _, _, _, _, e, he, e', he', dst, dst', apart⟩
    · rw [(Prod.mk.inj (same.symm.trans shape)).2]
      exact supplied P entry he (back e he dst).2.2
    · obtain ⟨pos, phase, _⟩ := back e he dst
      obtain ⟨pos', phase', _⟩ := back e' he' dst'
      obtain ⟨_, fnEq, plain, _⟩ := edge_at prm sp src fn (live_edge he).1
      obtain ⟨_, fnEq', plain', _⟩ := edge_at prm sp src fn (live_edge he').1
      exact (apart (RootTypes.source_same (fnEq.trans fnEq'.symm) (pos.trans pos'.symm)
        (phase.trans phase'.symm) (plain.trans plain'.symm))).elim

end SlotOrigin

variable {R : Reader} {src : SourceProgram} {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {strand : Strand SourcePt} {fn : SourceFn} {s0 : Tree}
  {st0 : State (R.setting src)} {inputs : SValuation → Prop}

theorem Here.supplied_value {B : Held → Prop} (h : Here R src m prior s f strand fn s0 st0 inputs)
    (accepts : R.Accepts src) (reads : R.Reads src) (laws : StateLaws (R.setting src))
    (later : f.point.phase ≠ 0) (producer : Nat) (x : String)
    (owns : ∀ u, B (.owned u))
    (back : ∀ e ∈ liveEdges (R.params src) (R.stateParams src) (R.source src) fn, e.dst = f.point →
      e.src.pos = f.point.pos ∧ e.src.phase = producer ∧
        SlotOrigin.SuppliesWith B x e) :
    SlotValueWith B st0 inputs x := by
  obtain ⟨settled, sig, entry, _, P, _⟩ := RootTypes.part_placed R src accepts reads laws h.mem
  have ordered := (RootTypes.code_induction P.formed (fun _ _ => True) (fun _ _ _ _ _ => trivial)
    (SPt.of f.point) st0 h.state).1
  obtain ⟨i, mem⟩ := P.only _ ordered h.named
  exact SlotOrigin.value owns laws P.formed (Formed.accepted_wellFormed R src accepts reads laws)
    (traced_run h.traced) st0 h.state (SlotOrigin.at_unique P entry h.caller later producer mem back)

theorem Here.result_value {B : Held → Prop} (h : Here R src m prior s f strand fn s0 st0 inputs)
    (accepts : R.Accepts src) (reads : R.Reads src) (laws : StateLaws (R.setting src))
    (one : f.point.phase = 1)
    (owns : ∀ u, B (.owned u))
    (back : ∀ e ∈ liveEdges (R.params src) (R.stateParams src) (R.source src) fn, e.dst = f.point →
      e.src.pos = f.point.pos ∧ e.src.phase = evalPhase fn f.point.pos ∧
        SlotOrigin.SuppliesWith B (takenName f.point.pos) e) :
    SlotValueWith B st0 inputs (takenName f.point.pos) :=
  h.supplied_value accepts reads laws (by omega) (evalPhase fn f.point.pos) (takenName f.point.pos) owns back

/-- Both a propagating let and a match take the result of an entered call.
Their continuations name that result even after a part move. -/
theorem Here.taken_value (h : Here R src m prior s f strand fn s0 st0 inputs)
    (accepts : R.Accepts src) (reads : R.Reads src) (laws : StateLaws (R.setting src))
    (one : f.point.phase = 1) (taking : RootTypes.Taking (RootTypes.rowStmt fn f.point.pos s0)) :
    SlotValueWith (fun value => value.targets = none) st0 inputs (takenName f.point.pos) := by
  refine h.result_value (B := fun value => value.targets = none) accepts reads laws one (fun _ => rfl) ?_
  intro e he dst
  obtain ⟨mem, none_⟩ := live_edge he
  have at_ := (edge_at _ _ _ fn mem).1
  have stands := h.stands
  rw [← dst] at stands one taking ⊢
  obtain ⟨⟨pos, first⟩, passed, c, called, name, _⟩ := RootTypes.takes_back reads h.mem at_ none_ one stands taking
  exact ⟨pos.symm, by rw [pos]; exact first, passed, .inl ⟨c, called, name⟩⟩

end Kernel.FormsProof
