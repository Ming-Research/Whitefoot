module

public import Whitefoot.DescribeProof.ClauseReads.RootsCounter
public import Whitefoot.DescribeProof.ClauseReads.RootsSites
public import Whitefoot.DescribeProof.Forms.Points
public import Whitefoot.DescribeProof.Headers.Carry
public import Whitefoot.DescribeProof.MeasuredPoint
public import Whitefoot.DescribeProof.Compose

/-! # The machines an activation's walk reads

No machine stands at a loop's header, and a run that reads an execution reads
one machine at least. -/

@[expose] public section


namespace Kernel.StateProof
open Extend DescribeProof ReferentVersions

variable {R : Reader} {src : SourceProgram}

section HeaderPoints
open DescribeProof.Formed

private theorem header_class {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {code : Source}
    {f : SourceFn} {settled : List (SPt × HeaderInfo)} {sig : EntrySig σ} (entry : sp.entry f = some sig)
    {y e : SPt} {acts : List (Act σ)} {info : HeaderInfo}
    (mem : (y, .header e acts info) ∈ (buildFn prm sp code f settled).table) :
    tagClass y.tag = 1 ∨ tagClass y.tag = 4 := by
  obtain ⟨_, _, _, _, rfl, _⟩ := header_part entry mem
  exact .inr tagClass_header

/-- No machine stands at a loop's header, so other sources never change an
arrival there. -/
theorem machine_no_header (reads : R.Reads src) (pt : SourcePt) {e : SPt}
    {acts : List (Act (R.setting src))} {info : HeaderInfo}
    (into : SymCode.into (R.symbolic src) (SPt.of pt) = .header e acts info) : False := by
  have off : tagClass (SPt.of pt).tag = 0 ∨ tagClass (SPt.of pt).tag = 2 := by
    unfold SPt.of
    dsimp only
    split
    · exact .inr (by decide)
    · exact .inl (by decide)
  have mem := RootsLive.into_listed reads into (fun eq => by cases eq)
  rw [symbolic_table] at mem
  obtain ⟨f, hf, mem⟩ := List.mem_flatMap.mp mem
  obtain ⟨_, table, _, _⟩ := part_nexts R src f
  rw [table] at mem
  obtain ⟨_, entry, _⟩ := reads.entry f hf
  rcases header_class entry mem with c | c <;> rcases off with o | o <;> rw [o] at c <;> cases c

end HeaderPoints

/-- The machines before turn `k`, the newest first. -/
abbrev MeasureHistory.past (x : MeasureHistory R src) (k : Nat) : List (Machine SourcePt) :=
  (List.range k).reverse.map x.ms

theorem traced_machine {s : StrandId} {act : ActId} {ms : List (Machine SourcePt)} {p : SPt}
    {a : ArrivalAt (R.setting src)} {prior : SValuation → Prop} (trace : R.Traced src s act ms p a prior) :
    ms ≠ [] := by
  induction trace with
  | entry ms p sig a _ _ _ began =>
    obtain ⟨_, _, _, _, _, sub, _⟩ := began
    rintro rfl
    cases List.suffix_nil.mp sub
  | along _ _ _ _ _ _ _ _ _ _ ih => exact ih
  | returned _ _ _ _ _ _ _ _ _ _ _ _ _ ih => exact ih
  | later => exact List.cons_ne_nil _ _
  | settles => exact List.cons_ne_nil _ _

end Kernel.StateProof
