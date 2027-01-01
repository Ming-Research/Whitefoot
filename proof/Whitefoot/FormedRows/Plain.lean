module

public import Whitefoot.FormedRows.Source
public import Whitefoot.ContextParts

/-! # Edges of runs and counted loops

A loop header can leave at phase 21. The site's structural judgment
identifies the statement as a counted loop, so that phase cannot index
a list of results.
-/

@[expose] public section


namespace Kernel.FormedRows

open DescribeProof.Formed (prodAt)

variable {c : SiteCode} {f : SourceFn} {pos : SPos} {ph : Nat} {tail : Prop} {act : ActId}

theorem loop_kind (sites : SitesFormed c) (fn : c.base.source.fn? f.name = some f)
    (loop : c.isLoop f.name pos = true) : prodAt f.body pos = some "for_stmt" := by
  obtain ⟨s, hs, ok⟩ := List.any_eq_true.mp loop
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at ok
  obtain ⟨g, found, _, shape⟩ := sites s hs
  rw [ok.1.1, fn] at found
  cases found
  have info : ∃ pi, posInfo f s.first = some pi ∧ pi.stmt.prod = "for_stmt" ∧
      (enterWith f.body s.first 0).isSome = true := by
    cases kind : s.form with
    | run => exact (ok.1.2 kind).elim
    | loop | certified => simpa only [kind] using shape
  obtain ⟨pi, here, stmt, _⟩ := info
  rw [← ok.2, prod_info here, stmt]

theorem refs_ends {K : Control SourcePt → Prop} (home : String → ActId)
    {k : List (String × Held) → Row SourcePt} (rest : ∀ refs, RowEnds K Other (k refs)) :
    ∀ names read, RowEnds K Other (readRefs home names read k)
  | [], read => rest read
  | _ :: names, _ => .read _ _ fun _ => refs_ends home rest names _

def PlainFlow (c : SiteCode) (f : SourceFn) (tail : Prop) (ctl : Control SourcePt) : Prop :=
  Flow c.base.source tail (Next c.base.params c.base.source f) ctl ∨
  ∃ p lo hi refs, ctl = .goto
    { fn := f.name, pos := p, phase := loopLaunchPhase, caller := some (.launch (some (lo, hi)) refs none) }

theorem plain_ends (formed : SourceFormed c.base.params c.base.source)
    (fn : c.base.source.fn? f.name = some f)
    (loop : c.isLoop f.name pos = true → prodAt f.body pos = some "for_stmt")
    (phase : Phase c.base.params c.base.source f pos ph)
    (allowed : prodAt f.body pos = some "return_stmt" → tail) :
    RowEnds (PlainFlow c f tail) Other (c.plainRow {fn := f.name, pos, phase := ph} act) := by
  simp only [SiteCode.plainRow, fn]
  split
  · next cond =>
    have kind := loop (Bool.and_eq_true_iff.mp cond).2
    unfold loopHeaderRow
    split
    · exact .outside _ (by decide +kernel)
    · refine .read _ _ fun _ => .read _ _ fun _ => ?_
      split
      · split
        · exact refs_ends _ (fun _ => .finish _ (Or.inr ⟨_, _, _, _, rfl⟩)) _ _
        · refine .finish _ (Or.inl ⟨rfl, rfl, Phase.leaving (p := pos) (k := 1) ?_⟩)
          rw [kind]
          decide
      · exact .outside _ (by decide +kernel)
  · split
    · rename_i cond
      have kind := loop (Bool.and_eq_true_iff.mp cond).2
      unfold loopEndRow
      split
      · exact .outside _ (by decide +kernel)
      · refine .read _ _ fun _ => ?_
        split
        · exact .write _ _ _ (.finish _ (Or.inl ⟨rfl, rfl, Phase.counting kind (.inl rfl)⟩))
        · exact .outside _ (by decide +kernel)
    · split
      · exact RowEnds.weaken (fun _ h => Or.inl h) (edge_ends following_ok)
      · exact RowEnds.weaken (fun _ h => Or.inl h) (source_ends formed fn phase allowed)

end Kernel.FormedRows
