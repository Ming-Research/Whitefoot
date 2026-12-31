module

public import Whitefoot.ViewsProof.Consumed
public import Whitefoot.ViewsProof.Constants
public import Whitefoot.ViewsProof.Grounds
public import Whitefoot.ViewsProof.Overlap
public import Whitefoot.ViewsProof.Typed
public import Whitefoot.ViewsProof.Written
public import Whitefoot.ViewsStatements

/-!
# Two agreeing views of an accepted program realize it

The proofs of `ViewsStatements.lean`, each from the files beside this one.
-/

@[expose] public section


namespace Kernel

open ViewsProof

theorem viewsRealize : ViewsRealize := by
  intro C P T K _ _ _ _ _ c env tc pr bodies prog states vm nodeOf val own calls h rest
  obtain ⟨inv, p, const2, reads⟩ := h.constArgs
  obtain ⟨_, copyAt, exchanges⟩ := h.exchanges
  have cl := clauses h.agree.program
  have typed := callsTyped_of_views h.agree calls h.read h.formations h.events
  obtain ⟨formed, names, entry, takes, steps, selects, ⟨walks, values⟩, edges, cells⟩ := rest
  refine ⟨own, formed, programArgs_of_views h.agree h.calls typed exchanges, typed,
    tailArgs_of_views h.agree calls,
    rowsCover_of_views h.agree calls (constArgs_of_const2 const2 reads) typed h.parts h.constants,
    cl.writes, refArgs_of_views h.agree h.calls, names, entry, takes, fun m _ => ⟨steps m, ?_⟩,
    ⟨fun m _ => walks m, fun m _ => values m⟩, fun m m' src _ => edges m m' src, cells⟩
  intro s st f fn j run point p q answer
  obtain ⟨rest, frames⟩ := run.1.2.2.2.2.2
  have there : ∃ x, nodeAt? tc bodies pr fn j = some x := by
    rcases (steps m run.2 s st f rest run.1 frames).2 with ⟨fn', j', at', ok, _⟩ | ⟨_, _, _, ends⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (point.symm.trans at'))
      unfold frameRealizes frameRealizesAt at ok
      obtain ⟨x, found, _⟩ := (Option.any_eq_true _ _).mp ok
      exact ⟨x, found⟩
    · unfold MemberControl.ends at ends
      split at ends
      · simp only [MemberControl.resumes, Bool.and_eq_true, Option.isNone_iff_eq_none] at ends
        rw [point] at ends
        exact nomatch ends.1.1.1
      · cases ends
  obtain ⟨⟨x, st0, node⟩, at'⟩ := there
  obtain ⟨b, hb, _, hn, _⟩ := nodeAt?_some at'
  obtain ⟨g, v, hg, hv, _⟩ := view_exists cl.functions cl.numbered hb hn
  obtain ⟨one, two⟩ := selects m s st f fn j b run point hb p q answer
  exact ⟨b, hb, apartGround_of_views h.agree h.rows hb hn hg hv answer one two⟩

theorem viewsCoverWrites : ViewsCoverWrites := by
  intro C P T K _ _ _ _ _ R prog r vm agree runs projection real
  exact rowKind_of_views true agree runs projection real

theorem viewsCoverReads : ViewsCoverReads := by
  intro C P T K _ _ _ _ _ R prog r vm agree runs projection real
  exact rowKind_of_views false agree runs projection real

theorem viewsOverlapSound : ViewsOverlapSound := by
  intro C P T _ _ _ c env r m cells answers held
  exact resolvedOverlapAt cells answers held

end Kernel
