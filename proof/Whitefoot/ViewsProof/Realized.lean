import Whitefoot.ViewsProof.Consumed
import Whitefoot.ViewsProof.Constants
import Whitefoot.ViewsProof.Grounds
import Whitefoot.ViewsProof.Overlap
import Whitefoot.ViewsProof.Typed
import Whitefoot.ViewsProof.Written
import Whitefoot.ViewsStatements

/-!
# Two agreeing views of an accepted program realize it

The proofs of `ViewsStatements.lean`, each from the files beside this one.
-/

namespace Kernel

open ViewsProof

theorem viewsRealize : ViewsRealize := by
  intro C P T K _ _ _ _ c env tc pr bodies prog states vm nodeOf val own calls h rest
  obtain ⟨inv, p, const2, reads⟩ := h.constArgs
  obtain ⟨_, copyAt, exchanges⟩ := h.exchanges
  have cl := clauses h.agree.program
  have typed := callsTyped_of_views h.agree calls h.read h.formations h.events
  obtain ⟨formed, names, entry, takes, steps, selects, ⟨walks, values⟩, edges, cells⟩ := rest
  refine ⟨own, formed, programArgs_of_views h.agree h.calls typed exchanges, typed,
    tailArgs_of_views h.agree calls,
    rowsCover_of_views h.agree calls (constArgs_of_const2 const2 reads) typed h.parts h.constants,
    cl.writes, refArgs_of_views h.agree h.calls, names, entry, takes, ?_,
    ⟨fun m _ => walks m, fun m _ => values m⟩, fun m m' src _ => edges m m' src, cells⟩
  intro m _ s st f run
  obtain ⟨fn, j, point, step, joins⟩ := steps m s st f run
  refine ⟨fn, j, point, step, joins, fun p q answer => ?_⟩
  have there : ∃ x, nodeAt? tc bodies pr fn j = some x := by
    cases at' : nodeAt? tc bodies pr fn j with
    | some x => exact ⟨x, rfl⟩
    | none =>
      unfold stepRealizes stepRealizesAt at step
      rw [at'] at step
      simp at step
  obtain ⟨⟨x, st0, node⟩, at'⟩ := there
  obtain ⟨b, hb, _, hn, _⟩ := nodeAt?_some at'
  obtain ⟨g, v, hg, hv, _⟩ := view_exists cl.functions cl.numbered hb hn
  obtain ⟨one, two⟩ := selects m s st f fn j b run point hb p q answer
  exact ⟨b, hb, apartGround_of_views h.agree h.rows hb hn hg hv answer one two⟩

theorem viewsCoverWrites : ViewsCoverWrites := by
  intro C P T K _ _ _ _ R prog r vm agree runs real
  exact rowKind_of_views true agree runs (fun h => nomatch h) real

theorem viewsCoverReads : ViewsCoverReads := by
  intro C P T K _ _ _ _ R prog r vm agree runs projection real
  exact rowKind_of_views false agree runs (fun _ => projection) real

theorem viewsOverlapSound : ViewsOverlapSound := by
  intro C P T _ _ c env r m cells answers held
  exact resolvedOverlapAt cells answers held

end Kernel
