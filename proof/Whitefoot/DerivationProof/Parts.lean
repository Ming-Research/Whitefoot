import Whitefoot.DerivationParts
import Whitefoot.DerivationProof.Compose

/-! # Soundness of refuting a part of a completed problem -/

namespace Kernel

open Der

theorem Der.St.PartOf.holds {q st : St} (h : q.PartOf st) {I : Interp}
    (hs : st.Holds I) : q.Holds I := by
  obtain ⟨hr, hl, hi, hd, hc⟩ := hs
  refine ⟨fun r m => hr r (h.reads.subset m), ?_, ?_, ?_, fun c m => hc c (h.choices m)⟩
  · intro l m
    exact hl l (List.mem_append.mpr ((List.mem_append.mp m).imp (fun a => h.lits a) (fun a => h.bounds a)))
  · intro i m
    exact hi i (List.mem_append.mpr ((List.mem_append.mp m).imp (fun a => h.facts a) (fun a => h.insts a)))
  · intro d m
    obtain ⟨d', m', he⟩ := h.defs d m
    rw [← he]
    exact hd d' m'

theorem derPartSound : DerPartSound := by
  rintro s q e h href ⟨I, hs⟩
  exact derDecisionSound derTheorySound s q I (h.holds hs) href

/-- Refuting part of the negation suffices for truth in every model. -/
theorem derPartGoal {p : Problem} {q : Elab} {s : Strategy} {I : Interp}
    (hw : p.WellFormed) (hm : Model p I) (h : q.st.PartOf (elaborate p .negated).st)
    (href : q.refuted s = true) : p.goal.holds I := by
  refine Classical.byContradiction fun hn => ?_
  obtain ⟨J, hj, _⟩ := NamesProof.elaborate_ext (u := .negated) hw hm hn
  exact derPartSound s q _ h href ⟨J, hj⟩

end Kernel
