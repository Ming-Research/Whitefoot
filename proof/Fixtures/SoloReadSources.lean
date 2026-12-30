import Whitefoot.SoloOffsets
import Whitefoot.SafetyProof.MemberLaunch

/-! # A member reads the current header under its own activation. -/

namespace SoloReadSources
open Kernel CallProof

variable {c : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt} {n j : Nat}
  {f : Frame SourcePt} {p q : SitePlace} {h : Ledger} {k l : Nat}

example (run : RunTo c env ms n) (lt : j < n)
    (a : SoloOffset.Visit c env (ms j) f k p h) (b : SoloOffset.Visit c env (ms j) f l q h)
    (first : a.first = ms (j+1)) (second : b.first = ms (j+1)) :
    ∃ (ka kb : MemberKey) sa sb es cs next es' cs' next', ka.index = k ∧ kb.index = l ∧
      MemberLaunch c env ms n j sa f es cs next a.strand ka ∧
      MemberLaunch c env ms n j sb f es' cs' next' b.strand kb := by
  obtain ⟨ka, sa, es, cs, next, i, _, left⟩ := a.indexed run lt first
  obtain ⟨kb, sb, es', cs', next', i', _, right⟩ := b.indexed run lt second
  exact ⟨ka, kb, sa, sb, es, cs, next, es', cs', next', i, i', left, right⟩

example (a : SoloOffset.Visit c env (ms j) f k p h) {i pos v : Nat}
    {loop : SPos} {holder : String} {root : SRoot}
    (inside : p.localHeader loop = true)
    (read : a.observed (h.atLaunch c.code.base.params c.code.base.source f) i
      (.header loop holder root pos) = some v)
    (absent : ∀ g, rowFrame? a.last (.strand a.strand) = some g →
      ∀ e, (a.ledger.atLaunch c.code.base.params c.code.base.source g).headers (a.strand, 0)
        (targetName loop holder) = some e → e.values[pos]?.join ≠ some v) : False := by
  obtain ⟨g, frame, e, lookup, _, got⟩ := a.local_header inside read
  exact absent g frame e lookup got

end SoloReadSources
