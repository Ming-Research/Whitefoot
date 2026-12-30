import Whitefoot.SoloReadSources
import Whitefoot.SoloAgreement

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

section Shared

variable {σ : StateSetting} {launch left right : State σ} {shared : Option (String × String)}
  {initial u v : SValuation}

/-- Joint numbering can compare stored contents before any merge is attempted. -/
example (a : SoloState.Agrees launch shared initial left u)
    (b : SoloState.Agrees launch shared initial right v)
    {x : String} (common : SitePair.shares (launch, shared) x = true) :
    contentIn (evalAll σ u left) x = contentIn (evalAll σ v right) x :=
  a.compare b common

example (b : Counted) :
    SitePair.shares (launch, some (b.value, b.ver)) b.value = false ∧
    SitePair.shares (launch, some (b.value, b.ver)) b.ver = false := by
  simp [SitePair.shares]

example (a : SoloState.Agrees launch shared initial left u)
    {j : String} (old : launch.namesJoin j = true) (different : initial.took j ≠ u.took j) : False :=
  different (a.choices j old)

end Shared

end SoloReadSources

namespace SoloReadSources
open Kernel CallProof

/-- The supplied history may end before the launch. Neither visit needs
to assume a transition at the next turn of that history. -/
example {c : Started SiteCode} {env : Env} {ms : Nat → Machine SourcePt}
    {ss : Nat → StepSource} {j : Nat} {f : Frame SourcePt} {p q : SitePlace}
    {h : Ledger} {k l : Nat} (prior : SelectedPrefix c env ms ss j)
    (a : SoloOffset.Visit c env (ms j) f k p h) (b : SoloOffset.Visit c env (ms j) f l q h) :
    ∃ path choices, SelectedPrefix c env path choices (j+1) ∧
      (∀ i ≤ j, path i = ms i) ∧ (∀ i < j, choices i = ss i) ∧
      a.first = path (j+1) ∧ b.first = path (j+1) :=
  a.extend_pair prior b

end SoloReadSources

namespace SoloReadSources
open Kernel CallProof MemberEntry

example {R : Reader} {src : SourceProgram} {start : EntryStart} {received : start.Formed}
    {env : Env} {permits : HostPermits} {ms : Nat → Machine SourcePt} {ss : Nat → StepSource}
    {j : Nat} {f : Frame SourcePt} {p q : SitePlace} {h : Ledger} {k l : Nat}
    (w : Witness R) (accepted : R.Accepts src) (base : R.TrustedBase permits src env start)
    (prior : SelectedPrefix (R.started src start received) env ms ss j)
    (a : SoloOffset.Visit (R.started src start received) env (ms j) f k p h)
    (b : SoloOffset.Visit (R.started src start received) env (ms j) f l q h) :
    ∃ path choices, ∃ cut : SelectedPrefix (R.started src start received) env path choices (j+1),
      (∀ i ≤ j, path i = ms i) ∧ (∀ i < j, choices i = ss i) ∧
      a.first = path (j+1) ∧ b.first = path (j+1) ∧
      ∃ st es cs next ka kb,
        ∃ left : MemberLaunch (R.started src start received) env path (j+1) j st f es cs next a.strand ka,
        ∃ right : MemberLaunch (R.started src start received) env path (j+1) j st f es cs next b.strand kb,
        ka.index = k ∧ kb.index = l ∧ MemberEntry.Entry a.first a.strand ka ∧ MemberEntry.Entry b.first b.strand kb ∧
        (LaunchInputs w src start received cut.run left → BirthValues w src start received cut.run left) ∧
        (LaunchInputs w src start received cut.run right → BirthValues w src start received cut.run right) :=
  a.paired prior b w accepted base

end SoloReadSources
