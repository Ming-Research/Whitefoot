import Whitefoot.DescribeProof.MemberRunRoots
import Whitefoot.SafetyProof.PrefixInduction

/-!
# Comparing the roots selected at a run

Separate questions about the source scope at the first statement from
the effect of installation. Scope and reference classification concern
only the predecessor. Neither requires a reading of the new machine.
-/

namespace Kernel.DescribeProof.MemberStacks

private theorem notKept {fn : SourceFn} {p : SPos} {pi : PosInfo}
    {id n : String} {inside : Option MemberAt} {act : ActId} {refs : List String}
    (owned : isReference fn ((fnPositions fn).length + 1) n = false) :
    (runMember id fn inside act p pi refs).keeps n = false := by
  apply Bool.eq_false_iff.mpr
  intro kept
  simp only [MemberAt.keeps, runMember, Bool.or_eq_true, List.contains_iff_mem] at kept
  rcases kept with used | bound
  · have hit := List.contains_iff_mem.mp (List.mem_filter.mp used).2
    unfold usedRefs at hit
    have yes := (List.mem_filter.mp hit).2
    rw [owned] at yes
    cases yes
  · unfold boundRefs at bound
    have yes := (List.mem_filter.mp bound).2
    simp [owned] at yes

def InScope (m : Machine SourcePt) (g : Frame SourcePt) (fn : SourceFn)
    (p : SPos) (pi : PosInfo) (a : ActId) (n : String) : Prop :=
  let base := reaching g.point.inside g.act
  let home := homeIn g.point.inside g.act
  let outside := namesOutside fn p pi.here
  (a = base ∧
    (n ∈ g.point.refs.map Prod.fst ∨ (n ∈ outside ∧ n ∉ boundRefs fn p pi.here) ∨
      ((∀ z, "%arg." ++ z ≠ n) ∧ m.store.root? (.binding (home n) n) = none)) ∧
    ∀ v, m.store.root? (.binding (home n) n) = some v →
      ∀ d name, .binding d name ∈ v.rootsNamed → (d = base ∨ d = home name) →
        isReference fn ((fnPositions fn).length + 1) name = false ∧ name ∈ outside) ∨
  (¬ Family m base a ∧ ∀ v, (m.asSource).store.root? (.binding a n) = some v → v.targets = none)

open ViewedArrivals ReadyArrivalsProof

variable {b : Started SiteCode} {env : Env} {m u : Machine SourcePt} {s : StrandId}
  {f : Frame SourcePt} {from_ : StepSource}

theorem runReading {ty : SourceTyping} {prior : ReadOrigins.History}
    (accepts : sourceRejections b.code.base.params b.code.base.source ty = []) (formed : SitesFormed b.code)
    (texts : ReaderTexts b.code.base.params b.code.base.source)
    (once : ty.SettlesAsRows b.code.base.params b.code.base.source)
    (entry : (Code.entryStart (P := SourcePt) b).Formed)
    (rows : RowsStayLocalIn b env m) (ex : Execution b env (m :: prior))
    {R : Reader} {src : SourceProgram} (step : stepAt b env m from_ = some u) (ordered : NoneTaken u)
    (ready : Ready (m.asStatements b.code) s f) (run : b.code.launchesRun f.point = true)
    (changed : u.strand? s ≠ m.strand? s) (copies : Copies.All m)
    (scope : ∀ g : Frame SourcePt, f = g.asStatement (viewNames m.running) → Ready m s g →
      ∀ site, b.code.siteAt g.point = some site → site.form = .run →
      ∀ fn, b.code.base.source.fn? site.fn = some fn → site.ready fn g.point = true →
      ∀ p ∈ site.positions, ∀ pi, posInfo fn p = some pi →
      ∀ a n, R.ReadsRoot src (m.asStatements b.code) (prior.map (Machine.asStatements b.code)) s f (.binding a n) →
        InScope m g fn p pi a n) :
    (∀ r, R.ReadsRoot src (m.asStatements b.code) (prior.map (Machine.asStatements b.code)) s f r →
      (u.asStatements b.code).store.root? r = (m.asStatements b.code).store.root? r) ∧
    (∀ a n, R.ReadsRoot src (m.asStatements b.code) (prior.map (Machine.asStatements b.code)) s f (.binding a n) →
      (a ∈ (u.asStatements b.code).store.acts ↔ a ∈ (m.asStatements b.code).store.acts)) := by
  refine ⟨?_, runActs accepts formed texts once entry rows ex step ordered ready run changed⟩
  have reach := newest_reached ex
  have before := ordered.before reach (.step _ _ _ from_ step (.refl _))
  have h := located accepts formed texts once reach before
  have post := located accepts formed texts once (reach.tail step) ordered
  rcases runTurn h formed reach step ordered ready run changed with eq | ⟨g, x, fs, site, fn, es, next, turn⟩
  · rw [eq]
    exact fun _ _ => rfl
  intro r read
  by_cases binding : ∃ a n, r = .binding a n
  case neg => exact turn.nonbinding reach h rows fun a n e => binding ⟨a, n, e⟩
  obtain ⟨a, n, rfl⟩ := binding
  have bound := readAllocated accepts formed texts once entry rows ex before (h.launchLive ready run) read
  rcases (turn.names h).2 with same | ⟨j, e, w, index, inside, base, mem⟩
  · apply turn.noExchange reach h same
    intro d name eq
    cases eq
    exact bound
  obtain ⟨_, _, p, hp, pi, info, made⟩ := turn.arguments index inside
  have raw : Ready m s g := by
    rw [← turn.id]
    obtain ⟨live, lookup, active, _, pending, mode, head, _⟩ := turn.running
    exact ⟨live, x, lookup, active, pending, mode, fs, head⟩
  have facts := scope g turn.view raw site turn.atSite turn.form fn turn.body turn.prepared p hp pi info a n read
  rcases facts with ⟨eq, source, targets⟩ | ⟨outside, plain⟩
  · have same : a = w.base := eq.trans base.symm
    rw [same]
    refine turn.baseRoot h post reach copies (allocatedTargets entry rows reach) index inside base mem n ?_ ?_
    · rw [made]
      rcases source with saved | ⟨seen, free⟩ | empty
      · exact .inl saved
      · exact .inr (.inl ⟨seenSlot seen, free⟩)
      · exact .inr (.inr empty)
    · intro v get d name target hit
      rw [base] at hit
      obtain ⟨owned, seen⟩ := targets v get d name target hit
      rw [made]
      exact ⟨notKept owned, seenSlot seen⟩
  · refine turn.externalRoot h post reach index inside base mem n bound (by rw [base]; exact outside) ?_
    simpa only [Machine.asStatements, turn.sites, Bool.false_eq_true, ↓reduceIte] using plain

/-- Use the same indexed history for the saved arguments and the reader.
Only strict predecessors need ownership edges. The remaining scope
condition refers to the old machine alone. -/
theorem runReadingAt {Ty : Type} [DecidableEq Ty] {Q : SeqRun (Started SiteCode) SourcePt Ty}
    {ms : Nat → Machine SourcePt} {j : Nat} {ty : SourceTyping}
    (accepts : sourceRejections Q.code.code.base.params Q.code.code.base.source ty = []) (formed : SitesFormed Q.code.code)
    (texts : ReaderTexts Q.code.code.base.params Q.code.code.base.source)
    (once : ty.SettlesAsRows Q.code.code.base.params Q.code.code.base.source)
    (entry : (Code.entryStart (P := SourcePt) Q.code).Formed)
    (rows : RowsStayLocalIn Q.code Q.env (ms j)) (path : RunTo Q.code Q.env ms j)
    (edges : EarlierEdges Q ms j)
    {R : Reader} {src : SourceProgram} (step : stepAt Q.code Q.env (ms j) from_ = some u) (ordered : NoneTaken u)
    (ready : Ready ((ms j).asStatements Q.code.code) s f) (run : Q.code.code.launchesRun f.point = true)
    (changed : u.strand? s ≠ (ms j).strand? s)
    (scope : ∀ g : Frame SourcePt, f = g.asStatement (viewNames (ms j).running) → Ready (ms j) s g →
      ∀ site, Q.code.code.siteAt g.point = some site → site.form = .run →
      ∀ fn, Q.code.code.base.source.fn? site.fn = some fn → site.ready fn g.point = true →
      ∀ p ∈ site.positions, ∀ pi, posInfo fn p = some pi →
      ∀ a n, R.ReadsRoot src ((ms j).asStatements Q.code.code)
        ((PrefixInduction.prior ms j).map (Machine.asStatements Q.code.code)) s f (.binding a n) →
        InScope (ms j) g fn p pi a n) :
    (∀ r, R.ReadsRoot src ((ms j).asStatements Q.code.code)
        ((PrefixInduction.prior ms j).map (Machine.asStatements Q.code.code)) s f r →
      (u.asStatements Q.code.code).store.root? r = ((ms j).asStatements Q.code.code).store.root? r) ∧
    (∀ a n, R.ReadsRoot src ((ms j).asStatements Q.code.code)
        ((PrefixInduction.prior ms j).map (Machine.asStatements Q.code.code)) s f (.binding a n) →
      (a ∈ (u.asStatements Q.code.code).store.acts ↔ a ∈ ((ms j).asStatements Q.code.code).store.acts)) := by
  have reach := path.started (Nat.le_refl j)
  have before := ordered.before reach (.step _ _ _ from_ step (.refl _))
  have copies := (copiesAndTargets accepts formed texts once entry rows path before
    (running_of_stepAt step) edges).1
  exact runReading accepts formed texts once entry rows (PrefixInduction.actual path)
    step ordered ready run changed copies scope

#print axioms runReading
#print axioms runReadingAt

end Kernel.DescribeProof.MemberStacks
