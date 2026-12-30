import Whitefoot.LaunchPrefix
import Whitefoot.SoloOffsets
import Whitefoot.LaunchQuotients

/-! # Comparing the two solo observations at a launch [PAR-1, PAR-2]

The order is determined by the two member indices. Each member uses its own
last reads and its current local header records. All other offsets use the ledger
at the pending launch, including the two endpoints of an empty range. -/

namespace Kernel.LaunchFrame

variable {c : Started SiteCode} {env : Env} {history : Machine SourcePt → Ledger}
    {m : Machine SourcePt} {f : Frame SourcePt} {k j : Nat} {p q : SitePlace}
    {ask : Option (List Stated)} {l r : Loc String} {v w : Valuation}

theorem actualOrder {pt : SourcePt}
    (pair : (siteReading c env history).Pair c.code.judges pt k j p q ask l r) :
    decide (j < k) ∈ ordersOf ask := by
  cases ask with
  | none => cases decide (j < k) <;> simp [ordersOf]
  | some rels =>
    have lt : k < j := pair.asked.1
    simp [ordersOf, Nat.not_lt.mpr (Nat.le_of_lt lt)]

/-- The second member must have the same enclosing path and exclusions.
A matching function and depth alone do not imply this. -/
theorem actualKeys {src : Source} {s : SitePair} (found : sitePairOf src p q = some s)
    (outer : p.path.take p.depth = q.path.take q.depth) (held : p.withheld = q.withheld) :
    s.key false = p.key ∧ s.key true = q.key := by
  unfold sitePairOf at found
  split at found
  · rename_i test
    obtain ⟨fn, _⟩ := Bool.and_eq_true_iff.mp test
    obtain ⟨g, lookup, rfl⟩ := Option.map_eq_some_iff.mp found
    have name : g.name = p.fn := by
      unfold Source.fn? at lookup
      have got := List.find?_some (p := fun x : SourceFn => x.name == p.fn) lookup
      simpa using got
    change (⟨g.name, p.path.take p.depth, p.path.drop p.depth, p.withheld⟩ : SoloKey) = p.key ∧
      (⟨g.name, p.path.take p.depth, q.path.drop q.depth, p.withheld⟩ : SoloKey) = q.key
    rw [name]
    exact ⟨rfl, by rw [SitePlace.key, outer, held, beq_iff_eq.mp fn]⟩
  · contradiction

/-- Row separation remains independent of the state derivation. -/
theorem missingMerge {src : Source} {R : SoloReader src}
    (absent : pairMerged R ask.isSome p q = none) (x : Query String) (rel : x.isApart = false) :
    siteAnswers R ask p q x = false ∧ siteNever R ask p q = false := by
  have blocked : ∀ h : State (siteStateSetting src) → Bool,
      (pairStates R ask p q).get.all (fun st => st.any h) = false := by
    intro h
    change ((ordersOf ask).map (fun lower =>
      (pairMerged R ask.isSome p q).map (·.ordered lower))).all _ = false
    rw [absent]
    cases ask <;> rfl
  constructor
  · have no : ∀ t : Rel, (pairStates R ask p q).get.all (fun st =>
        st.any fun s => siteDerives src s (.entails (ask.getD []) (.rel t))) = false :=
      fun _ => blocked _
    have empty : ∀ t : Option Rel, t.any (fun r => (pairStates R ask p q).get.all
        (fun st => st.any fun s => siteDerives src s (.entails (ask.getD []) (.rel r)))) = false := by
      intro t
      cases t with
      | none => rfl
      | some r => exact no r
    have answer : siteAnswers R ask p q x = (questionRel p q x).any (fun r =>
        (pairStates R ask p q).get.all (fun st => st.any fun s =>
          siteDerives src s (.entails (ask.getD []) (.rel r)))) := by
      cases x <;> first | rfl | contradiction
    exact answer.trans (empty _)
  · unfold siteNever neverBoth
    rw [blocked, Bool.and_false]

/-- Ledger updates follow the steps. Replaying them from another
ledger preserves the visited machines and ordinary observations. The
resulting ledger, and thus local header values, may differ. -/
private theorem replaySteps {y : StrandId} {fn : String} {os : List SiteOffset}
    {start last : Machine SourcePt} {initial final : Ledger} {seen : List (Option Nat)}
    (path : OffsetsSeen c env y fn os start initial last seen final) (other : Ledger) :
    ∃ result, OffsetsSeen c env y fn os start other last seen result := by
  induction path with
  | start => exact ⟨_, .start⟩
  | step _ edge ih =>
    obtain ⟨_, prior⟩ := ih
    exact ⟨_, .step prior edge⟩

/-- A child reaching a statement before a nested join does not supply
an enclosing visit. A missing visit excludes every history, even if
the incoming ledger already contains all fixed offsets. -/
theorem noVisit {before : Ledger}
    (unreachable : ¬ Nonempty (SoloOffset.Visit c env m f k p before))
    (record : Machine SourcePt → Ledger) (values : Valuation) :
    ¬ SiteValue c env m f k p values record := by
  intro value
  obtain ⟨a, _⟩ := SoloOffset.actual value
  obtain ⟨result, path⟩ := replaySteps a.path
    (before.step c.code.base.params c.code.base.source m (.strand f.act.1) a.first)
  exact unreachable ⟨⟨a.strand, a.first, a.last, a.seen, result, a.begins, path, a.here⟩⟩

#print axioms noVisit

/-- A complete visit supplies every required value, including a header
read in the member's current iteration. -/
def Complete {before : Ledger} (L : Ledger) (a : SoloOffset.Visit c env m f k p before)
    (v : Valuation) : Prop :=
  ∀ i o, p.offsets[i]? = some o → a.observed L i o = some (v (.at i))

theorem Complete.origin {before L : Ledger} {a : SoloOffset.Visit c env m f k p before}
    (ok : Complete L a v) {i : Nat} {o : SiteOffset} (hit : p.offsets[i]? = some o)
    (read : o.isRead = true) :
    ∃ atRead prior ledger, OffsetsSeen c env a.strand p.fn p.offsets a.first
      (before.step c.code.base.params c.code.base.source m (.strand f.act.1) a.first) atRead prior ledger ∧
      offsetAt a.strand p.fn atRead o = some (v (.at i)) ∧
      OffsetsSeen.Unchanged c env a.strand p.fn o atRead ledger a.last a.ledger :=
  a.origin hit read (ok i o hit)

def Matches {before : Ledger} (L : Ledger)
    (left : SoloOffset.Visit c env m f k p before) (right : SoloOffset.Visit c env m f j q before) : Prop :=
  ∀ i j n, (numbers (reads c) p q).1[i]? = some (some n) →
    (numbers (reads c) p q).2[j]? = some (some n) →
    ∃ x y, p.offsets[i]? = some x ∧ q.offsets[j]? = some y ∧
      ((x = y ∧ p.localOffset x = false ∧ q.localOffset y = false) ∨
        left.observed L i x = right.observed L j y)

private theorem numbered
    (equal : ∀ i j n, (numbers (reads c) p q).1[i]? = some (some n) →
      (numbers (reads c) p q).2[j]? = some (some n) → v (.at i) = w (.at j)) :
    Numbered (reads c) p q v w := by
  let atLeft := fun (n i : Nat) => (numbers (reads c) p q).1[i]? = some (some n)
  refine ⟨fun n => v (.at (Classical.epsilon (atLeft n))), ?_⟩
  intro i b n left right
  have found : ∃ a, atLeft n a := ⟨i, left⟩
  have same := equal _ b n (Classical.epsilon_spec found) right
  exact .inr ⟨(equal i b n left right).trans same.symm, same.symm⟩

/-- A present merged state describes each side at its own offsets.
The remaining clauses concern the model and the reads of the derivation. -/
structure PairModel (src : Source) (p q : SitePlace)
    (ask : Option (List Stated)) (left right : Nat → SiteOffset → Option Nat)
    (st : State (siteStateSetting src)) (fr : RelFrame (siteStateSetting src).toRelSetting)
    (sv : SValuation) : Prop where
  original : ModelsUnder (siteStateSetting src) st fr sv
  changed : ∀ r, (r = falsumRel ∨ ∃ x, questionRel p q x = some r) →
    ∀ t, rowProblem st (.entails (ask.getD []) (.rel r)) = some t →
      t ≠ st → ∀ fact ∈ t.facts, LaunchQuotient.FromRows st.facts fact
  constants : ConstantsInStore (siteStateSetting src).toRelSetting fr
  steps : ∀ s ∈ ask.getD [], Holds (siteStateSetting src).toRelSetting fr s
  offsets : ∀ n t, offsetTerm p q (.at n) = some t →
    let second := n % 2 == 1
    ∃ o, (if second then q else p).offsets[n / 2]? = some o ∧
      evalVal (siteStateSetting src).toRelSetting fr t =
        ((if second then right else left) (n / 2) o).map (fun x => .int x)
  available : ∀ h, (h = falsumRel ∨ ∃ x, questionRel p q x = some h) →
    let o := Obligation.entails (ask.getD []) (.rel h)
    frameReads (siteStateSetting src) fr o.rootReads = true ∧
      FrameSources (siteStateSetting src) st sv fr o.readUses

theorem membersFromSolo
    (pair : (siteReading c env history).Pair c.code.judges f.point k j p q ask l r)
    (first : SiteValue c env m f k p v history) (second : SiteValue c env m f j q w history)
    (solo : ∀ (left : SoloOffset.Visit c env m f k p (history m))
      (right : SoloOffset.Visit c env m f j q (history m)),
      Complete (launchLedger c env m f history) left v → Complete (launchLedger c env m f history) right w →
      Matches (launchLedger c env m f history) left right ∧
      ∀ merged, pairMerged (reads c) ask.isSome p q = some merged →
        ∃ fr sv, PairModel c.code.base.source p q ask
          (left.observed (launchLedger c env m f history)) (right.observed (launchLedger c env m f history))
          (merged.ordered (decide (j < k))) fr sv) :
    Numbered (reads c) p q v w ∧ Described (reads c) ask p q (joinSides v w) := by
  obtain ⟨left, read⟩ := SoloOffset.actual first
  obtain ⟨right, read'⟩ := SoloOffset.actual second
  obtain ⟨matchesAt, describes⟩ := solo left right read read'
  constructor
  · apply numbered (c := c)
    intro i b n u z
    obtain ⟨x, y, hx, hy, eq⟩ := matchesAt i b n u z
    rcases eq with ⟨sameOffset, fixed⟩ | same
    · subst y
      have same := SoloOffset.fixed left right (launchLedger c env m f history) i b x fixed.1 fixed.2
      exact Option.some.inj ((read i x hx).symm.trans (same.trans (read' b x hy)))
    · exact Option.some.inj ((read i x hx).symm.trans (same.trans (read' b y hy)))
  · let choice := (pairMerged (reads c) ask.isSome p q).map (·.ordered (decide (j < k)))
    refine ⟨choice, List.mem_map.mpr ⟨_, actualOrder pair, rfl⟩, ?_⟩
    intro st eq
    obtain ⟨merged, found, rfl⟩ := Option.map_eq_some_iff.mp eq
    obtain ⟨fr, sv, d⟩ := describes merged found
    refine ⟨fr, sv, fun h used t selected =>
      CertifiedAt.selectedModel selected d.original fun diff =>
        LaunchQuotient.selectedTruth d.original selected (d.changed h used t selected diff),
      d.constants, d.steps, ?_, fun h used => ⟨(d.available h used).1,
        fun _ selected => CertifiedAt.selectedSources selected (d.available h used).2⟩⟩
    intro s t term
    cases s with
    | header => cases term
    | «at» n =>
      obtain ⟨o, hit, value⟩ := d.offsets n t term
      by_cases even : n % 2 = 0
      · simp [even] at hit value
        rw [value, read _ o hit]
        simp [joinSides, even]
      · have odd : n % 2 = 1 := by omega
        simp [odd] at hit value
        rw [value, read' _ o hit]
        simp [joinSides, even]

/-- Build the launch reading from solo traces and the owning row,
without requesting member observations for a point that is not running. -/
theorem readingFromSolo {T K : Type} {prog : Prog T K} {layout : Realization T SourcePt}
    {ms : Nat → Machine SourcePt} {n : Nat}
    (owners : Owners (ms n) f)
    (solo : ∀ st, RunningFrame c env (ms n) st.id st f → ∀ k j p q ask l r,
      (siteReading c env history).Pair c.code.judges f.point k j p q ask l r →
      ∀ v w (left : SoloOffset.Visit c env (ms n) f k p (history (ms n)))
        (right : SoloOffset.Visit c env (ms n) f j q (history (ms n))),
        Complete (launchLedger c env (ms n) f history) left v → Complete (launchLedger c env (ms n) f history) right w →
        (∃ key, key.index = k ∧ MemberEntry.Entry left.first left.strand key ∧ ¬ NoneTaken left.first) →
        (∃ key, key.index = j ∧ MemberEntry.Entry right.first right.strand key ∧ ¬ NoneTaken right.first) →
        Matches (launchLedger c env (ms n) f history) left right ∧
        ∀ merged, pairMerged (reads c) ask.isSome p q = some merged →
          ∃ fr sv, PairModel c.code.base.source p q ask
            (left.observed (launchLedger c env (ms n) f history)) (right.observed (launchLedger c env (ms n) f history))
            (merged.ordered (decide (j < k))) fr sv)
    (entries : ∀ st, RunningFrame c env (ms n) st.id st f → ∀ k j p q ask l r,
      (siteReading c env history).Pair c.code.judges f.point k j p q ask l r →
      rowSeparates c.code.base.source p q = true → AtRow c env prog layout ms n f p q) :
    Reading c env prog layout ms n f history :=
  ⟨owners, fun st run k j p q ask l r v w pair first second =>
    membersFromSolo pair first second fun a b av bv =>
      solo st run k j p q ask l r pair v w a b av bv
        (a.begins.entryAt run.1) (b.begins.entryAt run.1), entries⟩

#print axioms missingMerge
#print axioms actualKeys
#print axioms Complete.origin
#print axioms readingFromSolo
#print axioms membersFromSolo

end Kernel.LaunchFrame
