import Whitefoot.LaunchPrefix

/-! # Comparing the two solo observations at a launch [PAR-1, PAR-2]

The order is determined by the two member indices. Only the member's
own reads use its last observation. All other offsets use the ledger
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

def observed (L : Ledger) (a : ActId) (seen : List (Option Nat)) (i : Nat) (o : SiteOffset) :
    Option Nat :=
  if o.isRead then seen[i]?.join else launchOffset L a o

/-- Evidence from the solo run, independent of any choice of valuation. -/
def SoloAt (c : Started SiteCode) (env : Env) (m : Machine SourcePt) (f : Frame SourcePt)
    (k : Nat) (p : SitePlace) (seen : List (Option Nat)) : Prop :=
  ∃ y start u, MemberStarts c env m f k y start ∧ OffsetsSeen c env y p.fn p.offsets start u seen ∧
    standsAt y p.fn p.here u = true

private theorem extract (value : SiteValue c env m f k p v history) :
    ∃ seen, SoloAt c env m f k p seen ∧ ∀ i o, p.offsets[i]? = some o →
      observed (launchLedger c env m f history) f.act seen i o = some (v (.at i)) := by
  obtain ⟨fixed, y, start, u, seen, began, path, here, read⟩ := value
  refine ⟨seen, ⟨y, start, u, began, path, here⟩, ?_⟩
  intro i o hit
  cases h : o.isRead with
  | false => simp [observed, h, fixed i o hit h]
  | true => simp [observed, h, read i o hit h]

/-- Equal numbers in the joint numbering have equal observed values.
A common launch offset is handled directly by SiteValue.same. -/
def Matches (c : Started SiteCode) (L : Ledger) (a : ActId) (p q : SitePlace)
    (left right : List (Option Nat)) : Prop :=
  ∀ i j n, (numbers (reads c) p q).1[i]? = some (some n) →
    (numbers (reads c) p q).2[j]? = some (some n) →
    ∃ x y, p.offsets[i]? = some x ∧ q.offsets[j]? = some y ∧
      ((x = y ∧ x.isRead = false) ∨ observed L a left i x = observed L a right j y)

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
structure PairModel (src : Source) (L : Ledger) (a : ActId) (p q : SitePlace)
    (ask : Option (List Stated)) (left right : List (Option Nat))
    (st : State (siteStateSetting src)) (fr : RelFrame (siteStateSetting src).toRelSetting)
    (sv : SValuation) : Prop where
  model : ModelsUnder (siteStateSetting src) st fr sv
  constants : ConstantsInStore (siteStateSetting src).toRelSetting fr
  steps : ∀ s ∈ ask.getD [], Holds (siteStateSetting src).toRelSetting fr s
  offsets : ∀ n t, offsetTerm p q (.at n) = some t →
    let second := n % 2 == 1
    ∃ o, (if second then q else p).offsets[n / 2]? = some o ∧
      evalVal (siteStateSetting src).toRelSetting fr t =
        (observed L a (if second then right else left) (n / 2) o).map (fun x => .int x)
  available : ∀ h, (h = falsumRel ∨ ∃ x, questionRel p q x = some h) →
    let o := Obligation.entails (ask.getD []) (.rel h)
    frameReads (siteStateSetting src) fr o.rootReads = true ∧
      FrameSources (siteStateSetting src) st sv fr o.readUses

theorem membersFromSolo
    (pair : (siteReading c env history).Pair c.code.judges f.point k j p q ask l r)
    (first : SiteValue c env m f k p v history) (second : SiteValue c env m f j q w history)
    (solo : ∀ left right, SoloAt c env m f k p left → SoloAt c env m f j q right →
      Matches c (launchLedger c env m f history) f.act p q left right ∧
      ∀ merged, pairMerged (reads c) ask.isSome p q = some merged →
        ∃ fr sv, PairModel c.code.base.source (launchLedger c env m f history) f.act p q ask
          left right (merged.ordered (decide (j < k))) fr sv) :
    Numbered (reads c) p q v w ∧ Described (reads c) ask p q (joinSides v w) := by
  obtain ⟨left, one, read⟩ := extract first
  obtain ⟨right, two, read'⟩ := extract second
  obtain ⟨matchesAt, describes⟩ := solo left right one two
  constructor
  · apply numbered (c := c)
    intro i b n u z
    obtain ⟨x, y, hx, hy, eq⟩ := matchesAt i b n u z
    rcases eq with ⟨rfl, fixed⟩ | same
    · exact first.same second hx hy fixed
    · exact Option.some.inj ((read i x hx).symm.trans (same.trans (read' b y hy)))
  · let choice := (pairMerged (reads c) ask.isSome p q).map (·.ordered (decide (j < k)))
    refine ⟨choice, List.mem_map.mpr ⟨_, actualOrder pair, rfl⟩, ?_⟩
    intro st eq
    obtain ⟨merged, found, rfl⟩ := Option.map_eq_some_iff.mp eq
    obtain ⟨fr, sv, d⟩ := describes merged found
    refine ⟨fr, sv, d.model, d.constants, d.steps, ?_, d.available⟩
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
      ∀ left right, SoloAt c env (ms n) f k p left → SoloAt c env (ms n) f j q right →
        Matches c (launchLedger c env (ms n) f history) f.act p q left right ∧
        ∀ merged, pairMerged (reads c) ask.isSome p q = some merged →
          ∃ fr sv, PairModel c.code.base.source (launchLedger c env (ms n) f history) f.act p q ask
            left right (merged.ordered (decide (j < k))) fr sv)
    (entries : ∀ st, RunningFrame c env (ms n) st.id st f → ∀ k j p q ask l r,
      (siteReading c env history).Pair c.code.judges f.point k j p q ask l r →
      rowSeparates c.code.base.source p q = true → AtRow c env prog layout ms n f p q) :
    Reading c env prog layout ms n f history :=
  ⟨owners, fun st run k j p q ask l r _ _ pair first second =>
    membersFromSolo pair first second (solo st run k j p q ask l r pair), entries⟩

#print axioms readingFromSolo
#print axioms membersFromSolo

end Kernel.LaunchFrame
