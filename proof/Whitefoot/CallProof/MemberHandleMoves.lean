import Whitefoot.CallProof.MemberHandleReads
import Whitefoot.ConcurrencyProof.HolderSteps
import Whitefoot.ConcurrencyProof.HandleMoves
import Whitefoot.ConcurrencyProof.MemberSharedHandles

/-! # Where a handle created under a member can move [EXEC-2] -/

namespace Kernel.CallProof

variable {c : Started SiteCode} {env : Env}
  {ms : Nat → Machine SourcePt} {p t j : Nat} {st : Strand SourcePt} {g : Frame SourcePt}
  {members : List (SourcePt × List (String × Held))} {cells : List Cell} {next : SourcePt}
  {v : StrandId} {l : MemberKey} {o : ObjId} {h : HandleHolder}

/-- The result and statement holders belong to strands. A place may
also be an external destination written since the launch. -/
def HolderUnder (ms : Nat → Machine SourcePt) (j t : Nat) (v : StrandId) : HandleHolder → Prop
  | .place q => StoredBy ms j t v q
  | .result s | .statement s => v <+: s
  | .status => False

theorem HolderUnder.later (hld : HolderUnder ms j t v h) : HolderUnder ms j (t + 1) v h := by
  cases h with
  | place q => exact StoredBy.mono hld (Nat.le_succ _)
  | _ => exact hld

theorem HolderUnder.put (run : RunTo c env ms p) (jt : j < t) (lt : t < p)
    {src : StepSource} (step : stepAt c env (ms t) src = some (ms (t + 1)))
    (lookup : (ms t).strand? src.concerns = some st) (under : v <+: src.concerns)
    (going : (ms (t + 1)).ended = none) (held : (ms (t + 1)).heldAt o h = true)
    (put : (ms t).puts (ms (t + 1)) src o h = true) : HolderUnder ms j (t + 1) v h := by
  cases h with
  | place q => exact StoredBy.put run jt lt step lookup under put
  | result s | statement s =>
    simp only [Machine.puts, Bool.and_eq_true, beq_iff_eq] at put
    rw [put.1]
    exact under
  | status => simp [Machine.heldAt, going] at held

/-- No origin allocated by the launch already owns an object. -/
theorem MemberLaunch.no_object (V : MemberLaunch c env ms p j st g members cells next v l)
    (run : RunTo c env ms p) (own : v <+: o.1) : (ms (j + 1)).obj? o = none := by
  have reach := run.started (Nat.le_of_lt V.begins.lt)
  have step : stepAt c env (ms j) (.strand st.id) = some (ms (j + 1)) := V.begins.begins.step
  apply Classical.byContradiction
  intro there
  have used : Lineage.Reserved (ms j) o.1 := by
    by_cases absent : (ms j).obj? o = none
    · rw [MemberHolders.born reach step absent there]
      exact (MemberBeside.ownerOf reach V.site.1).used
    exact (ObjectPlaces.reachedRes (ObjectPlaces.stepLaw c) reach (o := o)).2.2
      ((ObjectPlaces.life_ne _ _).mpr absent)
  rw [V.id] at own
  have := used _ _ own
  omega

/-- The initial holder is the destination of the actual write. The
object count rules out a second holder in the same step. -/
theorem MemberLaunch.first_holder (V : MemberLaunch c env ms p j st g members cells next v l)
    (run : RunTo c env ms p) (jt : j < t) (lt : t < p)
    {src : StepSource} (step : stepAt c env (ms t) src = some (ms (t + 1)))
    (counted : HandlesCountedIn (ms (t + 1))) (going : (ms (t + 1)).ended = none)
    (own : v <+: o.1) (absent : (ms t).obj? o = none) (live : (ms (t + 1)).liveAt o = true)
    (held : (ms (t + 1)).heldAt o h = true) : HolderUnder ms j (t + 1) v h := by
  have reach := run.started (Nat.le_of_lt lt)
  obtain ⟨ob, found, _⟩ := HandleOrder.there_of_live live
  obtain ⟨origin, e, mem, kind⟩ := (objectRootSteps _ _ c env env _ _ _ src o reach
    (.refl _) step).2.2.1 absent (by rw [found]; simp)
  obtain ⟨i, low, seen⟩ := HandleOrder.step_index mem
  obtain ⟨q, k, d, rfl, _, fresh, event, access⟩ :=
    HolderOrder.sole_holder reach step counted going low seen kind held
  have turn : AtTurn ms t k d := ⟨fresh, event⟩
  obtain ⟨m, x, _, made, _⟩ := turn.made run lt access
  obtain ⟨same, _, z, look, _⟩ := cause reach step made.listed
  have present := (StrandTrace.growth (run.started V.begins.lt)
    (run.reaches jt (Nat.le_of_lt lt))).present v V.child
  rw [origin, same] at own
  have under := (MemberBeside.ownerOf reach look).longest v present own
  exact Or.inr ⟨t, m, d.strand, x, _, jt, Nat.lt_succ_self _, under, made, rfl, ov_covers_refl _⟩

/-- The only sources of a new holder of an existing object: a transfer
from a current holder, a share, or an atomic begin. -/
def GainsHandle (m n : Machine SourcePt) (src : StepSource) (o : ObjId) : Prop :=
  (∃ h, m.heldAt o h = true ∧ m.takes n src o h = true) ∨
    ∃ e ∈ stepEvents m n, e.kind = .share o ∨ e.kind = .atomicBegin o

def HoldersUnder (ms : Nat → Machine SourcePt) (j t : Nat) (v : StrandId) : Prop :=
  ∀ o : ObjId, v <+: o.1 → (ms t).liveAt o = true →
    ∀ h, (ms t).heldAt o h = true → HolderUnder ms j t v h

theorem MemberLaunch.holders (V : MemberLaunch c env ms p j st g members cells next v l)
    (run : RunTo c env ms p) (jt : j < t) (lt : t < p)
    (counted : ∀ m, PassesThrough c env (ms p) m → HandlesCountedIn m)
    (gain : ∀ u, j < u → u < t → HoldersUnder ms j u v →
      ∀ src, stepAt c env (ms u) src = some (ms (u + 1)) →
      ∀ i : ObjId, v <+: i.1 → (ms u).liveAt i = true →
      GainsHandle (ms u) (ms (u + 1)) src i →
      ∀ h, (ms (u + 1)).heldAt i h = true → (ms u).puts (ms (u + 1)) src i h = true →
      v <+: src.concerns) : HoldersUnder ms j t v := by
  have counts (u : Nat) (le : u ≤ p) := counted _ ⟨run.started le, run.reaches le (Nat.le_refl _)⟩
  suffices ∀ u, j < u → u ≤ t → HoldersUnder ms j u v from this t jt (Nat.le_refl _)
  intro u
  induction u with
  | zero => intro h; omega
  | succ u ih =>
    intro early bound i own live holder held
    by_cases first : u = j
    · subst u
      obtain ⟨_, found, _⟩ := HandleOrder.there_of_live live
      rw [V.no_object run own] at found
      cases found
    have ju : j < u := by omega
    have up : u < p := by omega
    have reach := run.started (Nat.le_of_lt up)
    obtain ⟨src, step⟩ := run.2 u up
    obtain ⟨_, later⟩ := run.2 (u + 1) (by omega)
    have going := LateSteps.goingBefore later
    by_cases absent : (ms u).obj? i = none
    · exact V.first_holder run ju up step (counts _ up) going own absent live held
    have old := HandleOrder.live_before reach step live absent
    have past := ih ju (by omega)
    rcases HandleSteps.holders_gain reach step holder held with kept | put
    · exact (past i own old holder kept).later
    have from_ : GainsHandle (ms u) (ms (u + 1)) src i := by
      by_cases took : ∃ h, (ms u).heldAt i h = true ∧ (ms u).takes (ms (u + 1)) src i h = true
      · exact .inl took
      obtain ⟨e, mem, kind⟩ := HandleSteps.put_makes reach step (counts _ (Nat.le_of_lt up))
        (counts _ up) live holder held put (fun h has => Bool.eq_false_iff.mpr fun takes => took ⟨h, has, takes⟩)
      rcases kind with created | more
      · obtain ⟨_, low, seen⟩ := HandleOrder.step_index mem
        exact absurd (HandleOrder.create_new reach step low seen created).1 absent
      exact .inr ⟨e, mem, more⟩
    have under := gain u ju bound past src step i own old from_ holder held put
    obtain ⟨_, _, move⟩ := StrandTrace.moves reach step (MemberSharedHandles.not_terminate reach step going)
    exact HolderUnder.put run ju up step move.before under going held put

#print axioms MemberLaunch.holders

end Kernel.CallProof
