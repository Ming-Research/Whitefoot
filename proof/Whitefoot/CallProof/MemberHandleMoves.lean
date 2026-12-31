module

public import Whitefoot.CallProof.MemberHandleReads
public import Whitefoot.ConcurrencyProof.HolderSteps
public import Whitefoot.ConcurrencyProof.HandleMoves
public import Whitefoot.ConcurrencyProof.MemberSharedHandles

/-! # Where a handle created under a member can move [EXEC-2] -/

@[expose] public section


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

/-- A new handle starts at an admitted write, and subsequent claims
cannot move it into a word. No assumption about the initial store's
handles is needed for an object created below this launch. -/
theorem MemberLaunch.no_word_holder (V : MemberLaunch c env ms p j st g members cells next v l)
    (run : RunTo c env ms p) (rows : RowsStayLocalIn c env (ms p))
    (counted : ∀ m, PassesThrough c env (ms p) m → HandlesCountedIn m)
    (jt : j < t) (lt : t < p) (own : v <+: o.1) (live : (ms t).liveAt o = true)
    {q : Place} (held : (ms t).heldAt o (.place q) = true) (i : ObjId) : q.root ≠ .word i := by
  intro root
  induction t with
  | zero => omega
  | succ u ih =>
    by_cases first : u = j
    · subst u
      obtain ⟨_, found, _⟩ := HandleOrder.there_of_live live
      rw [V.no_object run own] at found
      cases found
    have up : u < p := by omega
    have reach := run.started (Nat.le_of_lt up)
    obtain ⟨src, step⟩ := run.2 u up
    have suffix := run.reaches (Nat.le_of_lt lt) (Nat.le_refl _)
    by_cases absent : (ms u).obj? o = none
    · obtain ⟨_, found, _⟩ := HandleOrder.there_of_live live
      obtain ⟨_, e, mem, kind⟩ := (objectRootSteps _ _ c env env _ _ _ src o reach
        (.refl _) step).2.2.1 absent (by rw [found]; simp)
      obtain ⟨_, low, seen⟩ := HandleOrder.step_index mem
      obtain ⟨_, later⟩ := run.2 _ lt
      obtain ⟨_, _, _, eq, ⟨_, adm⟩, _⟩ := HolderOrder.sole_holder reach step
        (counted _ ⟨reach.tail step, suffix⟩) (LateSteps.goingBefore later) low seen kind held
      cases eq
      simp [Access.admitted, root] at adm
    exact ih (by omega) up (HandleOrder.live_before reach step live absent)
      (decide_eq_true (HolderOrder.word_next reach step (MemberRestriction.localRows suffix rows)
        root (of_decide_eq_true held)))

/-- The only sources of a new holder of an existing object: a transfer
from a current holder, a share, or an atomic begin. -/
def GainsHandle (m n : Machine SourcePt) (src : StepSource) (o : ObjId) : Prop :=
  (∃ h, m.heldAt o h = true ∧ m.takes n src o h = true) ∨
    ∃ e ∈ stepEvents m n, e.kind = .share o ∨ e.kind = .atomicBegin o

def HoldersUnder (ms : Nat → Machine SourcePt) (j t : Nat) (v : StrandId) : Prop :=
  ∀ o : ObjId, v <+: o.1 → (ms t).liveAt o = true →
    ∀ h, (ms t).heldAt o h = true → HolderUnder ms j t v h

/-- A frozen value can itself hold handles. Its release, like the
release of shared state, follows the end of life of its object. -/
def CleanupDue (m : Machine SourcePt) (z : Strand SourcePt) (i : ObjId) : Prop :=
  MemberSharedHandles.Owes m z i ∨
    ∃ walk, Pending.release ⟨.frozen i, []⟩ walk ∈ z.pending

theorem CleanupDue.zero {m : Machine SourcePt} {z : Strand SourcePt}
    (due : CleanupDue m z o) (reach : Reaches c env (Machine.start c) m) (mem : z ∈ m.strands) :
    OtherStep.Zero m o := by
  have inv := MemberObjects.inv reach
  rcases due with (⟨_, life⟩ | ⟨⟨ob, found, dead⟩, _⟩) | ⟨walk, entry⟩
  · exact inv.owes z mem _ life
  · exact ⟨ob, found, inv.dead _ _ found dead⟩
  rcases inv.owes z mem _ entry with ⟨i, ob, found, _, zero, eq⟩ | ⟨_, adm⟩
  · have root : Root.frozen o = ob.kind.root i := congrArg Place.root eq
    have same := (MemberWords.kind_of_root (.inl root.symm)).2
    exact ⟨ob, by rw [← same]; exact found, zero⟩
  · simp [Access.admitted] at adm

theorem CleanupDue.before {m n : Machine SourcePt} {src : StepSource} {z : Strand SourcePt}
    (due : CleanupDue n z o) (reach : Reaches c env (Machine.start c) m)
    (step : stepAt c env m src = some n) (before : MemberStands.Good c env m)
    (after : MemberStands.Good c env n) (live : src ≠ .terminate) (mem : z ∈ n.strands) :
    (∃ y ∈ m.strands, y.id = z.id ∧ CleanupDue m y o) ∨
      (z.id = src.concerns ∧ OtherStep.Zero n o ∧ ¬ OtherStep.Zero m o) := by
  rcases due with owes | ⟨walk, entry⟩
  · exact (MemberSharedHandles.owed_before_of_counts reach step before after live mem owes).imp_left
      fun ⟨y, hy, eq, _, was⟩ => ⟨y, hy, eq, .inl was⟩
  left
  rcases OtherStep.newEntries reach step z mem _ entry with
    ⟨y, hy, eq, was⟩ | ⟨_, adm⟩ | ⟨y, hy, eq, i, r, was, kind, root⟩
  · exact ⟨y, hy, eq, .inr ⟨walk, was⟩⟩
  · simp [Access.admitted] at adm
  · have same := (MemberWords.kind_of_root (o := o) (.inl root.symm)).2
    subst i
    exact ⟨y, hy, eq, .inl (.inl ⟨r, was⟩)⟩

/-- The strand that took the last handle retains responsibility
for the object's cleanup across intervening turns. -/
def OwedUnder (m : Machine SourcePt) (v : StrandId) : Prop :=
  ∀ z ∈ m.strands, ∀ i : ObjId, v <+: i.1 → CleanupDue m z i → v <+: z.id

theorem MemberLaunch.holders (V : MemberLaunch c env ms p j st g members cells next v l)
    (run : RunTo c env ms p) (jt : j < t) (lt : t < p)
    (counted : ∀ m, PassesThrough c env (ms p) m → HandlesCountedIn m)
    (gain : ∀ u, j < u → u < t → HoldersUnder ms j u v → OwedUnder (ms u) v →
      ∀ src, stepAt c env (ms u) src = some (ms (u + 1)) →
      ∀ i : ObjId, v <+: i.1 → (ms u).liveAt i = true →
      GainsHandle (ms u) (ms (u + 1)) src i → v <+: src.concerns) :
    HoldersUnder ms j t v ∧ OwedUnder (ms t) v := by
  have good (u : Nat) (le : u ≤ p) : MemberStands.Good c env (ms u) :=
    have pass : PassesThrough c env (ms p) (ms u) := ⟨run.started le, run.reaches le (Nat.le_refl _)⟩
    ⟨pass.1, counted _ pass, HeldLive.All.passed counted pass⟩
  have counts (u : Nat) (le : u ≤ p) := (good u le).counted
  suffices ∀ u, j < u → u ≤ t → HoldersUnder ms j u v ∧ OwedUnder (ms u) v from this t jt (Nat.le_refl _)
  intro u
  induction u with
  | zero => intro h; omega
  | succ u ih =>
    intro early bound
    by_cases first : u = j
    · subst u
      constructor
      · intro i own live
        obtain ⟨_, found, _⟩ := HandleOrder.there_of_live live
        rw [V.no_object run own] at found
        cases found
      · intro z mem i own due
        obtain ⟨_, found, _⟩ := due.zero (run.started V.begins.lt) mem
        rw [V.no_object run own] at found
        cases found
    have ju : j < u := by omega
    have up : u < p := by omega
    have reach := run.started (Nat.le_of_lt up)
    obtain ⟨src, step⟩ := run.2 u up
    obtain ⟨_, later⟩ := run.2 (u + 1) (by omega)
    have going := LateSteps.goingBefore later
    have past := ih ju (by omega)
    have moving := MemberSharedHandles.not_terminate reach step going
    constructor
    · intro i own live holder held
      by_cases absent : (ms u).obj? i = none
      · exact V.first_holder run ju up step (counts _ up) going own absent live held
      have old := HandleOrder.live_before reach step live absent
      rcases HandleSteps.holders_gain reach step holder held with kept | put
      · exact (past.1 i own old holder kept).later
      have from_ : GainsHandle (ms u) (ms (u + 1)) src i := by
        by_cases took : ∃ h, (ms u).heldAt i h = true ∧ (ms u).takes (ms (u + 1)) src i h = true
        · exact .inl took
        obtain ⟨e, mem, kind⟩ := HandleSteps.put_makes reach step (counts _ (Nat.le_of_lt up))
          (counts _ up) live holder held put (fun h has => Bool.eq_false_iff.mpr fun takes => took ⟨h, has, takes⟩)
        rcases kind with created | more
        · obtain ⟨_, low, seen⟩ := HandleOrder.step_index mem
          exact absurd (HandleOrder.create_new reach step low seen created).1 absent
        exact .inr ⟨e, mem, more⟩
      have under := gain u ju bound past.1 past.2 src step i own old from_
      obtain ⟨_, _, move⟩ := StrandTrace.moves reach step (MemberSharedHandles.not_terminate reach step going)
      exact HolderUnder.put run ju up step move.before under going held put
    · intro z mem i own owes
      rcases owes.before reach step (good _ (Nat.le_of_lt up))
          (good _ up) moving mem with ⟨y, hy, eq, was⟩ | ⟨eq, zero, nz⟩
      · rw [← eq]
        exact past.2 y hy i own was
      rw [eq]
      by_cases absent : (ms u).obj? i = none
      · obtain ⟨_, _, move⟩ := StrandTrace.moves reach step moving
        obtain ⟨_, found, _⟩ := zero
        rw [MemberHolders.born reach step absent (by rw [found]; simp)] at own
        have present := (StrandTrace.growth (run.started V.begins.lt)
          (run.reaches ju (Nat.le_of_lt up))).present v V.child
        exact (MemberBeside.ownerOf reach move.before).longest v present own
      obtain ⟨live, ⟨holder, held⟩, gone⟩ := MemberSharedHandles.none_left_of_counts reach step
        (counts _ (Nat.le_of_lt up)) (counts _ up) going zero nz absent
      rcases HandleSteps.holders_lose reach step holder held with kept | taken
      · cases kept.symm.trans (gone holder)
      exact gain u ju bound past.1 past.2 src step i own live (.inl ⟨holder, held, taken⟩)

#print axioms MemberLaunch.holders

end Kernel.CallProof
