import Whitefoot.ConcurrencyProof.CellSteps

/-! # Runs of a member from several values of the cells it accumulates

Machines that differ in what the cells hold, and in nothing else, take a member's
steps together (`follow_runs`). A step that touches no cell is one step of all of
them; the row of a statement that accumulates a cell adds one contribution to
every value of it, or marks every copy of it, and the release it owes empties the
temporary it kept the old values in (`CellStep`, `together_step`). So whatever
each machine started from, the member contributes the same to it (`Shared`).

What each step is, is asked of one of the machines alone, the base, at the
machines its own run reaches; and that the others take the steps the base takes
is what the comparison proves.

Nothing here formalizes a sentence of the specification: it is proof machinery
over part L1's machine for #2186, which proves of a derived site what
`CellsAccumulate` and `MemberSite.Contributions` ask.
-/

namespace Kernel
namespace Varied

variable {mask : Root → Bool}

open MoreHandles FrameStep

variable {C P ι : Type}

/-! ## What the cells hold -/

/-- The cells by their roots: each one's family and the values of its type. -/
abbrev CellMap := Root → Option (Family × (Owned → Prop))

def CellMap.varied (cells : CellMap) : Root → Bool := fun r => (cells r).isSome

/-- Every machine's value of a cell is its start with one contribution, the same
for all; or the cell is marked in all, or in none. -/
def Shared (T : Owned → Prop) : Family → (ι → Option Held) → (ι → Option Held) → Prop
  | .op _ combine, a, b =>
    ∃ d, T d ∧ ∀ i, ∃ u, T u ∧ a i = some (.owned u) ∧ b i = some (.owned (combine u d))
  | .mark v, a, b => (∀ i, b i = some (.owned v)) ∨ ∀ i, b i = a i

/-- The operation a row computes is the family's on the values of its type, and
is defined of no operand of another type. -/
structure Combines (left : Bool) (eval : List Owned → Except String Owned) (combine : Owned → Owned → Owned)
    (T : Owned → Prop) : Prop where
  operand : ∀ u d v, T u → eval (pairOf left u d) = .ok v → T d
  value : ∀ u d, T u → T d → eval (pairOf left u d) = .ok (combine u d)

/-- The lawful cells: an operation's row is lawful at its cell's values. -/
def CellMap.Lawful (cells : CellMap) : Prop := ∀ r F T, cells r = some (F, T) → F.Lawful T

/-! ## What a step is -/

/-- A step of strand `s` from `m` to `m'`: it touches no cell; or it is the row
of a statement that accumulates one by an operation, or marks one. -/
inductive CellStep [Code C P] (c : C) (cells : CellMap) (s : StrandId) (m m' : Machine P) : Prop
  | quiet : Quiet cells.varied m.trace.size m' → Fits cells.varied m s →
      (∀ act x, cells.varied (.binding act x) = true → act ∈ m'.store.acts) → CellStep c cells s m m'
  | op {st : Strand P} {f : Frame P} {fs : List (Frame P)} {left : Bool} {eval : List Owned → Except String Owned}
      {T O : Place} {E : Row Held} {hold : Held → Held} {ctl : Control P} {act own : ActId} {x y : String}
      {walk : Owned → List ObjId} {rest : List Pending} {identity : Owned} {combine : Owned → Owned → Owned}
      {Ty : Owned → Prop} :
      m.strand? s = some st → st.mode = .run → st.pending = [] → st.frames = f :: fs →
      Code.rowAt c f.point f.act = accRow left eval T E (displace hold T O ctl) →
      (∀ v, hold (.owned v) = .owned v) → Transfers ctl → owes st ctl = .release (.binding own y) walk :: rest →
      T.redirectBy st.reach.redirect = .binding act x → O.redirectBy st.reach.redirect = .binding own y →
      cells (.binding act x) = some (.op identity combine, Ty) → cells (.binding own y) = none →
      (∀ s' evs ctl, execRow st.reach E m.store [] = .ok s' evs ctl →
        ∀ a ∈ RowEvent.accesses evs, cells.varied a.place.root = false) →
      Combines left eval combine Ty → (∀ v, Ty v → Plain walk v) → CellStep c cells s m m'
  | mark {st : Strand P} {f : Frame P} {fs : List (Frame P)} {T : Place} {ctl : Control P} {act : ActId}
      {x : String} {v : Owned} {Ty : Owned → Prop} :
      m.strand? s = some st → st.mode = .run → st.pending = [] → st.frames = f :: fs →
      Code.rowAt c f.point f.act = .write T (.owned v) (.finish ctl) → Transfers ctl →
      T.redirectBy st.reach.redirect = .binding act x → cells (.binding act x) = some (.mark v, Ty) →
      CellStep c cells s m m'

/-! ## The machines together -/

/-- The machines `n` are the base `m` but for the cells, and hold what they
started with and one contribution to each. -/
structure Level (cells : CellMap) (start : ι → Root → Option Held) (m : Machine P) (n : ι → Machine P) : Prop where
  alike : ∀ i, ∃ ks ls, Vary (fun _ => true) cells.varied ks ls m (n i)
  shared : ∀ r F T, cells r = some (F, T) → Shared T F (fun i => start i r) fun i => (n i).store.root? r

/-- Any stores agreeing off the cells suffice, even if a mark is absent
from one store or the cells were written in different orders. -/
theorem Level.of_stores {cells : CellMap} {start : ι → Root → Option Held} {m : Machine P}
    {n : ι → Machine P} (rest : ∀ i, n i = { m with store := (n i).store })
    (same : ∀ i, m.store.without cells.varied = (n i).store.without cells.varied)
    (shared : ∀ r F T, cells r = some (F, T) → Shared T F (fun i => start i r) fun i => (n i).store.root? r) :
    Level cells start m n := by
  refine ⟨fun i => ⟨_, _, rest i, alikeOf (same i) ?_⟩, shared⟩
  unfold order
  rw [sameWider (W := fun _ => true) (same i) (fun _ _ => rfl)]

/-- The machines between an accumulating row and the release it owes: each holds
its own old value in the temporary as well. -/
structure Owing (cells : CellMap) (start : ι → Root → Option Held) (s : StrandId) (m : Machine P)
    (n : ι → Machine P) (own : ActId) (y : String) : Prop where
  apart : cells (.binding own y) = none
  alike : ∀ i, ∃ ks ls, Vary (fun _ => true) (withOld cells.varied (.binding own y)) ks ls m (n i)
  shared : ∀ r F T, cells r = some (F, T) → Shared T F (fun i => start i r) fun i => (n i).store.root? r
  owed : ∃ st walk rest, m.strand? s = some st ∧ st.pending = .release (.binding own y) walk :: rest ∧
    ∀ i, ∃ u, (n i).store.root? (.binding own y) = some (.owned u) ∧ Plain walk u

def Together (cells : CellMap) (start : ι → Root → Option Held) (s : StrandId) (m : Machine P)
    (n : ι → Machine P) : Prop :=
  Level cells start m n ∨ ∃ own y, Owing cells start s m n own y

theorem Together.alike {cells : CellMap} {start : ι → Root → Option Held} {s : StrandId} {m : Machine P}
    {n : ι → Machine P} (h : Together cells start s m n) (i : ι) : ∃ V ks ls, Vary (fun _ => true) V ks ls m (n i) := by
  rcases h with h | ⟨own, y, h⟩
  · exact ⟨_, h.alike i⟩
  · exact ⟨_, h.alike i⟩

/-- What a varied root holds after a step that says where its stores differ. -/
theorem Vary.at_ {W : Root → Bool} {ks : List (Root × Held)} {t : Store} {m n : Machine P}
    (h : Vary mask W ks (goneRoots W t) m n) {r : Root} (at_ : W r = true) : n.store.root? r = t.root? r := by
  rw [root?_varied _ at_, root?_varied _ at_, h.store.right]

/-- A row that ran in a step that was taken. -/
theorem row_of_step [Code C P] {c : C} {env : Env} {m m' : Machine P} {s : StrandId} {es : List Effect}
    (raw : stepStrand c env m s = .next m' es) {st : Strand P} {f : Frame P} {fs : List (Frame P)}
    (found : m.strand? s = some st) (run : st.mode = .run) (idle : st.pending = []) (frames : st.frames = f :: fs) :
    ∃ s₁ evs ctl, execRow st.reach (Code.rowAt c f.point f.act) m.store [] = .ok s₁ evs ctl := by
  obtain ⟨running, ⟨st', found', active⟩, room⟩ := stepStrand_next_shape raw
  cases found.symm.trans found'
  have here : stepStrand c env m s = rowStep c env m { st with steps := st.steps + 1 } := by
    simp only [stepStrand, running, found, active, room, idle, run, Bool.false_eq_true, ↓reduceIte]
  cases row : execRow st.reach (Code.rowAt c f.point f.act) m.store [] with
  | ok s₁ evs ctl => exact ⟨s₁, evs, ctl, rfl⟩
  | stuck why =>
    have row' : execRow ({ st with steps := st.steps + 1 } : Strand P).reach (Code.rowAt c f.point f.act) m.store [] =
        .stuck why := row
    rw [here, rowStep_stuck (st := { st with steps := st.steps + 1 }) frames row'] at raw
    cases raw

section Step

variable [Code C P] {c : C} {env : Env} {cells : CellMap} {start : ι → Root → Option Held} {s : StrandId}
  {m m' : Machine P} {n : ι → Machine P} {es : List Effect} {base : ι}

/-- A step from machines that differ at the cells alone. -/
theorem level_step (h : Level cells start m n) (here : n base = m) (laws : cells.Lawful)
    (raw : stepStrand c env m s = .next m' es) (kind : CellStep c cells s m m') (inv : Inv m)
    (inOrder : ∀ o k, env.overlap o k = false) :
    ∃ n' : ι → Machine P, (∀ i, stepStrand c env (n i) s = .next (n' i) es) ∧ Together cells start s m' n' := by
  cases kind with
  | quiet still fits live =>
    have each : ∀ i, ∃ n₁, stepStrand c env (n i) s = .next n₁ es ∧ (∃ ks ls, Vary (fun _ => true) cells.varied ks ls m' n₁) ∧
        ∀ r, cells.varied r = true → n₁.store.root? r = (n i).store.root? r := by
      intro i
      obtain ⟨ks, ls, al⟩ := h.alike i
      obtain ⟨n₁, e₁, al₁⟩ := stepAlike al raw inv fits still live inOrder
      exact ⟨n₁, e₁, ⟨_, _, al₁⟩, fun r at_ => kept_right al.store al₁.store at_⟩
    refine ⟨fun i => (each i).choose, fun i => (each i).choose_spec.1, .inl ⟨fun i => (each i).choose_spec.2.1, ?_⟩⟩
    intro r F T cell
    have same : (fun i => ((each i).choose).store.root? r) = fun i => (n i).store.root? r :=
      funext fun i => (each i).choose_spec.2.2 r (by simp [CellMap.varied, cell])
    rw [same]
    exact h.shared r F T cell
  | mark found run idle frames row goes at_ cell =>
    rename_i st f fs T ctl act x v Ty
    have varied : cells.varied (.binding act x) = true := by simp [CellMap.varied, cell]
    obtain ⟨s₁, evs, ctl', ran⟩ := row_of_step raw found run idle frames
    have each : ∀ i, ∃ n₁, stepStrand c env (n i) s = .next n₁ es ∧ (∃ ks ls, Vary (fun _ => true) cells.varied ks ls m' n₁) ∧
        n₁.store.root? (.binding act x) = some (.owned v) ∧
        ∀ r, cells.varied r = true → r ≠ .binding act x → n₁.store.root? r = (n i).store.root? r := by
      intro i
      obtain ⟨ks, ls, al⟩ := h.alike i
      have ran' := ran
      rw [row] at ran'
      obtain ⟨rfl, _, _, t₁, ran₁, same, ordered, marked, others⟩ := markRow_alike al.store at_ varied ran'
      rw [← row] at ran₁
      obtain ⟨_, n₁, e₁, al₁⟩ := transferAlike al raw found run idle frames goes ran ran₁ same ordered
      exact ⟨n₁, e₁, ⟨_, _, al₁⟩, (al₁.at_ varied).trans marked,
        fun r hr ne => (al₁.at_ hr).trans (others r hr ne)⟩
    refine ⟨fun i => (each i).choose, fun i => (each i).choose_spec.1, .inl ⟨fun i => (each i).choose_spec.2.1, ?_⟩⟩
    intro r F Ty' cell'
    by_cases e : r = .binding act x
    · subst e
      rw [cell] at cell'
      cases cell'
      exact .inl fun i => (each i).choose_spec.2.2.1
    · have same : (fun i => ((each i).choose).store.root? r) = fun i => (n i).store.root? r :=
        funext fun i => (each i).choose_spec.2.2.2 r (by simp [CellMap.varied, cell']) e
      rw [same]
      exact h.shared r F Ty' cell'
  | op found run idle frames row owned goes owed at_ old cell apart still combines plain =>
    rename_i st f fs left eval T O E hold ctl act own x y walk rest identity combine Ty
    have varied : cells.varied (.binding act x) = true := by simp [CellMap.varied, cell]
    have free : cells.varied (.binding own y) = false := by simp [CellMap.varied, apart]
    obtain ⟨s₁, evs, ctl', ran⟩ := row_of_step raw found run idle frames
    obtain ⟨d₀, typed₀, starts⟩ := h.shared _ _ _ cell
    obtain ⟨u₀, tu₀, _, now₀⟩ := starts base
    have lawful : (AccRow.mk combine identity).Lawful Ty := laws _ _ _ cell
    have closed : ∀ a b, Ty a → Ty b → Ty (combine a b) := lawful.2.1
    have assoc : ∀ a b c, Ty a → Ty b → Ty c → combine (combine a b) c = combine a (combine b c) := lawful.2.2.1
    have held : m.store.root? (.binding act x) = some (.owned (combine u₀ d₀)) := by
      have now₀ : (n base).store.root? (.binding act x) = some (.owned (combine u₀ d₀)) := now₀
      rwa [here] at now₀
    have ran' := ran
    rw [row] at ran'
    -- The operand's value, which the base's run gives.
    obtain ⟨d, ⟨s₂, mid, value⟩, typed⟩ : ∃ d,
        (∃ s₂ mid, execRow st.reach E m.store [] = .ok s₂ mid (.goto (.owned d))) ∧ Ty d := by
      obtain ⟨ks, ls, al⟩ := h.alike base
      obtain ⟨d, v, value, got, _⟩ := accRow_alike owned al.store at_ old varied free held still ran'
      exact ⟨d, value, combines.operand _ _ _ (closed _ _ tu₀ typed₀) got⟩
    have each : ∀ i, ∃ n₁, stepStrand c env (n i) s = .next n₁ es ∧
        (∃ ks ls, Vary (fun _ => true) (withOld cells.varied (.binding own y)) ks ls m' n₁) ∧
        (∃ q, m'.strand? s = some { st with
          steps := st.steps + 1, frames := { f with point := q } :: fs, pending := owes st ctl }) ∧
        (∃ w, n₁.store.root? (.binding own y) = some (.owned w) ∧ Plain walk w) ∧
        (∃ u, Ty u ∧ start i (.binding act x) = some (.owned u) ∧
          n₁.store.root? (.binding act x) = some (.owned (combine u (combine d₀ d)))) ∧
        ∀ r, cells.varied r = true → r ≠ .binding act x → n₁.store.root? r = (n i).store.root? r := by
      intro i
      obtain ⟨ks, ls, al⟩ := h.alike i
      obtain ⟨u, tu, begun, now⟩ := starts i
      obtain ⟨d', v, ⟨_, _, value'⟩, _, same, _, _, _, more⟩ :=
        accRow_alike owned al.store at_ old varied free held still ran'
      rw [value] at value'
      cases value'
      subst same
      obtain ⟨t₁, ran₁, alike, ordered, newCell, newOld, others⟩ :=
        more _ _ now (combines.value _ _ (closed _ _ tu typed₀) typed)
      rw [← row] at ran₁
      obtain ⟨strand, n₁, e₁, al₁⟩ := transferAlike al raw found run idle frames goes ran ran₁ alike ordered
      have inCells : ∀ r, cells.varied r = true → withOld cells.varied (.binding own y) r = true := by
        intro r hr
        simp [withOld, hr]
      refine ⟨n₁, e₁, ⟨_, _, al₁⟩, strand,
        ⟨_, (al₁.at_ (by simp [withOld])).trans newOld, plain _ (closed _ _ tu typed₀)⟩, ⟨u, tu, begun, ?_⟩,
        fun r hr ne => (al₁.at_ (inCells r hr)).trans (others r hr ne)⟩
      rw [← assoc _ _ _ tu typed₀ typed]
      exact (al₁.at_ (inCells _ varied)).trans newCell
    refine ⟨fun i => (each i).choose, fun i => (each i).choose_spec.1,
      .inr ⟨own, y, apart, fun i => (each i).choose_spec.2.1, ?_, ?_⟩⟩
    · intro r F Ty' cell'
      by_cases e : r = .binding act x
      · subst e
        rw [cell] at cell'
        cases cell'
        exact ⟨combine d₀ d, closed _ _ typed₀ typed, fun i => (each i).choose_spec.2.2.2.2.1⟩
      · have same : (fun i => ((each i).choose).store.root? r) = fun i => (n i).store.root? r :=
          funext fun i => (each i).choose_spec.2.2.2.2.2 r (by simp [CellMap.varied, cell']) e
        rw [same]
        exact h.shared r F Ty' cell'
    · obtain ⟨q, strand⟩ := (each base).choose_spec.2.2.1
      exact ⟨_, walk, rest, strand, owed, fun i => (each i).choose_spec.2.2.2.1⟩

/-- The release of the temporary, after which the machines differ at the cells
alone again. -/
theorem owing_step {own : ActId} {y : String} (h : Owing cells start s m n own y) (here : n base = m)
    (raw : stepStrand c env m s = .next m' es) :
    ∃ n' : ι → Machine P, (∀ i, stepStrand c env (n i) s = .next (n' i) es) ∧ Level cells start m' n' := by
  obtain ⟨st, walk, rest, found, owed, holds⟩ := h.owed
  have free : cells.varied (.binding own y) = false := by simp [CellMap.varied, h.apart]
  obtain ⟨u₀, held₀, plain₀⟩ := holds base
  rw [here] at held₀
  have each : ∀ i, ∃ n₁, stepStrand c env (n i) s = .next n₁ es ∧ (∃ ks ls, Vary (fun _ => true) cells.varied ks ls m' n₁) ∧
      ∀ r, cells.varied r = true → n₁.store.root? r = (n i).store.root? r := by
    intro i
    obtain ⟨ks, ls, al⟩ := h.alike i
    obtain ⟨u, held, plain⟩ := holds i
    obtain ⟨_, n₁, e₁, al₁⟩ := emptiesAlike al free raw found owed held₀ held plain₀ plain
    exact ⟨n₁, e₁, ⟨_, _, al₁⟩, fun r hr => al₁.at_ hr⟩
  refine ⟨fun i => (each i).choose, fun i => (each i).choose_spec.1, fun i => (each i).choose_spec.2.1, ?_⟩
  intro r F T cell
  have same : (fun i => ((each i).choose).store.root? r) = fun i => (n i).store.root? r :=
    funext fun i => (each i).choose_spec.2.2 r (by simp [CellMap.varied, cell])
  rw [same]
  exact h.shared r F T cell

/-- The machines take one step together, with the same effects. -/
theorem together_step (h : Together cells start s m n) (here : n base = m) (laws : cells.Lawful)
    (raw : stepStrand c env m s = .next m' es) (kind : CellStep c cells s m m') (inv : Inv m)
    (inOrder : ∀ o k, env.overlap o k = false) :
    ∃ n' : ι → Machine P, (∀ i, stepStrand c env (n i) s = .next (n' i) es) ∧ Together cells start s m' n' := by
  rcases h with h | ⟨own, y, h⟩
  · exact level_step h here laws raw kind inv inOrder
  · obtain ⟨n', steps, level⟩ := owing_step h here raw
    exact ⟨n', steps, .inl level⟩

/-- The effects a step commits leave them together. -/
theorem Together.commit (h : Together cells start s m n) (es : List Effect) :
    Together cells start s (commit m es) fun i => Kernel.commit (n i) es := by
  rcases h with h | ⟨own, y, h⟩
  · refine .inl ⟨fun i => ?_, h.shared⟩
    obtain ⟨ks, ls, al⟩ := h.alike i
    exact ⟨ks, ls, al.commits es⟩
  · refine .inr ⟨own, y, h.apart, fun i => ?_, h.shared, h.owed⟩
    obtain ⟨ks, ls, al⟩ := h.alike i
    exact ⟨ks, ls, al.commits es⟩

end Step

/-! ## The base takes the steps the others take -/

/-- A strand's step that is taken or stops for want of a definition. -/
def Runs (r : StrandStep P) : Prop := (∃ m es, r = .next m es) ∨ ∃ why, r = .stop (.stuck why)

theorem control_runs (env : Env) (m : Machine P) (st : Strand P) (f : Frame P) (fs : List (Frame P))
    (ctl : Control P) (accs : List Access) (eff : List Effect) : Runs (applyControl env m st f fs ctl accs eff) := by
  cases ctl <;> simp only [applyControl] <;> repeat' split
  all_goals first
    | exact .inl ⟨_, _, rfl⟩
    | exact .inr ⟨_, rfl⟩

theorem owed_runs (m : Machine P) (st : Strand P) (p : Pending) : Runs (pendingStep m st p) := by
  cases p <;> simp only [pendingStep] <;> repeat' split
  all_goals first
    | exact .inl ⟨_, _, rfl⟩
    | exact .inr ⟨_, rfl⟩

theorem row_runs [Code C P] (c : C) (env : Env) (m : Machine P) (st : Strand P) : Runs (rowStep c env m st) := by
  unfold rowStep
  split
  · exact .inr ⟨_, rfl⟩
  · split
    · exact .inr ⟨_, rfl⟩
    · exact control_runs _ _ _ _ _ _ _ _

/-- Where a machine that differs from the base at some bindings takes a step, the
base does, unless it is stuck: nothing else it may wait for is of its store but a
guard. -/
theorem base_steps [Code C P] {c : C} {env : Env} {V : Root → Bool} {ks ls : List (Root × Held)} {m k k' : Machine P}
    {s : StrandId} {es : List Effect} (h : Vary mask V ks ls m k) (raw : stepStrand c env k s = .next k' es)
    (fine : ∀ why, stepStrand c env m s ≠ .stop (.stuck why))
    (open_ : ∀ st o hd seen next, m.strand? s = some st → st.mode ≠ .atomic o hd seen next) :
    ∃ m' es', stepStrand c env m s = .next m' es' := by
  have done : Runs (stepStrand c env m s) → ∃ m' es', stepStrand c env m s = .next m' es' := by
    rintro (yes | ⟨why, no⟩)
    · exact yes
    · exact absurd no (fine why)
  apply done
  obtain ⟨running, ⟨st, found, active⟩, room⟩ := stepStrand_next_shape raw
  have foundM : m.strand? s = some st := (h.strand s).symm.trans found
  have runningM : m.ended = none := by
    obtain ⟨_, rfl, _⟩ := h.out
    exact running
  have roomM : m.exhausted env = false := by
    obtain ⟨_, rfl, _⟩ := h.out
    exact room
  cases owed : st.pending with
  | cons p rest =>
    rw [stepStrand_pending runningM foundM active roomM owed]
    exact owed_runs _ _ _
  | nil =>
    simp only [stepStrand, running, found, active, room, Bool.false_eq_true, ↓reduceIte] at raw
    simp only [stepStrand, runningM, foundM, active, roomM, Bool.false_eq_true, ↓reduceIte]
    cases mode : st.mode <;> simp only [owed, mode] at raw ⊢
    case run => exact row_runs _ _ _ _
    case joining ids cells next =>
      have waits : waitingAtJoin k ids = waitingAtJoin m ids := by
        unfold waitingAtJoin
        simp only [h.strand]
      rw [waits] at raw
      cases w : waitingAtJoin m ids with
      | some i =>
        rw [w] at raw
        cases raw
      | none =>
        dsimp only
        repeat' split
        all_goals first
          | exact .inl ⟨_, _, rfl⟩
          | exact .inr ⟨_, rfl⟩
    case host call dest ws next produced =>
      split at raw <;> try contradiction
      split
      · exact .inl ⟨_, _, rfl⟩
      · exact .inr ⟨_, rfl⟩
    case atomic o hd seen next => exact absurd mode (open_ st o hd seen next foundM)

/-! ## Runs -/

theorem alone_next [Code C P] {c : C} {env : Env} {s : StrandId} {inside : Machine P → Prop} {a m m' : Machine P}
    (run : StepsAlone c env s inside a m) (at_ : inside m) (step : stepBy c env m s = some m') :
    StepsAlone c env s inside a m' := by
  induction run with
  | refl m => exact .step _ _ _ at_ step (.refl _)
  | step m₁ m₂ m₃ within first _ ih => exact .step _ _ _ within first (ih at_ step)

section Runs

variable [Code C P] {c : C} {env open_ : Env} {cells : CellMap} {start : ι → Root → Option Held} {s : StrandId}
  {inside : Machine P → Prop} {base : ι}

/-- Machines related by `T` run together. Where one of them runs from `n j` to `u`,
the base runs with every order open, and each other as that one does, and they are
related at the end. `alike` says that `T` relates machines that differ in their
stores, `next` that a step of the base from a machine its run reaches is one step
of them all, `commits` that the effects a step commits keep `T`, and `free` that
no step of the base's own run is stuck or waits at a guard. -/
theorem follow {T : Machine P → (ι → Machine P) → Prop} {a : Machine P}
    (turns : ∀ (x : Machine P) es, stepInTurn open_ x s es = true)
    (same : ∀ x : Machine P, x.exhausted env = false → stepStrand c env x s = stepStrand c open_ x s)
    (strands : ∀ x y : Machine P, y.strands = x.strands → inside x → inside y)
    (free : ∀ x, StepsAlone c open_ s (fun _ => True) a x →
      (∀ why, stepStrand c open_ x s ≠ .stop (.stuck why)) ∧
      ∀ st o hd seen next, x.strand? s = some st → st.mode ≠ .atomic o hd seen next)
    (alike : ∀ x k, T x k → ∀ i, ∃ V ks ls, Vary mask V ks ls x (k i))
    (commits : ∀ x k es, T x k → T (commit x es) fun i => Kernel.commit (k i) es)
    (next : ∀ x x' k es, StepsAlone c open_ s (fun _ => True) a x → T x k → k base = x →
      stepStrand c open_ x s = .next x' es →
        ∃ k' : ι → Machine P, (∀ i, stepStrand c open_ (k i) s = .next (k' i) es) ∧ T x' k')
    {m : Machine P} (reached : StepsAlone c open_ s (fun _ => True) a m) {n : ι → Machine P}
    (h : T m n) (here : n base = m) (j : ι) {v u : Machine P} (from_ : n j = v)
    (run : StepsAlone c env s inside v u) :
    ∃ (m' : Machine P) (n' : ι → Machine P), StepsAlone c open_ s (fun _ => True) a m' ∧
      (∀ i, StepsAlone c env s inside (n i) (n' i)) ∧ n' j = u ∧ n' base = m' ∧ T m' n' := by
  induction run generalizing m n with
  | refl v => exact ⟨m, n, reached, fun i => .refl _, from_, here, h⟩
  | step v v' u within step _ ih =>
    subst from_
    obtain ⟨v₁, es, raw⟩ := stepBy_next step
    have room : (n j).exhausted env = false := (stepStrand_next_shape raw).2.2
    rw [same _ room] at raw
    obtain ⟨V, ks, ls, al⟩ := alike _ _ h j
    obtain ⟨fine, unguarded⟩ := free m reached
    obtain ⟨m₁, es', rawM⟩ := base_steps al raw fine unguarded
    obtain ⟨n₁, steps, after⟩ := next _ _ _ _ reached h here rawM
    have effects := (steps j).symm.trans raw
    simp only [StrandStep.next.injEq] at effects
    obtain ⟨e₁, rfl⟩ := effects
    have strandsOf : ∀ i, (n i).strands = m.strands := by
      intro i
      obtain ⟨_, _, _, al⟩ := alike _ _ h i
      exact al.strands
    have turn : ∀ i, stepInTurn env (n i) s es' = stepInTurn env (n j) s es' := by
      intro i
      obtain ⟨_, _, _, ali⟩ := alike _ _ h i
      rw [ali.turn, al.turn]
    have taken : ∀ i, stepBy c env (n i) s = some (commit (n₁ i) es') := by
      intro i
      have room' : (n i).exhausted env = false := by
        have eq : (n i).exhausted env = (n j).exhausted env := by
          unfold Machine.exhausted
          rw [strandsOf i, strandsOf j]
        rw [eq, room]
      have got : stepStrand c env (n j) s = .next (n₁ j) es' := by rw [same _ room, steps j]
      have allowed : stepInTurn env (n j) s es' = true := by
        simp only [stepBy, got] at step
        split at step <;> first | assumption | contradiction
      simp only [stepBy, same _ room', steps i, turn i, allowed, ↓reduceIte]
    have onM : stepBy c open_ m s = some (commit m₁ es') := by
      simp only [stepBy, rawM, turns, ↓reduceIte]
    have baseIs : n₁ base = m₁ := by
      have := steps base
      rw [here, rawM] at this
      simp only [StrandStep.next.injEq, and_true] at this
      exact this.symm
    have ends : commit (n₁ j) es' = v' := by
      have := (taken j).symm.trans step
      simpa using this
    obtain ⟨m', n', reached', runs, at_, isBase, together⟩ :=
      ih (alone_next reached True.intro onM) (commits _ _ es' after) (by rw [baseIs]) ends
    refine ⟨m', n', reached', fun i => ?_, at_, isBase, together⟩
    exact .step _ _ _ (strands _ _ ((strandsOf i).trans (strandsOf j).symm) within) (taken i) (runs i)

/-- The machines run together. Where one of them runs from `n j` to `u`, the base
runs with every order open, and each other as that one does; and they are
together at the end. `free` says of the base's own run that no step is stuck or
waits at a guard, and `kind` what each step of it is. -/
theorem follow_runs {a : Machine P} (laws : cells.Lawful) (inOrder : ∀ o k, open_.overlap o k = false)
    (turns : ∀ (x : Machine P) es, stepInTurn open_ x s es = true)
    (same : ∀ x : Machine P, x.exhausted env = false → stepStrand c env x s = stepStrand c open_ x s)
    (strands : ∀ x y : Machine P, y.strands = x.strands → inside x → inside y)
    (free : ∀ x, StepsAlone c open_ s (fun _ => True) a x → Inv x ∧
      (∀ why, stepStrand c open_ x s ≠ .stop (.stuck why)) ∧
      ∀ st o hd seen next, x.strand? s = some st → st.mode ≠ .atomic o hd seen next)
    (kind : ∀ x x' es, StepsAlone c open_ s (fun _ => True) a x → stepStrand c open_ x s = .next x' es →
      CellStep c cells s x x')
    {m : Machine P} (reached : StepsAlone c open_ s (fun _ => True) a m) {n : ι → Machine P}
    (h : Together cells start s m n) (here : n base = m) (j : ι) {v u : Machine P} (from_ : n j = v)
    (run : StepsAlone c env s inside v u) :
    ∃ (m' : Machine P) (n' : ι → Machine P), StepsAlone c open_ s (fun _ => True) a m' ∧
      (∀ i, StepsAlone c env s inside (n i) (n' i)) ∧ n' j = u ∧ n' base = m' ∧ Together cells start s m' n' :=
  follow (mask := fun _ => true) (T := Together cells start s) turns same strands (fun x path => (free x path).2)
    (fun _ _ h i => h.alike i) (fun _ _ es h => h.commit es)
    (fun x _ _ _ path h here raw => together_step h here laws raw (kind _ _ _ path raw) (free x path).1 inOrder)
    reached h here j from_ run

end Runs

end Varied
end Kernel
