import Whitefoot.ConcurrencyProof.HeldValues

/-! # Steps of runs that differ at cells and temporaries

The machines `n` differ from the base `m` at the cells and the temporaries alone,
where they hold what `Holding` says (`Kept`). Three kinds of step keep this. A step
that touches none of these places is taken by every run alike (`Kept.quiet`). So
is the row of an assignment, where each run's row makes the same accesses and
leaves stores that agree but at the cells and the temporaries there are then
(`Kept.assign`). And so is the release of a temporary (`Kept.release`), after
which the runs agree at it again.

Nothing here formalizes a sentence of the specification: it is proof machinery
for part L12.
-/

namespace Kernel
namespace Varied

open MoreHandles FrameStep

variable {C P ι : Type}

/-- The machines `n` are the base `m` but for the cells and the temporaries, which
hold what is said of them. -/
structure Kept (cells : CellMap) (temps : Temps) (start : ι → Root → Option Held) (m : Machine P)
    (n : ι → Machine P) : Prop where
  alike : ∀ i, ∃ ks ls, Vary (differs cells temps) ks ls m (n i)
  holds : Holding cells temps start fun i r => (n i).store.root? r

section Step

variable [Code C P] {c : C} {env : Env} {cells : CellMap} {temps temps' : Temps} {start : ι → Root → Option Held}
  {s : StrandId} {m m' : Machine P} {n : ι → Machine P} {es : List Effect}

/-- A step that touches no cell and no temporary. -/
theorem Kept.quiet (h : Kept cells temps start m n) (raw : stepStrand c env m s = .next m' es) (inv : Inv m)
    (fits : Fits (differs cells temps) m s) (still : Quiet (differs cells temps) m.trace.size m')
    (live : ∀ act x, differs cells temps (.binding act x) = true → act ∈ m'.store.acts)
    (inOrder : ∀ o k, env.overlap o k = false) :
    ∃ n' : ι → Machine P, (∀ i, stepStrand c env (n i) s = .next (n' i) es) ∧ Kept cells temps start m' n' := by
  have each : ∀ i, ∃ n₁, stepStrand c env (n i) s = .next n₁ es ∧
      (∃ ks ls, Vary (differs cells temps) ks ls m' n₁) ∧
      ∀ r, differs cells temps r = true → n₁.store.root? r = (n i).store.root? r := by
    intro i
    obtain ⟨ks, ls, al⟩ := h.alike i
    obtain ⟨n₁, e₁, al₁⟩ := stepAlike al raw inv fits still live inOrder
    exact ⟨n₁, e₁, ⟨_, _, al₁⟩, fun r at_ => kept_right al.store al₁.store at_⟩
  exact ⟨fun i => (each i).choose, fun i => (each i).choose_spec.1, fun i => (each i).choose_spec.2.1,
    h.holds.kept fun i r at_ => (each i).choose_spec.2.2 r at_⟩

/-- The row of an assignment. `stores` are what it leaves in each run, and `temps'`
the temporaries after it. -/
theorem Kept.assign (h : Kept cells temps start m n) (base : ι) (raw : stepStrand c env m s = .next m' es) {st : Strand P}
    {f : Frame P} {fs : List (Frame P)} (found : m.strand? s = some st) (run : st.mode = .run)
    (idle : st.pending = []) (frames : st.frames = f :: fs) {s₁ : Store} {stores : ι → Store}
    {evs : List RowEvent} {ctl : Control P} (goes : Transfers ctl)
    (row : execRow st.reach (Code.rowAt c f.point f.act) m.store [] = .ok s₁ evs ctl)
    (rows : ∀ i, execRow st.reach (Code.rowAt c f.point f.act) (n i).store [] = .ok (stores i) evs ctl)
    (same : ∀ i, s₁.without (differs cells temps') = (stores i).without (differs cells temps'))
    (holds : Holding cells temps' start fun i r => (stores i).root? r) :
    ∃ n' : ι → Machine P, (∀ i, stepStrand c env (n i) s = .next (n' i) es) ∧ Kept cells temps' start m' n' ∧
      ∃ q, m'.strand? s = some { st with
        steps := st.steps + 1, frames := { f with point := q } :: fs, pending := owes st ctl } := by
  have each : ∀ i, ∃ n₁, stepStrand c env (n i) s = .next n₁ es ∧
      (∃ ks ls, Vary (differs cells temps') ks ls m' n₁) ∧
      ∀ r, differs cells temps' r = true → n₁.store.root? r = (stores i).root? r := by
    intro i
    obtain ⟨ks, ls, al⟩ := h.alike i
    obtain ⟨_, n₁, e₁, al₁⟩ := transferAlike al raw found run idle frames goes row (rows i) (same i)
    exact ⟨n₁, e₁, ⟨_, _, al₁⟩, fun r at_ => al₁.at_ at_⟩
  refine ⟨fun i => (each i).choose, fun i => (each i).choose_spec.1, ⟨fun i => (each i).choose_spec.2.1,
    holds.kept fun i r at_ => (each i).choose_spec.2.2 r at_⟩, ?_⟩
  obtain ⟨ks, ls, al⟩ := h.alike base
  exact (transferAlike al raw found run idle frames goes row (rows base) (same base)).1

/-- The places at which the runs differ, one temporary set apart. -/
theorem differs_put {r : Root} (free : cells r = none) {t : Temp} (temp : temps r = some t) :
    differs cells temps = withOld (differs cells (temps.put r none)) r := by
  funext q
  by_cases e : q = r
  · subst e
    simp [differs, withOld, temp]
  · simp [differs, withOld, Temps.put, e]

/-- The release of a temporary, where its value owns nothing in any run. -/
theorem Kept.release (h : Kept cells temps start m n) {base : ι} (here : n base = m)
    (raw : stepStrand c env m s = .next m' es) {own : ActId} {y : String} {t : Temp}
    (temp : temps (.binding own y) = some t) {st : Strand P} {walk : Owned → List ObjId} {rest : List Pending}
    (found : m.strand? s = some st) (owed : st.pending = .release (.binding own y) walk :: rest)
    (plain : ∀ i, ∃ u, (n i).store.root? (.binding own y) = some (.owned u) ∧ Plain walk u) :
    ∃ n' : ι → Machine P, (∀ i, stepStrand c env (n i) s = .next (n' i) es) ∧
      Kept cells (temps.put (.binding own y) none) start m' n' := by
  have free : cells (.binding own y) = none := (h.holds.temp _ _ temp).1
  have apart : differs cells (temps.put (.binding own y) none) (.binding own y) = false := by
    simp [differs, Temps.put, free]
  obtain ⟨u₀, held₀, plain₀⟩ := plain base
  rw [here] at held₀
  have each : ∀ i, ∃ n₁, stepStrand c env (n i) s = .next n₁ es ∧
      (∃ ks ls, Vary (differs cells (temps.put (.binding own y) none)) ks ls m' n₁) ∧
      ∀ r, differs cells (temps.put (.binding own y) none) r = true →
        n₁.store.root? r = (n i).store.root? r := by
    intro i
    obtain ⟨ks, ls, al⟩ := h.alike i
    rw [differs_put free temp] at al
    obtain ⟨u, held, plain⟩ := plain i
    obtain ⟨_, n₁, e₁, al₁⟩ := emptiesAlike al apart raw found owed held₀ held plain₀ plain
    exact ⟨n₁, e₁, ⟨_, _, al₁⟩, fun r at_ => al₁.at_ at_⟩
  exact ⟨fun i => (each i).choose, fun i => (each i).choose_spec.1, fun i => (each i).choose_spec.2.1,
    (h.holds.drop _).kept fun i r at_ => (each i).choose_spec.2.2 r at_⟩

/-- The effects a step commits keep it. -/
theorem Kept.commit (h : Kept cells temps start m n) (es : List Effect) :
    Kept cells temps start (Kernel.commit m es) fun i => Kernel.commit (n i) es := by
  refine ⟨fun i => ?_, h.holds⟩
  obtain ⟨ks, ls, al⟩ := h.alike i
  exact ⟨ks, ls, al.commits es⟩

end Step

end Varied
end Kernel
