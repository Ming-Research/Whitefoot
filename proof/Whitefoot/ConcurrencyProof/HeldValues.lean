module

public import Whitefoot.ConcurrencyProof.CellRuns

/-! # What temporaries hold of a cell, over runs from several values of it

[PAR-4] follows the old value of a cell through a member's temporaries. Over runs
that differ in what the cells hold, a temporary holds in each run the cell's
present value there (`Keeps.old`), or that value with one contribution that is
the same in every run (`Keeps.result`), or some value of the cell's type
(`Keeps.varied`), as after a write of the cell; one that is none of these holds
the same in every run (`Holding`).

An assignment keeps this (`Holding.toTemp`, `Holding.toCell`, `Holding.toMark`):
to a temporary, of a value of any of these kinds; to a cell, of the result over
its present value, whose contribution joins the ones before it. A write of the
cell leaves each temporary of it varied (`Temps.spoil`), and so is the temporary
that keeps a displaced value.

Nothing here formalizes a sentence of the specification: it is proof machinery
for the comparison of runs in part L12 (#2186).
-/

@[expose] public section


namespace Kernel
namespace Varied

variable {ι : Type}

/-! ## Temporaries -/

/-- What a temporary holds of its cell in every run. -/
inductive Keeps where
  | old
  | result
  | varied
  deriving DecidableEq

/-- A temporary's cell, by its root, and what it holds of it. -/
structure Temp where
  cell : Root
  keeps : Keeps
  deriving DecidableEq

/-- The temporaries, by their roots. -/
abbrev Temps := Root → Option Temp

/-- The temporaries once `r` holds what `k` says. -/
def Temps.put (temps : Temps) (r : Root) (k : Option Temp) : Temps := fun q => if q = r then k else temps q

/-- The temporaries once the cell `c` is written. -/
def Temps.spoil (temps : Temps) (c : Root) : Temps := fun q =>
  (temps q).map fun t => if t.cell = c then { t with keeps := .varied } else t

/-- The roots at which the runs may differ. -/
def differs (cells : CellMap) (temps : Temps) : Root → Bool := fun r => (cells r).isSome || (temps r).isSome

/-- What the temporary holds in each run, where the cell holds `cell`. -/
def Keeps.Holds (combine : Owned → Owned → Owned) (T : Owned → Prop) : Keeps → (ι → Option Held) →
    (ι → Option Held) → Prop
  | .old, cell, temp => ∀ i, temp i = cell i
  | .result, cell, temp =>
    ∃ d, T d ∧ ∀ i, ∃ u, T u ∧ cell i = some (.owned u) ∧ temp i = some (.owned (combine u d))
  | .varied, _, temp => ∀ i, ∃ u, T u ∧ temp i = some (.owned u)

/-- The runs' stores `h`, by root: each cell holds its start with one contribution
that is the same in every run, and each temporary what it is said to hold of an
operation's cell. -/
structure Holding (cells : CellMap) (temps : Temps) (start h : ι → Root → Option Held) : Prop where
  cell : ∀ r F T, cells r = some (F, T) → Shared T F (fun i => start i r) fun i => h i r
  temp : ∀ r t, temps r = some t → cells r = none ∧ ∃ identity combine T,
    cells t.cell = some (.op identity combine, T) ∧ t.keeps.Holds combine T (fun i => h i t.cell) fun i => h i r

/-- The values `v` the runs compute: of kind `t` of a cell's, or one value. -/
def Computes (cells : CellMap) (h : ι → Root → Option Held) : Option Temp → (ι → Owned) → Prop
  | none, v => ∀ i j, v i = v j
  | some t, v => ∃ identity combine T, cells t.cell = some (.op identity combine, T) ∧
      t.keeps.Holds combine T (fun i => h i t.cell) fun i => some (.owned (v i))

section Holding

variable {cells : CellMap} {temps : Temps} {start h h' : ι → Root → Option Held}

/-- A cell of an operation holds a value of its type in each run. -/
theorem Holding.cellTyped (hold : Holding cells temps start h) (laws : cells.Lawful) {c : Root} {identity : Owned}
    {combine : Owned → Owned → Owned} {T : Owned → Prop} (cell : cells c = some (.op identity combine, T)) (i : ι) :
    ∃ u, T u ∧ h i c = some (.owned u) := by
  obtain ⟨d, typed, each⟩ := hold.cell _ _ _ cell
  obtain ⟨u, tu, _, now⟩ := each i
  have lawful : (AccRow.mk combine identity).Lawful T := laws _ _ _ cell
  exact ⟨combine u d, lawful.2.1 _ _ tu typed, now⟩

/-- What a kind says of a temporary gives it a value of the cell's type. -/
theorem Keeps.typed {k : Keeps} {combine : Owned → Owned → Owned} {T : Owned → Prop} {cell temp : ι → Option Held}
    (closed : ∀ a b, T a → T b → T (combine a b)) (at_ : ∀ i, ∃ u, T u ∧ cell i = some (.owned u))
    (holds : k.Holds combine T cell temp) (i : ι) : ∃ u, T u ∧ temp i = some (.owned u) := by
  cases k with
  | old =>
    obtain ⟨u, tu, now⟩ := at_ i
    exact ⟨u, tu, (holds i).trans now⟩
  | result =>
    obtain ⟨d, typed, each⟩ := holds
    obtain ⟨u, tu, _, now⟩ := each i
    exact ⟨_, closed _ _ tu typed, now⟩
  | varied => exact holds i

theorem Holding.tempTyped (hold : Holding cells temps start h) (laws : cells.Lawful) {r : Root} {t : Temp}
    (temp : temps r = some t) :
    ∃ identity combine T, cells t.cell = some (.op identity combine, T) ∧
      ∀ i, ∃ u, T u ∧ h i r = some (.owned u) := by
  obtain ⟨_, identity, combine, T, cell, holds⟩ := hold.temp _ _ temp
  have lawful : (AccRow.mk combine identity).Lawful T := laws _ _ _ cell
  exact ⟨identity, combine, T, cell, Keeps.typed lawful.2.1 (hold.cellTyped laws cell) holds⟩

/-- A cell's value read is its present value. -/
theorem Holding.readCell {c : Root} (cell : ∃ identity combine T, cells c = some (.op identity combine, T)) {v : ι → Owned}
    (now : ∀ i, h i c = some (.owned (v i))) : Computes cells h (some ⟨c, .old⟩) v := by
  obtain ⟨identity, combine, T, cell⟩ := cell
  exact ⟨identity, combine, T, cell, fun i => (now i).symm⟩

/-- A temporary's value read is of its kind. -/
theorem Holding.readTemp (hold : Holding cells temps start h) {r : Root} {t : Temp} (temp : temps r = some t)
    {v : ι → Owned} (now : ∀ i, h i r = some (.owned (v i))) : Computes cells h (some t) v := by
  obtain ⟨_, identity, combine, T, cell, holds⟩ := hold.temp _ _ temp
  refine ⟨identity, combine, T, cell, ?_⟩
  have same : (fun i => h i r) = fun i => some (.owned (v i)) := funext now
  rw [← same]
  exact holds

/-- An operation over the present value and one operand gives a result. -/
theorem Holding.over (hold : Holding cells temps start h) (laws : cells.Lawful) {c : Root} {identity : Owned}
    {combine : Owned → Owned → Owned} {T : Owned → Prop} (cell : cells c = some (.op identity combine, T))
    {v : ι → Owned} (old : Computes cells h (some ⟨c, .old⟩) v) {d : Owned} (typed : T d) :
    Computes cells h (some ⟨c, .result⟩) fun i => combine (v i) d := by
  obtain ⟨_, _, _, cell', now⟩ := old
  refine ⟨identity, combine, T, cell, d, typed, fun i => ?_⟩
  obtain ⟨u, tu, at_⟩ := hold.cellTyped laws cell i
  have same : some (Held.owned (v i)) = h i c := now i
  rw [at_] at same
  cases same
  exact ⟨_, tu, at_, rfl⟩

/-- An assignment to a temporary, or the declaration of one. -/
theorem Holding.toTemp (hold : Holding cells temps start h) {r : Root} (free : cells r = none) {k : Option Temp}
    {v : ι → Owned} (value : Computes cells h k v) (at_ : ∀ i, h' i r = some (.owned (v i)))
    (others : ∀ i q, differs cells temps q = true → q ≠ r → h' i q = h i q) :
    Holding cells (temps.put r k) start h' := by
  have cellKept : ∀ c F T, cells c = some (F, T) → (fun i => h' i c) = fun i => h i c := by
    intro c F T cell
    refine funext fun i => others i c (by simp [differs, cell]) ?_
    intro e
    rw [e, free] at cell
    cases cell
  refine ⟨fun c F T cell => ?_, fun q t temp => ?_⟩
  · rw [cellKept c F T cell]
    exact hold.cell c F T cell
  · unfold Temps.put at temp
    split at temp
    · rename_i e
      subst e
      subst temp
      obtain ⟨identity, combine, T, cell, holds⟩ := value
      refine ⟨free, identity, combine, T, cell, ?_⟩
      have now : (fun i => h' i _) = fun i => some (.owned (v i)) := funext at_
      rw [cellKept _ _ _ cell, now]
      exact holds
    · rename_i ne
      obtain ⟨none_, identity, combine, T, cell, holds⟩ := hold.temp q t temp
      refine ⟨none_, identity, combine, T, cell, ?_⟩
      have same : (fun i => h' i q) = fun i => h i q :=
        funext fun i => others i q (by simp [differs, temp]) ne
      rw [cellKept _ _ _ cell, same]
      exact holds

/-- The write of a cell: its present value with one more contribution. -/
theorem Holding.toCell (hold : Holding cells temps start h) (laws : cells.Lawful) {c : Root} {identity : Owned}
    {combine : Owned → Owned → Owned} {T : Owned → Prop} (cell : cells c = some (.op identity combine, T))
    {v : ι → Owned} (value : Computes cells h (some ⟨c, .result⟩) v) (at_ : ∀ i, h' i c = some (.owned (v i)))
    (others : ∀ i q, differs cells temps q = true → q ≠ c → h' i q = h i q) :
    Holding cells (temps.spoil c) start h' := by
  have lawful : (AccRow.mk combine identity).Lawful T := laws _ _ _ cell
  have closed : ∀ a b, T a → T b → T (combine a b) := lawful.2.1
  have assoc : ∀ a b c, T a → T b → T c → combine (combine a b) c = combine a (combine b c) := lawful.2.2.1
  refine ⟨fun r F T' cell' => ?_, fun q t temp => ?_⟩
  · by_cases e : r = c
    · subst e
      rw [cell] at cell'
      cases cell'
      obtain ⟨d₀, typed₀, each⟩ := hold.cell _ _ _ cell
      obtain ⟨_, _, _, again, d, typed, results⟩ := value
      cases cell.symm.trans again
      refine ⟨combine d₀ d, closed _ _ typed₀ typed, fun i => ?_⟩
      obtain ⟨u, tu, begun, now⟩ := each i
      obtain ⟨w, _, present, result⟩ := results i
      refine ⟨u, tu, begun, ?_⟩
      have result : v i = combine w d := by
        have same : some (Held.owned (v i)) = some (.owned (combine w d)) := result
        simpa using same
      have same : w = combine u d₀ := by
        have both : some (Held.owned w) = some (.owned (combine u d₀)) := present.symm.trans now
        simpa using both
      show h' i r = _
      rw [at_ i, result, same, assoc _ _ _ tu typed₀ typed]
    · have same : (fun i => h' i r) = fun i => h i r :=
        funext fun i => others i r (by simp [differs, cell']) e
      rw [same]
      exact hold.cell r F T' cell'
  · obtain ⟨t₀, temp₀, made⟩ := Option.map_eq_some_iff.mp temp
    obtain ⟨none_, identity', combine', T', cell', holds⟩ := hold.temp q t₀ temp₀
    have ne : q ≠ c := by
      intro e
      rw [e, cell] at none_
      cases none_
    have same : (fun i => h' i q) = fun i => h i q :=
      funext fun i => others i q (by simp [differs, temp₀]) ne
    have made : (if t₀.cell = c then ({ t₀ with keeps := .varied } : Temp) else t₀) = t := made
    split at made
    · rename_i of
      subst made
      refine ⟨none_, identity', combine', T', cell', ?_⟩
      rw [same]
      have lawful' : (AccRow.mk combine' identity').Lawful T' := laws _ _ _ cell'
      exact Keeps.typed lawful'.2.1 (hold.cellTyped laws cell') holds
    · rename_i other
      subst made
      refine ⟨none_, identity', combine', T', cell', ?_⟩
      have kept : (fun i => h' i t₀.cell) = fun i => h i t₀.cell :=
        funext fun i => others i t₀.cell (by simp [differs, cell']) other
      rw [same, kept]
      exact holds

/-- The write of a mark's constant. -/
theorem Holding.toMark (hold : Holding cells temps start h) {c : Root} {v : Owned} {T : Owned → Prop}
    (cell : cells c = some (.mark v, T)) (at_ : ∀ i, h' i c = some (.owned v))
    (others : ∀ i q, differs cells temps q = true → q ≠ c → h' i q = h i q) : Holding cells temps start h' := by
  refine ⟨fun r F T' cell' => ?_, fun q t temp => ?_⟩
  · by_cases e : r = c
    · subst e
      rw [cell] at cell'
      cases cell'
      exact .inl at_
    · have same : (fun i => h' i r) = fun i => h i r :=
        funext fun i => others i r (by simp [differs, cell']) e
      rw [same]
      exact hold.cell r F T' cell'
  · obtain ⟨none_, identity, combine, T', cell', holds⟩ := hold.temp q t temp
    refine ⟨none_, identity, combine, T', cell', ?_⟩
    have ne : q ≠ c := by
      intro e
      rw [e, cell] at none_
      cases none_
    have ne' : t.cell ≠ c := by
      intro e
      rw [e, cell] at cell'
      cases cell'
    have same : (fun i => h' i q) = fun i => h i q :=
      funext fun i => others i q (by simp [differs, temp]) ne
    have kept : (fun i => h' i t.cell) = fun i => h i t.cell :=
      funext fun i => others i t.cell (by simp [differs, cell']) ne'
    rw [same, kept]
    exact holds

/-- What the runs hold where nothing they differ at is touched. -/
theorem Holding.kept (hold : Holding cells temps start h)
    (same : ∀ i q, differs cells temps q = true → h' i q = h i q) : Holding cells temps start h' := by
  refine ⟨fun r F T cell => ?_, fun q t temp => ?_⟩
  · have eq : (fun i => h' i r) = fun i => h i r := funext fun i => same i r (by simp [differs, cell])
    rw [eq]
    exact hold.cell r F T cell
  · obtain ⟨none_, identity, combine, T, cell, holds⟩ := hold.temp q t temp
    refine ⟨none_, identity, combine, T, cell, ?_⟩
    have eq : (fun i => h' i q) = fun i => h i q := funext fun i => same i q (by simp [differs, temp])
    have eq' : (fun i => h' i t.cell) = fun i => h i t.cell :=
      funext fun i => same i t.cell (by simp [differs, cell])
    rw [eq, eq']
    exact holds

/-- A temporary forgotten, as where its scope ends. -/
theorem Holding.drop (hold : Holding cells temps start h) (r : Root) : Holding cells (temps.put r none) start h := by
  refine ⟨hold.cell, fun q t temp => ?_⟩
  unfold Temps.put at temp
  split at temp
  · cases temp
  · exact hold.temp q t temp

end Holding

/-! ## The ends of the rows that assign -/

section Rows

variable {Q : Type} {V W : Root → Bool} {s s' t : Store} {r : StrandReach} {acc evs : List RowEvent} {ctl C : Control Q}
  {T O : Place} {act own : ActId} {x y : String}

/-- One value written to a root where the stores may have differed: they are one
there after it. -/
theorem setRoot_same {X : Root} (h : s.without V = t.without V) (wider : ∀ r, V r = true → W r = true ∨ r = X)
    (free : W X = false) (v : Held) : (s.setRoot X (some v)).without W = (t.setRoot X (some v)).without W := by
  have same : s.without (withOld W X) = t.without (withOld W X) :=
    sameWider h fun r hr => by
      rcases wider r hr with w | rfl
      · simp [withOld, w]
      · simp [withOld]
  have cut : ∀ k : Store, (k.setRoot X (some v)).without W =
      { k.without (withOld W X) with roots := (X, v) :: (k.without (withOld W X)).roots } := by
    intro k
    refine congrArg (fun l => ({ k with roots := l } : Store)) ?_
    show ((X, v) :: k.roots.filter (·.1 != X)).filter (fun x => !W x.1) = (X, v) :: k.roots.filter _
    rw [List.filter_cons_of_pos (by simp [free]), List.filter_filter]
    refine congrArg (List.cons _) (List.filter_congr fun x _ => ?_)
    simp only [withOld, Bool.not_or, bne]
  rw [cut, cut, same]

/-- Values written to a root the stores may differ at from then on. -/
theorem setRoot_apart {X : Root} (h : s.without V = t.without V) (wider : ∀ r, V r = true → W r = true ∨ r = X)
    (varied : W X = true) (v w : Option Held) : (s.setRoot X v).without W = (t.setRoot X w).without W := by
  rw [setRoot_varied _ varied, setRoot_varied _ varied]
  refine sameWider h fun r hr => ?_
  rcases wider r hr with w | rfl
  · exact w
  · exact varied

/-- A row that writes a value to a whole binding and goes on. -/
theorem written {v : Owned} (at_ : T.redirectBy r.redirect = .binding act x)
    (ok : execRow r (.write T (.owned v) (.finish C)) s acc = .ok s' evs ctl) :
    ctl = C ∧ s' = s.setRoot (.binding act x) (some (.owned v)) ∧
      ∀ (t : Store) (w : Owned), t.acts = s.acts →
        execRow r (.write T (.owned w) (.finish C)) t acc = .ok (t.setRoot (.binding act x) (some (.owned w))) evs C := by
  have begun := of_write at_ ok
  rw [run_write at_ begun] at ok
  simp only [execRow, RowResult.ok.injEq] at ok
  obtain ⟨rfl, rfl, rfl⟩ := ok
  refine ⟨rfl, rfl, fun t w acts => ?_⟩
  rw [run_write at_ (by rw [acts]; exact begun)]
  rfl

/-- A row that writes a value over the one its target holds, which it keeps
first. -/
theorem displaced {hold : Held → Held} (owned : ∀ v, hold (.owned v) = .owned v) {v u : Owned}
    (at_ : T.redirectBy r.redirect = .binding act x) (old : O.redirectBy r.redirect = .binding own y)
    (here : s.root? (.binding act x) = some (.owned u))
    (ok : execRow r (displace hold T O C (.owned v)) s acc = .ok s' evs ctl) :
    ctl = C ∧ s' = (s.setRoot (.binding own y) (some (.owned u))).setRoot (.binding act x) (some (.owned v)) ∧
      ∀ (t : Store) (w z : Owned), t.acts = s.acts → t.root? (.binding act x) = some (.owned w) →
        execRow r (displace hold T O C (.owned z)) t acc =
          .ok ((t.setRoot (.binding own y) (some (.owned w))).setRoot (.binding act x) (some (.owned z))) evs C := by
  have begun := (of_read at_ ok).1
  have begunOld : s.acts.contains own = true := by
    unfold displace at ok
    rw [run_read at_ begun here] at ok
    exact of_write old ok
  have ends : ∀ {k : Store} {w z : Owned}, k.acts = s.acts → k.root? (.binding act x) = some (.owned w) →
      execRow r (displace hold T O C (.owned z)) k acc =
        .ok ((k.setRoot (.binding own y) (some (.owned w))).setRoot (.binding act x) (some (.owned z)))
          (acc ++ [.access { kind := .read, place := .binding act x } none] ++
            [.access { kind := .write, place := .binding own y } none] ++
            [.access { kind := .write, place := .binding act x } none]) C := by
    intro k w z acts held
    unfold displace
    rw [run_read at_ (by rw [acts]; exact begun) held, owned, run_write old (by rw [acts]; exact begunOld),
      run_write at_ (by rw [setRoot_acts, acts]; exact begun)]
    rfl
  rw [ends rfl here] at ok
  simp only [RowResult.ok.injEq] at ok
  obtain ⟨rfl, rfl, rfl⟩ := ok
  exact ⟨rfl, rfl, fun t w z acts held => ends acts held⟩

end Rows

end Varied
end Kernel
