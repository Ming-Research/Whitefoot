import Fixtures.RowActsInstances
import Whitefoot.SecondCase
import Whitefoot.DescribeProof.Complete

/-!
# Which writes the execution of a row reaches

`WritesTake` and `ExpressionsTake` (`Whitefoot/RowActsStatements.lean`) take
that the row came to stand before the write or the walk (`RowWrites`,
`RowPrefix`). Equal results would not say it: two rows that stop for one
reason are equal whatever they did before. `writesOf` computes the writes and
consumptions execution reaches, `rowWrites_iff` proves it right, and the rows
here are one that completes, one that stops before its write and one that
stops after it. The last two parts are of the store a row comes to a walk
in (`KeepsComplete`) and of a release a row leaves to its strand (`RowReleases`).
-/

namespace RowPrefixes

open Kernel

/-! ## The writes and consumptions execution makes, with the records before -/

def writesOf {P : Type} (r : StrandReach) : Row P → Store → List RowEvent → List (List RowEvent × Place)
  | .read p k, s, acc =>
    let a : Access := { kind := .read, place := p.redirectBy r.redirect }
    match a.defined s r.holding, s.get? a.place with
    | true, some h => writesOf r (k h) s (acc ++ [.access a none])
    | _, _ => []
  | .consume p k mark, s, acc =>
    let a : Access := { kind := .consume, place := p.redirectBy r.redirect, updateTarget := mark }
    match a.defined s r.writeHolding, s.get? a.place, s.put a.place none with
    | true, some h, some s' => (acc, a.place) :: writesOf r (k h) s' (acc ++ [.access a (if mark then some h else none)])
    | _, _, _ => []
  | .write p v next, s, acc =>
    let a : Access := { kind := .write, place := p.redirectBy r.redirect }
    match a.defined s r.writeHolding, s.put a.place (some v) with
    | true, some s' => (acc, a.place) :: writesOf r next s' (acc ++ RowEvent.ofWrite a a.place v)
    | _, _ => []
  | .claim p update k, s, acc =>
    let a : Access := { kind := .write, place := p.redirectBy r.redirect, claim := true }
    match a.defined s r.writeHolding, s.get? a.place with
    | true, some old =>
      match update old with
      | none => (acc, a.place) :: writesOf r (k old) s (acc ++ [.access a none])
      | some new =>
        match s.put a.place (some new) with
        | some s' => (acc, a.place) :: writesOf r (k old) s' (acc ++ [.access a (some new)])
        | none => []
    | _, _ => []
  | .outside _, _, _ | .finish _, _, _ => []

variable {P : Type} {r : StrandReach} {start : Row P} {initial : Store}

theorem writesOf_sound {x : List RowEvent × Place} : ∀ (row : Row P) (s : Store) (acc : List RowEvent),
    RowPrefix r start initial row s acc → x ∈ writesOf r row s acc → RowWrites r start initial x.1 x.2 := by
  intro row
  induction row with
  | read p k ih =>
    intro s acc before h
    simp only [writesOf] at h
    split at h
    · rename_i hd hg
      exact ih _ _ _ (.step before (.read rfl hd hg)) h
    · simp at h
  | consume p k mark ih =>
    intro s acc before h
    simp only [writesOf] at h
    split at h
    · rename_i hd hg hp
      rcases List.mem_cons.mp h with rfl | h
      · exact ⟨_, _, _, _, _, _, before, .consume rfl hd hg hp, by simp, rfl⟩
      · exact ih _ _ _ (.step before (.consume rfl hd hg hp)) h
    · simp at h
  | write p v next ih =>
    intro s acc before h
    simp only [writesOf] at h
    split at h
    · rename_i hd hp
      rcases List.mem_cons.mp h with rfl | h
      · exact ⟨_, _, _, _, _, _, before, .write rfl hd hp, by simp, rfl⟩
      · exact ih _ _ (.step before (.write rfl hd hp)) h
    · simp at h
  | claim p update k ih =>
    intro s acc before h
    simp only [writesOf] at h
    split at h
    · rename_i hd hg
      split at h
      · rename_i hu
        rcases List.mem_cons.mp h with rfl | h
        · exact ⟨_, _, _, _, _, _, before, .claim rfl hd hg hu rfl, by simp, rfl⟩
        · exact ih _ _ _ (.step before (.claim rfl hd hg hu rfl)) h
      · rename_i hu
        split at h
        · rename_i hp
          rcases List.mem_cons.mp h with rfl | h
          · exact ⟨_, _, _, _, _, _, before, .claim rfl hd hg hu hp, by simp, rfl⟩
          · exact ih _ _ _ (.step before (.claim rfl hd hg hu hp)) h
        · simp at h
    · simp at h
  | outside why => intro s acc _ h; simp [writesOf] at h
  | finish c => intro s acc _ h; simp [writesOf] at h

theorem writesOf_claim {p : Place} {u : Held → Option Held} {k : Held → Row P} {s t : Store} {a : Access} {old : Held}
    {acc : List RowEvent}
    (ha : a = ({ kind := .write, place := p.redirectBy r.redirect, claim := true } : Access))
    (hd : a.defined s r.writeHolding = true) (hg : s.get? a.place = some old)
    (hp : (match u old with | none => some s | some v => s.put a.place (some v)) = some t) :
    writesOf r (.claim p u k) s acc = (acc, a.place) :: writesOf r (k old) t (acc ++ [.access a (u old)]) := by
  subst ha
  cases hu : u old with
  | none =>
    rw [hu] at hp
    have same : some s = some t := hp
    cases same
    simp only [writesOf, hd, hg, hu]
  | some v =>
    rw [hu] at hp
    have put : s.put (p.redirectBy r.redirect) (some v) = some t := hp
    simp only [writesOf, hd, hg, hu, put]

/-- What one advance adds to the writes, and what those after it keep. -/
theorem writesOf_advance {row next : Row P} {s t : Store} {a : Access} {added acc : List RowEvent}
    (step : RowAdvance r row s a added next t) :
    (a.kind ≠ .read → (acc, a.place) ∈ writesOf r row s acc) ∧
      ∀ x ∈ writesOf r next t (acc ++ added), x ∈ writesOf r row s acc := by
  cases step with
  | read ha hd hg =>
    subst ha
    refine ⟨fun ne => absurd rfl ne, fun x hx => ?_⟩
    simp only [writesOf, hd, hg]
    exact hx
  | consume ha hd hg hp =>
    subst ha
    simp only [writesOf, hd, hg, hp]
    exact ⟨fun _ => List.mem_cons_self, fun x hx => List.mem_cons_of_mem _ hx⟩
  | write ha hd hp =>
    subst ha
    simp only [writesOf, hd, hp]
    exact ⟨fun _ => List.mem_cons_self, fun x hx => List.mem_cons_of_mem _ hx⟩
  | claim ha hd hg hu hp =>
    rename Option Held => value
    rename Held → Option Held => u
    rename Held → Row P => k
    cases value with
    | none =>
      have same : some s = some t := hp
      cases same
      have reached := writesOf_claim (u := u) (k := k) (acc := acc) ha hd hg (by rw [hu])
      rw [hu] at reached
      rw [reached]
      exact ⟨fun _ => List.mem_cons_self, fun x hx => List.mem_cons_of_mem _ hx⟩
    | some v =>
      have put : s.put a.place (some v) = some t := hp
      have reached := writesOf_claim (u := u) (k := k) (acc := acc) ha hd hg (by rw [hu]; exact put)
      rw [hu] at reached
      rw [reached]
      exact ⟨fun _ => List.mem_cons_self, fun x hx => List.mem_cons_of_mem _ hx⟩

theorem writesOf_later {row : Row P} {s : Store} {acc : List RowEvent}
    (before : RowPrefix r start initial row s acc) :
    ∀ x ∈ writesOf r row s acc, x ∈ writesOf r start initial [] := by
  induction before with
  | entry => exact fun _ h => h
  | step _ step ih => exact fun x h => ih x ((writesOf_advance step).2 x h)

theorem rowWrites_iff {acc : List RowEvent} {p : Place} :
    RowWrites r start initial acc p ↔ (acc, p) ∈ writesOf r start initial [] := by
  constructor
  · rintro ⟨row, s, a, added, next, t, before, step, ne, rfl⟩
    exact writesOf_later before _ ((writesOf_advance step).1 ne)
  · exact writesOf_sound start initial [] .entry

/-- The places of those writes. -/
def written (r : StrandReach) (start : Row P) (initial : Store) : List Place :=
  (writesOf r start initial []).map (·.2)

theorem written_iff {p : Place} : (∃ acc, RowWrites r start initial acc p) ↔ p ∈ written r start initial := by
  simp only [rowWrites_iff, written, List.mem_map]
  constructor
  · rintro ⟨acc, h⟩
    exact ⟨_, h, rfl⟩
  · rintro ⟨x, h, rfl⟩
    exact ⟨x.1, h⟩

/-! ## A row of the second whole program, which completes -/

/-- The row of `let values = array_filled::<u64, 4>(value: 0_u64);`. -/
def first : Row SourcePt := Code.rowAt secondCaseCode (Code.entry secondCaseCode) ([], 0)

def firstStore : Store := (Machine.start secondCaseCode).store

def values : Place := { root := .binding ([], 0) (binderName "values" [0]), path := [] }

theorem first_written : written {} first firstStore = [values] := by
  decide +kernel

/-- The row reaches its write, which nothing about acts was asked for. -/
theorem first_writes : ∃ acc, RowWrites {} first firstStore acc values :=
  written_iff.mpr (by rw [first_written]; exact List.mem_singleton_self _)

/-- It reaches no write at any other place. -/
theorem first_writes_only {acc : List RowEvent} {p : Place} (h : RowWrites {} first firstStore acc p) :
    p = values := by
  have at_ := written_iff.mp ⟨acc, h⟩
  rw [first_written] at at_
  exact List.mem_singleton.mp at_

#guard (match execRow {} first firstStore [] with | .ok .. => true | .stuck _ => false)

/-! ## A row that stops before its write -/

/-- The writes of `let x = p^[i][b[k]];`, and why it stops, where it does. -/
def pick (i k : Nat) : Option (List Place × Option String) := do
  let src ← RowActsInstances.Subscripts.source
  let row : Row SourcePt := Code.rowAt ({ source := src, params := Fixture.params } : SourceCodeK)
    { fn := "pick", pos := [0] } ([], 0)
  let s := RowActsInstances.Subscripts.entering i k
  return (written {} row s, match execRow {} row s [] with | .stuck why => some why | .ok .. => none)

def picked : Place := { root := .binding ([], 0) (binderName "x" [0]), path := [] }

#guard pick 0 1 == some ([picked], none)
#guard pick 5 1 == some ([], some RowActsInstances.Subscripts.past)

/-! ## Rows that stop, of which one has written -/

def place (x : String) : Place := { root := .binding ([], 0) x, path := [] }

/-- A row that stops at a read of what is not there, then writes `x`. -/
def before_ : Row SourcePt := .read (place "gone") fun _ => .write (place "x") (.owned .unit) (.outside "stopped")

/-- A row that writes `x`, then stops. -/
def after_ : Row SourcePt := .write (place "x") (.owned .unit) (.outside "stopped")

theorem before_writes_nothing {acc : List RowEvent} {p : Place} : ¬ RowWrites {} before_ firstStore acc p := by
  intro h
  have at_ := written_iff.mp ⟨acc, h⟩
  have none_ : written {} before_ firstStore = [] := by decide +kernel
  rw [none_] at at_
  cases at_

theorem after_writes : ∃ acc, RowWrites {} after_ firstStore acc (place "x") := by
  refine written_iff.mpr ?_
  have one : written {} after_ firstStore = [place "x"] := by decide +kernel
  rw [one]
  exact List.mem_singleton_self _

theorem after_writes_only {acc : List RowEvent} {p : Place} (h : RowWrites {} after_ firstStore acc p) :
    p = place "x" := by
  have at_ := written_iff.mp ⟨acc, h⟩
  have one : written {} after_ firstStore = [place "x"] := by decide +kernel
  rw [one] at at_
  exact List.mem_singleton.mp at_

/-! ## The store at a walk, and the arrival's -/

/-- `i` holding `n`, and `x` a value of two parts. -/
def holding (n : Nat) : Store :=
  (({} : Store).setRoot (place "i").root (some (.owned (u64V n)))).setRoot (place "x").root
    (some (.owned (.agg false 0 (.full (u64V 1) (.full (u64V 2) .nil)))))

/-- `holding 5` with the first part of `x` consumed. -/
def moved : Option Store := (holding 5).put { place "x" with path := [0] } none

/-- A row that consumed first has a store that meets the condition. -/
theorem moved_keeps {s : Store} (h : moved = some s) : KeepsComplete s (holding 5) :=
  KeepsComplete.of_consume h fun x there => by
    have value : (holding 5).get? { place "x" with path := [0] } = some (.owned (u64V 1)) := by decide +kernel
    rw [value] at there
    cases there
    rfl

/-- A row's store that lacks a reference of the arrival's is refused: the acts
could not tell whether what ends it has been made. -/
theorem missing_reference_refused : ¬ KeepsComplete {}
    (({} : Store).setRoot (place "x").root (some (.ref (place "i") []))) := by
  intro keeps
  have there := keeps.references _ _ (Store.root?_setRoot_self _ _ _) rfl
  cases there

#guard moved.isSome
-- What is left of `x` is not complete, and is not what `x` was; its other part is.
#guard (moved.bind (·.get? (place "x"))).map Held.complete == some false
#guard (moved.bind (·.get? { place "x" with path := [1] })) == some (.owned (u64V 2))

/-- An arrival at which the index has another value is refused. -/
theorem other_index_refused : ¬ KeepsComplete (holding 5) (holding 0) := by
  intro h
  exact absurd (h.kept (place "i") (.owned (u64V 5)) (by decide +kernel) (by decide +kernel)) (by decide +kernel)

/-- So is the other direction, in which the arrival lacks what the row has. -/
theorem lacking_refused : ¬ KeepsComplete (holding 5) {} := by
  intro h
  exact absurd (h.kept (place "i") (.owned (u64V 5)) (by decide +kernel) (by decide +kernel)) (by decide +kernel)

/-- So is an arrival with a reference at the root where the row has an owned
value, here one whose part was consumed. -/
theorem reference_refused : ¬ KeepsComplete
    ((holding 5).setRoot (place "x").root (some (.owned (.agg false 0 (.vacant .nil)))))
    ((holding 5).setRoot (place "x").root (some (.ref (place "i") []))) := by
  intro keeps
  have none_ := keeps.kinds _ _ _ (Store.root?_setRoot_self _ _ _) (Store.root?_setRoot_self _ _ _) rfl
  cases none_

/-- So is an arrival with an index where the row has a value whose part was
consumed: the arrival's walk would go on to an element, and the row stops. -/
theorem index_refused : ¬ KeepsComplete
    ((holding 5).setRoot (place "x").root (some (.owned (.agg false 0 (.vacant .nil)))))
    ((holding 5).setRoot (place "x").root (some (.owned (u64V 0)))) := by
  intro keeps
  have same := keeps.leaves (place "x") _ _ (Store.root?_setRoot_self _ _ _) (Store.root?_setRoot_self _ _ _) rfl
  simp [u64V] at same

/-- So is an arrival with another variant where the row has a value whose part
was consumed: a payload's place would have two types. -/
theorem other_variant_refused : ¬ KeepsComplete
    ((holding 5).setRoot (place "x").root (some (.owned (.agg false 0 (.vacant .nil)))))
    ((holding 5).setRoot (place "x").root (some (.owned (.agg false 1 (.vacant .nil))))) := by
  intro keeps
  have same := keeps.tags (place "x") _ _ (Store.root?_setRoot_self _ _ _) (Store.root?_setRoot_self _ _ _)
  exact absurd same (by decide)

/-! ## A release the row leaves to its strand -/

/-- A row that writes `ret`, leaves the releases of `b` and `c` and ends the
scope of `c`. -/
def leaving : Row SourcePt := .write (place "ret") (.owned .unit)
  (.finish (.scopeExit ["c"] [(place "b", fun _ => []), (place "c", fun _ => [])] { fn := "f", pos := [] }))

def began : Store := { acts := [([], 0)] }

/-- The strand owes the release of `b`, -/
theorem leaving_releases : ∃ acc, RowReleases {} leaving began acc (place "b") :=
  ⟨_, _, _, _, _, _, [], _, rfl, rfl, rfl⟩

/-- and that of `c`, as an edge whose state keeps `c` has an act for it. -/
theorem leaving_releases_ended : ∃ acc, RowReleases {} leaving began acc (place "c") :=
  ⟨_, _, _, _, _, _, [_], [], rfl, rfl, rfl⟩

/-- which is no write or consumption the row makes. -/
theorem leaving_writes_only {acc : List RowEvent} {p : Place} (h : RowWrites {} leaving began acc p) :
    p = place "ret" := by
  have at_ := written_iff.mp ⟨acc, h⟩
  have one : written {} leaving began = [place "ret"] := by decide +kernel
  rw [one] at at_
  exact List.mem_singleton.mp at_

-- Where the next state has `c` no more, its release is not among those owed:
-- the end of its scope says it.
#guard (match execRow {} leaving began [] with
  | .ok _ _ (.scopeExit names rel _) =>
    (RowEvent.accesses (owedConsumes {} (names.map (Root.binding ([], 0))) rel)).map (·.place) == [place "b"]
  | _ => false)

end RowPrefixes
