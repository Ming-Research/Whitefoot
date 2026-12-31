module

public import Whitefoot.DescribeProof.Expressions.Evaluated

/-!
# A row stopped where a reference is expected [OP-11]

An exchange reads a reference variable whole, while its acts name the place
the reference leads to. The two rows differ only where the variable holds no
reference: one goes on to the other operand and the other stops. `Cut` says
that a row is another one stopped earlier, and `cutting` lets a walker stand
at such a row, so the common step for places serves the operand.
-/

@[expose] public section


namespace Kernel.DescribeProof

variable {Q : Type}

/-- `r'` does what `r` does up to a read or a consumption after which it
stops. -/
inductive Cut : Row Q → Row Q → Prop
  | same (r : Row Q) : Cut r r
  | outside (r : Row Q) (why : String) (other : why ≠ "the selecting key set is malformed") : Cut r (.outside why)
  | read {p : Place} {k k' : Held → Row Q} (each : ∀ h, Cut (k h) (k' h)) : Cut (.read p k) (.read p k')
  | consume {p : Place} {k k' : Held → Row Q} (each : ∀ h, Cut (k h) (k' h)) :
      Cut (.consume p k) (.consume p k')

theorem Cut.at_read {r : Row Q} {p : Place} {k : Held → Row Q} (h : Cut r (.read p k)) :
    ∃ k₀, r = .read p k₀ ∧ ∀ x, Cut (k₀ x) (k x) := by
  cases h with
  | same => exact ⟨k, rfl, fun x => .same _⟩
  | read each => exact ⟨_, rfl, each⟩

theorem Cut.at_consume {r : Row Q} {p : Place} {k : Held → Row Q} (h : Cut r (.consume p k)) :
    ∃ k₀, r = .consume p k₀ ∧ ∀ x, Cut (k₀ x) (k x) := by
  cases h with
  | same => exact ⟨k, rfl, fun x => .same _⟩
  | consume each => exact ⟨_, rfl, each⟩

theorem Cut.at_write {r next : Row Q} {p : Place} {v : Held} (h : Cut r (.write p v next)) :
    r = .write p v next := by
  cases h with
  | same => rfl

theorem Cut.trans {a b c : Row Q} (first : Cut a b) (second : Cut b c) : Cut a c := by
  induction second generalizing a with
  | same => exact first
  | outside _ _ other => exact .outside _ _ other
  | read _ ih =>
    obtain ⟨_, rfl, each⟩ := first.at_read
    exact .read fun x => ih x (each x)
  | consume _ ih =>
    obtain ⟨_, rfl, each⟩ := first.at_consume
    exact .consume fun x => ih x (each x)

/-- The reads and the writes of an exchange stop nowhere, so a row that
reaches them has them. -/
theorem Cut.at_exchange {r next : Row Q} {p q : Place} (h : Cut r (Row.exchange p q next)) :
    r = Row.exchange p q next := by
  unfold Row.exchange at h ⊢
  obtain ⟨k₀, rfl, first⟩ := h.at_read
  congr 1
  funext x
  obtain ⟨k₁, eq, second⟩ := (first x).at_read
  rw [eq]
  congr 1
  funext y
  exact (second y).at_write

/-- The walker that may stand at a row cut from the one it is at. -/
def cutting {σ : StateSetting} {act : ActId} {E : Prop} (K : Walking σ Q act E) : Walking σ Q act E where
  Ends := K.Ends
  Stands := fun row acc st a => ∃ r, K.Stands r acc st a ∧ Cut r row
  Left := K.Left
  Edge := K.Edge
  where_ := K.where_
  here := K.here
  outside := K.outside
  bind := K.bind
  bind_stops := K.bind_stops
  stands_kept := fun ⟨r, stands, cut⟩ roots => ⟨r, K.stands_kept stands roots, cut⟩
  left_kept := fun ⟨_, stands, _⟩ roots => K.left_kept stands roots
  left_after := K.left_after
  edge_after := K.edge_after
  edge_first := K.edge_first
  stays := K.stays
  read := by
    rintro p k acc st a ⟨r, stands, cut⟩
    obtain ⟨k₀, rfl, each⟩ := cut.at_read
    rcases K.read stands with stop | ⟨evs, x, y, there, exists_, walk, alike, next, left, valid⟩
    · exact .inl stop
    · exact .inr ⟨evs, x, y, there, exists_, walk, alike, ⟨_, next, each y⟩, left, valid⟩
  consume := by
    rintro p k acc st a ⟨r, stands, cut⟩
    obtain ⟨k₀, rfl, each⟩ := cut.at_consume
    rcases K.consume stands with stop | ⟨evs, x, y, t, there, walk, alike, valid, makes⟩
    · exact .inl stop
    · refine .inr ⟨evs, x, y, t, there, walk, alike, valid, fun st1 held taken roots edge typed written => ?_⟩
      obtain ⟨b, out, acts, store, left, next⟩ := makes st1 held taken roots edge typed written
      exact ⟨b, out, acts, store, left, _, next, each y⟩

/-- It may stand at a row cut further. -/
theorem cutting_stands {σ : StateSetting} {act : ActId} {E : Prop} {K : Walking σ Q act E} {row row' : Row Q}
    {acc : List RowEvent} {st : State σ} {a : ArrivalAt σ} (stands : (cutting K).Stands row acc st a)
    (cut : Cut row row') : (cutting K).Stands row' acc st a := by
  obtain ⟨r, there, before⟩ := stands
  exact ⟨r, there, before.trans cut⟩

end Kernel.DescribeProof
