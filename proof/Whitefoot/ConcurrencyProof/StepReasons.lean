module

public import Whitefoot.ReadyArrivals
public import Whitefoot.RowReasons.Defs
public import Whitefoot.OwnProofs.Stops

/-!
# The reasons of the machine's own steps

A strand is stuck in a row, in a guard's test, or in a step the machine makes
itself: a write, a release, an object's creation, a join. The reasons of the
last are those of the machine's own functions (`MachineReason`): each has an
owner, none is one a source's code excludes, and none is of an operation's
domain or a subscript. So a strand stuck for such a reason stands at a row, or
at the guard of an atomic statement, whose own execution gives the reason
(`stop_operations`).

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine.
-/

@[expose] public section


namespace Kernel

variable {C P : Type} {m : Machine P}

/-- A reason of the machine's own functions. -/
abbrev MachineReason (why : String) : Prop := Fine why ∧ stuckOwner why ≠ some .operations

namespace StepReasons

variable {s : StrandId} {why : String}

theorem write_reason {hs : List ObjId} {p : Place} {v : Held}
    (h : lifecycleWrite m s hs p v = .error why) : MachineReason why := by
  simp only [lifecycleWrite] at h
  split at h
  · cases h
  · cases h
    decide +kernel

theorem writes_reason {hs : List ObjId} :
    ∀ {ps : List (Place × Held)} {m : Machine P}, writePairs m s hs ps = .error why → MachineReason why
  | [], m, h => by simp [writePairs] at h
  | (p, v) :: ps, m, h => by
    simp only [writePairs] at h
    split at h
    · exact writes_reason h
    · cases h
      exact write_reason (by assumption)

theorem create_reason {hs : List ObjId} {o : ObjId} {k : ObjKind} {w : Owned → List ObjId} {v : Owned}
    {p : Place} (h : create m s hs o k w v p = .error why) : MachineReason why := by
  simp only [create] at h
  exact write_reason h

theorem share_reason {hs : List ObjId} {o : ObjId} {p : Place}
    (h : share m s hs o p = .error why) : MachineReason why := by
  simp only [share] at h
  repeat' split at h
  all_goals first
    | exact write_reason h
    | (cases h; decide +kernel)

theorem endHandle_reason {o : ObjId} {r : Option Place} (h : endHandle m s o r = .error why) : MachineReason why := by
  simp only [endHandle] at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (cases h; decide +kernel)

theorem endHandles_reason : ∀ {os : List ObjId} {m : Machine P}, endHandles m s os = .error why → MachineReason why
  | [], m, h => by simp [endHandles] at h
  | o :: os, m, h => by
    simp only [endHandles] at h
    split at h
    · cases h
      exact endHandle_reason (by assumption)
    · split at h
      · cases h
        exact endHandles_reason (by assumption)
      · cases h

theorem complete_reason : ∀ {os : List ObjId} {m : Machine P}, completeStatement m s os = .error why → MachineReason why
  | [], m, h => by simp [completeStatement] at h
  | o :: os, m, h => by
    simp only [completeStatement] at h
    split at h
    · cases h
      exact endHandle_reason (by assumption)
    · split at h
      · cases h
        exact complete_reason (by assumption)
      · cases h

theorem release_reason {w : Owned → List ObjId} {p : Place} (h : release w m s p = .error why) :
    MachineReason why := by
  simp only [release] at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | exact endHandles_reason h
    | (cases h; decide +kernel)

theorem life_reason {o : ObjId} {r : Option Place} (h : endOfLife m s o r = .error why) : MachineReason why := by
  simp only [endOfLife] at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (cases h; decide +kernel)

theorem begin_reason {o : ObjId} (h : beginStatement m s o = .error why) : MachineReason why := by
  simp only [beginStatement] at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (cases h; decide +kernel)

theorem begins_reason : ∀ {os : List ObjId} {m : Machine P}, beginStatements m s os = .error why → MachineReason why
  | [], _, h => by cases h
  | _ :: _, _, h => by
    simp only [beginStatements] at h
    split at h
    · rename_i failed
      cases h
      exact begin_reason failed
    · exact begins_reason h

theorem results_reason {r : StrandReach} :
    ∀ {ids : List StrandId} {m : Machine P}, joinResults m s r ids = .error why → MachineReason why
  | [], m, h => by simp [joinResults] at h
  | i :: is, m, h => by
    simp only [joinResults] at h
    repeat' split at h
    all_goals first
      | exact results_reason h
      | (cases h; exact write_reason (by assumption))
      | (cases h; decide +kernel)

theorem owed_reason {st : Strand P} {p : Pending} (h : pendingStep m st p = .stop (.stuck why)) :
    MachineReason why := by
  cases p <;> simp only [pendingStep] at h <;> split at h
  all_goals first
    | (cases h; done)
    | (cases h; exact release_reason (by assumption))
    | (cases h; exact life_reason (by assumption))
    | (cases h; decide +kernel)

theorem close_reason {hs : List ObjId} {p q : Place} (h : close m s hs p q = .error why) : MachineReason why := by
  simp only [close] at h
  repeat' split at h
  all_goals first
    | exact endHandle_reason h
    | (cases h; decide +kernel)

/-! ## A stop for an operation's domain is a row's or a guard's -/

theorem reduce_apart {r : StrandReach} {acts : List ActId} {x : CellPart}
    (h : reduceCell m s r acts x = .error why) : stuckOwner why ≠ some .operations := by
  simp only [reduceCell] at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | exact (write_reason h).2
    | (cases h; decide +kernel)

theorem parts_apart {r : StrandReach} {acts : List ActId} :
    ∀ {parts : List CellPart} {m : Machine P}, reduceParts m s r acts parts = .error why →
      stuckOwner why ≠ some .operations
  | [], _, h => by cases h
  | _ :: _, _, h => by
    simp only [reduceParts] at h
    split at h
    · exact parts_apart h
    · cases h
      exact reduce_apart (by assumption)

theorem reduces_apart {r : StrandReach} {acts : List ActId} {cells : List Cell} {i : Nat} {m : Machine P}
    (h : reduceCells m s r acts i cells = .error why) : stuckOwner why ≠ some .operations :=
  parts_apart h

theorem control_apart {env : Env} {st : Strand P} {f : Frame P} {callers : List (Frame P)} {ctl : Control P}
    {accs : List Access} {eff : List Effect}
    (h : applyControl env m st f callers ctl accs eff = .stop (.stuck why)) : stuckOwner why ≠ some .operations := by
  cases ctl
  all_goals simp only [applyControl] at h
  all_goals repeat' split at h
  all_goals first
    | (cases h; done)
    | (cases h; exact (write_reason (by assumption)).2)
    | (cases h; exact (writes_reason (by assumption)).2)
    | (cases h; exact (create_reason (by assumption)).2)
    | (cases h; exact (share_reason (by assumption)).2)
    | (cases h; exact (begins_reason (by assumption)).2)
    | (cases h; exact (complete_reason (by assumption)).2)
    | (cases h; exact (close_reason (by assumption)).2)
    | (cases h; decide +kernel)

variable [Code C P] {c : C} {env : Env}

/-- A strand stuck for the domain of an operation or the bounds of a subscript
stands at a row whose execution gives the reason, or at the guard of an atomic
statement whose test does, which it makes only where no other strand holds an
object the statement names. -/
theorem stop_operations (h : stepStrand c env m s = .stop (.stuck why)) (owner : stuckOwner why = some .operations) :
    (∃ f st, Ready m s f ∧ m.strand? s = some st ∧
        execRow st.reach (Code.rowAt c f.point f.act) m.store [] = .stuck why) ∨
      ∃ st o header seen next, m.strand? s = some st ∧ st.completed = false ∧ st.pending = [] ∧
        st.mode = .atomic o header seen next ∧ header.words[seen.length]? = none ∧
        (∀ y ∈ m.strands, y.id ≠ s → ∀ i ∈ header.held o, i ∉ y.holding) ∧
        evalTest (header.held o) (header.test (seen.map (·.1))) m.store [] = .error why := by
  obtain ⟨live, st, hs, active, room⟩ := Stops.stuck_at h
  simp only [stepStrand, live, hs, active, room, Bool.false_eq_true, ↓reduceIte] at h
  split at h
  · exact absurd owner (owed_reason h).2
  · rename_i owes
    split at h
    · rename_i running
      simp only [rowStep] at h
      split at h
      · cases h
        exact absurd owner (by decide +kernel)
      · rename_i f callers eq
        split at h
        · rename_i row
          cases h
          exact .inl ⟨f, st, ⟨live, st, hs, active, owes, running, callers, eq⟩, hs, row⟩
        · exact absurd owner (control_apart h)
    · repeat' split at h
      all_goals first
        | (cases h; done)
        | (cases h; exact absurd owner (results_reason (by assumption)).2)
        | (cases h; exact absurd owner (reduces_apart (by assumption)))
    · repeat' split at h
      all_goals first
        | (cases h; done)
        | (cases h; exact absurd owner (write_reason (by assumption)).2)
    · rename_i o header seen next eq
      simp only [atomicStep] at h
      split at h
      · split at h
        · cases h
        · cases h
          exact absurd owner (by decide +kernel)
      · rename_i none
        split at h
        · cases h
        · rename_i free
          have id : st.id = s := StepWalk.found_id hs
          have free : ∀ y ∈ m.strands, y.id ≠ s → ∀ i ∈ header.held o, i ∉ y.holding := fun y mem ne i named held =>
            free (List.any_eq_true.2 ⟨i, named, List.any_eq_true.2 ⟨y, mem, by simp [id, ne, held]⟩⟩)
          repeat' split at h
          all_goals first
            | (cases h; done)
            | (cases h; exact .inr ⟨st, o, header, seen, next, hs, active, owes, eq, none, free, by assumption⟩)

end StepReasons

end Kernel
