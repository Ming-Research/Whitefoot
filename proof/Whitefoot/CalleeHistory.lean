module

public import Whitefoot.CalleeRows

/-! # The last row of an enclosing activation along a strand's history

Follow an entry backwards. A new strand inherits from the acting strand.
An existing one follows itself until it reaches a row of this activation.
An initial table can itself be the result of another history. -/

@[expose] public section


namespace Kernel.CalleeRows

abbrev Table := StrandId → Option Begun

/-- Evidence for one entry. Each link records the actual transition. At a
strand step the entry either comes from this row, follows the acting strand
through a step with no such row, or belongs to another existing strand. -/
inductive Saved (c : Started SiteCode) (env : Env) (y : StrandId) (a : ActId)
    (who : StrandId → Prop) (start : Machine SourcePt) (initial : Table) :
    Machine SourcePt → StrandId → Option Begun → Prop where
  | initialAt (s) : Saved c env y a who start initial start s (initial s)
  | beginAt {m n s x b} (prefixRun : ∃ t,
      FollowedRuns c env (Machine.beginning? y a) who start initial m t)
      (allowed : who s) (step : stepBy c env m s = some n)
      (follows : x = s ∨ (m.strand? x).isNone = true)
      (row : m.beginning? y a s = some b) (exec : Ran c y a b) :
      Saved c env y a who start initial n x (some b)
  | delay {m n s x b} (prior : Saved c env y a who start initial m s b)
      (allowed : who s) (step : stepBy c env m s = some n)
      (follows : x = s ∨ (m.strand? x).isNone = true)
      (noRow : m.beginning? y a s = none) :
      Saved c env y a who start initial n x b
  | other {m n s x b} (prior : Saved c env y a who start initial m x b)
      (allowed : who s) (step : stepBy c env m s = some n)
      (different : x ≠ s) (existsBefore : (m.strand? x).isNone = false) :
      Saved c env y a who start initial n x b
  | host {m n src x b} (prior : Saved c env y a who start initial m x b)
      (notStrand : ∀ s, src ≠ .strand s) (step : stepAt c env m src = some n) :
      Saved c env y a who start initial n x b

variable {c : Started SiteCode} {env : Env} {y s : StrandId} {a : ActId}
  {start m n : Machine SourcePt} {initial now : Table} {who : StrandId → Prop}

theorem saved (path : FollowedRuns c env (Machine.beginning? y a) who start initial m now) :
    ∀ x, Saved c env y a who start initial m x (now x) := by
  induction path with
  | refl => exact fun x => .initialAt x
  | host src _ other step ih => exact fun x => .host (ih x) other step
  | @step u v t z path allowed step ih =>
    intro x
    unfold stillExecuting
    split
    · rename_i follows
      cases row : u.beginning? y a z with
      | some b => exact .beginAt ⟨t, path⟩ allowed step follows row (ran step row)
      | none => exact .delay (ih z) allowed step follows row
    · rename_i different
      exact .other (ih x) allowed step (fun eq => different (.inl eq))
        (Bool.eq_false_iff.mpr fun absent => different (.inr absent))

/-- A continuing entry either keeps its initial witness or gives a completed
row from this segment. The saved machine is the one before that row. -/
theorem Saved.witness {value : Option Begun}
    (h : Saved c env y a who start initial m s value) :
    (∃ z, initial z = value) ∨ ∃ b, value = some b ∧ Ran c y a b ∧ who b.strand ∧
      ∃ t, FollowedRuns c env (Machine.beginning? y a) who start initial b.machine t := by
  induction h with
  | initialAt z => exact .inl ⟨z, rfl⟩
  | beginAt pre allowed _ _ row exec =>
    obtain ⟨_, _, _, rfl⟩ := beginning_iff.mp row
    exact .inr ⟨_, rfl, exec, allowed, pre⟩
  | delay _ _ _ _ _ ih | other _ _ _ _ _ ih | host _ _ _ ih => exact ih

def Valid (c : Started SiteCode) (y : StrandId) (a : ActId) (t : Table) : Prop :=
  ∀ s b, t s = some b → Ran c y a b

theorem continues (path : FollowedRuns c env (Machine.beginning? y a) who start initial m now)
    (valid : Valid c y a initial) : Valid c y a now := by
  intro x b hit
  rcases (saved path x).witness with ⟨z, eq⟩ | ⟨v, eq, exec, _⟩
  · exact valid z b (eq.trans hit)
  · obtain rfl := Option.some.inj (eq.symm.trans hit)
    exact exec

theorem fromStart (path : FollowedRuns c env (Machine.beginning? y a) (fun _ => True)
    (Machine.start c) (fun _ => none) m now) : Valid c y a now :=
  continues path (by intro _ _ h; cases h)

theorem alone {child : StrandId}
    (pre : FollowedRuns c env (Machine.beginning? y a) (fun _ => True)
      (Machine.start c) (fun _ => none) start initial)
    (path : FollowedRuns c env.solo (Machine.beginning? y a) (· = child) start initial m now) :
    Valid c y a now :=
  continues path (fromStart pre)

theorem currentOrSaved (valid : Valid c y a now) (step : stepBy c env m s = some n) {b : Begun}
    (hit : ((m.beginning? y a s).or (now s)) = some b) : Ran c y a b := by
  cases row : m.beginning? y a s with
  | none => rw [row] at hit; exact valid s b hit
  | some v =>
    rw [row] at hit
    obtain rfl := Option.some.inj (show some v = some b from hit)
    exact ran step row

#print axioms saved
#print axioms alone
#print axioms currentOrSaved

end Kernel.CalleeRows
