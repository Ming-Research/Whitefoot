module

public import Whitefoot.Rows
public import Whitefoot.OwnProofs.RowSteps
public import Whitefoot.ConcurrencyProof.StepReasons
public import Whitefoot.ConcurrencyProof.MemberRowRun
public import Whitefoot.OwnProofs.RowPart

/-! Replay up to a failed instruction under a fixed redirection.
The events belong to a row prefix, even when no step commits them. -/

@[expose] public section

namespace Kernel.AttemptReplay

-- An attempted row need not have a result or a committed event.
open MemberEdits (Edited)
open MemberRowRun (definedSame readSame)
open ReplayRows (defined_exists)

section
variable {P : Type} {r : StrandReach} {row next : Row P} {s t u : Store}
  {x : Access} {added : List RowEvent}

theorem advance (a : RowAdvance r row s x added next t)
    (agree : StorePut.Agrees u s x.place) :
    ∃ w, RowAdvance r row u x added next w ∧ Edited u s w t := by
  cases a with
  | read ha hd hg =>
    exact ⟨_, .read ha ((definedSame (x := x) (hs := r.holding) agree.1).trans hd) ((readSame agree.1).trans hg), .refl _ _⟩
  | consume ha hd hg hp =>
    have d := (definedSame (x := x) (hs := r.writeHolding) agree.1).trans hd
    obtain ⟨w, put⟩ := agree.putDefined (defined_exists hd) hp
    exact ⟨w, .consume ha d ((readSame agree.1).trans hg) put,
      .put put hp (defined_exists d) (defined_exists hd)⟩
  | write ha hd hp =>
    have d := (definedSame (x := x) (hs := r.writeHolding) agree.1).trans hd
    obtain ⟨w, put⟩ := agree.putDefined (defined_exists hd) hp
    exact ⟨w, .write ha d put, .put put hp (defined_exists d) (defined_exists hd)⟩
  | @claim p update k _ _ old value _ ha hd hg hu hp =>
    have d := (definedSame (x := x) (hs := r.writeHolding) agree.1).trans hd
    have g := (readSame agree.1).trans hg
    cases value with
    | none =>
      change some s = some t at hp
      cases hp
      exact ⟨u, .claim ha d g hu rfl, .refl _ _⟩
    | some v =>
      change s.put x.place (some v) = some t at hp
      obtain ⟨w, put⟩ := agree.putDefined (defined_exists hd) hp
      exact ⟨w, .claim ha d g hu put, .put put hp (defined_exists d) (defined_exists hd)⟩

theorem prefixMatch {first : Row P} {acc : List RowEvent}
    (matchAt : ∀ a ∈ RowEvent.accesses acc, StorePut.Agrees u s a.place)
    (path : RowPrefix r first s row t acc) :
    ∃ w, RowPrefix r first u row w acc ∧ Edited u s w t := by
  induction path with
  | entry => exact ⟨u, .entry, .refl _ _⟩
  | step prev one ih =>
    rw [RowEvent.accesses_append, one.one_access] at matchAt
    obtain ⟨_, pre, edits⟩ := ih fun a mem => matchAt a (List.mem_append_left _ mem)
    have here := matchAt _ (List.mem_append_right _ (List.mem_singleton_self _))
    obtain ⟨w, moved, edit⟩ := advance one (edits.entry _ here)
    exact ⟨w, .step pre moved, edits.trans edit⟩

theorem atCut {first : Row P} {acc : List RowEvent} (path : RowPrefix r first s row t acc) :
    execRow r first s [] = execRow r row t acc := by
  induction path with
  | entry => rfl
  | step _ one ih => exact ih.trans (one.runs _)

/-- Recover the exact cut even if the first instruction reports the failure.
An undefined access itself has a different owner. -/
theorem rowCut {first : Row P} {why : String} (owner : stuckOwner why = some .operations)
    (stop : execRow r first s [] = .stuck why) :
    ∃ out events, RowPrefix r first s (.outside why) out events := by
  suffices walk : ∀ (a : Row P) b es, RowPrefix r first s a b es →
      execRow r a b es = .stuck why →
      ∃ out events, RowPrefix r first s (.outside why) out events from
    walk first s [] .entry stop
  intro a
  induction a with
  | read p k ih =>
    intro b es path run
    simp only [execRow] at run
    split at run
    · rename_i v hd hg
      have move : RowAdvance r (.read p k) b _ _ (k v) b := .read rfl hd hg
      exact ih v _ _ (.step path move) run
    · cases run
      exact absurd owner (by decide +kernel)
  | consume p k mark ih =>
    intro b es path run
    simp only [execRow] at run
    split at run
    · rename_i v w hd hg hp
      have move : RowAdvance r (.consume p k mark) b _ _ (k v) w := .consume rfl hd hg hp
      exact ih v _ _ (.step path move) run
    · cases run
      exact absurd owner (by decide +kernel)
  | write p v n ih =>
    intro b es path run
    simp only [execRow] at run
    split at run
    · rename_i w hd hp
      have move : RowAdvance r (.write p v n) b _ _ n w := .write rfl hd hp
      exact ih _ _ (.step path move) run
    · cases run
      exact absurd owner (by decide +kernel)
  | claim p update k ih =>
    intro b es path run
    simp only [execRow] at run
    split at run
    · rename_i old hd hg
      split at run
      · rename_i hu
        have move : RowAdvance r (.claim p update k) b _ _ (k old) b := .claim rfl hd hg hu rfl
        exact ih old _ _ (.step path move) run
      · rename_i v hu
        split at run
        · rename_i w hp
          have move : RowAdvance r (.claim p update k) b _ _ (k old) w := .claim rfl hd hg hu hp
          exact ih old _ _ (.step path move) run
        · cases run
          exact absurd owner (by decide +kernel)
    · cases run
      exact absurd owner (by decide +kernel)
  | outside w =>
    intro b es path run
    simp only [execRow, RowResult.stuck.injEq] at run
    subst w
    exact ⟨_, _, path⟩
  | finish => intro b es _ run; simp [execRow] at run

theorem transfer {first : Row P} {acc : List RowEvent} {why : String}
    (matchAt : ∀ a ∈ RowEvent.accesses acc, StorePut.Agrees u s a.place)
    (path : RowPrefix r first s (.outside why) t acc) :
    execRow r first u [] = .stuck why := by
  obtain ⟨_, moved, _⟩ := prefixMatch matchAt path
  exact (atCut moved).trans rfl

end

/-- Guard reads up to an explicit failure. Keep occurrences, including
repeated reads of the same place, in evaluation order. -/
inductive Guard (hs : List ObjId) (s : Store) (why : String) :
    Test → List (Place × Held) → Prop where
  | stop : Guard hs s why (.outside why) []
  | read {p : Place} {k : Held → Test} {h : Held} {rest : List (Place × Held)}
      (plain : ∀ w, p.root ≠ .word w)
      (valid : ({ kind := .read, place := p } : Access).defined s hs = true)
      (value : s.get? p = some h)
      (tail : Guard hs s why (k h) rest) :
      Guard hs s why (.read p k) ((p, h) :: rest)

section
variable {hs : List ObjId} {s u : Store} {why : String} {test : Test} {reads : List (Place × Held)}

theorem guardCut (owner : stuckOwner why = some .operations) :
    ∀ (t : Test) (acc : List Access), evalTest hs t s acc = .error why →
      ∃ xs, Guard hs s why t xs := by
  intro t
  induction t with
  | read p k ih =>
    intro acc fail
    simp only [evalTest] at fail
    split at fail
    · cases fail
      exact absurd owner (by decide +kernel)
    · rename_i h valid value plain
      obtain ⟨xs, tail⟩ := ih h _ fail
      exact ⟨_, .read plain valid value tail⟩
    · cases fail
      exact absurd owner (by decide +kernel)
  | result => intro acc fail; simp [evalTest] at fail
  | outside =>
    intro acc fail
    simp only [evalTest, Except.error.injEq] at fail
    subst why
    exact ⟨[], .stop⟩

theorem Guard.replay (path : Guard hs s why test reads)
    (same : ∀ p h, (p, h) ∈ reads → PlaceAgrees u s p) :
    Guard hs u why test reads := by
  induction path with
  | stop => exact .stop
  | @read p k h rest plain valid value _ ih =>
    have here := same p h (List.mem_cons_self ..)
    exact .read plain ((definedSame (hs := hs) (x := { kind := .read, place := p }) here).trans valid)
      ((readSame here).trans value) (ih fun q v mem => same q v (List.mem_cons_of_mem _ mem))

theorem Guard.failure (path : Guard hs s why test reads) :
    ∀ acc, evalTest hs test s acc = .error why := by
  induction path with
  | stop => intro acc; rfl
  | @read p k h rest plain valid value _ ih =>
    intro acc
    cases root : p.root with
    | word w => exact absurd root (plain w)
    | _ => simp only [evalTest, root, valid, value]; exact ih _

/-- A failed test determines the whole sequence of observations, even
when two reads of the same value have different targets. -/
theorem Guard.unique (path : Guard hs s why test reads) {other : List (Place × Held)}
    (second : Guard hs s why test other) : reads = other := by
  induction path generalizing other with
  | stop => cases second; rfl
  | read _ _ value _ ih =>
    cases second with
    | read _ _ value' tail =>
      obtain rfl := Option.some.inj (value.symm.trans value')
      rw [ih tail]

def guardEvent (read : Place × Held) : RowEvent :=
  .access { kind := .read, place := read.1 } none

/-- A source guard uses the row of its expression, with no redirects.
The fallback for a control other than a Boolean result, or for an
instruction with effects, cannot be an operation failure. -/
theorem Guard.toRow {row : Row Bool} (owner : stuckOwner why = some .operations)
    (path : Guard hs s why (rowTest row) reads) :
    RowPrefix { holding := hs } row s (.outside why) s (reads.map guardEvent) := by
  have bad : stuckOwner "a guard that writes, consumes or claims" ≠ some .operations :=
    by decide +kernel
  have unsupported : ∀ xs, Guard hs s why (.outside "a guard that writes, consumes or claims") xs →
      False := by
    intro xs h
    have eq : "a guard that writes, consumes or claims" = why := Except.error.inj (h.failure [])
    exact bad (eq.symm ▸ owner)
  suffices walk : ∀ (r : Row Bool) xs acc, Guard hs s why (rowTest r) xs →
      RowPrefix { holding := hs } row s r s acc →
      RowPrefix { holding := hs } row s (.outside why) s (acc ++ xs.map guardEvent) from
    walk row reads [] path .entry
  intro r
  induction r with
  | read p k ih =>
    intro xs acc h prior
    simp only [rowTest] at h
    cases h with
    | @read _ _ v tail _ valid value rest =>
      have advance : RowAdvance { holding := hs } (.read p k) s
          { kind := .read, place := p } [guardEvent (p,v)] (k v) s :=
        .read rfl valid value
      simpa only [List.append_assoc, List.singleton_append, List.map_cons] using
        ih v tail _ rest (.step prior advance)
  | outside reason =>
    intro xs acc h prior
    simp only [rowTest] at h
    cases h
    simpa only [List.map_nil, List.append_nil] using prior
  | finish ctl =>
    intro xs acc h _
    cases ctl
    case goto => simp only [rowTest] at h; cases h
    all_goals exact (unsupported xs h).elim
  | consume | write | claim =>
    intro xs _ h _
    exact (unsupported xs h).elim

end

/-- Only the failed strand's actual row or a guard it got to evaluate
needs a domain argument. No successor of that strand is required. -/
theorem attempted {C P : Type} [Code C P] {c : C} {env : Env} {m : Machine P}
    {s : StrandId} {why : String} (stop : stepStrand c env m s = .stop (.stuck why))
    (owner : stuckOwner why = some .operations) :
    (∃ f st, Ready m s f ∧ m.strand? s = some st ∧
      ∃ out es, RowPrefix st.reach (Code.rowAt c f.point f.act) m.store (.outside why) out es) ∨
    ∃ st o header seen next, m.strand? s = some st ∧ st.completed = false ∧ st.pending = [] ∧
      st.mode = .atomic o header seen next ∧ header.words[seen.length]? = none ∧
      (∀ y ∈ m.strands, y.id ≠ s → ∀ i ∈ header.held o, i ∉ y.holding) ∧
      ∃ xs, Guard (header.held o) m.store why (header.test (seen.map (·.1))) xs := by
  rcases StepReasons.stop_operations stop owner with
    ⟨f, st, ready, look, row⟩ | ⟨st, o, hd, seen, next, look, active, idle, mode, done, free, test⟩
  · exact .inl ⟨f, st, ready, look, rowCut owner row⟩
  · exact .inr ⟨st, o, hd, seen, next, look, active, idle, mode, done, free, guardCut owner _ _ test⟩

#print axioms attempted
#print axioms transfer
#print axioms guardCut
#print axioms Guard.replay
#print axioms Guard.toRow
#print axioms Guard.failure

end Kernel.AttemptReplay
