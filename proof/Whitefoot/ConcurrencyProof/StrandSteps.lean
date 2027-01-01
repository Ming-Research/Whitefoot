module

public import Whitefoot.ConcurrencyProof.FrameStep
public import Whitefoot.ConcurrencyProof.OwnStep
public import Whitefoot.OwnProofs.RowNext
public import Whitefoot.OwnProofs.Strands

/-! # What a step does to the strands' counts of steps

A retry retires completed members and banks their counts. Surviving
records keep their counts or advance them (`stepCount`). A step of a strand counts one more step in that strand's
record or ends the execution (`ownCount`), the host's termination ends it, and
the host's production gives a strand that waits its outcome, which the
strand's next step takes. So `Machine.taken`, which counts each strand's
step twice, an outcome a strand has yet to take once, and the end once,
strictly rises at every step (`taken_lt`). An induction on it covers, at a
machine, every machine that reaches that one by whatever path.

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine.
-/

@[expose] public section


namespace Kernel

/-- What the strands of `m` have taken (`Strand.taken`), and one more once the
execution has ended. -/
def Machine.taken {P : Type} (m : Machine P) : Nat :=
  m.retiredTaken + (m.strands.map Strand.taken).sum + if m.ended.isSome then 1 else 0

namespace StrandSteps

variable {C P : Type} [Code C P] {c : C} {env : Env}

/-! ## Records that stay, and counts that do not fall -/

/-- What the counts of a machine's strands need of it: its records keep what
the frame of a step rests on, and its strands' ids are distinct. -/
def Steady (u : Machine P) : Prop := FrameStep.Inv u ∧ (u.strands.map (·.id)).Nodup

theorem steady {u : Machine P} (reach : Reaches c env (Machine.start c) u) : Steady u :=
  ⟨FrameStep.inv_reaches reach (FrameStep.inv_start c), strandIds_nodup reach⟩

/-- A strand's record stays where the relation of another strand's step holds. -/
theorem restKeeps {u v : Machine P} {s x : StrandId} {t : Strand P} (rel : FrameStep.Rel s u v)
    (get : u.strand? x = some t) (other : x ≠ s) : v.strand? x = some t := by
  have keep : v.strand? x = u.strand? x := by
    apply Classical.byContradiction
    intro ne
    have gone := (rel.strands x other ne).1
    rw [get] at gone
    cases gone
  exact keep.trans get

/-- The only exception to preservation is retirement of a completed member. -/
theorem otherRecord {u v : Machine P} {src : StepSource} {x : StrandId} {t : Strand P}
    (ok : Steady u) (step : stepAt c env u src = some v)
    (get : u.strand? x = some t) (other : x ≠ src.concerns) :
    v.strand? x = some t ∨
      (v.strand? x = none ∧ t.member = true ∧ t.completed = true ∧ t.pending = []) := by
  by_cases same : v.strand? x = u.strand? x
  · exact .inl (same.trans get)
  rcases (FrameStep.stepAt_rel ok.1 step).records.other other same with
    ⟨missing, _⟩ | ⟨gone, y, old, done_⟩
  · rw [get] at missing
    cases missing
  · obtain rfl := Option.some.inj (old.symm.trans get)
    exact .inr ⟨gone, done_⟩

theorem otherKeeps {u v : Machine P} {src : StepSource} {x : StrandId} {t : Strand P}
    (reach : Reaches c env (Machine.start c) u) (step : stepAt c env u src = some v)
    (get : u.strand? x = some t) (other : x ≠ src.concerns) (live : t.completed = false) :
    v.strand? x = some t :=
  ((frameRecords _ _ c env u v src reach step).active other get live).trans get

/-- When both lookups succeed there was no retirement at this step. -/
theorem otherFound {u v : Machine P} {src : StepSource} {x : StrandId} {t t' : Strand P}
    (reach : Reaches c env (Machine.start c) u) (step : stepAt c env u src = some v)
    (get : u.strand? x = some t) (other : x ≠ src.concerns) (now : v.strand? x = some t') :
    v.strand? x = some t :=
  (otherRecord (steady reach) step get other).resolve_right fun gone => by
    rw [gone.1] at now
    cases now

/-- The commit of a step keeps the record a step set. -/
private theorem setLookup (M : Machine P) {R x : Strand P} {s : StrandId} (e : List Effect)
    (hid : R.id = s) (kept : M.strand? s = some x) :
    (commit (M.setStrand R) e).strand? s = some R :=
  FrameStep.strand?_setStrand_self M hid kept

/-- One more step outweighs an outcome taken. -/
private theorem taken_of_steps {t t' : Strand P} (h : t'.steps = t.steps + 1) : t.taken + 1 ≤ t'.taken := by
  have low : t.taken ≤ 2 * t.steps + 1 := by
    unfold Strand.taken
    split <;> omega
  have high : 2 * t'.steps ≤ t'.taken := by
    unfold Strand.taken
    exact Nat.le_add_right _ _
  omega

/-- The host's production changes only the mode of the strand it concerns,
which has an outcome to take after it. -/
private theorem hostSteps {u v : Machine P} {s : StrandId} {t : Strand P}
    (step : stepAt c env u (.host s) = some v) (get : u.strand? s = some t) :
    ∃ t', v.strand? s = some t' ∧ t.steps ≤ t'.steps ∧ t.taken + 1 ≤ t'.taken := by
  simp only [stepAt] at step
  split at step <;> try contradiction
  unfold produceStep at step
  split at step <;> try contradiction
  rename_i x hx
  have e : x = t := Option.some.inj (hx.symm.trans get)
  subst e
  split at step <;> try contradiction
  rename_i waits
  split at step <;> try contradiction
  dsimp only at step
  split at step <;> try contradiction
  rename_i w' made
  unfold produce at made
  generalize hpairs : writePairs _ _ _ _ = result at made
  cases result with
  | error => contradiction
  | ok w =>
    change (Except.ok (w.markHost u.trace.size) : Except String (Machine P)) = .ok w' at made
    cases made
    cases step
    have kept : (w.markHost u.trace.size).strand? s = some x := by
      change w.strands.find? (·.id == s) = some x
      rw [writePairs_strands hpairs, Machine.emit_strands]
      exact hx
    have hid : x.id = s := strand?_id hx
    refine ⟨_, setLookup _ _ hid kept, Nat.le_refl _, ?_⟩
    have none_yet : x.taken = 2 * x.steps := by simp [Strand.taken, waits]
    rw [none_yet]
    exact Nat.le_refl (2 * x.steps + 1)

/-- Counts are monotone within the lifetime of a strand. -/
private theorem stepTaken {u v : Machine P} {src : StepSource} {x : StrandId} {t : Strand P}
    (ok : Steady u) (step : stepAt c env u src = some v)
    (get : u.strand? x = some t) (kept : x ≠ src.concerns → v.strand? x ≠ none) :
    ∃ t', v.strand? x = some t' ∧ t.steps ≤ t'.steps ∧ t.taken ≤ t'.taken := by
  cases src with
  | terminate =>
    obtain ⟨_, _, _, strands, _⟩ := stepAt_terminate step
    refine ⟨t, ?_, Nat.le_refl _, Nat.le_refl _⟩
    change v.strands.find? (·.id == x) = some t
    rw [strands]
    exact get
  | strand s =>
    by_cases same : x = s
    · subst same
      have kept := (OwnStep.keptWalk c env x).step
        (.initial _ ok.1 (ok.2)) (show stepBy c env u x = some v from step)
      obtain ⟨t', found, grows⟩ := kept.own t get
      refine ⟨t', found, ?_⟩
      rcases grows with rfl | adv
      · exact ⟨Nat.le_refl _, Nat.le_refl _⟩
      · exact ⟨by rw [adv.1]; exact Nat.le_succ _, Nat.le_of_succ_le (taken_of_steps adv.1)⟩
    · exact ⟨t, (otherRecord ok step get same).resolve_right (fun gone => kept same gone.1),
        Nat.le_refl _, Nat.le_refl _⟩
  | host s =>
    by_cases same : x = s
    · subst same
      obtain ⟨t', found, steps, more⟩ := hostSteps step get
      exact ⟨t', found, steps, Nat.le_of_succ_le more⟩
    · exact ⟨t, (otherRecord ok step get same).resolve_right (fun gone => kept same gone.1),
        Nat.le_refl _, Nat.le_refl _⟩

/-- A strand that survives a step retains its accumulated count. -/
theorem stepCount {u v : Machine P} {src : StepSource} {x : StrandId} {t : Strand P}
    (reach : Reaches c env (Machine.start c) u) (step : stepAt c env u src = some v)
    (get : u.strand? x = some t) (kept : x ≠ src.concerns → v.strand? x ≠ none) :
    ∃ t', v.strand? x = some t' ∧ t.steps ≤ t'.steps := by
  obtain ⟨t', found, le, _⟩ := stepTaken (steady reach) step get kept
  exact ⟨t', found, le⟩

/-- On an ordered prefix, a retry cannot remove any strand. A removed
strand would itself witness overlap, even after its launch key is gone. -/
theorem orderedCount {u v : Machine P} {src : StepSource} {x : StrandId} {t : Strand P}
    (reach : Reaches c env (Machine.start c) u) (step : stepAt c env u src = some v)
    (get : u.strand? x = some t) (limit : NoneTaken v) :
    ∃ t', v.strand? x = some t' ∧ t.steps ≤ t'.steps := by
  apply stepCount reach step get
  intro other missing
  have keep {w : Machine P} (rel : RecordChanges u w src.concerns) : w.strand? x = some t := by
    by_cases eq : w.strand? x = u.strand? x
    · exact eq.trans get
    have absent := (rel.1 x other eq).1
    rw [get] at absent
    contradiction
  rcases frameRecords _ _ c env u v src reach step with rel |
    ⟨w, _, st, g, rel, _, _, _, hid, _, _, _, _, rfl⟩
  · rw [keep rel] at missing
    contradiction
  have found := keep rel
  have empty : w.strands.any (fun z => g.child z.id) = false :=
    (Bool.or_eq_false_iff.mp limit.1).2
  have outside : g.child x = false := by
    apply Bool.eq_false_iff.mpr
    intro hit
    have yes : w.strands.any (fun z => g.child z.id) = true :=
      List.any_eq_true.mpr ⟨t, List.mem_of_find?_eq_some found, by rwa [StepWalk.found_id found]⟩
    exact Bool.false_ne_true (empty.symm.trans yes)
  have ne : x ≠ st.id := by rwa [hid]
  rw [FrameStep.strand?_setStrand_other _ ne, StepWalk.strand_retire, outside,
    ite_eq_right (by decide : ¬ false = true), found] at missing
  contradiction

/-- A completed member may disappear. Its last count remains available
at the preceding cut and contributes to the total after retirement. -/
theorem countOrRetired {u v : Machine P} {src : StepSource} {x : StrandId} {t : Strand P}
    (reach : Reaches c env (Machine.start c) u) (step : stepAt c env u src = some v)
    (get : u.strand? x = some t) :
    (∃ t', v.strand? x = some t' ∧ t.steps ≤ t'.steps) ∨
      (v.strand? x = none ∧ t.member = true ∧ t.completed = true ∧ t.pending = []) := by
  by_cases same : x = src.concerns
  · exact .inl (stepCount reach step get (fun ne => (ne same).elim))
  rcases otherRecord (steady reach) step get same with kept | gone
  · exact .inl ⟨t, kept, Nat.le_refl _⟩
  · exact .inr gone

/-! ## The step a strand takes -/

/-- A step's result `n` that ends the execution or sets a record of the
strand of `x` with `x`'s count of steps. -/
def Sets (x : Strand P) (n : Machine P) : Prop :=
  n.ended.isSome = true ∨ ∃ (M : Machine P) (y : Strand P), n = M.setStrand y ∧ y.id = x.id ∧ y.steps = x.steps

theorem Sets.goto {x y : Strand P} {M : Machine P} (p : P) (id : y.id = x.id) (steps : y.steps = x.steps) :
    Sets x (M.setStrand (y.goto p)) := by
  refine .inr ⟨M, y.goto p, rfl, ?_, ?_⟩
  · unfold Strand.goto
    split <;> exact id
  · unfold Strand.goto
    split <;> exact steps

/-- Only the strand's id and count of steps matter. -/
theorem Sets.of {x y : Strand P} {n : Machine P} (h : Sets y n) (id : y.id = x.id) (steps : y.steps = x.steps) :
    Sets x n :=
  h.imp_right fun ⟨M, z, eq, zid, zsteps⟩ => ⟨M, z, eq, zid.trans id, zsteps.trans steps⟩

private theorem emitEnded (m : Machine P) (s : StrandId) (ks : List EvKind) : (m.emit s ks).ended = m.ended := by
  unfold Machine.emit
  split <;> rfl

private theorem pendingSets {m n : Machine P} {st : Strand P} {p : Pending} {e : List Effect}
    (h : pendingStep m st p = .next n e) : Sets st n := by
  cases p <;> simp only [pendingStep] at h <;> repeat' split at h
  all_goals first
    | (cases h; done)
    | (cases h; exact .inr ⟨_, _, rfl, rfl, rfl⟩)

/-- A guard decision changes the continuation but retains the count
already charged to the returning strand. -/
private theorem guardSets {m n : Machine P} {st : Strand P} {g : GuardAttempt P}
    {order : List StrandId} {eff e : List Effect}
    (h : finishGuard order eff m st g = .next n e) : Sets st n := by
  unfold finishGuard at h
  split at h
  · cases h
  · simp only [settleGuard] at h
    split at h
    · cases h
      exact .inr ⟨_, _, rfl, rfl, rfl⟩
    · split at h
      · cases h
        exact .inr ⟨_, _, rfl, rfl, rfl⟩
      · cases h

private theorem resumeSets {m n : Machine P} {st : Strand P} {ds : List Place}
    {order : List StrandId} {eff e : List Effect}
    (h : resumeCaller order eff m st ds = .next n e) : Sets st n := by
  unfold resumeCaller at h
  split at h
  · split at h
    · split at h <;> try contradiction
      exact guardSets h
    · cases h
      exact .inr ⟨_, _, rfl, rfl, rfl⟩
  · cases h
    exact .inr ⟨_, _, rfl, rfl, rfl⟩

private theorem controlSets {m n : Machine P} {st : Strand P} {f : Frame P} {callers : List (Frame P)}
    {ctl : Control P} {accs : List Access} {eff e : List Effect}
    (h : applyControl env m st f callers ctl accs eff = .next n e) : Sets st n := by
  cases ctl <;> simp only [applyControl] at h <;> repeat' split at h
  all_goals first
    | exact (resumeSets h).of rfl rfl
    | (cases h; done)
    | (cases h; exact .inr ⟨_, _, rfl, rfl, rfl⟩)
    | (cases h
       refine .inl ?_
       first
         | (rw [emitEnded]; rfl)
         | (show (Machine.emit _ _ _).ended.isSome = true
            rw [emitEnded]; rfl))

private theorem atomicSets {m n : Machine P} {st : Strand P} {o : ObjId} {h : Atomic} {seen : List (Held × Nat)}
    {next : P} {e : List Effect} (hs : atomicStep m st o h seen next = .next n e) : Sets st n := by
  simp only [atomicStep] at hs
  repeat' split at hs
  all_goals first
    | (cases hs; done)
    | (cases hs; exact .inr ⟨_, _, rfl, rfl, rfl⟩)
    | (cases hs; exact Sets.goto _ rfl rfl)

/-- What a strand's step leaves: an ended execution, or that strand's record
set with one more step counted. -/
private theorem strandSets {m n : Machine P} {s : StrandId} {x : Strand P} {e : List Effect}
    (look : m.strand? s = some x) (h : stepStrand c env m s = .next n e) :
    Sets { x with steps := x.steps + 1 } n := by
  obtain ⟨open_, ⟨x', look', active⟩, room⟩ := stepStrand_next_shape h
  obtain rfl : x' = x := Option.some.inj (look'.symm.trans look)
  cases hp : x'.pending with
  | cons p rest =>
    rw [stepStrand_pending open_ look active room hp] at h
    rcases pendingSets h with done | ⟨M, y, eq, id, steps⟩
    · exact .inl done
    · exact .inr ⟨M, y, eq, id, steps⟩
  | nil =>
    simp only [stepStrand, open_, look, active, room, hp, Bool.false_eq_true, ↓reduceIte] at h
    cases hm : x'.mode with
    | run =>
      simp only [hm] at h
      unfold rowStep at h
      split at h
      · cases h
      · split at h
        · cases h
        · dsimp only at h
          exact (controlSets h).of rfl rfl
    | joining ids cells next =>
      simp only [hm] at h
      repeat' split at h
      all_goals first
        | (cases h; done)
        | (cases h; exact Sets.goto _ rfl rfl)
    | host k dest writes next produced =>
      simp only [hm] at h
      repeat' split at h
      all_goals first
        | (cases h; done)
        | (cases h; exact Sets.goto _ rfl rfl)
    | atomic o hd seen next =>
      simp only [hm] at h
      exact (atomicSets h).of rfl rfl

/-- A step of a strand ends the execution or counts one more step in that
strand's record. -/
theorem steadyCount {u v : Machine P} {s : StrandId} {t : Strand P}
    (ok : Steady u) (step : stepBy c env u s = some v) (get : u.strand? s = some t) :
    v.ended.isSome = true ∨ ∃ t', v.strand? s = some t' ∧ t'.steps = t.steps + 1 := by
  obtain ⟨t', found, _⟩ := stepTaken ok (src := .strand s) step get (fun ne => (ne rfl).elim)
  obtain ⟨n, e, raw⟩ := stepBy_next step
  obtain rfl : v = commit n e := by
    unfold stepBy at step
    simp only [raw] at step
    split at step
    · exact (Option.some.inj step).symm
    · cases step
  rcases strandSets get raw with done | ⟨M, y, rfl, id, steps⟩
  · exact .inl done
  · refine .inr ⟨t', found, ?_⟩
    have mem : t' ∈ Strands.setL M.strands y := (Strands.strandAt_some (xs := Strands.setL M.strands y) found).1
    have tid : t'.id = s := (Strands.strandAt_some (xs := Strands.setL M.strands y) found).2
    have yid : y.id = s := Eq.trans (show y.id = t.id from id) (strand?_id get)
    obtain ⟨z, _, eq⟩ := List.mem_map.mp mem
    split at eq
    · rw [← eq]
      exact steps
    · rename_i other
      rw [← eq] at tid
      exact absurd (by simpa using tid.trans yid.symm) other

theorem ownCount {u v : Machine P} {s : StrandId} {t : Strand P}
    (reach : Reaches c env (Machine.start c) u) (step : stepBy c env u s = some v)
    (get : u.strand? s = some t) :
    v.ended.isSome = true ∨ ∃ t', v.strand? s = some t' ∧ t'.steps = t.steps + 1 :=
  steadyCount (steady reach) step get

/-! ## The measure -/

/-- Where the strands `l` have distinct ids and each has one of its id in
`l'` that has taken at least what `g` gives it, what those of `l'` have taken
sums to at least what `g` does. -/
private theorem sumLe (g : Strand P → Nat) : ∀ (l l' : List (Strand P)), (l.map (·.id)).Nodup →
    (∀ t ∈ l, ∃ t' ∈ l', t'.id = t.id ∧ g t ≤ t'.taken) → (l.map g).sum ≤ (l'.map Strand.taken).sum
  | [], _, _, _ => by simp
  | t :: l, l', distinct, each => by
    rw [List.map_cons, List.nodup_cons] at distinct
    obtain ⟨t', mem, id, le⟩ := each t List.mem_cons_self
    obtain ⟨a, b, rfl⟩ := List.append_of_mem mem
    have rest := sumLe g l (a ++ b) distinct.2 (fun u hu => by
      obtain ⟨u', mem', id', le'⟩ := each u (List.mem_cons_of_mem _ hu)
      refine ⟨u', ?_, id', le'⟩
      rcases List.mem_append.mp mem' with h | h
      · exact List.mem_append_left _ h
      · rcases List.mem_cons.mp h with rfl | h
        · exact absurd (List.mem_map.mpr ⟨u, hu, (id'.symm.trans id)⟩) distinct.1
        · exact List.mem_append_right _ h)
    simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons] at rest ⊢
    omega

/-- Adding one for the strand of one id adds one to the sum, where a
strand has that id. -/
private theorem sumMore (s : StrandId) : ∀ (l : List (Strand P)), (∃ t ∈ l, t.id = s) →
    (l.map Strand.taken).sum + 1 ≤ (l.map fun t => t.taken + if t.id = s then 1 else 0).sum
  | [], h => by obtain ⟨_, h, _⟩ := h; cases h
  | t :: l, h => by
    have all : ∀ l : List (Strand P),
        (l.map Strand.taken).sum ≤ (l.map fun t => t.taken + if t.id = s then 1 else 0).sum := by
      intro l
      induction l with
      | nil => simp
      | cons a l ih =>
        simp only [List.map_cons, List.sum_cons]
        omega
    simp only [List.map_cons, List.sum_cons]
    by_cases here : t.id = s
    · have := all l
      rw [ite_eq_left here]
      omega
    · obtain ⟨u, mem, id⟩ := h
      rcases List.mem_cons.mp mem with rfl | mem
      · exact absurd id here
      · have := sumMore s l ⟨u, mem, id⟩
        omega

/-- Count the disappearing records exactly once, at the cut before
filtering. Every other source contributes an empty list. -/
private theorem account {u v : Machine P} {s : StrandId} (h : FrameStep.After s u v) :
    ∃ gone : List (Strand P), v.retiredTaken = u.retiredTaken + (gone.map Strand.taken).sum ∧
      ∀ x t, u.strand? x = some t → x ≠ s → v.strand? x = none → t ∈ gone := by
  cases h with
  | ordinary rel =>
    refine ⟨[], rel.retired, fun x t get ne missing => ?_⟩
    rw [restKeeps rel get ne] at missing
    cases missing
  | @retry m issuer st g rel _ _ hid _ _ _ _ _ _ =>
    refine ⟨m.strands.filter (fun t => g.child t.id), ?_, fun x t get ne missing => ?_⟩
    · rw [← rel.retired]
      rfl
    have old := restKeeps rel get ne
    have diff : x ≠ st.id := by rwa [hid]
    rw [FrameStep.strand?_setStrand_other _ diff, StepWalk.strand_retire, old] at missing
    refine List.mem_filter.mpr ⟨List.mem_of_find?_eq_some old, ?_⟩
    rw [strand?_id get]
    split at missing
    · assumption
    · cases missing

/-- The strands of `v` have taken more than those of `u` where each has taken
no less, the execution goes on at `u` and one strand has taken more. -/
private theorem raised {u v : Machine P} (distinct : (u.strands.map (·.id)).Nodup)
    (gone : List (Strand P)) (total : v.retiredTaken = u.retiredTaken + (gone.map Strand.taken).sum)
    (each : ∀ x t, u.strand? x = some t → ∃ t' ∈ v.strands ++ gone, t'.id = x ∧ t.taken ≤ t'.taken)
    (open_ : u.ended = none) {s : StrandId} {x x' : Strand P} (look : u.strand? s = some x)
    (found : v.strand? s = some x') (more : x.taken + 1 ≤ x'.taken) : u.taken < v.taken := by
  have rise : (u.strands.map fun t => t.taken + if t.id = s then 1 else 0).sum ≤
      ((v.strands ++ gone).map Strand.taken).sum :=
    sumLe _ _ _ distinct fun t mem => by
      have get := strand?_of_nodup distinct mem
      by_cases here : t.id = s
      · rw [here] at get
        obtain rfl : t = x := Option.some.inj (get.symm.trans look)
        refine ⟨x', List.mem_append_left _ (List.mem_of_find?_eq_some found), (strand?_id found).trans here.symm, ?_⟩
        rw [ite_eq_left here]
        exact more
      · obtain ⟨t', mem', id', le⟩ := each _ _ get
        refine ⟨t', mem', id', ?_⟩
        rw [ite_eq_right here]
        exact le
  rw [List.map_append, List.sum_append] at rise
  have one := sumMore s u.strands ⟨x, List.mem_of_find?_eq_some look, strand?_id look⟩
  simp only [Machine.taken, open_, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
  omega

/-- Every step strictly raises what the strands have taken. -/
theorem steady_lt {u v : Machine P} {src : StepSource} (ok : Steady u)
    (step : stepAt c env u src = some v) : u.taken < v.taken := by
  have distinct := ok.2
  obtain ⟨gone, total, removed⟩ := account (FrameStep.stepAt_rel ok.1 step)
  have each : ∀ x t, u.strand? x = some t →
      ∃ t' ∈ v.strands ++ gone, t'.id = x ∧ t.taken ≤ t'.taken := by
    intro x t get
    by_cases kept : x ≠ src.concerns → v.strand? x ≠ none
    · obtain ⟨t', found, _, le⟩ := stepTaken ok step get kept
      exact ⟨t', List.mem_append_left _ (List.mem_of_find?_eq_some found), strand?_id found, le⟩
    · refine ⟨t, List.mem_append_right _ ?_, strand?_id get, Nat.le_refl _⟩
      exact Classical.byContradiction fun miss => kept fun ne absent => miss (removed x t get ne absent)
  have kept : (u.strands.map Strand.taken).sum ≤ ((v.strands ++ gone).map Strand.taken).sum :=
    sumLe _ _ _ distinct fun t mem => each _ _ (strand?_of_nodup distinct mem)
  rw [List.map_append, List.sum_append] at kept
  have ending (before : u.ended = none) (after : v.ended.isSome = true) : u.taken < v.taken := by
    simp only [Machine.taken, before, after, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    omega
  -- one strand that has taken more, while the execution goes on
  have rising {s : StrandId} {x x' : Strand P} (open_ : u.ended = none) (look : u.strand? s = some x)
      (found : v.strand? s = some x') (more : x.taken + 1 ≤ x'.taken) : u.taken < v.taken :=
    raised distinct gone total each open_ look found more
  have going (may : u.hostMay env = true) : u.ended = none := by
    unfold Machine.hostMay at may
    cases open_ : u.ended with
    | none => rfl
    | some _ => simp [open_] at may
  cases src with
  | host s =>
    have may : u.hostMay env = true := by
      have taken := step
      simp only [stepAt] at taken
      split at taken
      · assumption
      · cases taken
    obtain ⟨x, look⟩ : ∃ x, u.strand? s = some x := by
      cases look : u.strand? s with
      | some x => exact ⟨x, rfl⟩
      | none =>
        have taken := step
        simp [stepAt, produceStep, look] at taken
    obtain ⟨x', found, _, more⟩ := hostSteps step look
    exact rising (going may) look found more
  | terminate =>
    obtain ⟨_, ended, _⟩ := stepAt_terminate step
    refine ending (going ?_) (by rw [ended]; rfl)
    have taken := step
    simp only [stepAt] at taken
    split at taken
    · assumption
    · cases taken
  | strand s =>
    have step' : stepBy c env u s = some v := step
    obtain ⟨n, e, raw⟩ := stepBy_next step'
    obtain ⟨open_, ⟨x, look, _⟩, _⟩ := stepStrand_next_shape raw
    rcases steadyCount ok step' look with done | ⟨x', found, count⟩
    · exact ending open_ done
    · exact rising open_ look found (taken_of_steps count)

theorem taken_lt {u v : Machine P} {src : StepSource} (reach : Reaches c env (Machine.start c) u)
    (step : stepAt c env u src = some v) : u.taken < v.taken :=
  steady_lt (steady reach) step

omit [Code C P] in
/-- A shift counts one more step in its strand's record. -/
theorem shift_lt {Ty : Type} {R : SeqRun C P Ty} {u v : Machine P} {s : StrandId} (ok : Steady u)
    (sh : R.Shift u s v) : u.taken < v.taken := by
  have more : sh.st.taken + 1 ≤ (SeqRun.shiftedTo sh.st sh.f sh.rest sh.pt sh.origin).taken :=
    taken_of_steps rfl
  have total : v.retiredTaken = u.retiredTaken := by
    rw [sh.after]
    change sh.base.retiredTaken = u.retiredTaken
    suffices ∀ {origin base}, R.Shifts u s sh.f sh.rest origin base →
        base.retiredTaken = u.retiredTaken from this sh.shifts
    intro origin base shifts
    cases shifts <;> first | rfl | (unfold Machine.emit; split <;> rfl)
  refine raised ok.2 [] total (fun x t get => ?_) sh.live sh.found sh.now more
  by_cases here : x = s
  · subst here
    obtain rfl : t = sh.st := Option.some.inj (get.symm.trans sh.found)
    exact ⟨_, List.mem_append_left _ (List.mem_of_find?_eq_some sh.now), strand?_id sh.now, Nat.le_of_succ_le more⟩
  · exact ⟨t, List.mem_append_left _ (List.mem_of_find?_eq_some ((sh.others here).trans get)), strand?_id get, Nat.le_refl _⟩

/-- The step count never decreases along a reachable path. -/
theorem taken_le {u v : Machine P} (reach : Reaches c env (Machine.start c) u)
    (path : Reaches c env u v) : u.taken ≤ v.taken := by
  induction path with
  | refl => exact Nat.le_refl _
  | step _ _ _ _ step _ ih =>
    exact Nat.le_trans (Nat.le_of_lt (taken_lt reach step)) (ih (reach.tail step))

end StrandSteps
/-! ## At a machine of a run -/

section
variable {C P Ty : Type} [Code C P] {R : SeqRun C P Ty} {m m' : Machine P}

theorem SeqRun.At.taken_lt {src : StepSource} (h : R.At m) (goes : R.Goes m src m') : m.taken < m'.taken :=
  match h.steps goes with
  | .honest step => StrandSteps.steady_lt ⟨h.inv, h.strandIds_nodup⟩ step
  | .shift sh => StrandSteps.shift_lt ⟨h.inv, h.strandIds_nodup⟩ sh

end

end Kernel
