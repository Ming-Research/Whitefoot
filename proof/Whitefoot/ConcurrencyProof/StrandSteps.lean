module

public import Whitefoot.ConcurrencyProof.FrameStep
public import Whitefoot.ConcurrencyProof.OwnStep
public import Whitefoot.OwnProofs.RowNext
public import Whitefoot.OwnProofs.Strands

/-! # What a step does to the strands' counts of steps

No step drops a strand or lowers its count of steps (`stepCount`), and a step
leaves the record of every strand it does not concern as it was
(`otherKeeps`). A step of a strand counts one more step in that strand's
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

/-- Twice the steps strand `t` has taken, and one more while it has the host's
outcome yet to take. -/
def Strand.taken {P : Type} (t : Strand P) : Nat :=
  2 * t.steps + match t.mode with
    | .host _ _ _ _ (some _) => 1
    | _ => 0

/-- What the strands of `m` have taken (`Strand.taken`), and one more once the
execution has ended. -/
def Machine.taken {P : Type} (m : Machine P) : Nat :=
  (m.strands.map Strand.taken).sum + if m.ended.isSome then 1 else 0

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

/-- A step of another source leaves a strand's record. -/
theorem otherKeeps {u v : Machine P} {src : StepSource} {x : StrandId} {t : Strand P}
    (reach : Reaches c env (Machine.start c) u) (step : stepAt c env u src = some v)
    (get : u.strand? x = some t) (other : x ≠ src.concerns) : v.strand? x = some t :=
  restKeeps (FrameStep.stepAt_rel (steady reach).1 step) get other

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

/-- No step lowers the count of steps of a strand that exists, or what it has
taken. -/
private theorem stepTaken {u v : Machine P} {src : StepSource} {x : StrandId} {t : Strand P}
    (ok : Steady u) (step : stepAt c env u src = some v)
    (get : u.strand? x = some t) :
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
        ⟨FrameStep.Rel.refl ok.1, ok.2, fun w hw => ⟨w, hw, .inl rfl⟩⟩ (show stepBy c env u x = some v from step)
      obtain ⟨t', found, grows⟩ := kept.own t get
      refine ⟨t', found, ?_⟩
      rcases grows with rfl | adv
      · exact ⟨Nat.le_refl _, Nat.le_refl _⟩
      · exact ⟨by rw [adv.1]; exact Nat.le_succ _, Nat.le_of_succ_le (taken_of_steps adv.1)⟩
    · exact ⟨t, restKeeps (FrameStep.stepAt_rel ok.1 step) get same, Nat.le_refl _, Nat.le_refl _⟩
  | host s =>
    by_cases same : x = s
    · subst same
      obtain ⟨t', found, steps, more⟩ := hostSteps step get
      exact ⟨t', found, steps, Nat.le_of_succ_le more⟩
    · exact ⟨t, restKeeps (FrameStep.stepAt_rel ok.1 step) get same, Nat.le_refl _, Nat.le_refl _⟩

/-- No step lowers the count of steps of a strand that exists. -/
theorem stepCount {u v : Machine P} {src : StepSource} {x : StrandId} {t : Strand P}
    (reach : Reaches c env (Machine.start c) u) (step : stepAt c env u src = some v)
    (get : u.strand? x = some t) : ∃ t', v.strand? x = some t' ∧ t.steps ≤ t'.steps := by
  obtain ⟨t', found, le, _⟩ := stepTaken (steady reach) step get
  exact ⟨t', found, le⟩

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

private theorem controlSets {m n : Machine P} {st : Strand P} {f : Frame P} {callers : List (Frame P)}
    {ctl : Control P} {accs : List Access} {eff e : List Effect}
    (h : applyControl env m st f callers ctl accs eff = .next n e) : Sets st n := by
  cases ctl <;> simp only [applyControl] at h <;> repeat' split at h
  all_goals first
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
  obtain ⟨t', found, _⟩ := stepTaken ok (src := .strand s) step get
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

/-- The strands of `v` have taken more than those of `u` where each has taken
no less, the execution goes on at `u` and one strand has taken more. -/
private theorem raised {u v : Machine P} (distinct : (u.strands.map (·.id)).Nodup)
    (each : ∀ x t, u.strand? x = some t → ∃ t', v.strand? x = some t' ∧ t.taken ≤ t'.taken)
    (open_ : u.ended = none) {s : StrandId} {x x' : Strand P} (look : u.strand? s = some x)
    (found : v.strand? s = some x') (more : x.taken + 1 ≤ x'.taken) : u.taken < v.taken := by
  have rise : (u.strands.map fun t => t.taken + if t.id = s then 1 else 0).sum ≤
      (v.strands.map Strand.taken).sum :=
    sumLe _ _ _ distinct fun t mem => by
      have get := strand?_of_nodup distinct mem
      by_cases here : t.id = s
      · rw [here] at get
        obtain rfl : t = x := Option.some.inj (get.symm.trans look)
        refine ⟨x', List.mem_of_find?_eq_some found, (strand?_id found).trans here.symm, ?_⟩
        rw [ite_eq_left here]
        exact more
      · obtain ⟨t', found', le⟩ := each _ _ get
        refine ⟨t', List.mem_of_find?_eq_some found', strand?_id found', ?_⟩
        rw [ite_eq_right here]
        exact le
  have one := sumMore s u.strands ⟨x, List.mem_of_find?_eq_some look, strand?_id look⟩
  simp only [Machine.taken, open_, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
  omega

/-- Every step strictly raises what the strands have taken. -/
theorem steady_lt {u v : Machine P} {src : StepSource} (ok : Steady u)
    (step : stepAt c env u src = some v) : u.taken < v.taken := by
  have distinct := ok.2
  have kept : (u.strands.map Strand.taken).sum ≤ (v.strands.map Strand.taken).sum :=
    sumLe _ _ _ distinct fun t mem => by
      obtain ⟨t', found, _, le⟩ := stepTaken ok step (strand?_of_nodup distinct mem)
      exact ⟨t', List.mem_of_find?_eq_some found, strand?_id found, le⟩
  have ending (before : u.ended = none) (after : v.ended.isSome = true) : u.taken < v.taken := by
    simp only [Machine.taken, before, after, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    omega
  -- one strand that has taken more, while the execution goes on
  have rising {s : StrandId} {x x' : Strand P} (open_ : u.ended = none) (look : u.strand? s = some x)
      (found : v.strand? s = some x') (more : x.taken + 1 ≤ x'.taken) : u.taken < v.taken :=
    raised distinct (fun _ _ get => by
      obtain ⟨t', found', _, le⟩ := stepTaken ok step get
      exact ⟨t', found', le⟩) open_ look found more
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
  refine raised ok.2 (fun x t get => ?_) sh.live sh.found sh.now more
  by_cases here : x = s
  · subst here
    obtain rfl : t = sh.st := Option.some.inj (get.symm.trans sh.found)
    exact ⟨_, sh.now, Nat.le_of_succ_le more⟩
  · exact ⟨t, (sh.others here).trans get, Nat.le_refl _⟩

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
