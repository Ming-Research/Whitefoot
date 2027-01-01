module

public import Whitefoot.OwnProofs.NamedStep

/-!
# The steps of a strand that waits, under other root names

A strand that waits for the host, or whose atomic statement has begun, takes its
next step by what its mode holds and not by a row. The places and the values in
the mode are renamed with the store, so the step is the same one
(`Reading.stepResume`, `Reading.stepGuard`).
-/

@[expose] public section


namespace Kernel.NamedSteps

variable {P Q : Type} {g : Root → Root} {k : List (Frame P) → List (Frame Q)} {f : Strand P → Strand Q}
  {m m' : Machine P} {n : Machine Q} {st : Strand P}

theorem Reading.setMoving {md : StrandId → Mode P → Mode Q} (h : Reading g f m n) (F : StrandMap g k f)
    (M : ModeMap md f) {fs : List (Frame P)} {fs' : List (Frame Q)} {x : Mode P} {x' : Mode Q} (stack : k fs = fs')
    (mode : md st.id x = x') :
    Reading g f (m.setStrand { st with mode := x, frames := fs })
      (n.setStrand { f st with mode := x', frames := fs' }) := by
  have same := h.setStrand F { st with mode := x, frames := fs }
  have read : f { st with mode := x, frames := fs } = { f st with mode := x', frames := fs' } :=
    (F.frames { st with mode := x } fs).trans (by rw [M.mode st x, stack, mode])
  rw [read] at same
  exact same

variable {C D : Type} [Code C P] [Code D Q] {c : C} {d : D} {env env' : Env} {s : StrandId} {p : P → Q}
  {tests : StrandId → List Held → Test} {steps : StrandId → Nat → Nat}

/-! ## A call the host has answered -/

theorem stepStrand_resume (live : m.ended = none) (found : m.strand? s = some st) (active : st.completed = false)
    (ready : m.exhausted env = false) (owes : st.pending = []) {call : Nat} {dest : Place} {writes : List Place}
    {next : P} {v : Held} (mode : st.mode = .host call dest writes next (some v)) {a : Frame P} {as : List (Frame P)}
    (frames : st.frames = a :: as) :
    stepStrand c env m s =
      match lifecycleWrite (m.emit st.id [.hostResume call]) st.id st.writes (st.reached dest) v with
      | .ok u => .next (u.setStrand { st with
          steps := st.steps + 1, mode := .run, frames := { a with point := next } :: as }) [.host]
      | .error e => .stop (.stuck e) := by
  unfold stepStrand
  rw [live, found]
  simp only [active, ready, owes, mode, Bool.false_eq_true, ↓reduceIte, Strand.goto, frames]
  rfl

theorem Reading.stepResume (h : Reading g (namedStrand g p tests k steps) m n) (R : Names g)
    (empty : ∀ fs, (k fs).isEmpty = fs.isEmpty)
    (origins : ∀ st, (namedStrand g p tests k steps st).origin = st.origin) (orders : SameOrders env env')
    (once : (m.strands.map (·.id)).Nodup) (taken : stepBy c env m s = some m') (ready : n.exhausted env' = false)
    (found : m.strand? s = some st) (owes : st.pending = []) (straight : st.redirect = []) {call : Nat}
    {dest : Place} {writes : List Place} {next : P} {v : Held}
    (mode : st.mode = .host call dest writes next (some v)) {a : Frame P} {as : List (Frame P)} {b : Frame Q}
    {bs : List (Frame Q)} (frames : st.frames = a :: as) (stack : k (a :: as) = b :: bs)
    (after : k ({ a with point := next } :: as) = { b with point := p next } :: bs) :
    ∃ n', stepBy d env' n s = some n' ∧
      Reading g (namedStrand g p tests k (tick steps s st.steps)) m' n' := by
  have id_ : st.id = s := by simpa using List.find?_some found
  cases ran : stepStrand c env m s with
  | next m₁ es =>
    obtain ⟨live, ⟨st', hit, active⟩, going⟩ := stepStrand_next_shape ran
    obtain rfl : st = st' := Option.some.inj (found.symm.trans hit)
    refine h.allowed (fun _ => rfl) origins orders taken ran ?_
    have found' := (h.strand (fun _ => rfl) s).trans (congrArg (Option.map (namedStrand g p tests k steps)) found)
    have F := namedStrand_map (g := g) p tests (tick steps s st.steps) empty
    have M := namedStrand_modes (g := g) (k := k) p tests (tick steps s st.steps)
    rw [stepStrand_resume live found active going owes mode frames] at ran
    rw [stepStrand_resume (h.ended.trans live) found' active ready (congrArg (List.map (Pending.renamed g)) owes)
      (congrArg (namedMode g p (tests st.id)) mode) ((congrArg k frames).trans stack)]
    split at ran <;> try contradiction
    rename_i u first
    cases ran
    obtain ⟨n₁, same, more⟩ := ((h.ticked once found).emit st.id st.id [.hostResume call] [.hostResume call]).write
      (y' := st.id) R first
    rw [← F.reached straight] at same
    have same' : lifecycleWrite (n.emit (namedStrand g p tests k steps st).id [.hostResume call])
        (namedStrand g p tests k steps st).id (namedStrand g p tests k steps st).writes
        ((namedStrand g p tests k steps st).reached (dest.renamed g)) (v.renamed g) = .ok n₁ := same
    simp only [same']
    refine ⟨_, rfl, ?_⟩
    have moved := more.setMoving (st := { st with steps := st.steps + 1 }) F M (x := .run) (x' := .run) after rfl
    rw [namedStrand_tick s id_] at moved
    exact moved
  | _ =>
    unfold stepBy at taken
    rw [ran] at taken
    cases taken

/-- A call that waits leaves the strand at the host, its places in the names
of each. -/
theorem Reading.waits (h : Reading g (namedStrand g p tests k steps) m n)
    (empty : ∀ fs, (k fs).isEmpty = fs.isEmpty) {a : Frame P} {as : List (Frame P)} {b : Frame Q}
    {bs : List (Frame Q)} {xs xs' : List Access} {es es' : List Effect} {fn : HostFn} {args : List Owned}
    {dest : Place} {writes : List Place} {next : P} (origin : b.origin = a.origin)
    (stack : k ({ a with point := next } :: as) = { b with point := p next } :: bs)
    (ok : applyControl env m st a as (.host fn args true dest writes next) xs es = .next m' es') :
    ∃ n', applyControl env' n (namedStrand g p tests k steps st) b bs
        (.host fn args true (dest.renamed g) (writes.map (Place.renamed g)) (p next)) xs' es = .next n' es' ∧
      Reading g (namedStrand g p tests k steps) m' n' := by
  obtain ⟨point, act, sent, children, o⟩ := b
  change o = a.origin at origin
  subst origin
  have F := namedStrand_map (g := g) p tests steps empty
  have M := namedStrand_modes (g := g) (k := k) p tests steps
  simp only [applyControl, ↓reduceIte] at ok ⊢
  rw [h.counts]
  split at ok
  · cases ok
  rename_i own
  cases ok
  exact ⟨_, ite_eq_right own, ((h.setCounts a.origin _).emit st.id st.id _ _).setMoving F M stack rfl⟩

#print axioms Reading.stepResume
#print axioms Reading.waits

end Kernel.NamedSteps
