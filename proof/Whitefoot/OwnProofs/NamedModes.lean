module

public import Whitefoot.OwnProofs.NamedStep

/-!
# The steps of a strand that waits, under other root names

A strand that waits for the host or for contexts it started, or whose atomic
statement has begun, takes its next step by what its mode holds and not by a row.
The places and the values in the mode are renamed with the store, so the step is
the same one (`Reading.stepResume`, `Reading.stepGuard`, `Reading.stepJoin`). The
host's own steps are too (`Reading.stepProduce`, `Reading.stepTerminate`).
-/

@[expose] public section


namespace Kernel.NamedSteps

variable {P Q : Type} {g : Root → Root} {k : List (Frame P) → List (Frame Q)} {f : Strand P → Strand Q}
  {m m' : Machine P} {n : Machine Q} {st : Strand P}

variable {C D : Type} [Code C P] [Code D Q] {c : C} {d : D} {env env' : Env} {s : StrandId} {p : P → Q}
  {tests : StrandId → List Held → Test} {steps : StrandId → Nat → Nat}

/-! ## A call the host has answered -/

theorem stepStrand_resume (live : m.ended = none) (found : m.strand? s = some st) (active : st.completed = false)
    (ready : m.exhausted env = false) (owes : st.pending = []) {call : Nat} {dest : Place} {writes : List Place}
    {next : P} {v : Held} (mode : st.mode = .host call dest writes next (some v)) {a : Frame P} {as : List (Frame P)}
    (frames : st.frames = a :: as) :
    stepStrand c env m s =
      match lifecycleWrite (m.emit s [.hostResume call]) s st.writes (st.reached dest) v with
      | .ok u => .next (u.setStrand { st with
          steps := st.steps + 1, mode := .run, frames := { a with point := next } :: as }) [.host]
      | .error e => .stop (.stuck e) := by
  unfold stepStrand
  rw [live, found]
  simp only [active, ready, owes, mode, Bool.false_eq_true, ↓reduceIte, Strand.goto, frames] <;> rfl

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
    obtain ⟨n₁, same, more⟩ := ((h.ticked once found).emit s s [.hostResume call] [.hostResume call]).write
      (y' := s) R first
    rw [← F.reached straight] at same
    have same' : lifecycleWrite (n.emit s [.hostResume call]) s (namedStrand g p tests k steps st).writes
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

/-! ## A begun atomic statement -/

theorem stepStrand_guard (live : m.ended = none) (found : m.strand? s = some st) (active : st.completed = false)
    (ready : m.exhausted env = false) (owes : st.pending = []) {o : ObjId} {header : Atomic}
    {seen : List (Held × Nat)} {next : P} (mode : st.mode = .atomic o header seen next) :
    stepStrand c env m s = atomicStep m { st with steps := st.steps + 1 } o header seen next := by
  simp only [stepStrand, live, found, active, ready, owes, mode, Bool.false_eq_true, ↓reduceIte]

theorem goto_cons {x : Strand P} {a : Frame P} {as : List (Frame P)} (frames : x.frames = a :: as) (next : P) :
    x.goto next = { x with frames := { a with point := next } :: as } := by
  unfold Strand.goto
  rw [frames]

/-- The point at which a statement takes effect. A source's header names no
one-word cell [SHARE-2], and the test gives the same truth in both readings. -/
theorem Reading.effect (h : Reading g (namedStrand g p tests k steps) m n)
    (empty : ∀ fs, (k fs).isEmpty = fs.isEmpty) {o : ObjId} {header : Atomic} {seen : List (Held × Nat)} {next : P}
    (plain : header.words = []) {a : Frame P} {as : List (Frame P)} {b : Frame Q} {bs : List (Frame Q)}
    (frames : st.frames = a :: as) (stack : k (a :: as) = b :: bs)
    (after : k ({ a with point := next } :: as) = { b with point := p next } :: bs)
    (same : ∀ reads, evalTest (header.held o) (header.test (seen.map (·.1))) m.store [] = .ok (true, reads) →
      ∃ reads', evalTest (header.held o) (tests st.id ((seen.map fun x => (x.1.renamed g, x.2)).map (·.1)))
        n.store [] = .ok (true, reads'))
    {es : List Effect} (ok : atomicStep m st o header seen next = .next m' es) :
    ∃ n', atomicStep n (namedStrand g p tests k steps st) o (namedHeader g (tests st.id) header)
        (seen.map fun x => (x.1.renamed g, x.2)) (p next) = .next n' es ∧
      Reading g (namedStrand g p tests k steps) m' n' := by
  have F := namedStrand_map (g := g) p tests steps empty
  have held : (namedHeader g (tests st.id) header).held o = header.held o := rfl
  have only : (namedHeader g (tests st.id) header).readOnly = header.readOnly := rfl
  have test : (namedHeader g (tests st.id) header).test = tests st.id := rfl
  have words : (namedHeader g (tests st.id) header).words = [] := congrArg (List.map (Place.renamed g)) plain
  have free : ((header.held o).any fun i => n.strands.any fun x =>
        x.id != (namedStrand g p tests k steps st).id && x.holding.contains i) =
      (header.held o).any fun i => m.strands.any fun x => x.id != st.id && x.holding.contains i := by
    refine congrArg (List.any (header.held o)) (funext fun i => ?_)
    rw [h.strands, List.any_map]
    rfl
  simp only [atomicStep, plain, List.getElem?_nil] at ok
  simp only [atomicStep, words, List.getElem?_nil]
  rw [held, test, only, free]
  split at ok
  · cases ok
  rename_i alone
  rw [ite_eq_right alone]
  split at ok
  · cases ok
  · rename_i reads tested
    obtain ⟨reads', tested'⟩ := same reads tested
    cases ok
    simp only [tested']
    refine ⟨_, rfl, ?_⟩
    have e₁ := goto_cons (x := { st with mode := .run, holding := header.held o, readOnly := header.readOnly })
      frames next
    have e₂ := goto_cons (x := { namedStrand g p tests k steps st with
      mode := .run, holding := header.held o, readOnly := header.readOnly })
      ((congrArg k frames).trans stack) (p next)
    have done := (h.emit st.id st.id (header.effects o ++ reads.map EvKind.access)
      ((namedHeader g (tests st.id) header).effects o ++ reads'.map EvKind.access)).setStrand F
        { st with mode := .run, holding := header.held o, readOnly := header.readOnly,
                  frames := { a with point := next } :: as }
    have read : namedStrand g p tests k steps { st with
          mode := .run, holding := header.held o, readOnly := header.readOnly
          frames := { a with point := next } :: as } =
        { namedStrand g p tests k steps st with
          mode := .run, holding := header.held o, readOnly := header.readOnly
          frames := { b with point := p next } :: bs } :=
      congrArg (fun fs => ({ namedStrand g p tests k steps st with
        mode := .run, holding := header.held o, readOnly := header.readOnly, frames := fs } : Strand Q)) after
    rw [read] at done
    rw [e₁, e₂]
    exact done
  · simp only [List.zip_nil_left, List.any_nil, Bool.false_eq_true, ↓reduceIte] at ok
    cases ok

theorem Reading.stepGuard (h : Reading g (namedStrand g p tests k steps) m n)
    (empty : ∀ fs, (k fs).isEmpty = fs.isEmpty)
    (origins : ∀ st, (namedStrand g p tests k steps st).origin = st.origin) (orders : SameOrders env env')
    (once : (m.strands.map (·.id)).Nodup) (taken : stepBy c env m s = some m') (ready : n.exhausted env' = false)
    (found : m.strand? s = some st) (owes : st.pending = []) {o : ObjId} {header : Atomic}
    {seen : List (Held × Nat)} {next : P} (mode : st.mode = .atomic o header seen next) (plain : header.words = [])
    {a : Frame P} {as : List (Frame P)} {b : Frame Q} {bs : List (Frame Q)} (frames : st.frames = a :: as)
    (stack : k (a :: as) = b :: bs)
    (after : k ({ a with point := next } :: as) = { b with point := p next } :: bs)
    (same : ∀ reads, evalTest (header.held o) (header.test (seen.map (·.1))) m.store [] = .ok (true, reads) →
      ∃ reads', evalTest (header.held o) (tests st.id ((seen.map fun x => (x.1.renamed g, x.2)).map (·.1)))
        n.store [] = .ok (true, reads')) :
    ∃ n', stepBy d env' n s = some n' ∧
      Reading g (namedStrand g p tests k (tick steps s st.steps)) m' n' := by
  have id_ : st.id = s := by simpa using List.find?_some found
  cases ran : stepStrand c env m s with
  | next m₁ es =>
    obtain ⟨live, ⟨st', hit, active⟩, going⟩ := stepStrand_next_shape ran
    obtain rfl : st = st' := Option.some.inj (found.symm.trans hit)
    refine h.allowed (fun _ => rfl) origins orders taken ran ?_
    have found' := (h.strand (fun _ => rfl) s).trans (congrArg (Option.map (namedStrand g p tests k steps)) found)
    rw [stepStrand_guard live found active going owes mode] at ran
    rw [stepStrand_guard (h.ended.trans live) found' active ready (congrArg (List.map (Pending.renamed g)) owes)
      (congrArg (namedMode g p (tests st.id)) mode)]
    obtain ⟨n₁, next_, more⟩ := (h.ticked once found).effect (st := { st with steps := st.steps + 1 }) empty plain
      frames stack after same ran
    refine ⟨n₁, ?_, more⟩
    rw [← next_]
    exact congrArg (fun y : Strand Q => atomicStep n y o (namedHeader g (tests st.id) header)
      (seen.map fun x => (x.1.renamed g, x.2)) (p next)) (namedStrand_tick s id_).symm
  | _ =>
    unfold stepBy at taken
    rw [ran] at taken
    cases taken

/-! ## A join with no cells

A join with cells ends the members of an overlap site, which the projected
source runs in order, so it has no counterpart there. -/

theorem stepStrand_join (live : m.ended = none) (found : m.strand? s = some st) (active : st.completed = false)
    (ready : m.exhausted env = false) (owes : st.pending = []) {ids : List StrandId} {next : P}
    (mode : st.mode = .joining ids [] next) :
    stepStrand c env m s =
      match waitingAtJoin m ids with
      | some i => .stop (.waits (.join i))
      | none =>
        match joinResults (m.emit s (ids.map EvKind.join)) s st.reach ids with
        | .ok u => .next (((u.emit s ((ids.map fun i => ((i, 0) : ActId)).flatMap (activationEnd u))).dropActivations
            (ids.map fun i => (i, 0))).setStrand
              (Strand.goto { st with steps := st.steps + 1, mode := .run } next)) []
        | .error e => .stop (.stuck e) := by
  simp only [stepStrand, live, found, active, ready, owes, mode, Bool.false_eq_true, ↓reduceIte,
    reduceCells_nil] <;> rfl

theorem Reading.stepJoin (h : Reading g (namedStrand g p tests k steps) m n) (R : Names g)
    (empty : ∀ fs, (k fs).isEmpty = fs.isEmpty)
    (origins : ∀ st, (namedStrand g p tests k steps st).origin = st.origin) (orders : SameOrders env env')
    (once : (m.strands.map (·.id)).Nodup) (taken : stepBy c env m s = some m') (ready : n.exhausted env' = false)
    (found : m.strand? s = some st) (owes : st.pending = []) (straight : st.redirect = []) {ids : List StrandId}
    {next : P} (mode : st.mode = .joining ids [] next) (fixed : ∀ i ∈ ids, Fixed g (i, 0))
    (plain : ∀ x ∈ m.strands, ∀ v, x.result = some v → v.renamed g = v) {a : Frame P} {as : List (Frame P)}
    {b : Frame Q} {bs : List (Frame Q)} (frames : st.frames = a :: as) (stack : k (a :: as) = b :: bs)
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
    have waits : waitingAtJoin n ids = waitingAtJoin m ids := by
      unfold waitingAtJoin
      refine congrArg (fun q => List.find? q ids) (funext fun i => ?_)
      rw [h.strand (fun _ => rfl) i]
      cases m.strand? i <;> rfl
    have reach : (namedStrand g p tests k steps st).reach = st.reach := rfl
    have none_ : st.reach.redirect = [] := by
      unfold Strand.reach
      split <;> exact straight
    rw [stepStrand_join live found active going owes mode] at ran
    rw [stepStrand_join (h.ended.trans live) found' active ready (congrArg (List.map (Pending.renamed g)) owes)
      (congrArg (namedMode g p (tests st.id)) mode), waits, reach]
    split at ran
    · cases ran
    split at ran <;> try contradiction
    rename_i u first
    cases ran
    obtain ⟨n₁, same, more⟩ := Reading.results (y' := s) R none_
      ((h.ticked once found).emit s s (ids.map EvKind.join) (ids.map EvKind.join)) (by rw [Machine.emit_strands]; exact plain) first
    simp only [same]
    refine ⟨_, rfl, ?_⟩
    rw [goto_cons (x := { st with steps := st.steps + 1, mode := .run }) frames next,
      goto_cons (x := { namedStrand g p tests k steps st with
        steps := (namedStrand g p tests k steps st).steps + 1, mode := .run })
        ((congrArg k frames).trans stack) (p next)]
    have gone : ∀ act ∈ ids.map fun i => ((i, 0) : ActId), Fixed g act := by
      intro act mem
      obtain ⟨i, there, rfl⟩ := List.mem_map.mp mem
      exact fixed i there
    have moved := ((more.emit s s ((ids.map fun i => ((i, 0) : ActId)).flatMap (activationEnd u))
      ((ids.map fun i => ((i, 0) : ActId)).flatMap (activationEnd n₁))).drops R gone).setMoving
        (st := { st with steps := st.steps + 1 }) F M (x := .run) (x' := .run) after rfl
    rw [namedStrand_tick s id_] at moved
    exact moved
  | _ =>
    unfold stepBy at taken
    rw [ran] at taken
    cases taken

/-! ## The host's own steps -/

theorem Reading.produced {f : Strand P → Strand Q} (h : Reading g f m n) (R : Names g) {y y' : StrandId}
    {hs : List ObjId} {call : Nat} {v : Held} {ps : List (Place × Held)}
    (ok : produce m y hs call v ps = .ok m') :
    ∃ n', produce n y' hs call (v.renamed g) (ps.map fun x => (x.1.renamed g, x.2.renamed g)) = .ok n' ∧
      Reading g f m' n' := by
  unfold produce at ok ⊢
  cases first : writePairs (m.emit y [.hostProduce call v (ps.map Prod.snd)]) y hs ps with
  | error e =>
    rw [first] at ok
    cases ok
  | ok m₁ =>
    rw [first] at ok
    cases ok
    obtain ⟨n₁, e₁, h₁⟩ := Reading.writes (y' := y') R (h.emit y y' [.hostProduce call v (ps.map Prod.snd)]
      [.hostProduce call (v.renamed g) ((ps.map fun x => (x.1.renamed g, x.2.renamed g)).map Prod.snd)]) first
    rw [e₁]
    exact ⟨_, rfl, ⟨h₁.store, h₁.live, h₁.objects, h₁.strands, h₁.walks, h₁.origins, h₁.members, h₁.ended,
      h₁.endedByHost, h₁.shared, h₁.hostDone, h₁.ends⟩⟩

theorem Reading.stepProduce (h : Reading g (namedStrand g p tests k steps) m n) (R : Names g)
    (empty : ∀ fs, (k fs).isEmpty = fs.isEmpty)
    (origins : ∀ st, (namedStrand g p tests k steps st).origin = st.origin) (orders : SameOrders env env')
    (found : m.strand? s = some st) (straight : st.redirect = [])
    (gives : ∀ call dest writes next, st.mode = .host call dest writes next none →
      Delivers g env env' st.origin call writes.length)
    (taken : produceStep env m s = some m') :
    ∃ n', produceStep env' n s = some n' ∧ Reading g (namedStrand g p tests k steps) m' n' := by
  have F := namedStrand_map (g := g) p tests steps empty
  have found' : n.strand? s = some (namedStrand g p tests k steps st) :=
    (h.strand (fun _ => rfl) s).trans (congrArg (Option.map (namedStrand g p tests k steps)) found)
  simp only [produceStep, found] at taken
  simp only [produceStep, found']
  split at taken <;> try contradiction
  rename_i call dest writes next mode
  have mode' : (namedStrand g p tests k steps st).mode =
      .host call (dest.renamed g) (writes.map (Place.renamed g)) (p next) none :=
    congrArg (namedMode g p (tests st.id)) mode
  have places : (writes.map (Place.renamed g)).map (namedStrand g p tests k steps st).reached =
      (writes.map st.reached).map (Place.renamed g) := by
    rw [List.map_map, List.map_map]
    exact List.map_congr_left fun q _ => F.reached straight q
  have active : (namedStrand g p tests k steps st).completed = st.completed := rfl
  simp only [mode']
  have given := gives _ _ _ _ mode
  rw [active, h.inTurn (fun _ => rfl) origins orders, origins, given.outcome, places,
    zip_delivered (writes.map st.reached) (env.inputs.hostWrites st.origin call) _
      (by rw [List.length_map]; exact given.written), F.writes]
  split at taken <;> try contradiction
  rename_i turn
  rw [ite_eq_left turn]
  split at taken <;> try contradiction
  rename_i m₁ first
  cases taken
  obtain ⟨n₁, same, more⟩ := h.produced (y' := s) R first
  simp only [same]
  exact ⟨_, rfl, (more.setStrand F { st with
    mode := .host call dest writes next (some (env.inputs.hostOutcome st.origin call)) }).commits [.host]⟩

theorem Reading.stepTerminate {f : Strand P → Strand Q} (h : Reading g f m n) (orders : SameOrders env env')
    (taken : terminateStep env m = some m') : ∃ n', terminateStep env' n = some n' ∧ Reading g f m' n' := by
  unfold terminateStep at taken ⊢
  rw [orders.stop, h.hostDone]
  split at taken <;> try contradiction
  split at taken <;> try contradiction
  rename_i due
  cases taken
  dsimp only
  rw [ite_eq_left due]
  refine ⟨_, rfl, Reading.commits ?_ [.host, .ending]⟩
  exact ⟨h.store, h.live, h.objects, h.strands, h.walks, h.origins, h.members, rfl, rfl, h.shared, rfl, h.ends⟩

#print axioms Reading.stepResume
#print axioms Reading.stepGuard
#print axioms Reading.stepJoin
#print axioms Reading.stepProduce
#print axioms Reading.stepTerminate

end Kernel.NamedSteps
