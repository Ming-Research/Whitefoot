import Whitefoot.ConcurrencyProof.JoinWrites
import Whitefoot.ConcurrencyProof.MemberOrdinaryStep

/-! # The source of a step's events and the sites it passes (#830)

Each event of a step is made by the strand the step concerns, at the origin
that strand's running activation has before the step. A step emits all its
events before it replaces the record of its strand. The host's termination
names the root context and makes no access. No step takes back an overlap
site its origin counted.

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine.
-/

namespace Kernel
namespace StepEvents

variable {C P : Type} {s : StrandId} {x : Strand P} {a m n : Machine P}

/-- Every event since `a` is strand `s`'s at the origin of its record `x`. -/
abbrev Made (s : StrandId) (x : Strand P) (l r : Array Event) : Prop :=
  Ordinary.Emits s x.origin (fun _ => True) l r

/-- What a step of `s` whose record was `x` leaves of the machine `a`: the
events are its own, and each origin counts at least the sites it counted. -/
structure After (s : StrandId) (x : Strand P) (a m : Machine P) : Prop where
  log : Made s x a.trace m.trace
  sites : ∀ o, (a.counts o).sites ≤ (m.counts o).sites

/-- A machine a step of `s` builds from `a` before it replaces the record `x`
of `s`. -/
structure Before (s : StrandId) (x : Strand P) (a m : Machine P) : Prop extends After s x a m where
  here : m.strand? s = some x

namespace Before

theorem start (here : a.strand? s = some x) : Before s x a a :=
  ⟨⟨.refl, fun _ => Nat.le_refl _⟩, here⟩

theorem same (h : Before s x a m) (strands : n.strands = m.strands) (trace : n.trace = m.trace)
    (origins : n.origins = m.origins) : Before s x a n := by
  have counts : ∀ o, n.counts o = m.counts o := fun o => by
    unfold Machine.counts
    rw [origins]
  refine ⟨⟨by rw [trace]; exact h.log, fun o => by rw [counts]; exact h.sites o⟩, ?_⟩
  unfold Machine.strand?
  rw [strands]
  exact h.here

theorem emit (h : Before s x a m) (ks : List EvKind) : Before s x a (m.emit s ks) := by
  have more := Ordinary.Emits.emit (W := fun _ => True) m s ks (by
    intro k _
    cases k <;> trivial)
  have org : m.originOf s = x.origin := by simp [Machine.originOf, h.here]
  rw [org] at more
  have counts : ∀ o, (m.emit s ks).counts o = m.counts o := fun o => by
    unfold Machine.counts
    rw [Machine.emit_origins]
  refine ⟨⟨h.log.trans more, fun o => by rw [counts]; exact h.sites o⟩, ?_⟩
  unfold Machine.strand?
  rw [Machine.emit_strands]
  exact h.here

theorem store (h : Before s x a m) (t : Store) : Before s x a { m with store := t } :=
  h.same rfl rfl rfl

theorem ended (h : Before s x a m) (v : Option Held) : Before s x a { m with ended := v } :=
  h.same rfl rfl rfl

theorem setObj (h : Before s x a m) (o : ObjId) (ob : Obj) : Before s x a (m.setObj o ob) :=
  h.same rfl rfl rfl

theorem setCounts (h : Before s x a m) (o : StrandId) (k : Counts)
    (more : (a.counts o).sites ≤ k.sites) : Before s x a (m.setCounts o k) := by
  refine ⟨⟨h.log, fun y => ?_⟩, h.here⟩
  rw [Ordinary.setCountsAt]
  split
  · next eq => rw [eq]; exact more
  · exact h.sites y

theorem noteLaunch (h : Before s x a m) (o : StrandId) (site : Nat) (pt : P) :
    Before s x a (m.noteLaunch o site pt) :=
  h.same rfl rfl rfl

theorem drops (h : Before s x a m) (acts : List ActId) : Before s x a (m.dropActivations acts) :=
  h.same rfl rfl rfl

theorem drop (h : Before s x a m) (act : ActId) : Before s x a (m.dropActivation act) :=
  h.same rfl rfl rfl

theorem claims (h : Before s x a m) (as : List Access) : Before s x a (m.noteClaims as) :=
  h.same (Machine.noteClaims_strands _ _) (PlaceFrame.trace_note _ _)
    (Machine.noteClaims_origins _ _)

/-- The record replaced once the events are made. -/
theorem set (h : Before s x a m) (st : Strand P) : After s x a (m.setStrand st) := ⟨h.log, h.sites⟩

theorem lastReturn (h : Before s x a m) (act : ActId) : Before s x a (m.lastReturn s act) := by
  rcases Machine.lastReturn_cases m s act with ⟨_, eq⟩ | ⟨_, eq⟩ <;> rw [eq]
  · exact h
  · exact (h.emit _).drop _

theorem write (h : Before s x a m) {hs : List ObjId} {p : Place} {v : Held}
    (ok : lifecycleWrite m s hs p v = .ok n) : Before s x a n := by
  unfold lifecycleWrite at ok
  dsimp only at ok
  split at ok <;> cases ok
  exact (h.store _).emit _

theorem writes (h : Before s x a m) {hs : List ObjId} {ws : List (Place × Held)}
    (ok : writePairs m s hs ws = .ok n) : Before s x a n := by
  induction ws generalizing m with
  | nil =>
    rw [writePairs] at ok
    cases ok
    exact h
  | cons w ws ih =>
    obtain ⟨p, v⟩ := w
    rw [writePairs] at ok
    split at ok
    · next u e => exact ih (h.write e) ok
    · contradiction

theorem create (h : Before s x a m) {hs : List ObjId} {o : ObjId} {kind : ObjKind}
    {walk : Owned → List ObjId} {value : Owned} {dest : Place}
    (ok : Kernel.create m s hs o kind walk value dest = .ok n) : Before s x a n := by
  unfold Kernel.create at ok
  dsimp only at ok
  refine Before.write (Before.emit (h.same ?_ ?_ ?_) _) ok <;> rfl

theorem share (h : Before s x a m) {hs : List ObjId} {o : ObjId} {dest : Place}
    (ok : Kernel.share m s hs o dest = .ok n) : Before s x a n := by
  unfold Kernel.share at ok
  split at ok
  · split at ok
    · exact ((h.setObj _ _).emit _).write ok
    · contradiction
  · contradiction

theorem endHandle (h : Before s x a m) {o : ObjId} {r : Option Place} {ps : List Pending}
    (ok : Kernel.endHandle m s o r = .ok (n, ps)) : Before s x a n := by
  unfold Kernel.endHandle at ok
  split at ok
  · contradiction
  · split at ok
    · contradiction
    · dsimp only at ok
      split at ok <;> cases ok <;> exact (h.setObj _ _).emit _

theorem endHandles (h : Before s x a m) {os : List ObjId} {ps : List Pending}
    (ok : Kernel.endHandles m s os = .ok (n, ps)) : Before s x a n := by
  induction os generalizing m ps with
  | nil =>
    simp only [Kernel.endHandles, Except.ok.injEq, Prod.mk.injEq] at ok
    obtain ⟨rfl, _⟩ := ok
    exact h
  | cons o os ih =>
    rw [Kernel.endHandles] at ok
    split at ok
    · contradiction
    · next first =>
      split at ok
      · contradiction
      · next rest =>
        cases ok
        exact ih (h.endHandle first) rest

theorem complete (h : Before s x a m) {os : List ObjId} {ps : List Pending}
    (ok : completeStatement m s os = .ok (n, ps)) : Before s x a n := by
  induction os generalizing m ps with
  | nil =>
    simp only [completeStatement, Except.ok.injEq, Prod.mk.injEq] at ok
    obtain ⟨rfl, _⟩ := ok
    exact h
  | cons o os ih =>
    rw [completeStatement] at ok
    split at ok
    · contradiction
    · next first =>
      split at ok
      · contradiction
      · next rest =>
        cases ok
        exact ih ((h.emit _).endHandle first) rest

theorem close (h : Before s x a m) {hs : List ObjId} {p d : Place} {ps : List Pending}
    (ok : Kernel.close m s hs p d = .ok (n, ps)) : Before s x a n := by
  simp only [Kernel.close] at ok
  split at ok
  · exact ((h.store _).emit _).endHandle ok
  all_goals contradiction

theorem release (h : Before s x a m) {walk : Owned → List ObjId} {p : Place} {ps : List Pending}
    (ok : Kernel.release walk m s p = .ok (n, ps)) : Before s x a n := by
  unfold Kernel.release at ok
  split at ok
  · next value store _ _ =>
    have first : Before s x a (({ m with store } : Machine P).emit s
        [.access { kind := .consume, place := p }]) := (h.store store).emit _
    cases value with
    | ref => cases ok; exact first
    | range => cases ok; exact first
    | owned v =>
      refine Before.endHandles ?_ ok
      split
      · exact first
      · exact first.emit _
  · contradiction

theorem life (h : Before s x a m) {o : ObjId} {r : Option Place} {ps : List Pending}
    (ok : endOfLife m s o r = .ok (n, ps)) : Before s x a n := by
  simp only [endOfLife] at ok
  repeat' split at ok
  all_goals first
    | contradiction
    | (cases ok; exact (h.setObj _ _).emit _)
    | (cases ok; exact (((h.setObj _ _).emit _).store _).emit _)

theorem begins (h : Before s x a m) {o : ObjId} (ok : beginStatement m s o = .ok n) :
    Before s x a n := by
  unfold beginStatement at ok
  split at ok
  · split at ok
    · cases ok
      exact (h.setObj _ _).emit _
    · contradiction
  · contradiction

theorem reduce (h : Before s x a m) {r : StrandReach} {acts : List ActId} {i : Nat} {cl : Cell}
    (ok : reduceCell m s r acts i cl = .ok n) : Before s x a n := by
  unfold reduceCell at ok
  dsimp only at ok
  split at ok
  · split at ok <;> try contradiction
    split at ok <;> try contradiction
    exact (h.emit _).write ok
  · split at ok
    · exact (h.emit _).write ok
    · cases ok
      exact h.emit _

theorem reduces (h : Before s x a m) {r : StrandReach} {acts : List ActId} {cells : List Cell}
    {i : Nat} (ok : reduceCells m s r acts i cells = .ok n) : Before s x a n := by
  induction cells generalizing m i with
  | nil =>
    rw [reduceCells] at ok
    cases ok
    exact h
  | cons cl cells ih =>
    rw [reduceCells] at ok
    split at ok
    · next first => exact ih (h.reduce first) ok
    · contradiction

theorem results (h : Before s x a m) {r : StrandReach} {ids : List StrandId}
    (ok : joinResults m s r ids = .ok n) : Before s x a n := by
  induction ids generalizing m with
  | nil =>
    rw [joinResults] at ok
    cases ok
    exact h
  | cons i ids ih =>
    rw [joinResults] at ok
    split at ok
    · split at ok
      · split at ok
        · next first => exact ih (h.write first) ok
        · contradiction
      · contradiction
      · exact ih h ok
    · exact ih h ok

/-- A strand added after the others leaves the record of `s`. -/
theorem append (h : Before s x a m) (strands : ∃ y, n.strands = m.strands ++ [y])
    (trace : n.trace = m.trace) (origins : n.origins = m.origins) : Before s x a n := by
  obtain ⟨y, strands⟩ := strands
  have counts : ∀ o, n.counts o = m.counts o := fun o => by
    unfold Machine.counts
    rw [origins]
  refine ⟨⟨by rw [trace]; exact h.log, fun o => by rw [counts]; exact h.sites o⟩, ?_⟩
  unfold Machine.strand?
  rw [strands, List.find?_append]
  have here : m.strands.find? (·.id == s) = some x := h.here
  rw [here]
  rfl

theorem launch (o : StrandId) (site : Nat) (cells : List Cell) (r : StrandReach) :
    ∀ (entries : List (P × List (String × Held))) (m : Machine P) (k : Nat), Before s x a m →
      Before s x a (startMembers m s o site cells r k entries).1
  | [], _, _, h => h
  | (entry, args) :: rest, m, k, h => by
    rw [startMembers_cons]
    refine launch o site cells r rest _ (k + 1) ?_
    unfold startNext
    refine Before.emit ?_ _
    unfold startBase
    refine Before.setCounts (append h ?_ ?_ ?_) _ _ (by exact h.sites _)
    · exact ⟨_, rfl⟩
    · rfl
    · rfl

theorem inOrder (o : StrandId) (site : Nat) :
    ∀ (entries : List (P × List (String × Held))) (m : Machine P) (k : Nat), Before s x a m →
      Before s x a (inOrderMembers m o site k entries).1
  | [], _, _, h => h
  | (entry, args) :: rest, m, k, h => by
    rw [inOrderMembers_cons]
    refine inOrder o site rest _ (k + 1) ?_
    unfold inOrderNext
    refine Before.setCounts ?_ o _ ?_
    · exact h.same rfl rfl rfl
    · exact h.sites o

end Before

/-- A control makes its events before it replaces the record. -/
theorem controls {env : Env} {st : Strand P} {f : Frame P} {fs : List (Frame P)} {ctl : Control P}
    {accs : List Access} {eff es : List Effect} (h : Before st.id x a m)
    (ok : applyControl env m st f fs ctl accs eff = .next n es) :
    After st.id x a n := by
  cases ctl <;> simp only [applyControl] at ok
  case goto => cases ok; exact h.set _
  case call => cases ok; exact (((h.store _).emit _).setCounts _ _ (by exact h.sites _)).set _
  case ret results =>
    repeat' split at ok
    all_goals first
      | contradiction
      | (cases ok; exact ((h.ended _).emit _).toAfter)
      | (rename_i hw; cases ok; exact (h.write hw).set _)
      | (cases ok; exact (h.lastReturn _).set _)
      | (cases ok; exact h.set _)
      | (rename_i hw; cases ok; exact (((h.emit _).drop _).writes hw).set _)
      | (rename_i hw; have out := ((h.emit _).drop _).writes hw; cases ok; exact out.set _)
  case tail =>
    repeat' split at ok
    all_goals first
      | contradiction
      | (cases ok; exact (((h.store _).emit _).setCounts _ _ (by exact h.sites _)).set _)
  case start entry args dest next walk =>
    cases ok
    refine Before.set (Before.emit (Before.setCounts (h.append ?_ ?_ ?_) _ _ (by exact h.sites _)) _) _
    · exact ⟨_, rfl⟩
    · rfl
    · rfl
  case join => cases ok; exact h.set _
  case joinOne =>
    split at ok
    · cases ok; exact h.set _
    · contradiction
  case overlap entries cells next =>
    split at ok
    · cases ok
      exact ((Before.launch _ _ _ _ _ _ _
        (h.setCounts _ _ (Nat.le_succ_of_le (h.sites _)))).noteLaunch _ _ _).set _
    · cases ok
      exact (((Before.inOrder _ _ _ _ _
        (h.setCounts _ _ (Nat.le_succ_of_le (h.sites _)))).emit _).noteLaunch _ _ _).set _
  case create =>
    split at ok
    · next made => cases ok; have out := h.create made; exact (out.setCounts _ _ (by exact h.sites _)).set _
    · contradiction
  case share =>
    split at ok
    · next made => cases ok; exact (h.share made).set _
    · contradiction
  case close =>
    split at ok
    · next made => cases ok; exact (h.close made).set _
    · contradiction
  case scopeExit ends rel next =>
    split at ok
    · cases ok
      refine Before.set ?_ _
      split
      · exact h
      · exact h.emit _
    · contradiction
  case atomicBegin =>
    split at ok
    · contradiction
    · split at ok
      · next made => cases ok; exact (h.begins made).set _
      · contradiction
  case atomicEnd =>
    split at ok
    · next made => cases ok; exact (h.complete made).set _
    · contradiction
  case host =>
    split at ok
    · split at ok
      · contradiction
      · cases ok; exact ((h.setCounts _ _ (by exact h.sites _)).emit _).set _
    · split at ok
      · contradiction
      · next first =>
        split at ok
        · next last =>
          cases ok
          exact ((((h.setCounts _ _ (by exact h.sites _)).emit _).writes first).write last).set _
        · contradiction
  case input =>
    split at ok
    · next made => cases ok; exact ((h.write made).setCounts _ _ (by exact h.sites _)).set _
    · contradiction
  case endExecution =>
    split at ok
    · contradiction
    · cases ok; exact (((h.ended _).emit _).setCounts _ _ (by exact h.sites _)).toAfter

/-- A strand's step makes its events as that strand. -/
theorem strandStep [Code C P] {c : C} {env : Env} {es : List Effect}
    (here : a.strand? s = some x) (ok : stepStrand c env a s = .next n es) :
    After s x a n := by
  obtain ⟨live, _, room⟩ := stepStrand_next_shape ok
  have id : x.id = s := StepWalk.found_id here
  subst id
  have h : Before x.id x a a := .start here
  unfold stepStrand at ok
  simp only [live, here, room, Bool.false_eq_true, ↓reduceIte] at ok
  split at ok
  · contradiction
  split at ok
  · next p rest _ =>
    cases p with
    | release q walk =>
      simp only [pendingStep] at ok
      split at ok
      · next made => cases ok; exact (h.release made).set _
      · contradiction
    | endOfLife o r =>
      simp only [pendingStep] at ok
      split at ok
      · next made => cases ok; exact (h.life made).set _
      · contradiction
    | drop act =>
      simp only [pendingStep] at ok
      split at ok
      · contradiction
      · cases ok; exact ((h.emit _).drop _).set _
  · split at ok
    · unfold rowStep at ok
      split at ok
      · contradiction
      · split at ok
        · contradiction
        · next store evs ctl _ =>
          exact controls (st := { x with steps := x.steps + 1 }) (((h.store store).emit _).claims _) ok
    · split at ok
      · contradiction
      · split at ok
        · next first =>
          split at ok
          · next last =>
            cases ok
            exact (((((h.emit _).reduces first).results last).emit _).drops _).set _
          · contradiction
        · contradiction
    · split at ok
      · contradiction
      · split at ok
        · next made => cases ok; exact ((h.emit _).write made).set _
        · contradiction
    · simp only [atomicStep] at ok
      repeat' split at ok
      all_goals first
        | contradiction
        | (cases ok; exact (h.emit _).set _)
        | (cases ok; exact h.set _)

/-- A step makes its events as the strand it concerns, or is the host's
termination, which makes the one event of its end. -/
theorem after [Code C P] {c : C} {env : Env} {src : StepSource} (step : stepAt c env a src = some n) :
    (∃ x, a.strand? src.concerns = some x ∧ After src.concerns x a n) ∨
      (n.origins = a.origins ∧ ∀ e ∈ stepEvents a n, e.strand = [] ∧ ∃ v, e.kind = .hostTermination v) := by
  cases src with
  | strand s =>
    obtain ⟨u, eff, raw⟩ := stepBy_next step
    obtain ⟨_, ⟨x, here, _⟩, _⟩ := stepStrand_next_shape raw
    simp only [stepAt, stepBy, raw] at step
    split at step
    · cases step
      have made := strandStep here raw
      exact .inl ⟨x, here, made.log, made.sites⟩
    · cases step
  | host s =>
    simp only [stepAt] at step
    split at step <;> try contradiction
    unfold produceStep at step
    split at step <;> try contradiction
    next x here =>
    split at step <;> try contradiction
    split at step <;> try contradiction
    dsimp only at step
    split at step <;> try contradiction
    next b made =>
    unfold produce at made
    generalize hpairs : writePairs _ _ _ _ = result at made
    cases result with
    | error => contradiction
    | ok u =>
      change (Except.ok (u.markHost a.trace.size) : Except String (Machine P)) = .ok b at made
      cases made
      cases step
      have done := ((Before.start here).emit _).writes hpairs
      exact .inl ⟨x, here, Ordinary.Emits.mark (u := a) (v := u) done.log, done.sites⟩
  | terminate =>
    simp only [stepAt] at step
    split at step <;> try contradiction
    unfold terminateStep at step
    split at step <;> try contradiction
    next k status _ =>
    split at step <;> try contradiction
    cases step
    refine .inr ⟨rfl, fun e he => ?_⟩
    unfold stepEvents at he
    change e ∈ (if a.record then a.trace.push _ else a.trace).toList.drop a.trace.size at he
    split at he
    · rw [Array.toList_push, ← Array.length_toList, List.drop_left] at he
      cases List.mem_singleton.mp he
      exact ⟨rfl, _, rfl⟩
    · rw [← Array.length_toList, List.drop_length] at he
      cases he

/-- Every event of a step is made by the strand the step concerns at its
running origin, or is the host's termination, which is no access. -/
theorem source [Code C P] {c : C} {env : Env} {src : StepSource}
    (step : stepAt c env a src = some n) {e : Event} (he : e ∈ stepEvents a n) :
    (e.strand = src.concerns ∧ e.origin = a.originOf src.concerns ∧
        ∃ x, a.strand? src.concerns = some x) ∨
      (e.strand = [] ∧ ∃ v, e.kind = .hostTermination v) := by
  rcases after step with ⟨x, here, made⟩ | ⟨_, only⟩
  · have org : a.originOf src.concerns = x.origin := by simp [Machine.originOf, here]
    have own := made.log.events he
    exact .inl ⟨own.1, own.2.1.trans org.symm, x, here⟩
  · exact .inr (only e he)

/-- A step leaves each origin at least the overlap sites it counted. -/
theorem sites [Code C P] {c : C} {env : Env} {src : StepSource}
    (step : stepAt c env a src = some n) (o : StrandId) : (a.counts o).sites ≤ (n.counts o).sites := by
  rcases after step with ⟨_, _, made⟩ | ⟨same, _⟩
  · exact made.sites o
  · unfold Machine.counts
    rw [same]
    exact Nat.le_refl _

end StepEvents
end Kernel
