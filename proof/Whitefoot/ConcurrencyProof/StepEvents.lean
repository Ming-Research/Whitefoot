module

public import Whitefoot.ConcurrencyProof.JoinWrites
public import Whitefoot.ConcurrencyProof.MemberOrdinaryStep
public import Whitefoot.OwnProofs.RowNext

/-! # The source of a step's events and the sites it passes (#830)

Each event of a step is made by the strand the step concerns, at the origin
that strand's running activation has before the step. A step emits all its
events before it replaces the record of its strand. The host's termination
names the root context and makes no access. Only retirement can rewind a private site count. An event that a statement takes effect or completes, or
that the execution ends, tells the mode, the held object or the kind of the
strand that makes it (`fitting`).

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine.
-/

@[expose] public section


namespace Kernel
namespace StepEvents

variable {C P : Type} {s : StrandId} {x : Strand P} {a m n : Machine P}

/-- What an event says of the record `x` that strand `s` had before the step
that makes it: an atomic statement takes effect where `x` has begun one that
names the object, one completes where `x` holds its object, no member but the root ends
the execution, and only the host terminates it. -/
def Fits (s : StrandId) (x : Strand P) : EvKind → Prop
  | .atomicEffect o _ =>
    (∃ t h seen next, x.mode = .atomic t h seen next ∧ o ∈ h.held t) ∨
    ∃ g, x.attempt = some g ∧ x.holding = g.header.held g.target ∧ o ∈ x.holding
  | .atomicEnd o => o ∈ x.holding
  | .ended => s = [] ∨ x.member = false
  | .hostTermination _ => False
  | _ => True

namespace Fits

theorem one {k : EvKind} (h : Fits s x k) : ∀ k' ∈ [k], Fits s x k' := by
  intro k' hk
  rw [List.mem_singleton.mp hk]
  exact h

theorem rows (evs : List RowEvent) : ∀ k ∈ evs.map RowEvent.toEvKind, Fits s x k := by
  intro k hk
  obtain ⟨e, _, rfl⟩ := List.mem_map.mp hk
  cases e <;> trivial

theorem stamped (w : WindowStamp) (evs : List RowEvent) : ∀ k ∈ w.kinds evs, Fits s x k := by
  intro k hk
  rcases List.mem_append.mp hk with row | last
  · obtain ⟨e, _, rfl⟩ := List.mem_map.mp row
    cases e <;> trivial
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp last
    trivial

theorem binds (act : ActId) (args : List (String × Held)) : ∀ k ∈ bindEvents act args, Fits s x k := by
  intro k hk
  obtain ⟨_, _, h⟩ := List.mem_filterMap.mp hk
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h
  trivial

theorem exit (m : Machine P) (act : ActId) : ∀ k ∈ activationEnd m act, Fits s x k := by
  intro k hk
  obtain ⟨_, rfl⟩ := activationEnd_scope hk
  trivial

theorem exits (m : Machine P) (acts : List ActId) : ∀ k ∈ acts.flatMap (activationEnd m), Fits s x k := by
  intro k hk
  obtain ⟨act, _, h⟩ := List.mem_flatMap.mp hk
  exact exit m act k h

theorem mapped {α : Type} {f : α → EvKind} (l : List α) (h : ∀ y, Fits s x (f y)) :
    ∀ k ∈ l.map f, Fits s x k := by
  intro k hk
  obtain ⟨y, _, rfl⟩ := List.mem_map.mp hk
  exact h y

theorem cons {k : EvKind} {ks : List EvKind} (h : Fits s x k) (hs : ∀ k ∈ ks, Fits s x k) :
    ∀ k' ∈ k :: ks, Fits s x k' := by
  intro k' hk
  rcases List.mem_cons.mp hk with rfl | rest
  · exact h
  · exact hs k' rest

theorem point {t : ObjId} {h : Atomic} {seen : List (Held × Nat)} {next : P} {reads : List Access}
    (mode : x.mode = .atomic t h seen next) :
    ∀ k ∈ h.effects t ++ reads.map EvKind.access, Fits s x k := by
  intro k hk
  rcases List.mem_append.mp hk with hk | hk
  · obtain ⟨o, named, _, rfl⟩ := Atomic.effects_of hk
    exact .inl ⟨t, h, seen, next, mode, named⟩
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hk
    trivial

theorem completes {o : ObjId} (held : o ∈ x.holding) : Fits s x (.atomicEnd o) := held

theorem ends (alone : s = [] ∨ x.member = false) : Fits s x .ended := alone

end Fits

/-- The events of an operation that is no point, completion or end. -/
syntax "fits" : tactic

macro_rules
  | `(tactic| fits) => `(tactic| first
  | (refine Fits.one ?_; trivial)
  | exact Fits.binds _ _
  | exact Fits.exit _ _
  | exact Fits.exits _ _
  | (refine Fits.mapped _ ?_; intro _; trivial)
  | exact Fits.rows _
  | (refine Fits.cons ?_ ?_; trivial; fits))

/-- Every event since `a` is strand `s`'s at the origin of its record `x`,
and says of that record what is so (`Fits`). -/
def Made (s : StrandId) (x : Strand P) (l r : Array Event) : Prop :=
  ∃ more, r.toList = l.toList ++ more ∧ ∀ e ∈ more, e.strand = s ∧ e.origin = x.origin ∧ Fits s x e.kind

namespace Made

variable {l r t : Array Event}

theorem refl : Made s x l l := ⟨[], (List.append_nil _).symm, by simp⟩

theorem trans (h : Made s x l r) (g : Made s x r t) : Made s x l t := by
  obtain ⟨a, ha, ea⟩ := h
  obtain ⟨b, hb, eb⟩ := g
  exact ⟨a ++ b, by rw [hb, ha, List.append_assoc],
    fun e he => (List.mem_append.mp he).elim (ea e) (eb e)⟩

theorem events (made : Made s x a.trace n.trace) {e : Event} (he : e ∈ stepEvents a n) :
    e.strand = s ∧ e.origin = x.origin ∧ Fits s x e.kind := by
  obtain ⟨more, eq, ok⟩ := made
  apply ok
  unfold stepEvents at he
  rw [eq, ← Array.length_toList, List.drop_left] at he
  exact he

/-- Marking the host's events changes neither their strands, their origins
nor their kinds. -/
theorem mark (made : Made s x a.trace n.trace) : Made s x a.trace (n.markHost a.trace.size).trace := by
  obtain ⟨more, eq, ok⟩ := made
  refine ⟨more.map fun e => { e with byHost := true }, Machine.markHost_append eq, ?_⟩
  intro e he
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp he
  exact ok y hy

end Made

/-- What a step of `s` whose record was `x` leaves of the machine `a`: the
events are its own, and any rollback follows the saved attempt. -/
structure After (s : StrandId) (x : Strand P) (a m : Machine P) : Prop where
  log : Made s x a.trace m.trace
  sites : ∀ o, (a.counts o).sites ≤ (m.counts o).sites ∨
    ∃ g, x.attempt = some g ∧
      ((g.child o = true ∧ m.counts o = {}) ∨ (o = g.origin ∧ m.counts o = g.base))

structure Growing (s : StrandId) (x : Strand P) (a m : Machine P) : Prop where
  log : Made s x a.trace m.trace
  sites : ∀ o, (a.counts o).sites ≤ (m.counts o).sites

/-- A machine a step of `s` builds from `a` before it replaces the record `x`
of `s`. -/
structure Before (s : StrandId) (x : Strand P) (a m : Machine P) : Prop extends Growing s x a m where
  here : m.strand? s = some x

namespace Before

theorem toAfter (h : Before s x a m) : After s x a m :=
  ⟨h.log, fun o => .inl (h.sites o)⟩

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

theorem emit (h : Before s x a m) (ks : List EvKind) (ok : ∀ k ∈ ks, Fits s x k := by fits) :
    Before s x a (m.emit s ks) := by
  have org : m.originOf s = x.origin := by simp [Machine.originOf, h.here]
  have more : Made s x m.trace (m.emit s ks).trace := by
    unfold Machine.emit
    split
    · refine ⟨ks.map (fun k => ({ strand := s, kind := k, origin := m.originOf s } : Event)), by simp, ?_⟩
      intro e he
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp he
      exact ⟨rfl, org, ok k hk⟩
    · exact .refl
  have counts : ∀ o, (m.emit s ks).counts o = m.counts o := fun o => by
    unfold Machine.counts
    rw [Machine.emit_origins]
  refine ⟨⟨h.log.trans more, fun o => by rw [counts]; exact h.sites o⟩, ?_⟩
  unfold Machine.strand?
  rw [Machine.emit_strands]
  exact h.here

theorem store (h : Before s x a m) (t : Store) : Before s x a { m with store := t } :=
  h.same rfl rfl rfl

theorem ended (h : Before s x a m) (v : Option (List Held)) : Before s x a { m with ended := v } :=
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
theorem set (h : Before s x a m) (st : Strand P) : After s x a (m.setStrand st) := ⟨h.log, fun o => .inl (h.sites o)⟩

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
    (held : ∀ o ∈ os, o ∈ x.holding) (ok : completeStatement m s os = .ok (n, ps)) : Before s x a n := by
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
        exact ih ((h.emit _ (Fits.one (Fits.completes (held o List.mem_cons_self)))).endHandle first)
          (fun o' mem => held o' (List.mem_cons_of_mem _ mem)) rest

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

theorem beginAll (h : Before s x a m) {os : List ObjId} (ok : beginStatements m s os = .ok n) : Before s x a n :=
  beginStatements_keeps (R := Before s x a) (fun _ kept one => kept.begins one) h ok

theorem reduce (h : Before s x a m) {r : StrandReach} {acts : List ActId} {cl : CellPart}
    (ok : reduceCell m s r acts cl = .ok n) : Before s x a n := by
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
    {i : Nat} (ok : reduceCells m s r acts i cells = .ok n) : Before s x a n :=
  reduceCells_keeps (R := Before s x a) ok (fun ks reads => h.emit ks fun k mem => by
    obtain ⟨_, _, _, rfl⟩ := reads k mem
    trivial) (fun _ _ _ _ g first => g.reduce first)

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
    refine Before.emit ?_ _ (Fits.cons (by trivial) (Fits.binds _ _))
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

theorem resumed {st : Strand P} {order : List StrandId} {eff es : List Effect}
    {ds : List Place} (ok : resumeCaller order eff m st ds = .next n es)
    (h : Before st.id x a m) (attempt : st.attempt = x.attempt)
    (holds : st.holding = x.holding) : After st.id x a n := by
  unfold resumeCaller at ok
  split at ok
  · rename_i g found
    split at ok
    · split at ok
      · rename_i held
        have reserved : x.holding = g.header.held g.target := holds.symm.trans (eq_of_beq held)
        have saved := attempt.symm.trans found
        unfold finishGuard at ok
        split at ok
        · cases ok
        · rename_i answer reads _
          have cleared := (h.store (m.store.setRoot g.result none)).emit (g.resultEvents reads) (by
            intro k hk
            rcases List.mem_append.mp hk with read | tail
            · obtain ⟨_, _, rfl⟩ := List.mem_map.mp read
              trivial
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at tail
              rcases tail with rfl | rfl <;> trivial)
          simp only [settleGuard] at ok
          split at ok
          · cases ok
            refine (cleared.emit (g.header.effects g.target) ?_).set _
            intro k hk
            obtain ⟨o, named, _, rfl⟩ := Atomic.effects_of hk
            exact .inr ⟨g, saved, reserved, reserved.symm ▸ named⟩
          · split at ok
            · cases ok
              refine ⟨cleared.log, fun o => ?_⟩
              let u := ({ m with store := m.store.setRoot g.result none } : Machine P).emit
                st.id (g.resultEvents reads)
              change (a.counts o).sites ≤ ((g.retire u).counts o).sites ∨ _
              have eq := StepWalk.counts_retire g u o
              by_cases child : g.child o = true
              · exact .inr ⟨g, saved, .inl ⟨child, eq.trans (ite_eq_left child)⟩⟩
              by_cases same : o = g.origin
              · exact .inr ⟨g, saved, .inr ⟨same, eq.trans (by rw [ite_eq_right child, ite_eq_left same])⟩⟩
              left
              rw [eq, ite_eq_right child, ite_eq_right same]
              exact cleared.sites o
            · cases ok
      · cases ok
    · cases ok; exact h.set _
  · cases ok; exact h.set _

end Before

/-- A control makes its events before it replaces the record. -/
theorem controls {env : Env} {st : Strand P} {f : Frame P} {fs : List (Frame P)} {ctl : Control P}
    {accs : List Access} {eff es : List Effect} (h : Before st.id x a m)
    (holds : st.holding = x.holding) (member : st.member = x.member) (attempt : st.attempt = x.attempt)
    (ok : applyControl env m st f fs ctl accs eff = .next n es) :
    After st.id x a n := by
  cases ctl <;> simp only [applyControl] at ok
  case goto => cases ok; exact h.set _
  case call => cases ok; exact (((h.store _).emit _).setCounts _ _ (by exact h.sites _)).set _
  case ret results =>
    repeat' split at ok
    all_goals first
      | contradiction
      | (rename_i alone
         cases ok
         exact ((h.ended _).emit _ (Fits.one
           (Fits.ends (Or.inl (by simpa using (Bool.and_eq_true_iff.mp alone).1))))).toAfter)
      | (rename_i hw; cases ok; exact (h.write hw).set _)
      | (cases ok; exact (h.lastReturn _).set _)
      | (cases ok; exact h.set _)
      | (rename_i hw; cases ok; exact (((h.emit _).drop _).writes hw).set _)
      | (rename_i hw
         have resumed := Before.resumed (x := x) (a := a) ok
         exact resumed (((h.emit _).drop _).writes hw) attempt holds)
  case tail =>
    repeat' split at ok
    all_goals first
      | contradiction
      | (cases ok; exact (((h.store _).emit _).setCounts _ _ (by exact h.sites _)).set _)
  case start entry args dest next walk =>
    cases ok
    refine Before.set (Before.emit (Before.setCounts (h.append ?_ ?_ ?_) _ _ (by exact h.sites _)) _
      (Fits.cons (by trivial) (Fits.binds _ _))) _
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
      refine Before.set (Before.noteLaunch (Before.emit
        (Before.inOrder _ _ _ _ _ (h.setCounts _ _ (Nat.le_succ_of_le (h.sites _)))) _ fun k hk => ?_) _ _ _) _
      obtain ⟨⟨g, _, args⟩, _, bound⟩ := List.mem_flatMap.mp hk
      exact Fits.binds _ _ k bound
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
      · next made => cases ok; exact (h.beginAll made).set _
      · contradiction
  case atomicEnd =>
    split at ok
    · next made => cases ok; exact (h.complete (fun _ mem => holds ▸ mem) made).set _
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
    · next alone =>
      cases ok
      refine (Before.setCounts (Before.emit (h.ended _) _ (Fits.cons (by trivial)
        (Fits.one (Fits.ends (Or.inr ?_))))) _ _
        (by exact h.sites _)).toAfter
      rw [← member]
      simpa using alone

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
          exact controls (st := windowStrand { x with steps := x.steps + 1 } _ ctl _)
            (((h.store store).emit _ (Fits.stamped _ _)).claims _) rfl rfl rfl ok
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
    · next mode =>
      simp only [atomicStep] at ok
      repeat' split at ok
      all_goals first
        | contradiction
        | (cases ok; exact (h.emit _).set _)
        | (cases ok; exact (h.emit _ (Fits.point mode)).set _)
        | (cases ok; exact h.set _)

/-- A step makes its events as the strand it concerns, or is the host's
termination, which makes the one event of its end. -/
theorem after [Code C P] {c : C} {env : Env} {src : StepSource} (step : stepAt c env a src = some n) :
    (∃ x, a.strand? src.concerns = some x ∧ After src.concerns x a n) ∨
      (src = .terminate ∧ n.origins = a.origins ∧ ∀ e ∈ stepEvents a n, e.strand = [] ∧ ∃ v, e.kind = .hostTermination v) := by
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
      exact .inl ⟨x, here, Made.mark (a := a) (n := u) done.log, fun o => .inl (done.sites o)⟩
  | terminate =>
    simp only [stepAt] at step
    split at step <;> try contradiction
    unfold terminateStep at step
    split at step <;> try contradiction
    next k status _ =>
    split at step <;> try contradiction
    cases step
    refine .inr ⟨rfl, rfl, fun e he => ?_⟩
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
  rcases after step with ⟨x, here, made⟩ | ⟨_, _, only⟩
  · have org : a.originOf src.concerns = x.origin := by simp [Machine.originOf, here]
    have own := made.log.events he
    exact .inl ⟨own.1, own.2.1.trans org.symm, x, here⟩
  · exact .inr (only e he)

/-- What an event of a step says of the record its strand had before
(`Fits`). -/
theorem fitting [Code C P] {c : C} {env : Env} {src : StepSource}
    (strand : src ≠ .terminate) (step : stepAt c env a src = some n)
    (here : a.strand? src.concerns = some x)
    {e : Event} (he : e ∈ stepEvents a n) : Fits src.concerns x e.kind := by
  rcases after step with ⟨y, look, made⟩ | ⟨host, _⟩
  · cases Option.some.inj (here.symm.trans look)
    exact (made.log.events he).2.2
  · exact absurd host strand

/-- A falling count identifies the retired attempt and the restored count. -/
theorem sites [Code C P] {c : C} {env : Env} {src : StepSource}
    (step : stepAt c env a src = some n) (o : StrandId) :
    (a.counts o).sites ≤ (n.counts o).sites ∨
    ∃ x g, a.strand? src.concerns = some x ∧ x.attempt = some g ∧
      ((g.child o = true ∧ n.counts o = {}) ∨ (o = g.origin ∧ n.counts o = g.base)) := by
  rcases after step with ⟨x, here, made⟩ | ⟨_, same, _⟩
  · rcases made.sites o with more | ⟨g, saved, reset⟩
    · exact .inl more
    · exact .inr ⟨x, g, here, saved, reset⟩
  · left
    unfold Machine.counts
    rw [same]
    exact Nat.le_refl _

end StepEvents
end Kernel
