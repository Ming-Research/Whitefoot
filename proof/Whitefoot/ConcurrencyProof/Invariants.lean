import Whitefoot.ConcurrencyLemmas
import Whitefoot.ConcurrencyProof.HeldLive
import Whitefoot.ConcurrencyProof.JoinLaunch
import Whitefoot.ConcurrencyProof.MemberOrdinaryControl
import Whitefoot.ConcurrencyProof.MemberRestrict
import Whitefoot.SafetyMachine

/-!
# Block I of part L12's proofs (#827)

Proves this part's invariants, `MembersJoinedByStarter`,
`HolderPrefixesMembers`, `ReferencesStayInContext` and `HeldObjectsLive`, at
every machine an execution reaches.

The first two follow from the links between members and starters (`Tree`): a
member that has not completed has a starter that waits to join it, whose id is
shorter and prefixes its own, and whose reach it copied. A step keeps the
links, since a strand waiting at a join of an unfinished strand cannot step
(`starterKept`) and every other record keeps what its strand was started with
(`HeldLive.Records`). An object a member reaches is then held along a chain of
starters, which ends because their ids get shorter.

References stay in context by the ordinary run's invariant
(`Ordinary.stateAlong`) at a machine that has not ended. The step that ends an
execution is the host's termination or a row's (`endsOnlyByItsSource`); it
changes no strand, and the store it leaves is its machine's or that row's
(`EndKeeps`), so the facts at the machine before carry over.

`HeldObjectsLive` is `HeldLive.All.passed` at the machine reached.
-/

namespace Kernel
namespace Invariants

variable {C P : Type} [Code C P] {c : C} {env : Env} {m u u' : Machine P}

/-! ## Members and their starters -/

/-- Unfinished strand `st` has the starter `p` in `u`: `p` waits to join it
and has not completed, `st` copied its reach, and its id is a proper prefix of
`st`'s. -/
structure Link (u : Machine P) (st p : Strand P) : Prop where
  look : u.strand? st.starter = some p
  active : p.completed = false
  pending : p.pending = []
  joins : p.mode.joins st.id = true
  within : st.within = p.reach.holding
  readOnly : st.withinReadOnly = p.reach.readOnly
  redirect : p.reach.redirect <:+ st.redirect
  pre : st.starter <+: st.id
  shorter : st.starter.length < st.id.length

/-- Every unfinished member has its starter, and a strand that is no member
reaches nothing through one. -/
def Tree (u : Machine P) : Prop :=
  ∀ st ∈ u.strands, (st.member = false → st.within = []) ∧
    (st.member = true → st.completed = false → ∃ p, Link u st p)

/-- A step keeps the record of a strand that waits to join an unfinished one:
its own step needs the join complete, the host's production needs a strand
waiting for the host, and no other step changes it. -/
theorem starterKept {src : StepSource} {st p : Strand P} {i : StrandId}
    (inv : FrameStep.Inv u) (step : stepAt c env u src = some u')
    (child : u.strand? st.id = some st) (unfinished : st.completed = false)
    (look : u.strand? i = some p) (pending : p.pending = []) (joins : p.mode.joins st.id = true) :
    u'.strand? i = some p := by
  have other (ne : i ≠ src.concerns) : u'.strand? i = some p := by
    refine Classical.byContradiction fun changed => ?_
    have new := ((FrameStep.stepAt_rel inv step).strands i ne
      (fun same => changed (same.trans look))).1
    rw [look] at new
    cases new
  have waits : ∃ ids cells next, p.mode = .joining ids cells next ∧ st.id ∈ ids := by
    cases mode : p.mode with
    | joining ids cells next =>
      rw [mode] at joins
      exact ⟨ids, cells, next, rfl, List.contains_iff_mem.mp joins⟩
    | _ => rw [mode] at joins; cases joins
  obtain ⟨ids, cells, next, mode, mem⟩ := waits
  cases src with
  | terminate =>
    have same := HeldLive.terminateStrands step
    unfold Machine.strand? at look ⊢
    rw [same]
    exact look
  | strand s =>
    by_cases eq : i = s
    · subst eq
      exfalso
      obtain ⟨_, _, raw⟩ := stepBy_next (show stepBy c env u i = some u' from step)
      obtain ⟨running, ⟨a, found, active⟩, fuel⟩ := stepStrand_next_shape raw
      cases Option.some.inj (found.symm.trans look)
      cases wait : waitingAtJoin u ids with
      | none => exact Ordinary.notActive wait mem ⟨st, child, unfinished⟩
      | some j => simp [stepStrand, running, look, active, fuel, pending, mode, wait] at raw
    · exact other eq
  | host s =>
    by_cases eq : i = s
    · subst eq
      exfalso
      simp only [stepAt] at step
      split at step <;> try contradiction
      unfold produceStep at step
      simp [look, mode] at step
    · exact other eq

theorem Tree.initial (c : C) : Tree (Machine.start c : Machine P) := by
  intro st mem
  cases List.mem_singleton.mp mem
  exact ⟨fun _ => rfl, fun member => by cases member⟩

theorem Tree.step {src : StepSource} (tree : Tree u) (reach : Reaches c env (Machine.start c) u)
    (step : stepAt c env u src = some u') : Tree u' := by
  have inv := FrameStep.inv_reaches reach (FrameStep.inv_start c)
  have valid := Launch.reachedValid reach
  have nodup := strandIds_nodup reach
  -- The link of an unfinished strand of `u` holds of its new record too.
  have old {st X : Strand P} (mem : st ∈ u.strands) (unfinished : st.completed = false)
      (same : HeldLive.Same st X) (link : ∃ p, Link u st p) : ∃ p, Link u' X p := by
    obtain ⟨p, link⟩ := link
    refine ⟨p, ?_, link.active, link.pending, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [same.starter]
      exact starterKept inv step (strand?_of_nodup nodup mem) unfinished link.look link.pending
        link.joins
    · rw [same.id]; exact link.joins
    · rw [same.within]; exact link.within
    · rw [same.readOnly]; exact link.readOnly
    · rw [same.redirect]; exact link.redirect
    · rw [same.starter, same.id]; exact link.pre
    · rw [same.starter, same.id]; exact link.shorter
  have kept (st : Strand P) (mem : st ∈ u.strands) : (st.member = false → st.within = []) ∧
      (st.member = true → st.completed = false → ∃ p, Link u' st p) :=
    ⟨(tree st mem).1, fun member unfinished =>
      old mem unfinished (.refl st) ((tree st mem).2 member unfinished)⟩
  intro st mem
  rcases HeldLive.stepRecords step with ⟨x, X, look, active, next, follows, all⟩ | same
  · have xmem : x ∈ u.strands := List.mem_of_find?_eq_some look
    rcases all st mem with was | rfl | born
    · exact kept st was
    · have same := follows.same
      refine ⟨fun outer => ?_, fun member _ => ?_⟩
      · rw [same.within]
        exact (tree x xmem).1 (same.member.symm.trans outer)
      · exact old xmem active same ((tree x xmem).2 (same.member.symm.trans member) active)
    · refine ⟨born.outer, fun member _ => ?_⟩
      obtain ⟨starter, unfinished, pending, joins, within, readOnly, redirect⟩ := born.starter member
      obtain ⟨n, id⟩ := born.child
      have above : x.id <+: x.origin := by
        unfold Strand.origin
        split
        · rename_i f _ frames
          exact ((valid.strands x xmem).2 f (by rw [frames]; exact List.mem_cons_self)).2
        · exact Ordinary.prefixSelf _
      have here : st.starter = x.id := starter.trans follows.same.id
      refine ⟨X, ?_, unfinished, pending, joins, within, readOnly, redirect, ?_, ?_⟩
      · rw [here, Ordinary.idOf look]
        exact next
      · rw [here, id]
        exact ov_prefix_trans above ⟨_, rfl⟩
      · rw [here, id]
        have := above.length_le
        simp
        omega
  · exact kept st (same ▸ mem)

theorem Tree.reached (reach : Reaches c env (Machine.start c) m) : Tree m :=
  reaches_invariant (Q := Tree) (.initial c) (fun _ _ _ before tree step => tree.step before step) reach

/-- Along the chain of starters, an object an unfinished strand reaches is held
by one whose id prefixes the strand's. -/
theorem Tree.holder (tree : Tree u) : ∀ (n : Nat) (st : Strand P), st.id.length < n → st ∈ u.strands →
    st.completed = false → ∀ o ∈ st.reach.holding, ∃ z ∈ u.strands, o ∈ z.holding ∧ z.id <+: st.id
  | 0, _, short => by omega
  | n + 1, st, short => by
    intro mem unfinished o held
    unfold Strand.reach at held
    split at held
    · cases member : st.member with
      | false =>
        rw [show st.within = [] from (tree st mem).1 member] at held
        cases held
      | true =>
        obtain ⟨p, link⟩ := (tree st mem).2 member unfinished
        have id : p.id = st.starter := Ordinary.idOf link.look
        have shorter := link.shorter
        have through : o ∈ p.reach.holding := link.within ▸ held
        obtain ⟨z, hz, own, pre⟩ := Tree.holder tree n p (by rw [id]; omega)
          (List.mem_of_find?_eq_some link.look) link.active o through
        exact ⟨z, hz, own, ov_prefix_trans pre (id ▸ link.pre)⟩
    · exact ⟨st, mem, held, Ordinary.prefixSelf _⟩

/-! ## References at an ended machine -/

/-- A reached machine is the first one or is left by a last step. -/
theorem lastStep {a : Machine P} (path : Reaches c env a m) :
    m = a ∨ ∃ u src, Reaches c env a u ∧ stepAt c env u src = some m := by
  induction path with
  | refl => exact .inl rfl
  | step a b d src first _ ih =>
    rcases ih with rfl | ⟨u, src', reach, last⟩
    · exact .inr ⟨a, src, .refl _, first⟩
    · exact .inr ⟨u, src', .step _ _ _ _ first reach, last⟩

/-- What the step that ends an execution leaves of the machine `u` it is taken
from: every strand, and the store or what a row of a running strand made of
it. -/
def EndKeeps (c : C) (env : Env) (u m : Machine P) : Prop :=
  m.strands = u.strands ∧ (m.store = u.store ∨
    ∃ (st : Strand P) (f : Frame P) (fs : List (Frame P)) (evs : List RowEvent) (ctl : Control P),
      stepBy c env u st.id = some m ∧ u.strand? st.id = some st ∧ st.pending = [] ∧ st.mode = .run ∧
      st.frames = f :: fs ∧
      execRow st.reach (Code.rowAt c f.point f.act) u.store [] = .ok m.store evs ctl)

theorem endKeeps {src : StepSource} (step : stepAt c env u src = some m) (running : u.ended = none)
    (ended : m.ended ≠ none) : EndKeeps c env u m := by
  rcases endsOnlyByItsSource C P c env u m src step running ended with
    rfl | ⟨s, fs, ctl, rfl, ⟨st, f, store, evs, look, pending, mode, frames, exec⟩, how⟩
  · refine ⟨HeldLive.terminateStrands step, .inl ?_⟩
    simp only [stepAt] at step
    split at step <;> try contradiction
    unfold terminateStep at step
    split at step <;> try contradiction
    split at step <;> try contradiction
    cases step
    rfl
  · have id := Ordinary.idOf look
    obtain ⟨store', evs', ctl', m₂, e, exec', control, eq⟩ :=
      ReplaySteps.rowNext (show stepBy c env u s = some m from step) look pending mode frames
    rw [exec] at exec'
    cases exec'
    suffices kept : m₂.strands = u.strands ∧ m₂.store = store by
      have stored : m.store = store := by rw [eq]; exact kept.2
      refine ⟨by rw [eq]; exact kept.1, .inr ⟨st, f, fs, evs, ctl, by rw [id]; exact step,
        by rw [id]; exact look, pending, mode, frames, by rw [stored]; exact exec⟩⟩
    have strands := ReplaySteps.rowMachine_strands u st.id store evs
    have stores := ReplaySteps.rowMachine_store u st.id store evs
    rcases how with ⟨root, rfl, results, rfl⟩ | ⟨fn, args, status, rfl⟩
    · have empty : st.id = [] := id.trans root
      simp only [applyControl, empty, List.isEmpty_nil, Bool.and_self, ↓reduceIte] at control
      split at control
      · cases control
      · cases control
        rw [Machine.emit_strands, Machine.emit_store]
        rw [empty] at strands stores
        exact ⟨strands, stores⟩
    · simp only [applyControl] at control
      split at control
      · cases control
      · cases control
        refine ⟨?_, ?_⟩
        · rw [Strands.setCounts_strands, Machine.emit_strands]
          exact strands
        · show (Machine.emit _ _ _).store = store
          rw [Machine.emit_store]
          exact stores

/-- An execution that has ended was left by a step of a machine that had not. -/
theorem endedBy (reach : Reaches c env (Machine.start c) m) (ended : m.ended ≠ none) :
    ∃ u src, Reaches c env (Machine.start c) u ∧ stepAt c env u src = some m ∧ u.ended = none := by
  rcases lastStep reach with rfl | ⟨u, src, before, last⟩
  · exact (ended rfl).elim
  · refine ⟨u, src, before, last, ?_⟩
    cases was : u.ended with
    | none => rfl
    | some w =>
      rw [endedTakesNoStep C P c env u src (by rw [was]; rfl)] at last
      cases last

/-- The step that ends an execution makes accesses only in its row, each at a
place on its strand's side of each context boundary. -/
theorem endEvents {src : StepSource} {r : Machine P} (before : Reaches c env (Machine.start c) u)
    (step : stepAt c env u src = some m) (running : u.ended = none) (ended : m.ended ≠ none)
    (state : Ordinary.State r u) (rows : RowsStayLocalIn c env m) :
    ∀ e ∈ m.trace.toList, e ∈ u.trace.toList ∨
      ∀ a, e.kind = .access a → Ordinary.Local r e.strand a.place := by
  intro e he
  rcases endsOnlyByItsSource C P c env u m src step running ended with
    rfl | ⟨s, fs, ctl, rfl, ⟨st, f, store, evs, look, pending, mode, frames, exec⟩, how⟩
  · simp only [stepAt] at step
    split at step <;> try contradiction
    unfold terminateStep at step
    split at step <;> try contradiction
    split at step <;> try contradiction
    cases step
    simp only [commit] at he
    split at he
    · rw [Array.toList_push] at he
      rcases List.mem_append.mp he with old | new
      · exact .inl old
      · cases List.mem_singleton.mp new
        exact .inr (fun a kind => by cases kind)
    · exact .inl he
  · have id := Ordinary.idOf look
    have tail (n : Machine P) (y : StrandId) (ks : List EvKind)
        (quiet : ∀ k ∈ ks, Ordinary.Checks (fun _ => False) k) :
        ∀ d ∈ (n.emit y ks).trace.toList, d ∈ n.trace.toList ∨
          ∀ a, d.kind = .access a → Ordinary.Local r d.strand a.place := by
      intro d hd
      obtain ⟨more, eq, events⟩ := Ordinary.Emits.emit n y ks quiet
      rw [eq] at hd
      rcases List.mem_append.mp hd with old | new
      · exact .inl old
      · right
        intro a kind
        have none := (events d new).2.2
        rw [kind] at none
        exact False.elim none
    have fromRow : ∀ d ∈ (ReplaySteps.rowMachine u st.id store evs).trace.toList,
        d ∈ u.trace.toList ∨ ∀ a, d.kind = .access a → Ordinary.Local r d.strand a.place := by
      have mem := List.mem_of_find?_eq_some look
      have ok := state.strands st mem
      have frame := ok.frames f (by rw [frames]; exact List.mem_cons_self)
      have taken : StepTaken c env m u st.id := ⟨before, m, by rw [id]; exact step, .refl _⟩
      have sources := rows.1 u st f fs store evs ctl taken mem mode pending frames exec
      have named := Ordinary.RowLocal.ofSources sources state.refs
        (by rw [frame.act]; exact frame.same) ok.copies
      obtain ⟨more, eq, events⟩ := (Ordinary.Built.row state.refs named exec).log
      intro d hd
      have grown : (ReplaySteps.rowMachine u st.id store evs).trace.toList =
        u.trace.toList ++ more := eq
      rw [grown] at hd
      rcases List.mem_append.mp hd with old | new
      · exact .inl old
      · right
        intro a kind
        obtain ⟨strand, _, within⟩ := events d new
        rw [kind] at within
        rw [strand]
        exact within.1
    obtain ⟨store', evs', ctl', m₂, effs, exec', control, eq⟩ :=
      ReplaySteps.rowNext (show stepBy c env u s = some m from step) look pending mode frames
    rw [exec] at exec'
    cases exec'
    have here : e ∈ m₂.trace.toList := by
      rw [eq] at he
      exact he
    rcases how with ⟨root, rfl, results, rfl⟩ | ⟨fn, args, status, rfl⟩
    · have empty : st.id = [] := id.trans root
      simp only [applyControl, empty, List.isEmpty_nil, Bool.and_self, ↓reduceIte] at control
      rw [empty] at fromRow
      split at control
      · cases control
      · cases control
        rcases tail _ _ _ (by simp [Ordinary.Checks]) e here with row | quiet
        · exact fromRow e row
        · exact .inr quiet
    · simp only [applyControl] at control
      split at control
      · cases control
      · cases control
        have here : e ∈ (Machine.emit _ _ _).trace.toList := here
        rcases tail _ _ _ (by simp [Ordinary.Checks]) e here with row | quiet
        · exact fromRow e row
        · exact .inr quiet

/-- Every reference and every frame of a machine that some machine `r` with
the same strands compares stays in its context. -/
theorem stays {r : Machine P} (strands : m.strands = r.strands) (refs : Ordinary.Refs r m.store)
    (ok : ∀ st ∈ r.strands, Ordinary.StrandOK r st) (x : StrandId) (context : IsContext m x) :
    (∀ (a : ActId) (name : String) (h : Held), m.store.root? (.binding a name) = some h →
      ∀ t ∈ h.places, ∀ (a' : ActId) (name' : String), t.root = .binding a' name' →
        (x <+: a.1 ↔ x <+: a'.1)) ∧
    ∀ st ∈ m.strands, ∀ f ∈ st.frames, ∀ d ∈ f.dests,
      ∀ (a' : ActId) (name' : String), d.root = .binding a' name' → (x <+: f.origin ↔ x <+: a'.1) := by
  have here : IsContext r x := by
    unfold IsContext Machine.strand? at context ⊢
    rw [← strands]
    exact context
  refine ⟨fun a name h look t mem a' name' root => ?_, fun st mem f hf d hd a' name' root => ?_⟩
  · obtain ⟨act, n, eq, within⟩ := refs.get look t mem
    cases eq
    exact within a' name' root x here
  · have frame := (ok st (strands ▸ mem)).frames f hf
    exact (frame.same x here).symm.trans (frame.dests d hd a' name' root x here)

end Invariants

open Invariants

/-- Every member of a taken site that has not completed has a starter that is
joining it and whose reach it copied [WAIT-2, SHARE-3]. -/
theorem membersJoinedByStarter : MembersJoinedByStarter := by
  intro C P _ c env m reach st mem member unfinished
  obtain ⟨p, link⟩ := (Tree.reached reach st mem).2 member unfinished
  exact ⟨p, link.look, link.joins, link.within, link.readOnly, link.redirect⟩

/-- An object in the reach of a strand that has not completed is held by a
strand whose id prefixes that strand's [SHARE-3]. -/
theorem holderPrefixesMembers : HolderPrefixesMembers := by
  intro C P _ c env m reach st mem unfinished o held
  exact (Tree.reached reach).holder _ st (Nat.lt_succ_self _) mem unfinished o held

/-- References stay within the started context that formed them [WAIT-3]. -/
theorem referencesStayInContext : ReferencesStayInContext := by
  intro C P _ c env m values reach rows x _ context
  cases ended : m.ended with
  | none =>
    have state := Ordinary.stateAlong (Ordinary.advancesLocal values rows ended) ⟨reach, .refl _⟩
    exact stays rfl state.refs state.strands x context
  | some v =>
    obtain ⟨u, src, before, last, running⟩ := endedBy reach (by rw [ended]; exact Option.some_ne_none v)
    have suffix : Reaches c env u m := .step _ _ _ _ last (.refl _)
    have state := Ordinary.stateAlong
      (Ordinary.advancesLocal values (MemberRestriction.localRows suffix rows) running)
      ⟨before, .refl _⟩
    obtain ⟨strands, stores⟩ := endKeeps last running (by rw [ended]; exact Option.some_ne_none v)
    refine stays strands ?_ state.strands x context
    rcases stores with same | ⟨st, f, fs, evs, ctl, step, look, pending, mode, frames, exec⟩
    · rw [same]
      exact state.refs
    · have mem := List.mem_of_find?_eq_some look
      have ok := state.strands st mem
      have frame := ok.frames f (by rw [frames]; exact List.mem_cons_self)
      have taken : StepTaken c env m u st.id := ⟨before, m, step, .refl _⟩
      have sources := rows.1 u st f fs m.store evs ctl taken mem mode pending frames exec
      have named := Ordinary.RowLocal.ofSources sources state.refs
        (by rw [frame.act]; exact frame.same) ok.copies
      have built := (Ordinary.Built.row state.refs named exec).refs
      rwa [show (u.afterRow st.id m.store evs).store = m.store from
        ReplaySteps.rowMachine_store u st.id m.store evs] at built

/-- Where the handles are counted at every machine passed through, an object a
strand's atomic statement holds or has begun on lives [EXEC-2]. -/
theorem heldObjectsLive : HeldObjectsLive := by
  intro C P _ c env m reach counted st mem o held
  exact HeldLive.All.passed counted ⟨reach, .refl _⟩ st mem o held

end Kernel
