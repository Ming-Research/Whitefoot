import Whitefoot.ConcurrencyProof.Serial
import Whitefoot.ConcurrencyProof.SerialAbove
import Whitefoot.OpStatements

/-!
# From a level to the one above

`serialBack` proves `SerialBack` from the six other parts, which it takes as
premises. The level above first takes the joins the level below does not have
(`joins_done`). Then each open site has a member left to run (`running`), so a
step below has a strand above to take it (`stepAbove`), and the part of its
kind gives the step below that matches (`lower_one`), which is the one it
started from.

Where the level below is final and every member returned, an open site has no
member left and none that completed, so it has none at all, and putting it back
leaves the store as it is (`same_store`). A late strand of the level above has
a frame (`late_frames`), so a member under which it runs has not returned.
-/

namespace Kernel.SerialAbove

open SerialSites SerialLower
open SerialStep (idSame modeSame framesSame pendingSame completedSame originSame)
open Levels (Down trans single)

/-! ## A site with no member -/

section store
variable {P : Type} {m n : Machine P} {y : StrandId} {r : StrandReach}

theorem write_same {hs : List ObjId} {p : Place} {v : Held} (held : m.store.get? p = some v)
    (ok : lifecycleWrite m y hs p v = .ok n) : ∀ x, n.store.root? x = m.store.root? x := by
  simp only [lifecycleWrite] at ok
  split at ok
  · rename_i t _ put
    cases ok
    rw [FrameStep.emit_store]
    exact Store.put_same _ _ _ _ held put
  · cases ok

/-- The reduction of no copy writes a cell the value it holds, or nothing. -/
theorem reduce_none : ∀ {cells : List Cell} {m n : Machine P} {i : Nat},
    reduceCells m y r [] i cells = .ok n → ∀ x, n.store.root? x = m.store.root? x
  | [], m, n, i, ok => by
    simp only [reduceCells, Except.ok.injEq] at ok
    rw [ok]
    exact fun _ => rfl
  | ⟨p, family⟩ :: cs, m, n, i, ok => by
    cases h : reduceCell m y r [] i ⟨p, family⟩ with
    | error e => simp [reduceCells, h] at ok
    | ok u =>
      simp only [reduceCells, h] at ok
      have first : ∀ x, u.store.root? x = m.store.root? x := by
        cases family with
        | op e op =>
          simp only [reduceCell] at h
          split at h
          · rename_i v held
            split at h
            · cases h
            · intro x
              have same := write_same (by rw [FrameStep.emit_store]; exact held) h x
              rw [FrameStep.emit_store] at same
              exact same
          · cases h
        | mark x =>
          simp only [reduceCell] at h
          split at h
          · rename_i test
            simp at test
          · cases h
            rw [FrameStep.emit_store]
            exact fun _ => rfl
      exact fun x => (reduce_none ok x).trans (first x)

theorem goto_frame {st : Strand P} {f : Frame P} (hf : f ∈ st.frames) (p : P) :
    ∃ g ∈ (st.goto p).frames, g.origin = f.origin := by
  unfold Strand.goto
  split
  · rename_i top rest frames
    rw [frames] at hf
    rcases List.mem_cons.mp hf with rfl | hf
    · exact ⟨_, List.mem_cons_self, rfl⟩
    · exact ⟨f, List.mem_cons_of_mem _ hf, rfl⟩
  · exact ⟨f, hf, rfl⟩

theorem goto_pending (st : Strand P) (p : P) : (st.goto p).pending = st.pending := by
  unfold Strand.goto
  split <;> rfl

end store

section
variable {C P Q : Type} [Code C P] {c : C} {env : Env} {J : Judges Q} {T : Place → Owned → Prop} {L : Nat}
  {m m' n n' u : Machine P} {os : List (LevelSite P)} {o : LevelSite P} {x y : Strand P} {s : StepSource}
  {z : StrandId} {e : List Effect}

/-- The sites of a pair, read site by site. -/
theorem sites_of (faithful : ChoiceFaithful (P := P) c env J T) (pair : LevelPair c env T L m n) :
    ∃ os, n.LevelSites c env T L os ∧ m.LevelAt L n os := by
  obtain ⟨_, os, distinct, opens, cover, defined, together⟩ := pair.related
  have sites : n.LevelSites c env T L os := ⟨distinct, fun o ho => ⟨(opens o ho).1, (opens o ho).2⟩, cover⟩
  exact ⟨os, sites, (relatedByRegion C P Q c env J T L m n os ⟨faithful, pair.outside⟩ sites).mp
    ⟨defined, together⟩⟩

theorem waits_none (rest : (o.split n).2 = []) : waitingAtJoin n o.ids = none := by
  refine waiting_of_clear ?_
  rintro i hi ⟨t, ht, lt⟩
  have inside : t ∈ (o.ids.filterMap n.strand?).dropWhile (·.completed) :=
    kept_drop (List.mem_filterMap.mpr ⟨i, hi, ht⟩) lt
  rw [split_eq] at rest
  have rest : (o.ids.filterMap n.strand?).dropWhile (·.completed) = [] := rest
  rw [rest] at inside
  cases inside

/-- Every member of an open site is one of the level. -/
theorem ids_level (b : Between c env J T L m n u os) (ho : o ∈ os) (hz : z ∈ o.ids) :
    ∃ k, Lineage.Taken u z k ∧ k.origin.length = L := by
  obtain ⟨st, w, _⟩ := b.waiter ho
  obtain ⟨x, hx, member⟩ := w.present z hz
  obtain ⟨k, taken⟩ := b.state.marked x (Lineage.lookupSelf hx) member
  rw [Lineage.foundId hx] at taken
  obtain ⟨i, eq⟩ := w.members z hz
  obtain ⟨i', eq'⟩ := key_child b.all b.path.reaches b.live taken
  exact ⟨k, taken, by rw [(Lineage.sameEdge (eq'.symm.trans eq)).1]; exact w.level⟩

/-- An open site no member of which is left to run, and which is not ready to
be joined, has no member. -/
theorem ids_none (b : Between c env J T L m n u os) (ho : o ∈ os) (rest : (o.split n).2 = [])
    (none : ∀ t, ¬ SiteReady L n t) : o.ids = [] := by
  refine List.eq_nil_iff_forall_not_mem.mpr fun z hz => ?_
  obtain ⟨st, w, _⟩ := b.waiter ho
  obtain ⟨k, taken, level⟩ := ids_level b ho hz
  exact none st.id ⟨st, _, _, _, (b.stands.look _).symm.trans w.look, w.live, w.idle, w.mode,
    ⟨z, hz, (b.stands.level L z).symm.trans (level_member.mpr ⟨k, taken, level⟩)⟩, waits_none rest⟩

/-- Where no open site has a member the two levels hold the same. -/
theorem same_store (b : Between c env J T L m n u os) (none : ∀ o ∈ os, o.ids = []) :
    SameStore m.store n.store := by
  intro x
  by_cases off : ∀ o ∈ os, ¬ o.region x
  · exact b.holds.roots x off
  obtain ⟨o, ho, inside⟩ : ∃ o ∈ os, o.region x :=
    Classical.byContradiction fun no => off fun o ho r => no ⟨o, ho, r⟩
  obtain ⟨r, low, roots, _⟩ := b.holds.sites o ho
  rw [roots x inside]
  obtain ⟨_, q, _, red, rfl⟩ := lower_some.mp low
  obtain ⟨_, q', _, cells, rfl⟩ := reduced_some.mp red
  have split : o.split n = ([], []) := by
    rw [split_eq, none o ho]
    rfl
  have ends : ended o n = [] := by
    unfold ended
    rw [split]
    rfl
  rw [ends] at cells
  show (placed o (q'.dropActivations (ended o n)).store (o.split n).2).root? x = _
  rw [split, ends]
  exact reduce_none cells x

/-! ## A step above, below -/

theorem kind_join (kind : serialKind c n (.strand z) = .join) (look : n.strand? z = some x) :
    ∃ ids cells next, x.mode = .joining ids cells next := by
  simp only [serialKind, look] at kind
  cases owed : x.pending with
  | cons p ps => simp [owed] at kind
  | nil =>
    cases mode : x.mode with
    | joining ids cells next => exact ⟨ids, cells, next, rfl⟩
    | run =>
      cases frames : x.frames with
      | nil => simp [owed, mode, frames] at kind
      | cons f fs =>
        simp only [owed, mode, frames, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at kind
        split at kind
        · rename_i ctl _
          cases ctl <;> cases kind
        · cases kind
    | host _ _ _ _ _ => simp [owed, mode] at kind
    | atomic _ _ _ _ => simp [owed, mode] at kind

/-- A serial step above is one step below of the source under it, where no join
is ready that the level below does not have. -/
theorem lower_one (d : Down) (faithful : ChoiceFaithful (P := P) c env J T) (pair : LevelPair c env T L m n)
    (joined : ∀ t, n.JoinReady t → m.AtJoin t) (early : ¬ AfterIncomplete n (n.originOf s.concerns))
    (step : stepAt c (env.below (L + 1)) n s = some n') :
    ∃ m', stepAt c (env.below L) m (s.under L n) = some m' ∧ LevelRelated c env T L m' n' := by
  have one : ∀ kind, SerialStepsMatch kind → serialKind c n s = kind →
      ∃ m', stepAt c (env.below L) m (s.under L n) = some m' ∧ LevelRelated c env T L m' n' :=
    fun kind part is => ((part C P Q c env J T L m n faithful pair).1 s n' early is step).2
  cases kind : serialKind c n s with
  | rows => exact one _ d.rows kind
  | calls => exact one _ d.calls kind
  | owed => exact one _ d.pending kind
  | launch => exact one _ d.launch kind
  | others => exact one _ d.others kind
  | join =>
    obtain ⟨t, rfl, ready⟩ := Levels.join_ready kind step
    have waits := joined t ready
    obtain ⟨_, _, holds⟩ := sites_of faithful pair
    have none : n.levelMember L t = false := by
      cases l : n.levelMember L t with
      | false => rfl
      | true =>
        obtain ⟨_, _, _, _, look, _⟩ := waits
        rw [holds.gone t l] at look
        cases look
    have stays : (StepSource.strand t).under L n = .strand t := by simp [StepSource.under, none]
    rw [stays]
    exact ((d.join C P Q c env J T L m n faithful pair).2 t n' early kind step waits).2

/-- A member of a site of the level that is not late has the ordered effects of
its starter below. -/
theorem lower_effects (d : Down) (faithful : ChoiceFaithful (P := P) c env J T) (pair : LevelPair c env T L m n)
    (member : n.levelMember L z = true) (early : ¬ AfterIncomplete n (n.originOf z))
    (other : serialKind c n (.strand z) ≠ .join)
    (ok : stepStrand c (env.below (L + 1)) n z = .next n' e) :
    ∃ m', stepStrand c (env.below L) m (StepSource.under L n (.strand z)).concerns = .next m' e := by
  have one : ∀ kind, SerialStepsMatch kind → serialKind c n (.strand z) = kind →
      ∃ m', stepStrand c (env.below L) m (StepSource.under L n (.strand z)).concerns = .next m' e :=
    fun kind part is => (part C P Q c env J T L m n faithful pair).2 z n' e member early is ok
  cases kind : serialKind c n (.strand z) with
  | rows => exact one _ d.rows kind
  | calls => exact one _ d.calls kind
  | owed => exact one _ d.pending kind
  | launch => exact one _ d.launch kind
  | others => exact one _ d.others kind
  | join => exact absurd kind other

/-! ## The joins above that the level below does not have -/

/-- The level above takes every ready join that the level below does not have.
A strand that took its join waits at none, and no other strand comes to one. -/
theorem joins_done (d : Down) (faithful : ChoiceFaithful (P := P) c env J T) :
    ∀ (k : Nat) (l : List StrandId) (n : Machine P), l.length ≤ k → LevelPair c env T L m n →
      (∀ t, n.AtJoin t → ¬ m.AtJoin t → t ∈ l) →
      ∃ n₁, SerialReaches c (env.below (L + 1)) n n₁ ∧ LevelRelated c env T L m n₁ ∧
        ∀ t, n₁.JoinReady t → m.AtJoin t := by
  intro k
  induction k with
  | zero =>
    intro l n len pair cover
    refine ⟨n, .refl n, pair.related, fun t ready => Classical.byContradiction fun no => ?_⟩
    obtain ⟨_, st, ids, cells, next, look, _, _, mode, _⟩ := ready
    have mem := cover t ⟨st, ids, cells, next, look, mode⟩ no
    rw [List.length_eq_zero_iff.mp (Nat.le_zero.mp len)] at mem
    cases mem
  | succ k ih =>
    intro l n len pair cover
    by_cases any : ∃ t, n.JoinReady t ∧ ¬ m.AtJoin t
    · obtain ⟨t, ready, no⟩ := any
      obtain ⟨early, n', step, related⟩ := (d.join C P Q c env J T L m n faithful pair).1 t ready no
      obtain ⟨_, st, ids, cells, next, look, _, idle, mode, _⟩ := ready
      have mem := cover t ⟨st, ids, cells, next, look, mode⟩ no
      have path := single (s := .strand t) early step
      have inv := FrameStep.inv_reaches pair.outside.reaches (FrameStep.inv_start c)
      obtain ⟨n₁, more, last, done⟩ := ih (l.erase t) n' (by rw [List.length_erase_of_mem mem]; omega)
        ⟨pair.inside, trans pair.outside path, related⟩ (by
          rintro s ⟨X, js, cs, pt, lookX, modeX⟩ no'
          have ne : s ≠ t := by
            rintro rfl
            rcases (SerialJoins.own inv step look lookX).2 _ _ _ modeX with ⟨owes, _⟩ | ⟨run, _⟩
            · exact owes idle
            · rw [mode] at run
              cases run
          refine (List.mem_erase_of_ne ne).mpr (cover s ?_ no')
          rcases SerialJoins.records pair.outside.reaches step lookX with old | ⟨_, eq, _⟩ | ⟨_, _, _, never⟩ |
            ⟨run, _⟩
          · exact ⟨X, js, cs, pt, old, modeX⟩
          · exact absurd (StepSource.strand.inj eq).symm ne
          · exact absurd modeX (never _ _ _)
          · rw [run] at modeX
            cases modeX)
      exact ⟨n₁, trans path more, last, done⟩
    · exact ⟨n, .refl n, pair.related, fun t ready => Classical.byContradiction fun no => any ⟨t, ready, no⟩⟩

theorem join_all (d : Down) (faithful : ChoiceFaithful (P := P) c env J T) (pair : LevelPair c env T L m n) :
    ∃ n₁, SerialReaches c (env.below (L + 1)) n n₁ ∧ LevelPair c env T L m n₁ ∧
      ∀ t, n₁.JoinReady t → m.AtJoin t := by
  obtain ⟨n₁, path, related, done⟩ := joins_done d faithful _ (n.strands.map (·.id)) n (Nat.le_refl _) pair (by
    rintro t ⟨st, _, _, _, look, _⟩ _
    exact List.mem_map.mpr ⟨st, List.mem_of_find?_eq_some look, Lineage.foundId look⟩)
  exact ⟨n₁, path, ⟨pair.inside, trans pair.outside path, related⟩, done⟩

/-- After those joins each open site has a member left to run: its starter
below stands after the join where none is. -/
theorem running (b : Between c env J T L m n n os) (joined : ∀ t, n.JoinReady t → m.AtJoin t) (ho : o ∈ os) :
    ∃ w later, (o.split n).2 = w :: later := by
  cases rest : (o.split n).2 with
  | cons w later => exact ⟨w, later, rfl⟩
  | nil =>
    exfalso
    obtain ⟨st, w, known⟩ := b.waiter ho
    obtain ⟨y, hy, bare, _⟩ := b.starter ho w known
    obtain ⟨y', ids, cells, next, hy', mode⟩ :=
      joined st.id ⟨b.live, st, _, _, _, w.look, w.live, w.idle, w.mode, waits_none rest⟩
    obtain rfl : y = y' := Option.some.inj (hy.symm.trans hy')
    rw [rest] at bare
    have after : y.mode = (Strand.goto { st with mode := .run } o.site.next).mode := (congrArg Strand.mode bare :)
    rw [HeldLive.goto_mode, mode] at after
    cases after

/-- After those joins no site of the level is ready to be joined. -/
theorem ready_left (b : Between c env J T L m n n os) (joined : ∀ t, n.JoinReady t → m.AtJoin t) :
    ∀ t, ¬ SiteReady L n t := by
  rintro t ⟨st, ids, cells, next, look, _, _, mode, ⟨z, hz, member⟩, none⟩
  obtain ⟨o, ho, id⟩ := b.sites.covers st (List.mem_of_find?_eq_some look) z member (by
    rw [mode]
    exact List.contains_iff_mem.mpr hz)
  obtain ⟨w, later, rest⟩ := running b joined ho
  obtain ⟨listed, gx, lx, _⟩ := first_early b ho rest
  obtain ⟨st', wait, _⟩ := b.waiter ho
  have look' := wait.look
  rw [wait.id, id, Lineage.lookupSelf look] at look'
  obtain rfl := Option.some.inj look'
  rw [(Mode.joining.inj (wait.mode.symm.trans mode)).1] at listed
  exact Lineage.clear none w.id listed ⟨w, gx, lx⟩

/-! ## A step below, above -/

theorem unexhausted (faithful : ChoiceFaithful (P := P) c env J T) {l : Nat}
    (reach : Reaches c (env.below l) (Machine.start c) m) : m.exhausted (env.below l) = false := by
  obtain ⟨_, _, facts⟩ := everywhere (P := P) faithful l m reach
  simp only [Machine.exhausted, List.any_eq_false]
  intro t _
  simp [facts.inexhaustible t.id t.steps]

/-- The root context runs for no member. -/
theorem root_early (b : Between c env J T L m n u os) : ¬ AfterIncomplete u (u.originOf []) := by
  rintro ⟨k, ⟨p, pre, mem⟩, taken, _⟩
  obtain ⟨i, eq⟩ := key_child b.all b.path.reaches b.live ⟨mem, taken⟩
  obtain ⟨t, ht, _⟩ := b.state.taken p k ⟨mem, taken⟩
  have none : p <+: [] := by
    cases look : u.strand? [] with
    | none =>
      simpa [Machine.originOf, look] using pre
    | some x =>
      rw [Machine.originOf, look] at pre
      have sub := (b.state.get look).owner.longest p ⟨t, ht⟩ pre
      rw [Lineage.foundId look] at sub
      exact sub
  rw [List.prefix_nil.mp none] at eq
  simp at eq

omit [Code C P] in
theorem terminate_above {env₁ env₂ : Env} (same : env₁.inputs.termination = env₂.inputs.termination)
    (done : m.hostDone = n.hostDone) (ok : terminateStep env₁ m = some m') :
    ∃ n', terminateStep env₂ n = some n' := by
  unfold terminateStep at ok ⊢
  rw [same] at ok
  split at ok
  · rename_i k status eq
    split at ok
    · rename_i le
      rw [done] at le
      rw [eq]
      dsimp only
      rw [ite_eq_left le]
      exact ⟨_, rfl⟩
    · cases ok
  · cases ok

theorem host_mode (step : stepAt c env m (.host z) = some m') (look : m.strand? z = some y) :
    ∃ k dest ws next, y.mode = .host k dest ws next none := by
  simp only [stepAt] at step
  split at step
  case isFalse => cases step
  unfold produceStep at step
  rw [look] at step
  dsimp only at step
  split at step
  · rename_i k dest ws next mode
    exact ⟨k, dest, ws, next, mode⟩
  · cases step

/-- A serial step below is matched above by a serial step of a source it is
under, where no join is ready that the level below does not have. -/
theorem stepAbove (d : Down) (faithful : ChoiceFaithful (P := P) c env J T) (pair : LevelPair c env T L m n)
    (joined : ∀ t, n.JoinReady t → m.AtJoin t) (early : ¬ AfterIncomplete m (m.originOf s.concerns))
    (step : stepAt c (env.below L) m s = some m') :
    ∃ s' n', ¬ AfterIncomplete n (n.originOf s'.concerns) ∧
      stepAt c (env.below (L + 1)) n s' = some n' ∧ LevelRelated c env T L m' n' := by
  have allM : Everywhere (P := P) c (env.below L) J T := everywhere faithful L
  have reachM := pair.inside.reaches
  have liveM : m.ended = none := by
    cases was : m.ended with
    | none => rfl
    | some w =>
      rw [endedTakesNoStep C P c (env.below L) m s (by rw [was]; rfl)] at step
      cases step
  have live : n.ended = none := pair.related.1.ended.1.symm.trans liveM
  obtain ⟨os, sites, holds⟩ := sites_of faithful pair
  have b : Between c env J T L m n n os :=
    ⟨everywhere faithful _, pair.outside, live, .refl n, pair.outside.reaches, sites, holds⟩
  have done : ∀ s' n', s'.under L n = s → ¬ AfterIncomplete n (n.originOf s'.concerns) →
      stepAt c (env.below (L + 1)) n s' = some n' →
      ∃ s' n', ¬ AfterIncomplete n (n.originOf s'.concerns) ∧
        stepAt c (env.below (L + 1)) n s' = some n' ∧ LevelRelated c env T L m' n' := by
    intro s' n' under early' step'
    obtain ⟨m₂, low, related⟩ := lower_one d faithful pair joined early' step'
    rw [under, step] at low
    cases low
    exact ⟨s', n', early', step', related⟩
  by_cases host : s = .terminate
  · subst host
    simp only [stepAt] at step
    split at step
    case isFalse => cases step
    obtain ⟨n', step'⟩ := terminate_above (env₂ := env.below (L + 1)) rfl pair.related.1.taken.2.1 step
    refine done .terminate n' rfl (root_early b) ?_
    have may : n.hostMay (env.below (L + 1)) = true := by
      unfold Machine.hostMay
      rw [live, unexhausted faithful pair.outside.reaches]
      rfl
    simp only [stepAt]
    rw [ite_eq_left may]
    exact step'
  obtain ⟨y, look, ly, idle⟩ := stepping allM reachM step host
  have early' : ¬ AfterIncomplete m y.origin := by
    rw [show m.originOf s.concerns = y.origin by rw [Machine.originOf, look]] at early
    exact early
  by_cases free : ∀ o ∈ os, o.site.starter.id ≠ s.concerns
  · obtain ⟨x, idx, h⟩ := ofBelow faithful pair sites holds live look ly idle early' free
    have origin : n.originOf x.id = x.origin := by rw [Machine.originOf, h.look]
    cases s with
    | terminate => exact absurd rfl host
    | strand z =>
      obtain rfl : x.id = z := idx
      obtain ⟨n', step'⟩ := strandAbove h step
      exact done (.strand x.id) n' (by simp [StepSource.under, h.kept.1])
        (by rw [show n.originOf (StepSource.strand x.id).concerns = x.origin from origin]; exact h.early) step'
    | host z =>
      obtain rfl : x.id = z := idx
      obtain ⟨n', step'⟩ := hostAbove h step
      exact done (.host x.id) n' rfl
        (by rw [show n.originOf (StepSource.host x.id).concerns = x.origin from origin]; exact h.early) step'
  · obtain ⟨o, ho, at_⟩ : ∃ o ∈ os, o.site.starter.id = s.concerns :=
      Classical.byContradiction fun no => free fun o ho e => no ⟨o, ho, e⟩
    obtain ⟨w, later, rest⟩ := running b joined ho
    obtain ⟨listed, gx, lx, ⟨k, taken, level⟩, first⟩ := first_early b ho rest
    obtain ⟨joins, hosts, atoms⟩ := member_runs b gx taken level
    obtain ⟨st, wait, known⟩ := b.waiter ho
    cases s with
    | terminate => exact absurd rfl host
    | host z =>
      exfalso
      obtain ⟨y', hy, bare, _⟩ := b.starter ho wait known
      have look : m.strand? z = some y := look
      rw [wait.id, show o.site.starter.id = z from at_, look] at hy
      obtain rfl : y = y' := Option.some.inj hy
      obtain ⟨i, dest, ws, next, mode⟩ := host_mode step look
      rw [rest] at bare
      exact hosts _ _ _ _ _ ((congrArg Strand.mode bare :).symm.trans mode)
    | strand z =>
      have at_ : o.site.starter.id = z := at_
      obtain ⟨_, _, waiting, _⟩ := SerialMember.waits_under b wait listed gx lx taken
      have starter : w.starter = z :=
        waiting.starter.trans ((Lineage.foundId waiting.lookup).symm.trans (wait.id.trans at_))
      have member : n.levelMember L w.id = true := level_member.mpr ⟨k, taken, level⟩
      have under : (StepSource.strand w.id).under L n = .strand z := by
        simp [StepSource.under, member, gx, starter]
      have origin : n.originOf w.id = w.origin := by rw [Machine.originOf, gx]
      have firstN : ¬ AfterIncomplete n (n.originOf w.id) := by rw [origin]; exact first
      obtain ⟨_, _, ⟨roomN, _⟩, turns⟩ := serialTurnKept C P Q c env J T L m n (.strand w.id) faithful pair
        (fun _ eq => by cases eq)
        ⟨w, gx, lx, fun ids cells next mode _ => absurd mode (joins ids cells next)⟩ firstN
      rw [under] at turns
      obtain ⟨n₁, e, high⟩ := goes (c := c) (env := env.below (L + 1)) live gx lx roomN
        ((faithful _ n (env.below_within _) b.reach).2 w.id)
        (fun ids cells next mode _ => absurd mode (joins ids cells next))
        (fun i dest ws next _ => hosts i dest ws next none)
        (fun a hd seen next _ _ mode => absurd mode (atoms a hd seen next))
      obtain ⟨_, low⟩ := lower_effects d faithful pair member firstN (fun kind => by
        obtain ⟨ids, cells, next, mode⟩ := kind_join kind gx
        exact joins ids cells next mode) high
      rw [under] at low
      obtain ⟨_, e', low', turn, _⟩ := FrameSample.stepAt_next step
      cases low'.symm.trans low
      exact done (.strand w.id) _ under firstN (FrameSample.stepAt_of high ((turns e).symm.trans turn))

/-! ## The ends of the two executions -/

/-- Where every member below returned, no member of an open site is left to
run: the frames of one that is are on its starter's stack. -/
theorem no_runner (b : Between c env J T L m n u os) (returned : MembersReturned m) (ho : o ∈ os) :
    (o.split n).2 = [] := by
  cases rest : (o.split n).2 with
  | nil => rfl
  | cons w later =>
    exfalso
    obtain ⟨listed, gx, lx, ⟨k, taken, _⟩, early⟩ := first_early b ho rest
    obtain ⟨_, _, frames⟩ := b.first ho listed gx lx early
    obtain ⟨f, fs, eq⟩ := List.exists_cons_of_ne_nil frames
    obtain ⟨st, wait, known⟩ := b.waiter ho
    obtain ⟨y, hy, bare, _⟩ := b.starter ho wait known
    rw [rest] at bare
    have stack : y.frames = w.frames ++ later.flatMap (·.frames) ++
        (Strand.goto { st with mode := .run } o.site.next).frames := (congrArg Strand.frames bare :)
    have sub : w.id <+: f.origin :=
      ((b.state.get gx).stack.frame f (by rw [eq]; exact List.mem_cons_self)).owner.under
    exact returned y (List.mem_of_find?_eq_some hy) f (by rw [stack, eq]; simp) w.id _
      ((b.holds.members _).mpr (List.mem_map.mpr ⟨(w.id, k), (b.stands.taken.mp taken).1, rfl⟩)) sub

/-- So every member above returned. -/
theorem returned_above (b : Between c env J T L m n u os) (returned : MembersReturned m) : MembersReturned n := by
  intro x hx f hf z k mem sub
  have gx := b.ordinary.index.lookup x (by rw [b.stands.strands]; exact hx)
  cases l : u.levelMember L x.id with
  | true =>
    obtain ⟨k', taken, level⟩ := level_member.mp l
    have sound := b.state.get gx
    have lx : x.completed = false := by
      cases done : x.completed with
      | false => rfl
      | true =>
        rw [sound.finished done] at hf
        cases hf
    obtain ⟨o, ho, listed, _⟩ := b.under gx lx taken level sound.owner.under
    have rest := no_runner b returned ho
    have clear := Lineage.clear (waits_none rest) x.id listed
    exact clear ⟨x, (b.stands.look _).symm.trans gx, lx⟩
  | false =>
    obtain ⟨y, hy, g, hg, origin⟩ : ∃ y, m.strand? x.id = some y ∧ ∃ g ∈ y.frames, g.origin = f.origin := by
      by_cases here : ∃ o ∈ os, o.site.starter.id = x.id
      · obtain ⟨o, ho, id⟩ := here
        obtain ⟨st, wait, known⟩ := b.waiter ho
        obtain ⟨y, hy, bare, _⟩ := b.starter ho wait known
        have look := wait.look
        rw [wait.id, id] at hy look
        obtain rfl : x = st := Option.some.inj (gx.symm.trans look)
        rw [no_runner b returned ho] at bare
        obtain ⟨g, hg, origin⟩ := goto_frame (st := { x with mode := .run }) hf o.site.next
        exact ⟨y, hy, g, by rw [show y.frames = _ from (congrArg Strand.frames bare :)]; exact hg, origin⟩
      · have same := b.plain l fun o ho e => here ⟨o, ho, e⟩
        rw [gx] at same
        cases look : m.strand? x.id with
        | none =>
          rw [look] at same
          cases same
        | some y =>
          rw [look] at same
          exact ⟨y, rfl, f, by rw [framesSame (Option.some.inj same)]; exact hf, rfl⟩
    exact returned y (List.mem_of_find?_eq_some hy) g hg z _
      ((b.holds.members _).mpr (List.mem_map.mpr ⟨(z, k), mem, rfl⟩)) (by rw [origin]; exact sub)

/-- In a serial execution that has not ended, a late strand that has not
completed has a frame: it has taken no step. -/
theorem late_frames {V : Views Q} {den : Denotes Q} (facts : MemberFacts c env J V den T n)
    (unended : n.ended = none) (path : SerialReaches c env (Machine.start c) n) :
    ∀ s st, n.strand? s = some st → st.completed = false → AfterIncomplete n st.origin → st.frames ≠ [] := by
  have steps := SerialJoins.preserves facts unended
  have main : ∀ a b, SerialReaches c env a b → Reaches c env (Machine.start c) a → Reaches c env b n →
      (∀ s st, a.strand? s = some st → st.completed = false → AfterIncomplete a st.origin → st.frames ≠ []) →
      ∀ s st, b.strand? s = some st → st.completed = false → AfterIncomplete b st.origin → st.frames ≠ [] := by
    intro a b path
    induction path with
    | refl => exact fun _ _ h => h
    | step m m' m'' src serial first rest ih =>
      intro before after old
      have after' := Lineage.append rest.reaches after
      refine ih (before.tail first) after ?_
      intro s st look live late
      have kept : m.strand? s = some st → st.frames ≠ [] := fun was =>
        old s st was live (SerialJoins.late_before facts unended before first after' was live late)
      have inv := FrameStep.inv_reaches before (FrameStep.inv_start c)
      rcases StrandOrigins.moved inv (StrandOrigins.everyone before) first with eq | ⟨x, _, hx, moves⟩
      · subst eq
        exact kept ((StrandOrigins.strand?_same (HeldLive.terminateStrands first) s).symm.trans look)
      by_cases same : s = src.concerns
      · subst same
        intro frames
        have state := steps.state ⟨before, .step _ _ _ src first after'⟩
        obtain ⟨z, hz, unfinished, _⟩ := (steps m m' src before first after' state).stepping
        obtain rfl : x = z := Option.some.inj (hx.symm.trans hz)
        have own : st.origin = src.concerns := by
          rw [show st.origin = st.id by simp [Strand.origin, frames]]
          exact Lineage.foundId look
        have above := (state.get hx).owner.under
        rw [Lineage.foundId hx] at above
        obtain ⟨k, ⟨p, pre, mem⟩, more⟩ := late
        rw [own] at pre
        apply serial
        rw [show m.originOf src.concerns = x.origin by rw [Machine.originOf, hx]]
        exact SerialJoins.late_before facts unended before first after' hx unfinished
          ⟨k, ⟨p, Lineage.chain pre above, mem⟩, more⟩
      · rcases moves.others s st same look with was | ⟨begun, _⟩
        · exact kept was
        · obtain ⟨p, eq⟩ := begun.frames
          rw [eq]
          exact List.cons_ne_nil _ _
  refine main _ _ path (.refl _) (.refl _) ?_
  rintro s st _ _ ⟨_, ⟨_, _, mem⟩, _⟩
  exact False.elim (List.not_mem_nil mem)

/-- The level above is final where the level below is, every member returned
and no join is left. -/
theorem final_above (d : Down) (faithful : ChoiceFaithful (P := P) c env J T) (pair : LevelPair c env T L m n)
    (joined : ∀ t, n.JoinReady t → m.AtJoin t) (b : Between c env J T L m n n os)
    (final : Final c (env.below L) m) (returned : MembersReturned n) : Final c (env.below (L + 1)) n := by
  intro s
  cases step : stepAt c (env.below (L + 1)) n s with
  | none => rfl
  | some n' =>
    exfalso
    by_cases late : AfterIncomplete n (n.originOf s.concerns)
    · by_cases host : s = .terminate
      · subst host
        exact root_early b late
      · obtain ⟨x, look, lx, _⟩ := stepping b.all b.reach step host
        rw [Machine.originOf, look] at late
        have late : AfterIncomplete n x.origin := late
        obtain ⟨_, _, facts⟩ := b.all n b.reach
        obtain ⟨f, fs, eq⟩ := List.exists_cons_of_ne_nil (late_frames facts b.live b.path _ x look lx late)
        obtain ⟨k, ⟨p, pre, mem⟩, _⟩ := late
        have origin : x.origin = f.origin := by simp only [Strand.origin, eq]
        rw [origin] at pre
        exact returned x (List.mem_of_find?_eq_some look) f (by rw [eq]; exact List.mem_cons_self) p k mem pre
    · obtain ⟨m', low, _⟩ := lower_one d faithful pair joined late step
      rw [final] at low
      cases low

/-- What a strand below shares with the one above, where no open site has a
member: its starter stands after the join. -/
theorem settled_strand (b : Between c env J T L m n u os) (none : ∀ o ∈ os, o.ids = [])
    (look : m.strand? z = some y) :
    ∃ x ∈ n.strands, y.pending = x.pending ∧ (y.mode = x.mode ∨ y.mode = .run) := by
  obtain ⟨free, x, hx, _⟩ := b.back look
  refine ⟨x, by rw [← b.stands.strands]; exact List.mem_of_find?_eq_some hx, ?_⟩
  by_cases here : ∃ o ∈ os, o.site.starter.id = z
  · obtain ⟨o, ho, id⟩ := here
    obtain ⟨st, wait, known⟩ := b.waiter ho
    obtain ⟨y', hy, bare, _⟩ := b.starter ho wait known
    have look' := wait.look
    rw [wait.id, id] at hy look'
    obtain rfl : y = y' := Option.some.inj (look.symm.trans hy)
    obtain rfl : x = st := Option.some.inj (hx.symm.trans look')
    have rest : (o.split n).2 = [] := by
      rw [split_eq, none o ho]
      rfl
    rw [rest] at bare
    exact ⟨((congrArg Strand.pending bare :) : y.pending = _).trans (goto_pending _ _),
      .inr (((congrArg Strand.mode bare :) : y.mode = _).trans (HeldLive.goto_mode _ _))⟩
  · have same := b.plain free fun o ho e => here ⟨o, ho, e⟩
    rw [look, hx] at same
    have same : y.bare = x.bare := Option.some.inj same
    exact ⟨pendingSame same, .inl (modeSame same)⟩

/-- Each strand of a machine a serial execution reached is found by its id. -/
theorem lookup_strand (all : Everywhere (P := P) c env J T) (path : SerialReaches c env (Machine.start c) m)
    (mem : y ∈ m.strands) : m.strand? y.id = some y := by
  obtain ⟨v, path', live, stands⟩ := serial_before_end path
  exact (stands.look _).symm.trans
    ((all.ordinary path'.reaches live).index.lookup y (by rw [stands.strands]; exact mem))

/-- Where the level above is settled no open site has a member. -/
theorem settled_none (b : Between c env J T L m n u os) (settled : n.Settled) (ho : o ∈ os) : o.ids = [] := by
  refine List.eq_nil_iff_forall_not_mem.mpr fun z hz => ?_
  obtain ⟨st, wait, _⟩ := b.waiter ho
  obtain ⟨k, taken, _⟩ := ids_level b ho hz
  have now := b.stands.taken.mp taken
  have no := settled.joined z k now.1 now.2 st (by
    rw [← b.stands.strands]
    exact List.mem_of_find?_eq_some wait.look)
  rw [wait.mode] at no
  exact Bool.eq_false_iff.mp no (List.contains_iff_mem.mpr hz)

theorem settled_below (faithful : ChoiceFaithful (P := P) c env J T) (pair : LevelPair c env T L m n)
    (b : Between c env J T L m n u os) (settled : n.Settled) : m.Settled := by
  have none : ∀ o ∈ os, o.ids = [] := fun _ ho => settled_none b settled ho
  have found : ∀ y ∈ m.strands, m.strand? y.id = some y :=
    fun _ mem => lookup_strand (everywhere faithful L) pair.inside mem
  refine ⟨fun z k mem taken => ?_, fun z k mem taken y hy => ?_, fun y hy => ?_⟩
  · obtain ⟨here, level⟩ := b.taken.mp ⟨mem, taken⟩
    obtain ⟨x, look, done⟩ := settled.complete z k (b.stands.taken.mp here).1 taken
    have free : u.levelMember L z = false :=
      Bool.eq_false_iff.mpr fun l => level ((level_key b.all b.path.reaches b.live here).mp l)
    obtain ⟨y, hy, agree⟩ := b.record free ((b.stands.look z).trans look)
    exact ⟨y, hy, agree.completed.trans done⟩
  · obtain ⟨here, _⟩ := b.taken.mp ⟨mem, taken⟩
    obtain ⟨x, hx, _, mode | run⟩ := settled_strand b none (found y hy)
    · rw [mode]
      exact settled.joined z k (b.stands.taken.mp here).1 taken x hx
    · rw [run]
      rfl
  · obtain ⟨x, hx, owes, _⟩ := settled_strand b none (found y hy)
    exact owes.trans (settled.owes x hx)

/-- An object no strand holds above is held by none below, and its state is in
no open site's region. -/
theorem unheld (faithful : ChoiceFaithful (P := P) c env J T) (pair : LevelPair c env T L m n)
    (b : Between c env J T L m n u os) {i : ObjId} (free : ∀ x ∈ n.strands, i ∉ x.holding) :
    (∀ y ∈ m.strands, i ∉ y.holding) ∧ m.store.root? (.state i) = n.store.root? (.state i) := by
  refine ⟨fun y hy held => ?_, b.holds.roots _ fun o ho inside => ?_⟩
  · have look := lookup_strand (everywhere faithful L) pair.inside hy
    obtain ⟨_, x, hx, _⟩ := b.back look
    rw [b.holding look hx] at held
    exact free x (by rw [← b.stands.strands]; exact List.mem_of_find?_eq_some hx) held
  · obtain ⟨st, wait, _⟩ := b.waiter ho
    rcases (wait.covers b.all b.path.reaches b.live).roots _ inside with ⟨_, _, eq⟩ | ⟨j, eq, has⟩
    · cases eq
    · cases eq
      obtain ⟨t, mem, holds, _⟩ := holder b.state wait.look wait.live i has
      exact free t (by rw [← b.stands.strands]; exact mem) holds

end

end Kernel.SerialAbove

namespace Kernel

open SerialSites SerialAbove in
theorem serialBack : SerialBack := by
  intro rows calls pending launch join others C P Q _ c env J T L m n faithful pair
  have d : Levels.Down := ⟨rows, calls, pending, launch, join, others⟩
  refine ⟨fun s m' early step => ?_, fun final returned ready => ?_, fun none => ?_⟩
  · obtain ⟨n₁, path, pair₁, joined⟩ := join_all d faithful pair
    obtain ⟨s', n', early', step', related⟩ := stepAbove d faithful pair₁ joined early step
    refine ⟨n', Levels.trans path (Levels.single early' step'), related, fun ended t ready => ?_⟩
    obtain ⟨live, stands⟩ := last_stands pair₁.outside.reaches step' ended
    obtain ⟨os, sites, holds⟩ := sites_of faithful pair₁
    have b : Between c env J T L m n₁ n₁ os :=
      ⟨everywhere faithful _, pair₁.outside, live, .refl n₁, pair₁.outside.reaches, sites, holds⟩
    obtain ⟨st, ids, cells, next, look, lx, idle, mode, ⟨z, hz, member⟩, wait⟩ := ready
    refine ready_left b joined t ⟨st, ids, cells, next, (stands.look t).trans look, lx, idle, mode,
      ⟨z, hz, (stands.level L z).trans member⟩, SerialLower.waiting_of_clear ?_⟩
    rintro i hi ⟨w, hw, lw⟩
    exact Lineage.clear wait i hi ⟨w, (stands.look i).symm.trans hw, lw⟩
  · cases ended : n.ended with
    | some v =>
      obtain ⟨os, sites, holds⟩ := sites_of faithful pair
      obtain ⟨u, b⟩ := between faithful pair.outside sites holds
      have left := ready (by rw [ended]; exact Option.some_ne_none v)
      exact ⟨n, .refl n, pair.related, fun s => endedTakesNoStep C P c _ n s (by rw [ended]; rfl),
        returned_above b returned, same_store b fun o ho => ids_none b ho (no_runner b returned ho) left⟩
    | none =>
      obtain ⟨n₁, path, pair₁, joined⟩ := join_all d faithful pair
      have live : n₁.ended = none :=
        pair₁.related.1.ended.1.symm.trans (pair.related.1.ended.1.trans ended)
      obtain ⟨os, sites, holds⟩ := sites_of faithful pair₁
      have b : Between c env J T L m n₁ n₁ os :=
        ⟨everywhere faithful _, pair₁.outside, live, .refl n₁, pair₁.outside.reaches, sites, holds⟩
      have back := returned_above b returned
      exact ⟨n₁, path, pair₁.related, final_above d faithful pair₁ joined b final back, back,
        same_store b fun o ho => ids_none b ho (no_runner b returned ho) (ready_left b joined)⟩
  · obtain ⟨os, sites, holds⟩ := sites_of faithful pair
    obtain ⟨u, b⟩ := between faithful pair.outside sites holds
    refine ⟨fun s early => ?_, fun o free => unheld faithful pair b free, fun settled =>
      ⟨settled_below faithful pair b settled, same_store b fun o ho => settled_none b settled ho⟩⟩
    cases step : stepAt c (env.below L) m s with
    | none => rfl
    | some m' =>
      exfalso
      have joined : ∀ t, n.JoinReady t → m.AtJoin t := fun t ready => Classical.byContradiction fun no => by
        obtain ⟨early', n', step', _⟩ := (join C P Q c env J T L m n faithful pair).1 t ready no
        rw [none (.strand t) early'] at step'
        cases step'
      obtain ⟨s', n', early', step', _⟩ := stepAbove d faithful pair joined early step
      rw [none s' early'] at step'
      cases step'

end Kernel
