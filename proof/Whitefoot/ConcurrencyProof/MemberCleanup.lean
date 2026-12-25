import Whitefoot.ConcurrencyProof.CleanupMachines
import Whitefoot.ConcurrencyProof.MemberBeside

/-!
# What the cleanup between two steps leaves as it was (#1958)

Between the steps of a `MemberPair` stands only cleanup of frozen and one-word
objects, by the strand of the second step. No value of such an object holds a
handle of a shared one (`FrozenHoldsNoShared`), so the cleanup leaves the
record of each shared object, every root but those of frozen values and words,
and what the strand owes of shared objects and of its own places
(`cleanupRests`). What the second step does to a shared object it could have
done from the machine of the first.

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine for part L12's simulation.
-/

namespace Kernel
namespace MemberCleanup

variable {C P : Type} {u m n : Machine P} {s t : StrandId} {x y : Strand P} {o : ObjId}

/-- Shared objects, and the roots but those of frozen values and words, are at
`n` as at `u`, and any other root is, or holds nothing. -/
structure Rest (u n : Machine P) : Prop where
  kinds : ∀ o, (n.obj? o).map Obj.kind = (u.obj? o).map Obj.kind
  shared : ∀ o ob, ob.kind = .shared → (n.obj? o = some ob ↔ u.obj? o = some ob)
  store : ∀ r, (∀ o, r ≠ .frozen o) → (∀ o, r ≠ .word o) → n.store.root? r = u.store.root? r
  gone : ∀ r, n.store.root? r = u.store.root? r ∨ n.store.root? r = none

theorem Rest.refl (u : Machine P) : Rest u u := ⟨fun _ => rfl, fun _ _ _ => Iff.rfl, fun _ _ _ => rfl, fun _ => .inl rfl⟩

theorem Rest.trans (f : Rest u m) (g : Rest m n) : Rest u n :=
  ⟨fun o => (g.kinds o).trans (f.kinds o), fun o ob k => (g.shared o ob k).trans (f.shared o ob k),
    fun r a b => (g.store r a b).trans (f.store r a b),
    fun r => (g.gone r).elim (fun e => (f.gone r).imp e.trans e.trans) .inr⟩

theorem Rest.same (h : Rest u m) (objects : n.objects = m.objects) (store : n.store = m.store) : Rest u n := by
  have look : ∀ o, n.obj? o = m.obj? o := fun o => by unfold Machine.obj?; rw [objects]
  exact ⟨fun o => by rw [look]; exact h.kinds o, fun o ob k => by rw [look]; exact h.shared o ob k,
    fun r a b => by rw [store]; exact h.store r a b, fun r => by rw [store]; exact h.gone r⟩

theorem Rest.emit (h : Rest u m) (ks : List EvKind) : Rest u (m.emit s ks) := by
  refine h.same ?_ (Machine.emit_store _ _ _)
  unfold Machine.emit
  split <;> rfl

theorem Rest.unshared (h : Rest u m) (o : ObjId) : m.unshared o = u.unshared o := by
  have k := h.kinds o
  unfold Machine.unshared
  cases a : m.obj? o <;> cases b : u.obj? o <;> rw [a, b] at k <;> simp at k ⊢
  rw [k]

theorem Rest.setObj (h : Rest u m) {ob v : Obj} (found : m.obj? o = some ob) (other : ob.kind ≠ .shared)
    (kind : v.kind = ob.kind) : Rest u (m.setObj o v) := by
  refine h.trans ⟨fun i => ?_, fun i w k => ?_, fun _ _ _ => rfl, fun _ => .inl rfl⟩
  · by_cases e : i = o
    · subst e
      rw [HeldLive.obj?_setObj_self, found]
      simp [kind]
    · rw [FrameStep.obj?_setObj_other m v e]
  · by_cases e : i = o
    · subst e
      rw [HeldLive.obj?_setObj_self, found]
      constructor
      · intro eq
        simp only [Option.map_some, Option.some.injEq] at eq
        subst eq
        exact absurd (kind.symm.trans k) other
      · intro eq
        cases eq
        exact absurd k other
    · rw [FrameStep.obj?_setObj_other m v e]

/-- An owed step is part of the cleanup of a frozen or one-word object of
`u`. -/
def Cleans (u : Machine P) : Pending → Prop
  | .endOfLife o _ => u.unshared o = true
  | .release p _ => ∃ o, p.root = .frozen o ∨ p.root = .word o
  | .drop _ => False

theorem Rest.cleans (h : Rest u m) {q : Pending} (c : Cleans m q) : Cleans u q := by
  cases q with
  | endOfLife o r =>
    have c : m.unshared o = true := c
    show u.unshared o = true
    rw [← h.unshared]
    exact c
  | release p w => exact c
  | drop a => exact c

theorem restEnd {ps : List Pending} (ok : endHandle u s o none = .ok (n, ps)) (other : u.unshared o = true) :
    Rest u n ∧ ∀ q ∈ ps, Cleans u q := by
  obtain ⟨ob, found, kind⟩ := Machine.unshared_iff.mp other
  simp only [endHandle, found] at ok
  split at ok
  · cases ok
  have kept : Rest u ((u.setObj o { ob with handles := ob.handles - 1, ended := ob.ended + 1 }).emit s
      [.handleEnd o]) := by
    refine Rest.emit (Rest.setObj (.refl u) found kind ?_) _
    rfl
  split at ok
  · cases ok
    refine ⟨kept, fun q mem => ?_⟩
    obtain rfl := List.mem_singleton.mp mem
    exact other
  · cases ok
    exact ⟨kept, fun q mem => absurd mem List.not_mem_nil⟩

theorem restEnds : ∀ {os : List ObjId} {u n : Machine P} {ps : List Pending},
    endHandles u s os = .ok (n, ps) → (∀ o ∈ os, u.unshared o = true) → Rest u n ∧ ∀ q ∈ ps, Cleans u q
  | [], u, n, ps, ok, _ => by
    cases ok
    exact ⟨.refl _, fun q mem => absurd mem List.not_mem_nil⟩
  | o :: os, u, n, ps, ok, other => by
    rw [endHandles] at ok
    split at ok <;> try contradiction
    rename_i u₁ p first
    split at ok <;> try contradiction
    rename_i u₂ q rest
    cases ok
    obtain ⟨kept, new⟩ := restEnd first (other o List.mem_cons_self)
    obtain ⟨kept', new'⟩ := restEnds rest fun i mem => by
      rw [kept.unshared]
      exact other i (List.mem_cons_of_mem _ mem)
    refine ⟨kept.trans kept', fun e mem => ?_⟩
    rcases List.mem_append.mp mem with mem | mem
    · exact new e mem
    · exact kept.cleans (new' e mem)

/-- The record a strand has after some of its cleanup: what it runs is as it
was, and what it owes further is cleanup or was owed. -/
structure After (u : Machine P) (y y' : Strand P) : Prop where
  id : y'.id = y.id
  frames : y'.frames = y.frames
  mode : y'.mode = y.mode
  holding : y'.holding = y.holding
  reach : y'.reach = y.reach
  completed : y'.completed = y.completed
  owes : ∀ q ∈ y'.pending, q ∈ y.pending ∨ Cleans u q

theorem After.refl (u : Machine P) (y : Strand P) : After u y y :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ h => .inl h⟩

section
variable [Code C P] {c : C} {env : Env}

/-- One step of the cleanup. -/
theorem cleanupRest (owned : CleanupOwned u) (frozen : FrozenHoldsNoShared u) (look : u.strand? s = some x)
    (cleans : u.cleansNext s = true) (step : stepAt c env u (.strand s) = some n) :
    Rest u n ∧ ∃ x', n.strand? s = some x' ∧ After u x x' := by
  obtain ⟨b, es, raw⟩ := stepBy_next (step : stepBy c env u s = some n)
  rw [ReplaySteps.commitOf step raw]
  obtain ⟨hend, ⟨x₁, look₁, active⟩, room⟩ := stepStrand_next_shape raw
  cases Option.some.inj (look.symm.trans look₁)
  have id : x.id = s := Machine.strand?_id look
  simp only [Machine.cleansNext, look, active, Bool.not_false, Bool.true_and] at cleans
  cases owes : x.pending with
  | nil => simp [owes] at cleans
  | cons p rest =>
    have entry : u.cleanupEntry p = true := by simpa [owes] using cleans
    have r := owned.queued x (List.mem_of_find?_eq_some look) p (by rw [owes]; exact List.mem_cons_self) entry
    rw [stepStrand_pending hend look active room owes] at raw
    have after : ∀ (u₁ : Machine P) (more : List Pending), u₁.strands = u.strands → Rest u u₁ →
        (∀ q ∈ more, Cleans u q) →
        Rest u (commit (u₁.setStrand { x with steps := x.steps + 1, pending := more ++ rest }) es) ∧
          ∃ x', (commit (u₁.setStrand { x with steps := x.steps + 1, pending := more ++ rest }) es).strand? s =
            some x' ∧ After u x x' := by
      intro u₁ more strands kept new
      refine ⟨kept.same rfl rfl, { x with steps := x.steps + 1, pending := more ++ rest }, ?_,
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun q mem => ?_⟩⟩
      · exact FrameStep.strand?_setStrand_self u₁ id (y := x) (by
          unfold Machine.strand?
          rw [strands]
          exact look)
      · rcases List.mem_append.mp mem with mem | mem
        · exact .inr (new q mem)
        · exact .inl (by rw [owes]; exact List.mem_cons_of_mem _ mem)
    cases p with
    | drop a => simp [Machine.cleanupEntry] at entry
    | endOfLife o' r' =>
      obtain ⟨_, rfl, ob, walk, found, alive, _, walks, _⟩ := r
      have other : ob.kind ≠ .shared := by
        obtain ⟨ob', found', kind⟩ := Machine.unshared_iff.mp (entry : u.unshared o' = true)
        cases found.symm.trans found'
        exact kind
      simp only [pendingStep] at raw
      split at raw <;> try contradiction
      rename_i u₁ more done
      cases raw
      refine after u₁ more (endOfLife_strands done) ?_ ?_
      all_goals
        simp only [endOfLife, found, alive, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at done
        split at done <;> try contradiction
        cases done
      · refine Rest.emit (Rest.setObj (.refl u) found other ?_) _
        rfl
      · intro q mem
        obtain rfl := List.mem_singleton.mp mem
        cases k : ob.kind with
        | shared => exact absurd k other
        | frozen => exact ⟨o', .inl rfl⟩
        | word => exact ⟨o', .inr rfl⟩
    | release p walk =>
      obtain ⟨_, perm, _⟩ := r
      cases clean : u.cleanupObject? p with
      | none => simp [Machine.cleanupEntry, clean] at entry
      | some o' =>
        obtain ⟨ob, found, _, _, rfl⟩ := ReplayCleanup.cleanup_some clean
        have other : ob.kind ≠ .shared := by
          obtain ⟨ob', found', kind⟩ := Machine.unshared_iff.mp (by simpa [Machine.cleanupEntry, clean] using entry)
          cases found.symm.trans found'
          exact kind
        have root : ∃ i, ob.kind.root o' = .frozen i ∨ ob.kind.root o' = .word i := by
          cases k : ob.kind with
          | shared => exact absurd k other
          | frozen => exact ⟨o', .inl rfl⟩
          | word => exact ⟨o', .inr rfl⟩
        simp only [pendingStep] at raw
        split at raw <;> try contradiction
        rename_i u₁ more done
        cases raw
        have strands := release_strands done
        unfold Kernel.release at done
        split at done <;> try contradiction
        rename_i held store get put
        dsimp only at done
        have put' : Rest u (({ u with store } : Machine P).emit x.id
            [.access { kind := .consume, place := ⟨ob.kind.root o', []⟩ }]) := by
          refine Rest.emit (u := u) (m := ({ u with store } : Machine P))
            ⟨fun _ => rfl, fun _ _ _ => Iff.rfl, fun r nf nw => ?_, fun r => ?_⟩ _
          · refine Store.put_root_other put fun e => ?_
            obtain ⟨i, h | h⟩ := root
            · exact nf i (e.trans h)
            · exact nw i (e.trans h)
          · by_cases e : r = ob.kind.root o'
            · subst e
              have put : some (u.store.setRoot (ob.kind.root o') none) = some store := put
              rw [← Option.some.inj put]
              exact .inr (Store.root?_setRoot_self _ _ _)
            · exact .inl (Store.put_root_other put e)
        have quiet : Rest u u₁ ∧ ∀ q ∈ more, Cleans u q := by
          cases held with
          | ref =>
            try dsimp only at done
            cases done
            exact ⟨put', fun q mem => absurd mem List.not_mem_nil⟩
          | range =>
            try dsimp only at done
            cases done
            exact ⟨put', fun q mem => absurd mem List.not_mem_nil⟩
          | owned v =>
            have here : u.store.root? (ob.kind.root o') = some (.owned v) := get
            have all : ∀ i ∈ walk v, u.unshared i = true := by
              intro i mem
              have mem := (perm v get).mem_iff.mp mem
              obtain ⟨w, look', _⟩ := owned.live _ (mem_roots_of_root? here) i mem
              have none := frozen _ _ here (by obtain ⟨j, h⟩ := root; exact ⟨j, h⟩)
              simp only [Machine.holdsShared, List.any_eq_false] at none
              have := none i mem
              rw [look'] at this
              exact Machine.unshared_iff.mpr ⟨w, look', by simpa using this⟩
            have ends : ∀ {w : Machine P}, Rest u w → endHandles w x.id (walk v) = .ok (u₁, more) →
                Rest u u₁ ∧ ∀ q ∈ more, Cleans u q := by
              intro w kept ok
              obtain ⟨kept', new⟩ := restEnds ok fun i mem => by rw [kept.unshared]; exact all i mem
              exact ⟨kept.trans kept', fun q mem => kept.cleans (new q mem)⟩
            try dsimp only at done
            split at done
            · exact ends put' done
            · exact ends (put'.emit _) done
        exact after u₁ more strands quiet.1 quiet.2

/-- The cleanup of strand `t` leaves shared objects, the other roots and what
the strand runs, and brings it to owe no more than cleanup. -/
theorem cleanupRests (handles : HandlesFaithful (P := P) c env.unordered)
    (path : CleanupReaches c env (· = t) u n) :
    Reaches c env.unordered (Machine.start c) u → u.strand? t = some x →
      Rest u n ∧ ∃ x', n.strand? t = some x' ∧ After u x x' := by
  induction path generalizing x with
  | refl u => exact fun _ look => ⟨.refl u, x, look, .refl u x⟩
  | step a b d s own cleans step _ ih =>
    intro reach look
    obtain rfl : s = t := own
    have facts := handles env.unordered a (.refl _) reach
    obtain ⟨kept, x₁, look₁, first⟩ := cleanupRest facts.owed facts.frozen look cleans step
    obtain ⟨kept', x₂, look₂, rest⟩ := ih (reach.tail step) look₁
    refine ⟨kept.trans kept', x₂, look₂, rest.id.trans first.id, rest.frames.trans first.frames,
      rest.mode.trans first.mode, rest.holding.trans first.holding, rest.reach.trans first.reach,
      rest.completed.trans first.completed, fun q mem => ?_⟩
    rcases rest.owes q mem with old | clean
    · exact first.owes q old
    · exact .inr (kept.cleans clean)

end

end MemberCleanup
end Kernel

/-! ## Old names

These names moved to the declarations below when their repeats were merged
(#1917). They are kept only so that work begun before the merge still builds.
#1951 deletes this section. Use the new names in new proofs. -/

namespace Kernel.MemberCleanup
export Kernel.Machine (unshared_iff)
end Kernel.MemberCleanup
