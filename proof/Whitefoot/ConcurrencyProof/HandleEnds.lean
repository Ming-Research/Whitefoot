import Whitefoot.ConcurrencyProof.MemberInTurn
import Whitefoot.ConcurrencyProof.StepOrders
import Whitefoot.OwnProofs.FirstAccess
import Whitefoot.SafetyMachine

/-!
# The handles a step ends, counted (#1958)

Of the controls only a close and the end of an atomic statement end a handle
(`controlEnds`). So a step that ends one shares none, begins no statement
(`noShare`) and does not end the execution (`endsRunning`), and each object it
ends handles of has exactly those fewer after it (`handlesAfter`). A handle that
a place holds is not among those of a value under another root (`countLeft`).

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine for part L12's simulation.
-/

namespace Kernel
namespace HandleEnds

open StepUses HeldLive

variable {C P : Type} [Code C P] {c : C} {env : Env} {m n : Machine P} {src : StepSource} {s : StrandId}
  {st x : Strand P} {f : Frame P} {callers : List (Frame P)} {ctl : Control P} {accs : List Access}
  {store : Store} {evs : List RowEvent} {es eff : List Effect} {e : Event} {o i : ObjId} {p q : Place}

/-- Of the controls only a close and the end of an atomic statement end a
handle, the latter those of the statements the strand holds. -/
theorem controlEnds (quiet : ∀ y ∈ eff, y = Effect.shared)
    (ok : applyControl env m st f callers ctl accs eff = .next n es)
    (ends : .handleEnd o ∈ es) :
    (∃ h d next, ctl = .close h d next) ∨ ∃ next, ctl = .atomicEnd next ∧ o ∈ st.holding := by
  cases ctl with
  | close h d next => exact .inl ⟨h, d, next, rfl⟩
  | atomicEnd next =>
    refine .inr ⟨next, rfl, ?_⟩
    simp only [applyControl] at ok
    split at ok
    · cases ok
      rcases List.mem_append.mp ends with old | new
      · cases quiet _ old
      · obtain ⟨a, held, eq⟩ := List.mem_map.mp new
        cases eq
        exact held
    · cases ok
  | _ =>
    exfalso
    simp only [applyControl] at ok
    repeat' split at ok
    all_goals first
      | contradiction
      | (cases ok
         first
           | exact nomatch quiet _ ends
           | (rcases List.mem_append.mp ends with old | new
              · exact nomatch quiet _ old
              · simp at new))

/-- A strand that owes nothing and runs rows runs one, then its control. -/
theorem ranOf (look : m.strand? s = some x) (owes : x.pending = []) (mode : x.mode = .run)
    (raw : stepStrand c env m s = .next n es) :
    ∃ f callers store evs ctl, Ran c m x f callers store evs ctl ∧ ∃ u,
      applyControl env u { x with steps := x.steps + 1 } f callers ctl (RowEvent.accesses evs)
        (((RowEvent.accesses evs).filter Access.shared).map fun _ => Effect.shared) = .next n es := by
  obtain ⟨going, ⟨y, look', active⟩, room⟩ := stepStrand_next_shape raw
  cases Option.some.inj (look.symm.trans look')
  rw [stepStrand_row going look active room owes mode] at raw
  unfold rowStep at raw
  split at raw
  · cases raw
  · rename_i f callers frames
    split at raw
    · cases raw
    · rename_i store evs ctl row
      exact ⟨f, callers, store, evs, ctl, ⟨owes, mode, frames, row⟩, _, raw⟩

/-- The control of the row that a strand ran is the one its step applied. -/
theorem ranControl (look : m.strand? s = some x) (ran : Ran c m x f callers store evs ctl)
    (raw : stepStrand c env m s = .next n es) (ends : .handleEnd o ∈ es) :
    (∃ h d next, ctl = .close h d next) ∨ ∃ next, ctl = .atomicEnd next ∧ o ∈ x.holding := by
  obtain ⟨f', callers', store', evs', ctl', ran', u, ok⟩ := ranOf look ran.owes ran.mode raw
  obtain ⟨hf, hfs⟩ := List.cons.inj (ran'.frames.symm.trans ran.frames)
  subst hf hfs
  have same := ran'.row.symm.trans ran.row
  injection same with h1 h2 h3
  subst h1 h2 h3
  refine controlEnds (st := { x with steps := x.steps + 1 }) (fun y hy => ?_) ok ends
  obtain ⟨_, _, eq⟩ := List.mem_map.mp hy
  exact eq.symm

/-! ## A step that ends a handle -/

/-- How often the step from `m` to `n` ends a handle of `o`. -/
abbrev ended (m n : Machine P) (o : ObjId) : Nat := (stepEvents m n).countP (·.kind == .handleEnd o)

section
variable (reach : Reaches c env (Machine.start c) m)
include reach

theorem endsRaw (step : stepAt c env m (.strand s) = some n) (ends : 0 < ended m n o) :
    ∃ b es, stepStrand c env m s = .next b es ∧ n = commit b es ∧ ended m n o = es.count (.handleEnd o) ∧
      .handleEnd o ∈ es := by
  obtain ⟨b, es, raw⟩ := stepBy_next (step : stepBy c env m s = some n)
  have eq : n = commit b es := ReplaySteps.commitOf step raw
  have count : ended m n o = es.count (.handleEnd o) := by
    rw [eq]
    exact StepOrders.handleEnds reach raw o
  exact ⟨b, es, raw, eq, count, List.count_pos_iff.mp (by rw [← count]; exact ends)⟩

variable (step : stepAt c env m src = some n)
include step

/-- A step that ends a handle shares none and begins no statement. -/
theorem noShare (ends : 0 < ended m n o) (he : e ∈ stepEvents m n) :
    e.kind ≠ .share i ∧ e.kind ≠ .atomicBegin i := by
  obtain ⟨j, low, hj⟩ := ObjectPlaces.mem_stepEvents he
  constructor
  · intro kind
    obtain ⟨s, x, prior, source, look, here, _⟩ := HandleOrder.origin reach step low hj
      (show e.kind.usesObject i = true by rw [kind]; simp [EvKind.usesObject, EvKind.objectUse])
    subst source
    obtain ⟨b, es, raw, _, _, mem⟩ := endsRaw reach step ends
    have from' := here.src
    rw [kind] at from'
    cases from' with
    | idle h =>
      have := h i
      simp [EvKind.usesObject, EvKind.objectUse] at this
    | share ran =>
      rcases ranControl look ran raw mem with ⟨_, _, _, eq⟩ | ⟨_, eq, _⟩ <;> cases eq
  · intro kind
    obtain ⟨s, x, prior, source, look, here, _⟩ := HandleOrder.origin reach step low hj
      (show e.kind.usesObject i = true by rw [kind]; simp [EvKind.usesObject, EvKind.objectUse])
    subst source
    obtain ⟨b, es, raw, _, _, mem⟩ := endsRaw reach step ends
    have from' := here.src
    rw [kind] at from'
    cases from' with
    | idle h =>
      have := h i
      simp [EvKind.usesObject, EvKind.objectUse] at this
    | begin ran =>
      rcases ranControl look ran raw mem with ⟨_, _, _, eq⟩ | ⟨_, eq, _⟩ <;> cases eq

/-- A strand's step that ends a handle does not end the execution. -/
theorem endsRunning (live : src ≠ .terminate) (ends : 0 < ended m n o) : n.ended = none := by
  cases h : n.ended with
  | none => rfl
  | some v =>
    exfalso
    have running : m.ended = none := by
      cases h : m.ended with
      | none => rfl
      | some v =>
        have none := endedTakesNoStep C P c env m src (by rw [h]; rfl)
        rw [step] at none
        cases none
    rcases endsOnlyByItsSource C P c env m n src step running (by rw [h]; exact Option.some_ne_none v) with
      eq | ⟨s, fs, ctl, eq, ⟨x, f, store, evs, look, owes, mode, frames, row⟩, how⟩
    · exact live eq
    · subst eq
      obtain ⟨b, es, raw, _, _, mem⟩ := endsRaw reach step ends
      rcases ranControl look ⟨owes, mode, frames, row⟩ raw mem with ⟨_, _, _, is⟩ | ⟨_, is, _⟩ <;>
        rcases how with ⟨_, _, _, is'⟩ | ⟨_, _, _, is'⟩ <;>
        · rw [is] at is'
          cases is'

end

/-! ## The count of an object -/

theorem afterOther (share : e.kind ≠ .share o) (starts : e.kind ≠ .atomicBegin o) (ends : e.kind ≠ .handleEnd o)
    (ob : Obj) : (Obj.after o ob e).handles = ob.handles := by
  unfold Obj.after
  split
  · rename_i x k
    split
    · rename_i eq
      exact (share (by rw [k, eq])).elim
    · rfl
  · rename_i x k
    split
    · rename_i eq
      exact (starts (by rw [k, eq])).elim
    · rfl
  · rename_i x k
    split
    · rename_i eq
      exact (ends (by rw [k, eq])).elim
    · rfl
  · split <;> rfl
  · split <;> rfl
  · rfl

theorem foldEnds : ∀ es : List Event, (∀ e ∈ es, e.kind ≠ .share o ∧ e.kind ≠ .atomicBegin o) →
    ∀ ob : Obj, (es.foldl (Obj.after o) ob).handles = ob.handles - es.countP (·.kind == .handleEnd o)
  | [], _, ob => rfl
  | e :: es, h, ob => by
    rw [List.foldl_cons, foldEnds es (fun e' he => h e' (List.mem_cons_of_mem _ he)), List.countP_cons]
    by_cases is : e.kind = .handleEnd o
    · have one : (Obj.after o ob e).handles = ob.handles - 1 := by simp [Obj.after, is]
      have hit : (e.kind == .handleEnd o) = true := beq_iff_eq.mpr is
      simp only [one, hit, ↓reduceIte]
      omega
    · have none := afterOther (h e List.mem_cons_self).1 (h e List.mem_cons_self).2 is ob
      have miss : (e.kind == .handleEnd o) = false := beq_eq_false_iff_ne.mpr is
      simp only [none, miss, Bool.false_eq_true, ↓reduceIte]
      omega

/-- An object that a step ends handles of has as many fewer after it. -/
theorem handlesAfter (reach : Reaches c env (Machine.start c) m) (step : stepAt c env m src = some n) {ob : Obj}
    (found : m.obj? o = some ob) (ends : 0 < ended m n o) :
    ∃ ob', n.obj? o = some ob' ∧ ob'.handles = ob.handles - ended m n o :=
  ⟨_, ((frameFromEvents C P c env m n src reach step).1 o ob found).1,
    foldEnds _ (fun _ he => noShare reach step ends he) ob⟩

/-- Where a place holds a handle of an object, a value under another root
holds fewer of them than the object has. -/
theorem countLeft (reach : Reaches c env (Machine.start c) m) (counted : HandlesCountedIn m) {ob : Obj}
    (found : m.obj? o = some ob) (live : ob.live = true) {v : Owned} (get : m.store.get? p = some (.owned v))
    (held : m.heldAt o (.place q) = true) (ne : q.root ≠ p.root) : v.handles.count o < ob.handles := by
  have unique : HandleCount.Unique m.store := (reachableWellFormed C P c env m reach).2.1
  obtain ⟨t, put⟩ := FirstAccess.put_none (s := m.store) (q := p) (by simp [Store.holds, get])
  have sum := HandleCount.put_count unique put o
  rw [get] at sum
  have there : t.get? q = some (.owned (.handle o)) := by
    obtain ⟨w, eq, _⟩ := HandleCount.put_root_value put
    rw [eq, FrameStep.get?_of_root (Store.root?_setRoot_other _ w ne)]
    exact of_decide_eq_true held
  obtain ⟨w, stored, has⟩ := Store.handleAtRoot there
    (show o ∈ Held.handleList (.owned (.handle o)) from List.mem_singleton.mpr rfl)
  have pos : 0 < (storeHandles t).count o :=
    List.count_pos_iff.mpr (List.mem_flatMap.mpr ⟨(q.root, w), stored, has⟩)
  have count := counted o ob found live
  have all : (storeHandles m.store).count o ≤ handlesHeld m o := by
    unfold handlesHeld
    exact Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) (Nat.le_add_right _ _)
  have sum : (storeHandles t).count o + v.handles.count o = (storeHandles m.store).count o + 0 := sum
  omega

/-! ## A release that is owed -/

/-- An owed step that ends a handle releases a value, and ends those its walk
visits. -/
theorem owedEnds {r : Pending} (h : pendingStep m st r = .next n es) (mem : .handleEnd o ∈ es) :
    ∃ p walk v, r = .release p walk ∧ m.store.get? p = some (.owned v) ∧ es = (walk v).map Effect.handleEnd ∧
      ∃ u pend, Kernel.release walk m st.id p = .ok (u, pend) ∧
        n = u.setStrand { st with pending := pend ++ st.pending } := by
  cases r with
  | release p walk =>
    cases rel : Kernel.release walk m st.id p with
    | error why => simp [pendingStep, rel] at h
    | ok r =>
      obtain ⟨u, pend⟩ := r
      cases get : m.store.get? p with
      | none =>
        simp only [pendingStep, rel, get] at h
        cases h
        exact absurd mem List.not_mem_nil
      | some held =>
        cases held with
        | owned v =>
          simp only [pendingStep, rel, get] at h
          cases h
          exact ⟨p, walk, v, rfl, get, rfl, u, pend, rel, rfl⟩
        | _ =>
          simp only [pendingStep, rel, get] at h
          cases h
          exact absurd mem List.not_mem_nil
  | endOfLife i r =>
    cases life : Kernel.endOfLife m st.id i r with
    | error why => simp [pendingStep, life] at h
    | ok r =>
      simp only [pendingStep, life] at h
      cases h
      exact absurd mem List.not_mem_nil
  | drop act =>
    simp only [pendingStep] at h
    split at h
    · cases h
    · cases h
      exact absurd mem List.not_mem_nil

end HandleEnds
end Kernel

/-! ## Old names

These names moved to the declarations below when their repeats were merged
(#1917). They are kept only so that work begun before the merge still builds.
#1951 deletes this section. Use the new names in new proofs. -/

section
namespace Kernel.HandleEnds
open StepUses HeldLive
theorem countMap {o : ObjId} : ∀ os : List ObjId, (os.map Effect.handleEnd).count
    (.handleEnd o) = os.count o :=
  fun os => count_handleEnds os o
end Kernel.HandleEnds
end
