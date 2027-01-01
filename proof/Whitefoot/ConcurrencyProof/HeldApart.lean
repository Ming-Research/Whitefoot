module

public import Whitefoot.ConcurrencyProof.StepWalk
public import Whitefoot.ConcurrencyProof.OwnStep

/-! # No object is held by two strands

At every machine an execution reaches, two strands of different ids hold no
object in common (`heldApart`), whatever the code: the first half of
[SHARE-3]'s exclusive access (`AtomicExclusive`). A strand can acquire the objects
when reserving them for a guard or taking effect directly. Neither step
can acquire an object another strand holds. A successful guard keeps the
reservation and a retry releases it. A new strand holds nothing.

The step function's cases are those of the walk over every kind of step
(`StepWalk`), of which `movesWalk` and `movesHost` are an instance. The
statement of a starter that a member runs within (`Strand.within`) is not
counted here: it is the holding of the strand that started the member.

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine.
-/

@[expose] public section


namespace Kernel
namespace HeldApart

variable {P : Type}

/-- What a step of strand `s` from `a` leaves of the objects strands hold:
each strand of `m` is one of `a`, holds nothing, or is `s` and holds only what
it held at `a` and what no other strand of `a` holds. -/
def Moves (s : StrandId) (a m : Machine P) : Prop :=
  ∀ y ∈ m.strands, y ∈ a.strands ∨ y.holding = [] ∨
    (y.id = s ∧ ∃ x, a.strand? s = some x ∧ Takes a s x y)

namespace Moves

variable {s : StrandId} {a m n : Machine P}

theorem refl (s : StrandId) (a : Machine P) : Moves s a a := fun _ hy => .inl hy

theorem same (h : Moves s a m) (e : n.strands = m.strands) : Moves s a n := by
  intro y hy
  rw [e] at hy
  exact h y hy

theorem set (h : Moves s a m) {x st : Strand P} (hs : a.strand? s = some x) (hid : st.id = s)
    (take : Takes a s x st) : Moves s a (m.setStrand st) := by
  intro y hy
  rcases FrameStep.setStrand_mem hy with rfl | old
  · exact .inr (.inr ⟨hid, x, hs, take⟩)
  · exact h y old

theorem append (h : Moves s a m) {z : Strand P} (e : n.strands = m.strands ++ [z])
    (none : z.holding = []) : Moves s a n := by
  intro y hy
  rw [e] at hy
  rcases List.mem_append.mp hy with old | new
  · exact h y old
  · obtain rfl := List.mem_singleton.mp new
    exact .inr (.inl none)

theorem startNext_holds (m : Machine P) (y o : StrandId) (site : Nat) (cells : List Cell)
    (r : StrandReach) (k : Nat) (entry : P) (args : List (String × Held)) :
    ∃ z : Strand P, (startNext m y o site cells r k entry args).strands = m.strands ++ [z] ∧
      z.holding = [] := by
  unfold startNext
  rw [Machine.emit_strands]
  exact ⟨_, rfl, rfl⟩

theorem launch {y o : StrandId} (site : Nat) (cells : List Cell) (r : StrandReach) :
    ∀ (entries : List (P × List (String × Held))) (m : Machine P) (i : Nat),
      Moves s a m → Moves s a (startMembers m y o site cells r i entries).1
  | [], _, _, h => h
  | (entry, args) :: rest, m, i, h => by
    rw [startMembers_cons]
    obtain ⟨z, e, hz⟩ := startNext_holds m y o site cells r i entry args
    exact launch site cells r rest _ (i + 1) (h.append e hz)

end Moves

/-- A record that holds what the strand's record at `a` holds takes nothing. -/
theorem takes_same {a : Machine P} {s : StrandId} {x st : Strand P} (e : st.holding = x.holding) :
    Takes a s x st := fun o ho => .inl (by rw [← e]; exact ho)

theorem movesWalk {C : Type} [Code C P] (c : C) (env : Env) (s : StrandId) :
    StepWalk c env s (Moves (P := P) s) where
  pending := by
    intro a n x st p es h hs ok hid hp hfr hsteps hm same
    have take : Takes a s x st := takes_same same.holding
    cases p with
    | release q w =>
      cases hr : Kernel.release w a st.id q with
      | error _ => simp [pendingStep, hr] at ok
      | ok res =>
        obtain ⟨b, more⟩ := res
        simp only [pendingStep, hr] at ok
        cases ok
        exact (h.same (release_strands hr)).set hs hid take
    | endOfLife o rcv =>
      cases hr : endOfLife a st.id o rcv with
      | error _ => simp [pendingStep, hr] at ok
      | ok res =>
        obtain ⟨b, more⟩ := res
        simp only [pendingStep, hr] at ok
        cases ok
        exact (h.same (endOfLife_strands hr)).set hs hid take
    | drop act =>
      simp only [pendingStep] at ok
      split at ok
      · cases ok
      · cases ok
        exact (h.same (by rw [Machine.dropActivation_strands, Machine.emit_strands])).set hs hid take
  row := fun h _ _ => h.same (by rw [Machine.noteClaims_strands, Machine.emit_strands])
  set := fun h hs hid _ _ _ _ _ take => h.set hs hid take
  emit := fun h _ _ => h.same (Machine.emit_strands _ _ _)
  ended := fun h => h.same rfl
  drop := fun h _ _ => h.same rfl
  write := fun h ok _ => h.same (lifecycleWrite_strands ok)
  guardReturn := by
    intro a m n x st g f eff es h hs hid _ _ _ _ _ _ _ held _ _ _ ok
    obtain ⟨u, y, rfl, id, _, holds, kept, _⟩ := StepWalk.finish_records ok
    have prior : Moves s a u := fun z hz => h z (kept z hz)
    refine prior.set hs (id.trans hid) ?_
    rcases holds with same | free
    · exact takes_same (same.trans held)
    · intro o mem
      rw [free] at mem
      cases mem
  counts := fun h _ _ _ _ => h.same rfl
  call := fun h _ _ => h.same (by rw [OwnStep.setCounts_strands, Machine.emit_strands] <;> rfl)
  start := by
    intro a m y o entry args dest walk h ho hx source
    refine h.append
      (z := { id := o ++ [(m.counts o).started],
              frames := [{ point := entry, act := (o ++ [(m.counts o).started], 0),
                           origin := o ++ [(m.counts o).started] }],
              resultTo := dest, resultRelease := walk }) ?_ rfl
    rw [Machine.emit_strands, OwnStep.setCounts_strands] <;> rfl
  launch := fun h _ _ => Moves.launch _ _ _ _ _ _ h
  inOrder := fun h _ _ => h.same (OwnStep.inOrderMembers_strands _ _ _ _ _)
  create := fun h _ ok _ _ _ => h.same (by rw [OwnStep.setCounts_strands, create_strands ok])
  share := fun h ok _ _ => h.same (OwnStep.share_strands ok)
  close := fun h ok hs hid _ _ _ _ _ _ _ take => (h.same (OwnStep.close_strands ok)).set hs hid take
  begin := fun h ok _ => h.same (OwnStep.begin_strands ok)
  complete := fun h ok hs hid _ _ _ _ _ take =>
    (h.same (OwnStep.complete_strands _ ok)).set hs hid take
  reduce := fun h ok _ => h.same (OwnStep.reduceCells_strands _ ok)
  results := fun h ok _ => h.same (OwnStep.joinResults_strands _ ok)
  commit := fun h => h.same rfl
  note := fun h => h.same rfl

theorem movesHost (s : StrandId) : HostWalk s (Moves (P := P) s) where
  mark := fun h => h.same rfl
  produced := fun {_ _ x _} _ h get _ _ => h.set get (StepWalk.found_id get : x.id = s) (takes_same rfl)
  hostEnded := fun h => h.same rfl

/-- Two strands of different ids hold no object in common. -/
def Apart (m : Machine P) : Prop :=
  ∀ x ∈ m.strands, ∀ y ∈ m.strands, x.id ≠ y.id → ∀ o ∈ x.holding, o ∉ y.holding

theorem Moves.apart {s : StrandId} {a m : Machine P} (h : Moves s a m) (old : Apart a) : Apart m := by
  -- What the stepping strand holds, no strand of `a` of another id holds.
  have away : ∀ {x st y : Strand P} {o : ObjId}, a.strand? s = some x → Takes a s x st →
      y ∈ a.strands → y.id ≠ s → o ∈ st.holding → o ∉ y.holding := by
    intro x st y o hs take hy ne ho
    rcases take o ho with had | free
    · exact old x (List.mem_of_find?_eq_some hs) y hy
        (by rw [StepWalk.found_id hs]; exact fun e => ne e.symm) o had
    · exact free y hy ne
  intro x hx y hy ne o ho held
  rcases h x hx with hx | none | ⟨hxs, x', hs, take⟩
  · rcases h y hy with hy | none | ⟨hys, y', hs, take⟩
    · exact old x hx y hy ne o ho held
    · rw [none] at held
      cases held
    · exact away hs take hx (by rw [← hys]; exact ne) held ho
  · rw [none] at ho
    cases ho
  · rcases h y hy with hy | none | ⟨hys, _⟩
    · exact away hs take hy (by rw [← hxs]; exact fun e => ne e.symm) ho held
    · rw [none] at held
      cases held
    · exact ne (hxs.trans hys.symm)

end HeldApart

/-- [SHARE-3]: at every machine an execution reaches, no two strands hold one
object at once. -/
theorem heldApart {C P : Type} [Code C P] {c : C} {env : Env} {m : Machine P}
    (reach : Reaches c env (Machine.start c) m) : HeldApart.Apart m := by
  refine reaches_invariant HeldApart.Apart ?_ (fun a b src _ old step => ?_) reach
  · intro x _ y hy _ o _ held
    simp only [Machine.start, Machine.startAt, List.mem_singleton] at hy
    subst hy
    cases held
  · exact (StepWalk.source (HeldApart.movesWalk c env src.concerns) (HeldApart.movesHost src.concerns)
      (HeldApart.Moves.refl _ _) step).apart old

/-! ## At a machine of a run -/

section
variable {C P Ty : Type} [Code C P] {R : SeqRun C P Ty} {m : Machine P}

theorem SeqRun.At.heldApart (h : R.At m) : HeldApart.Apart m := by
  refine h.invariant HeldApart.Apart ?_ fun a b src here old goes => ?_
  · intro x _ y hy _ o _ held
    simp only [Machine.start, Machine.startAt, List.mem_singleton] at hy
    subst hy
    cases held
  · refine (StepWalk.goes (HeldApart.movesWalk R.code R.env src.concerns) (HeldApart.movesHost src.concerns)
      (HeldApart.Moves.refl _ _) rfl rfl (here.steps goes) (fun _ _ k => k.same rfl)
      fun x _ _ _ _ turn => ?_).apart old
    exact (HeldApart.Moves.refl _ _).set turn.found
      (show x.id = _ from StepWalk.found_id (m := _) turn.found) (HeldApart.takes_same rfl)

end

end Kernel
