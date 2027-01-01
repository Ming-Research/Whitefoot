module

public import Whitefoot.ThirdCaseProof.Caller

/-! Replay a row with the caller's roots present. The premise examines
the accesses actually made, including the resolved targets of references. -/

@[expose] public section

namespace Kernel.HeapCase

variable {start : EntryStart} {P : Type} {s t : Store}

def localRoot (base : Nat) : Root → Bool
  | .binding a _ => decide (base ≤ a.2)
  | _ => false

def localEvent (base : Nat) : RowEvent → Bool
  | .access a _ => !a.claim && localRoot base a.place.root
  | .refBind .. => true

theorem local_read (args : start.args = []) {r : Root}
    (valid : localRoot start.act.2 r = true) (s : Store) :
    (retain start s).root? r = s.root? r := by
  cases r with
  | binding a x => exact (apart_of_entry args (a := a) (of_decide_eq_true valid)).read s x
  | _ => cases valid

theorem local_get (args : start.args = []) {p : Place}
    (valid : localRoot start.act.2 p.root = true) (s : Store) :
    (retain start s).get? p = s.get? p := by
  simp only [Store.get?, local_read args valid]

theorem local_defined (args : start.args = []) {a : Access}
    (valid : localRoot start.act.2 a.place.root = true) (s : Store) (hs : List ObjId) :
    a.defined (retain start s) hs = a.defined s hs := by
  have root : (retain start s).rootExists a.place.root = s.rootExists a.place.root := by
    cases a.place.root <;> rfl
  simp only [Access.defined, Store.placeExists, Store.holds, Store.get?, root, local_read args valid]

theorem local_put (args : start.args = []) {p : Place}
    (valid : localRoot start.act.2 p.root = true) {v : Option Held} (put : s.put p v = some t) :
    (retain start s).put p v = some (retain start t) := by
  have set (w : Option Held) :
      (retain start s).setRoot p.root w = retain start (s.setRoot p.root w) := by
    cases hr : p.root <;> rw [hr] at valid
    case binding a x => exact (apart_of_entry args (a := a) (of_decide_eq_true valid)).write s x w
    all_goals cases valid
  suffices (retain start s).put p v = (s.put p v).map (retain start) by rw [this, put]; rfl
  simp only [Store.put, local_read args valid]
  split
  · exact congrArg some (set _)
  · split <;> simp [Option.map_map, Function.comp_def, set]

private theorem writes_access (a : Access) (v : Held) :
    RowEvent.access a none ∈ RowEvent.ofWrite a a.place v := by
  unfold RowEvent.ofWrite
  split <;> exact List.mem_cons_self

/-- The induction also returns locality of the earlier events. In each
branch the continuation therefore justifies replaying the current access. -/
theorem retain_row (args : start.args = []) {r : StrandReach} {row : Row P}
    {acc es : List RowEvent} {ctl : Control P}
    (ran : execRow r row s acc = .ok t es ctl)
    (events : es.all (localEvent start.act.2) = true) :
    acc.all (localEvent start.act.2) = true ∧
    execRow r row (retain start s) acc = .ok (retain start t) es ctl := by
  induction row generalizing s acc with
  | outside => cases ran
  | finish => cases ran; exact ⟨events, rfl⟩
  | read p k ih =>
    rw [execRow] at ran ⊢
    split at ran
    · rename_i v defn get
      obtain ⟨prior, replay⟩ := ih v ran
      rw [List.all_append, Bool.and_eq_true, List.all_cons, List.all_nil, Bool.and_true] at prior
      refine ⟨prior.1, ?_⟩
      rw [local_defined args (a := {kind := .read, place := p.redirectBy r.redirect}) prior.2,
        local_get args (p := p.redirectBy r.redirect) prior.2, defn, get]
      exact replay
    · cases ran
  | consume p k mark ih =>
    rw [execRow] at ran ⊢
    split at ran
    · rename_i v u defn get put
      obtain ⟨prior, replay⟩ := ih v ran
      rw [List.all_append, Bool.and_eq_true, List.all_cons, List.all_nil, Bool.and_true] at prior
      refine ⟨prior.1, ?_⟩
      let a : Access := { kind := .consume, place := p.redirectBy r.redirect, updateTarget := mark }
      rw [local_defined args (a := a) prior.2, local_get args (p := p.redirectBy r.redirect) prior.2,
        local_put args prior.2 put, defn, get]
      exact replay
    · cases ran
  | write p v next ih =>
    rw [execRow] at ran ⊢
    split at ran
    · rename_i u defn put
      obtain ⟨prior, replay⟩ := ih ran
      rw [List.all_append, Bool.and_eq_true] at prior
      let a : Access := {kind := .write, place := p.redirectBy r.redirect}
      have valid : localRoot start.act.2 a.place.root = true :=
        List.all_eq_true.mp prior.2 _ (writes_access a v)
      refine ⟨prior.1, ?_⟩
      rw [local_defined args (a := a) valid, local_put args valid put, defn]
      exact replay
    · cases ran
  | claim p update k ih =>
    rw [execRow] at ran
    split at ran
    · rename_i old _ _
      split at ran
      · have prior := (ih old ran).1
        simp [localEvent] at prior
      · split at ran
        · have prior := (ih old ran).1
          simp [localEvent] at prior
        · cases ran
    · cases ran

end Kernel.HeapCase
