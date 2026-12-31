module

public import Whitefoot.SafetyProof.MemberEntry
public import Whitefoot.OwnProofs.FirstAccess
public import Whitefoot.OwnProofs.CutRow
public import Whitefoot.ConcurrencyProof.StorePut
public import Whitefoot.ConcurrencyProof.SerialMemberCalls

@[expose] public section


namespace Kernel

/-- Split by write number. Equal destinations need not receive equal values. -/
theorem SerialMemberCalls.Puts.atIndex {s t : Store} {ps : List (Place × Held)}
    (h : SerialMemberCalls.Puts s ps t) {i : Nat} {x : Place × Held} (at_i : ps[i]? = some x) :
    ∃ u v, SerialMemberCalls.Puts s (ps.take i) u ∧ u.placeExists x.1 = true ∧
      u.put x.1 (some x.2) = some v ∧ SerialMemberCalls.Puts v (ps.drop (i+1)) t := by
  induction ps generalizing s i with
  | nil => simp at at_i
  | cons a ps ih =>
    obtain ⟨w, live, put, rest⟩ := h
    cases i with
    | zero =>
      obtain rfl : a = x := Option.some.inj at_i
      exact ⟨s, w, rfl, live, put, rest⟩
    | succ i =>
      obtain ⟨u, v, pre, there, wrote, post⟩ := ih rest (i := i) at_i
      exact ⟨u, v, ⟨w, live, put, pre⟩, there, wrote, post⟩

namespace MemberEntry

variable {P : Type} {r : StrandReach} {start : Row P} {initial : Store}

/-- A reference occupies a whole binding. A keyed slot checks the value
being installed, including when the slot currently holds nothing. -/
def FitsWrite (s : Store) (p : Place) : Held → Prop
  | .owned v => s.takesAt p v = true
  | .ref .. | .range .. => p.path = []

theorem FitsWrite.put {s : Store} {p : Place} {h : Held}
    (fit : FitsWrite s p h) (live : s.placeExists p = true) :
    ∃ t, s.put p (some h) = some t := by
  cases h with
  | owned v =>
    apply StorePut.putDefined (x := some v) live
    intro w eq
    cases eq
    exact fit
  | ref | range =>
    change p.path = [] at fit
    simp only [Store.put, fit]
    exact ⟨_, rfl⟩

/-- Conditions at the next instruction, in the store left by its prefix.
Only a claim needs the old value at a write. -/
def ReadyAt (r : StrandReach) (s : Store) (row : Row P) : Prop :=
  match row.attempt r with
  | .outside _ => False
  | .finish => True
  | .access a value =>
    s.placeExists a.place = true ∧
    (a.kind ≠ .write → s.holds a.place = true) ∧
    (a.kind = .read → a.admitted r.holding = true) ∧
    (a.kind ≠ .read → a.admitted r.writeHolding = true) ∧
    (∀ v, value = some v → FitsWrite s a.place v) ∧
    match row with
    | .claim _ update _ => ∃ old, s.get? a.place = some old ∧
        ∀ v, update old = some v → FitsWrite s a.place v
    | _ => True

def RowReady (r : StrandReach) (start : Row P) (initial : Store) : Prop :=
  ∀ row s acc, RowPrefix r start initial row s acc → ReadyAt r s row

private theorem ordinary {row : Row P} {s : Store} {a : Access} {v : Option Held}
    (ready : ReadyAt r s row) (atRow : row.attempt r = .access a v) (plain : a.claim = false) :
    ∃ added next t, RowAdvance r row s a added next t := by
  unfold ReadyAt at ready
  rw [atRow] at ready
  obtain ⟨live, full, reads, writes, fits, _⟩ := ready
  exact FirstAccess.advance atRow plain live full reads writes fun _ x hx => (fits x hx).put live

theorem runReady (ready : RowReady r start initial) :
    ∃ t evs ctl, RowPrefix r start initial (.finish ctl) t evs ∧
      execRow r start initial [] = .ok t evs ctl := by
  suffices ∀ row s acc, RowPrefix r start initial row s acc →
      ∃ t evs ctl, RowPrefix r start initial (.finish ctl) t evs from by
    obtain ⟨t, evs, ctl, path⟩ := this _ _ _ .entry
    exact ⟨t, evs, ctl, path, (CutRow.path_runs path).trans (by rw [execRow])⟩
  intro row
  induction row with
  | finish ctl => exact fun s acc path => ⟨s, acc, ctl, path⟩
  | outside why => exact fun _ _ path => False.elim (ready _ _ _ path)
  | read p k ih =>
    intro s acc path
    obtain ⟨_, _, _, move⟩ := ordinary (ready _ _ _ path) rfl rfl
    have more := path.step move
    cases move
    exact ih _ _ _ more
  | consume p k mark ih =>
    intro s acc path
    obtain ⟨_, _, _, move⟩ := ordinary (ready _ _ _ path) rfl rfl
    have more := path.step move
    cases move
    exact ih _ _ _ more
  | write p v next ih =>
    intro s acc path
    obtain ⟨_, _, _, move⟩ := ordinary (ready _ _ _ path) rfl rfl
    have more := path.step move
    cases move
    exact ih _ _ more
  | claim p update k ih =>
    intro s acc path
    let a : Access := { kind := .write, place := p.redirectBy r.redirect, claim := true }
    obtain ⟨live, _, _, writes, _, old, get, fit⟩ := ready _ _ _ path
    have allowed := writes (by simp)
    have hd : a.defined s r.writeHolding = true := by
      simp only [Access.defined, a, live, allowed, beq_self_eq_true, Bool.true_or, Bool.and_self]
    cases hu : update old with
    | none => exact ih old s _ (path.step (.claim rfl hd get hu rfl))
    | some v =>
      obtain ⟨t, put⟩ := (fit v hu).put live
      exact ih old t _ (path.step (.claim rfl hd get hu put))

end MemberEntry
end Kernel
