module

public import Whitefoot.ThirdCaseProof.Windows
public import Whitefoot.Determinism

/-! Check which part of the store the root step uses, then replay that
same step, with its original effects, in the presence of the caller. -/

@[expose] public section

namespace Kernel.HeapCase

variable {start : EntryStart} {l : Linked} {m n : M} {env : Env} {st : Strand Point}
  {es : List Effect}

def localRow (base : Nat) (l : Linked) (m : M) (st : Strand Point) : Bool :=
  match st.frames with
  | [] => false
  | f :: stack =>
    match execRow st.reach (Code.rowAt l.code f.point f.act) m.store [] with
    | .stuck _ => false
    | .ok store evs ctl =>
      let boundary := windowBoundary l.code m.store store st f stack ctl
      let kinds := (rowStamp l.code m store st f stack ctl).kinds evs
      let after := ({ m with store } : M).emit st.id kinds
      evs.all (localEvent base) && localWindows base l m st f stack &&
        localControl base after (windowStrand st stack ctl boundary) f stack ctl

def localPending (base : Nat) (m : M) : Pending → Bool
  | .release p walk =>
    localRoot base p.root && (m.store.put p none).isSome &&
      match m.store.get? p with
      | some (.owned v) => (walk v).isEmpty
      | _ => false
  | _ => false

def localStep (base : Nat) (l : Linked) (m : M) : Bool :=
  match m.strand? [] with
  | none => false
  | some st =>
    match st.mode with
    | .run =>
      match st.pending with
      | p :: _ => localPending base m p
      | [] => localRow base l m { st with steps := st.steps + 1 }
    | _ => false

private theorem noClaims {base : Nat} {evs : List RowEvent}
    (events : evs.all (localEvent base) = true) (m : M) :
    m.noteClaims (RowEvent.accesses evs) = m := by
  induction evs with
  | nil => rfl
  | cons e evs ih =>
    rw [List.all_cons, Bool.and_eq_true] at events
    cases e with
    | refBind => exact ih events.2
    | access a v =>
      have quiet : a.claim = false := by
        have h := events.1
        simp only [localEvent, Bool.and_eq_true, Bool.not_eq_true'] at h
        exact h.1
      simpa only [Machine.noteClaims, RowEvent.accesses, List.filterMap_cons, List.foldl_cons,
        quiet] using ih events.2

theorem extend_rowStep (args : start.args = [])
    (valid : localRow start.act.2 l m st = true)
    (step : rowStep l.code env m st = .next n es) :
    rowStep l.code env (extend start m) st = .next (extend start n) es := by
  cases frames : st.frames with
  | nil => simp [localRow, frames] at valid
  | cons f stack =>
    cases ran : execRow st.reach (Code.rowAt l.code f.point f.act) m.store [] with
    | stuck => simp [localRow, frames, ran] at valid
    | ok t evs ctl =>
      simp only [localRow, frames, ran, Bool.and_eq_true] at valid
      have replay := (retain_row args ran valid.1.1).2
      obtain ⟨boundary, stamp⟩ := extend_windows args valid.1.2 t ctl
      simp only [rowStep, frames, ran, show (extend start m).store = retain start m.store from rfl,
        replay, boundary, stamp, noClaims valid.1.1, extend_store, extend_emit] at step ⊢
      exact extend_control args valid.2 step

theorem extend_pending (args : start.args = []) {p : Pending}
    (valid : localPending start.act.2 m p = true)
    (step : pendingStep m st p = .next n es) :
    pendingStep (extend start m) st p = .next (extend start n) es := by
  cases p with
  | release p walk =>
    simp only [localPending, Bool.and_eq_true] at valid
    obtain ⟨⟨root, stored⟩, handles⟩ := valid
    obtain ⟨s, put⟩ := Option.isSome_iff_exists.mp stored
    split at handles
    · rename_i v get
      have empty := List.isEmpty_iff.mp handles
      cases done : release walk m st.id p with
      | error => simp [pendingStep, done] at step
      | ok pair =>
        obtain ⟨after, ps⟩ := pair
        have replay := extend_release args root get put empty done
        simp only [pendingStep, done, replay, show (extend start m).store = retain start m.store from rfl,
          local_get args root] at step ⊢
        cases step
        rfl
    · cases handles
  | _ => cases valid

theorem extend_step (args : start.args = [])
    (valid : localStep start.act.2 l m = true)
    (step : stepStrand l.code env m [] = .next n es) :
    stepStrand l.code env (extend start m) [] = .next (extend start n) es := by
  obtain ⟨live, ⟨s, here, running⟩, available⟩ := stepStrand_next_shape step
  have mode : s.mode = .run := by
    cases h : s.mode <;> simp [localStep, here, h] at valid ⊢
  have live' : (extend start m).ended = none := live
  have here' : (extend start m).strand? [] = some s := here
  have available' : (extend start m).exhausted env = false := available
  cases hp : s.pending <;>
    simp only [localStep, here, mode, hp] at valid <;>
    simp only [stepStrand, live, live', here, here', running, available, available',
      Bool.false_eq_true, ↓reduceIte, hp, mode] at step ⊢
  · exact extend_rowStep args valid step
  · exact extend_pending args valid step

end Kernel.HeapCase
