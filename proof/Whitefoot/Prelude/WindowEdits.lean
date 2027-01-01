module

public import Whitefoot.Prelude.LinkedWindows
public import Whitefoot.StateProof.Basics

/-! # Stored window outputs and temporary release owners -/

@[expose] public section


namespace Kernel.Prelude

variable {P : Type} {r : StrandReach} {s t : Store} {acc events : List RowEvent} {ctl : Control P}

private theorem written_step {p : Place} {v : Owned} {k : Row P}
    (ran : execRow r (.write p (.owned v) k) s acc = .ok t events ctl) :
    ∃ u es, s.put (p.redirectBy r.redirect) (some (.owned v)) = some u ∧
      execRow r k u es = .ok t events ctl := by
  simp only [execRow] at ran
  split at ran
  · rename_i u _ put
    exact ⟨u, _, put, ran⟩
  · cases ran

private theorem staging_keeps {a : ActId} {work : List (String × Owned)} {last : Control P}
    {z : Place} (apart : ∀ x ∈ work, ((Place.binding a x.1).redirectBy r.redirect).overlaps z = false)
    (ran : execRow r (work.foldr (fun x rest =>
      Row.write (Place.binding a x.1) (.owned x.2) rest) (.finish last)) s acc = .ok t events ctl) :
    t.get? z = s.get? z := by
  induction work generalizing s acc with
  | nil =>
    simp only [List.foldr_nil, execRow] at ran
    cases ran
    rfl
  | cons x xs ih =>
    rw [List.foldr_cons] at ran
    obtain ⟨u, es, put, rest⟩ := written_step ran
    exact (ih (fun y hy => apart y (List.mem_cons_of_mem _ hy)) rest).trans
      (StateProof.get?_put_apart put (apart x (by simp)))

/-- A clear can still write temporary owners after replacing the window.
Check separation after redirection, including for an overlap member. -/
theorem whole_window_written {tc : TypeCells Ty} {row : WindowRow} {tys : List Ty}
    {a : ActId} {vs : List Owned} {q : Place} {old v : Owned} {out : WinResult} {next : P}
    (whole : (row.op.endsRefs 0 || row.op == .grow || row.op == .growPaged) = true)
    (one : out.windows = [v])
    (apart : (row.op == .clear) = true → ∀ x ∈ clearedOwners out.released,
      ((Place.binding a x.1).redirectBy r.redirect).overlaps (q.redirectBy r.redirect) = false)
    (ran : execRow r (windowEdits tc row tys a vs [(q, old)] out next) s acc = .ok t events ctl) :
    ownedAt t (q.redirectBy r.redirect) = some v := by
  simp only [windowEdits, one, writeWindows, whole, ↓reduceIte] at ran
  obtain ⟨u, es, put, rest⟩ := written_step ran
  have kept : t.get? (q.redirectBy r.redirect) = u.get? (q.redirectBy r.redirect) := by
    split at rest
    · rename_i clear
      split at rest
      · unfold clearExit at rest
        exact staging_keeps (apart clear) rest
      · cases rest
    · simp only [execRow] at rest
      cases rest
      rfl
  simp only [ownedAt, kept, StateProof.get?_put_self put]

private theorem staging_writes {a : ActId} {work : List (String × Owned)} {last : Control P}
    (apart : placesApart (work.map fun x => (Place.binding a x.1).redirectBy r.redirect) = true)
    (ran : execRow r (work.foldr (fun x rest =>
      Row.write (Place.binding a x.1) (.owned x.2) rest) (.finish last)) s acc = .ok t events ctl) :
    ∀ x ∈ work, t.get? ((Place.binding a x.1).redirectBy r.redirect) = some (.owned x.2) := by
  induction work generalizing s acc with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, placesApart, Bool.and_eq_true, List.all_eq_true] at apart
    rw [List.foldr_cons] at ran
    obtain ⟨u, es, put, rest⟩ := written_step ran
    intro y mem
    rcases List.mem_cons.mp mem with eq | later
    · subst y
      refine (staging_keeps (work := xs) (a := a) ?_ rest).trans (StateProof.get?_put_self put)
      intro z hz
      unfold Place.overlaps
      rw [Bool.or_comm]
      exact (Bool.not_eq_true' _).mp (apart.1 _ (List.mem_map_of_mem hz))
    · exact ih apart.2 rest y later

/-- These are the actual contents available to the subsequent scope exit. -/
theorem clear_owners_written {a : ActId} {vs : List Owned} {walk : Owned → List ObjId} {next : P}
    (apart : placesApart ((clearedOwners vs).map fun x =>
      (Place.binding a x.1).redirectBy r.redirect) = true)
    (ran : execRow r (clearExit a walk vs next) s acc = .ok t events ctl) :
    ∀ x ∈ clearedOwners vs,
      t.get? ((Place.binding a x.1).redirectBy r.redirect) = some (.owned x.2) := by
  unfold clearExit at ran
  exact staging_writes apart ran

/-- At the end of the edit row, before any pending releases. The count comes
from the execution, independently of the zip in rowExecuted. -/
theorem whole_window_executed {σ : StateSetting} {params : List (RootEntry σ.toRelSetting)}
    {result : RootEntry σ.toRelSetting} {callee : String} {before : Store}
    {tc : TypeCells Ty} {row : WindowRow} {tys : List Ty} {a : ActId} {vs : List Owned}
    {q : Place} {old : Owned} {out : WinResult} {next : P}
    (op : σ.rowOp callee = some row.op.spelling)
    (gives : storeGives σ row.op.spelling before params = some (out.windows, out.result))
    (places : windowPlaces (σ := σ) params = [q])
    (target : q.redirectBy r.redirect = q)
    (held : ownedOf (some result.held) = some out.result)
    (whole : (row.op.endsRefs 0 || row.op == .grow || row.op == .growPaged) = true)
    (apart : (row.op == .clear) = true → ∀ x ∈ clearedOwners out.released,
      ((Place.binding a x.1).redirectBy r.redirect).overlaps (q.redirectBy r.redirect) = false)
    (ran : execRow r (windowEdits tc row tys a vs [(q, old)] out next) s acc = .ok t events ctl) :
    out.windows.length = 1 ∧ rowExecuted σ callee params result before t = true := by
  have count : out.windows.length = 1 := by
    unfold windowEdits at ran
    exact writeWindows_count ran
  obtain ⟨v, one⟩ := List.length_eq_one_iff.mp count
  have written := whole_window_written whole one apart ran
  rw [target] at written
  refine ⟨count, ?_⟩
  simp [rowExecuted, op, gives, held, places, one, written]

end Kernel.Prelude
