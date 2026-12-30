import Whitefoot.Prelude.LinkedWindows
import Whitefoot.StateProof.Basics

/-! # Stored window outputs and temporary release owners -/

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

end Kernel.Prelude
