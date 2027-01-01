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

/-- A clear can still write temporary owners after its one write to the
window. Check separation after redirection, including for an overlap member. -/
theorem single_edit_written {tc : TypeCells Ty} {row : WindowRow} {tys : List Ty}
    {a : ActId} {vs : List Owned} {q : Place} {v result : Owned} {next : P}
    (apart : (row.op == .clear) = true → ∀ x ∈ clearedOwners (vs.filter Owned.releaseWork),
      ((Place.binding a x.1).redirectBy r.redirect).overlaps (q.redirectBy r.redirect) = false)
    (ran : execRow r (windowWrites tc row tys a vs [(q, v)] result next) s acc = .ok t events ctl) :
    ownedAt t (q.redirectBy r.redirect) = some v := by
  simp only [windowWrites, List.foldr_cons, List.foldr_nil] at ran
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

/-- An operation that reads and replaces its whole window asks the evaluator
itself, so its one write and its result are the evaluator's. -/
theorem whole_edit {row : WindowRow} {tys : List Ty} {p : Place} {ks : List Place} {args : List Held}
    {edit : WindowEdit} {vs : List Owned} {writes : List (Place × Owned)} {result : Owned}
    (whole : row.op = .placeFront ∨ row.op = .takeFront ∨ row.op = .grow ∨ row.op = .growPaged)
    (edited : windowEdit row tys (.ref p ks :: args) [] = some edit)
    (finished : edit.finish vs = some (writes, result)) :
    edit.inputs = [(p, false)] ∧ ∃ ws out v, row.eval Layouts.machine tys (vs ++ ws) = some out ∧
      out.windows = [v] ∧ writes = [(p, v)] ∧ result = out.result := by
  unfold windowEdit at edited
  rcases whole with op | op | op | op
  all_goals
    simp only [op] at edited
    obtain ⟨ws, _, made⟩ := Option.bind_eq_some_iff.mp edited
    cases Option.some.inj made
    obtain ⟨out, evaluated, made⟩ := Option.bind_eq_some_iff.mp finished
    split at made
    · rename_i v one
      cases Option.some.inj made
      exact ⟨rfl, ws, out, v, evaluated, one, rfl, rfl⟩
    · cases made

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

/-- At the end of the row of an operation that replaces its whole window
(`whole_edit`), before any pending releases. -/
theorem whole_window_executed {σ : StateSetting} {params : List (RootEntry σ.toRelSetting)}
    {result : RootEntry σ.toRelSetting} {callee : String} {before : Store}
    {tc : TypeCells Ty} {row : WindowRow} {tys : List Ty} {a : ActId} {vs : List Owned}
    {q : Place} {v given : Owned} {next : P}
    (op : σ.rowOp callee = some row.op.spelling)
    (gives : storeGives σ row.op.spelling before params = some ([v], given))
    (places : windowPlaces (σ := σ) params = [q])
    (target : q.redirectBy r.redirect = q)
    (held : ownedOf (some result.held) = some given)
    (apart : (row.op == .clear) = true → ∀ x ∈ clearedOwners (vs.filter Owned.releaseWork),
      ((Place.binding a x.1).redirectBy r.redirect).overlaps (q.redirectBy r.redirect) = false)
    (ran : execRow r (windowWrites tc row tys a vs [(q, v)] given next) s acc = .ok t events ctl) :
    rowExecuted σ callee params result before t = true := by
  have written := single_edit_written apart ran
  rw [target] at written
  simp [rowExecuted, op, gives, held, places, written]

end Kernel.Prelude
