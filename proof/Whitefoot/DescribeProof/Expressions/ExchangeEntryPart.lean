module

public import Whitefoot.DescribeProof.Expressions.ExchangePaths
public import Whitefoot.StateProof.Beside

/-! # Sparse slots below a changed version [OP-11] -/

@[expose] public section

namespace Kernel.DescribeProof

open StateProof StateProof.Writes ReferencesSelect

variable {σ : StateSetting} {path k slot : Path} {A B y : Owned}

theorem exchange_keyed {m : Sparse} (edit : A.setAt path (some y) = some B)
    (off : ¬ path <+: slot) (old : A.at? slot = some (.keyed m)) :
    ∃ n, B.at? slot = some (.keyed n) ∧ n.numbers = m.numbers := by
  by_cases pre : slot <+: path
  · obtain ⟨d,rfl⟩ := pre
    cases d with
    | nil => exact (off (by simp)).elim
    | cons i rest =>
      obtain ⟨_,_,prev,now,sub⟩ := setAt_above slot i rest A B _ edit
      cases Option.some.inj (prev.symm.trans old)
      rcases setAt_tag sub with ⟨_,bad,_⟩ | ⟨_,n,_,rfl⟩
      · cases bad
      exact ⟨n,now,setAt_numbers sub⟩
  obtain ⟨i,r,rfl⟩ := List.exists_cons_of_ne_nil (setAt_ne_nil edit)
  exact ⟨m,((setAt_reads r i A B _ edit).2 slot off pre).trans old,rfl⟩

private theorem entry_empty_suffix {m : Sparse} (ne : slot ≠ [])
    (table : B.at? slot.dropLast = some (.keyed m)) (layout : m.numbers = .map false)
    (got : B.at? slot = some y) : y.partAt [] = true := by
  obtain ⟨r,i,rfl⟩ := snoc_of_ne ne
  rw [List.dropLast_concat] at table
  rw [rel_at?_append,table,Option.bind_some] at got
  have read : (Owned.keyed m).at? [i] = m.get i := by
    simp only [Owned.at?]
    cases m.get i <;> rfl
  rw [read,Sparse.get,layout] at got
  cases found : m.find? i <;> rw [found] at got
  · cases got
    rfl
  rename_i ps
  cases ps <;> cases got <;> rfl

private theorem exchange_entry_tail {m : Sparse} {tail : Path}
    (edit : A.setAt path (some y) = some B) (safe : path <+: slot ++ tail → path = slot ++ tail)
    (ne : slot ≠ []) (table : B.at? slot.dropLast = some (.keyed m)) (layout : m.numbers = .map false)
    (old : (A.at? slot).any (fun c => c.partAt tail) = true) :
    (B.at? slot).any (fun c => c.partAt tail) = true := by
  by_cases pre : slot <+: path
  · obtain ⟨d,rfl⟩ := pre
    have sub : d <+: tail → d = tail := fun h =>
      List.append_cancel_left (safe ((List.prefix_append_right_inj slot).2 h))
    rcases put_child ne edit with ⟨rfl,now⟩ | ⟨c,b,prev,now,_,put⟩
    · rw [← sub List.nil_prefix]
      exact (Option.any_eq_true _ _).2 ⟨y,now,entry_empty_suffix ne table layout now⟩
    refine (Option.any_eq_true _ _).2 ⟨b,now,?_⟩
    by_cases nil : tail = []
    · rw [nil]
      exact entry_empty_suffix ne table layout now
    rw [prev,Option.any_some] at old
    exact exchange_part put sub nil old
  have off : ¬ path <+: slot := by
    intro hit
    exact pre (by rw [safe (hit.trans (List.prefix_append ..))]; exact List.prefix_append ..)
  obtain ⟨i,r,rfl⟩ := List.exists_cons_of_ne_nil (setAt_ne_nil edit)
  rw [(setAt_reads r i A B _ edit).2 slot off pre]
  exact old

theorem exchange_entry_part {src : RangeSource} {idx : String → Option Int} {loc : Option Place}
    {parent capture : Option Held} {ty : Option σ.Ty} {steps : SPath}
    (edit : A.setAt path (some y) = some B) (safe : path <+: k → path = k)
    (old : src.entryPart σ idx loc parent capture ty steps A k = true) :
    src.entryPart σ idx loc parent capture ty steps B k = true := by
  unfold RangeSource.entryPart at old ⊢
  generalize ty.bind σ.referent = view at old ⊢
  cases capture with
  | none => cases old
  | some g =>
    cases g with
    | owned | ref => cases old
    | range =>
      cases steps with
      | nil => cases old
      | cons step rest =>
        cases step with
        | field | payload => cases old
        | index =>
          cases view with
          | none => cases old
          | some =>
            dsimp only at old ⊢
            obtain ⟨el,he,check⟩ := (Option.any_eq_true _ _).1 old
            obtain ⟨same,check⟩ := Bool.and_eq_true_iff.1 check
            obtain ⟨z,hz,check⟩ := (Option.any_eq_true _ _).1 check
            obtain ⟨pos,check⟩ := Bool.and_eq_true_iff.1 check
            obtain ⟨p,hp,check⟩ := (Option.any_eq_true _ _).1 check
            obtain ⟨slot,hs,check⟩ := (Option.any_eq_true _ _).1 check
            refine (Option.any_eq_true _ _).2 ⟨el,he,Bool.and_eq_true_iff.2 ⟨same,
              (Option.any_eq_true _ _).2 ⟨z,hz,Bool.and_eq_true_iff.2 ⟨pos,
              (Option.any_eq_true _ _).2 ⟨p,hp,(Option.any_eq_true _ _).2 ⟨slot,hs,?_⟩⟩⟩⟩⟩⟩
            split at check
            · next m table =>
              obtain ⟨head,last⟩ := Bool.and_eq_true_iff.1 check
              obtain ⟨both,prefixEq⟩ := Bool.and_eq_true_iff.1 head
              obtain ⟨layout,nz⟩ := Bool.and_eq_true_iff.1 both
              have ne : slot ≠ [] := by intro nil; simp [nil] at nz
              have eq : slot ++ k.drop slot.length = k := by
                exact (congrArg (· ++ k.drop slot.length) (eq_of_beq prefixEq).symm).trans (List.take_append_drop ..)
              have off : ¬ path <+: slot.dropLast := by
                intro pre
                have le := pre.length_le
                rw [safe (pre.trans ((List.dropLast_prefix _).trans ⟨_,eq⟩)),List.length_dropLast] at le
                have len := congrArg List.length eq
                rw [List.length_append] at len
                exact ne (List.length_eq_zero_iff.mp (by omega))
              obtain ⟨n,now,numbers⟩ := exchange_keyed edit off table
              rw [now]
              refine Bool.and_eq_true_iff.2 ⟨by rw [numbers]; exact head,?_⟩
              by_cases empty : rest.isEmpty = true
              · rw [ite_eq_left empty] at last ⊢
                exact last
              · rw [ite_eq_right empty] at last ⊢
                exact exchange_entry_tail (tail := k.drop slot.length) edit (by rw [eq]; exact safe) ne now
                  (numbers.trans (of_decide_eq_true layout)) last
            · cases check

end Kernel.DescribeProof
