module

public import Whitefoot.DescribeProof.Returns.WindowLevels

/-! # Paths below each window delivered by a table row -/

@[expose] public section


namespace Kernel.DescribeProof.Returns

variable {σ : StateSetting} {st : State σ} {v : SValuation} {a : ArrivalAt σ}
  {root : String} {p : Place} {old actual out : Owned}

/-- Retain the entire integer, including its width and signedness. -/
def integerPart : Option Owned → Option Owned
  | some (.int b s n) => some (.int b s n)
  | _ => none

private theorem integerPart_eq {x y : Option Owned}
    (same : ∀ b s n, x = some (.int b s n) ↔ y = some (.int b s n)) :
    integerPart x = integerPart y := by
  have absent : ∀ w : Option Owned, (¬ ∃ b s n, w = some (.int b s n)) → integerPart w = none := by
    intro w miss
    cases w with
    | none => rfl
    | some w =>
      cases w with
      | int b s n => exact (miss ⟨b, s, n, rfl⟩).elim
      | _ => rfl
  by_cases hit : ∃ b s n, x = some (.int b s n)
  · obtain ⟨b, s, n, hx⟩ := hit
    exact congrArg integerPart (hx.trans ((same b s n).mp hx).symm)
  rw [absent x hit, absent y]
  rintro ⟨b, s, n, hy⟩
  exact hit ⟨b, s, n, (same b s n).mpr hy⟩

/-- Compare all immediate integers together, except at the final parent
where the path asks only whether there is room for its last step. -/
def windowLevel (w : Option Owned) (s : Path) (i : Nat) : Option (Option Nat × Nat × List (Option Owned)) :=
  (w.bind (·.at? (s.take i))).map fun x =>
    (x.tag?, x.partCount, if i + 1 < s.length then
      (List.range x.partCount).map fun k => integerPart (x.at? [k]) else [])

theorem LevelFrom.equal {s : Path} {i : Nat} {k : Nat}
    (level : LevelFrom out old (s.take i) k (s.drop (i + 1))) :
    windowLevel (some out) s i = windowLevel (some old) s i := by
  obtain ⟨h, g, tag, xs, ys, left, right, _, size, words⟩ := level
  simp only [windowLevel, Option.bind_some, left, right, Option.map_some, Owned.tag?, Owned.partCount]
  by_cases deep : i + 1 < s.length
  · have tail : s.drop (i + 1) ≠ [] := fun empty => Nat.not_le_of_gt deep (List.drop_eq_nil_iff.mp empty)
    have eq : (List.range xs.length).map (fun j => integerPart ((Owned.agg h tag xs).at? [j])) =
        (List.range xs.length).map (fun j => integerPart ((Owned.agg g tag ys).at? [j])) :=
      List.map_congr_left fun j hj => integerPart_eq (words tail j (List.mem_range.mp hj))
    rw [ite_eq_left deep, ite_eq_left deep, ← size, eq]
  · rw [ite_eq_right deep, ite_eq_right deep, size]

theorem PartialOutputs.levels {s : Path} (outputs : PartialOutputs old actual out)
    (before : AbovePath old s) (after : AbovePath actual s) (i : Nat) (lt : i < s.length) :
    windowLevel (some out) s i = windowLevel (some old) s i ∨
    windowLevel (some out) s i = windowLevel (some actual) s i := by
  have cut : s = s.take i ++ s[i] :: s.drop (i + 1) :=
    (List.take_append_drop i s).symm.trans (congrArg (s.take i ++ ·) (List.drop_eq_getElem_cons lt))
  exact (outputs.level before after cut).imp LevelFrom.equal LevelFrom.equal

/-- A window compared with itself leads to the same places, whatever the
version had there. It needs no hypothesis on the history. -/
theorem identical_leads {x y : Option Owned} : leadsBelow σ st v a root p x y y = true := by
  unfold leadsBelow
  apply List.all_eq_true.mpr
  rintro ⟨r, ver⟩ _
  apply Bool.or_eq_true_iff.mpr
  right
  apply List.all_eq_true.mpr
  intro e _
  let s := e.path.drop p.path.length
  dsimp only
  by_cases both : (aggregatesAbove x s && aggregatesAbove y s) = true
  · rw [both, Bool.not_true, Bool.or_false]
    apply Bool.or_eq_true_iff.mpr
    right
    exact Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mp both).2, List.all_eq_true.mpr fun _ _ =>
      Bool.or_eq_true_iff.mpr (.inr (beq_self_eq_true _))⟩
  · rw [Bool.eq_false_iff.mpr both]
    simp

end Kernel.DescribeProof.Returns
