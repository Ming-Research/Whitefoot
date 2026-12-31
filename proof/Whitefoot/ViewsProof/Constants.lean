module

public import Whitefoot.Judgments
public import Whitefoot.Realize

/-!
# No call writes a named constant, from CONST-2's judgment

`judgeConst2` accepts no program whose arguments or targets write a const
item. Where its input holds what the call nodes write (`constWritesOf`), its
acceptance gives `ConstArgsUnwritten`.
-/

@[expose] public section


namespace Kernel
namespace ViewsProof

/-- CONST-2 accepts only where nothing writes a const item. -/
theorem const2_writes {inv : Inventory} {p : ConstProgram} (h : judgeConst2 inv p = .accept) : p.writes = [] := by
  unfold judgeConst2 at h
  dsimp only at h
  repeat' split at h
  all_goals first
    | assumption
    | cases h

variable {T K : Type}

theorem constArgs_ok {prog : Prog T K} {site : CallSite} (h : constWritesAt prog site = []) :
    constArgsOk prog site = true := by
  unfold constWritesAt at h
  unfold constArgsOk
  cases hg : boundaryOf prog site.callee with
  | none => rfl
  | some g =>
    rw [hg] at h
    dsimp only at h ⊢
    refine List.all_eq_true.mpr fun k hk => ?_
    have none := List.flatMap_eq_nil_iff.mp h k hk
    cases ha : site.args[k]? with
    | none => rfl
    | some a =>
      cases a with
      | byValue mv place offsets val => rfl
      | ref paths =>
        cases hp : g.params[k]? with
        | none => rfl
        | some p =>
          rw [ha, hp] at none
          dsimp only at none ⊢
          cases written : g.row.any fun e => e.root == p.name && e.cat == .writes with
          | false => rw [Bool.not_false, Bool.or_true]
          | true =>
            rw [written] at none
            rw [Bool.not_true, Bool.or_false, Bool.not_eq_true']
            refine List.any_eq_false.mpr fun x hx => ?_
            have one := List.filterMap_eq_nil_iff.mp none x hx
            cases hr : x.root with
            | constant c => rw [hr] at one; cases one
            | _ => simp

/-- CONST-2's acceptance, reading what the call nodes write, keeps every named
constant from a written parameter. -/
theorem constArgs_of_const2 {prog : Prog T K} {inv : Inventory} {p : ConstProgram}
    (accepts : judgeConst2 inv p = .accept) (reads : ∀ x ∈ constWritesOf prog, x ∈ p.writes) :
    ConstArgsUnwritten prog := by
  have empty : constWritesOf prog = [] := by
    refine List.eq_nil_iff_forall_not_mem.mpr fun x hx => ?_
    have := reads x hx
    rw [const2_writes accepts] at this
    cases this
  unfold ConstArgsUnwritten constArgsUnwritten
  refine List.all_eq_true.mpr fun f hf => ?_
  have inBody := List.flatMap_eq_nil_iff.mp empty f hf
  cases hb : f.body with
  | none => rfl
  | some b =>
    rw [hb] at inBody
    dsimp only at inBody ⊢
    refine List.all_eq_true.mpr fun n hn => ?_
    have one := List.flatMap_eq_nil_iff.mp inBody n hn
    cases n with
    | call site dests => exact constArgs_ok one
    | tail site facts => exact constArgs_ok one
    | _ => rfl

end ViewsProof
end Kernel
