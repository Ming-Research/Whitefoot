import Whitefoot.ReadRecords.InstanceNames
import Whitefoot.TypeProof.BoundaryNames
import Whitefoot.TypeProof.Names

/-!
# Two instances with one name are one instance (FN-6)

Every part of an instance's name stands in a frame its reader leaves whole,
so the name gives back the instance. The first character is `@`, so it is no
declaration's name and no name of the machine.
-/

namespace Kernel.ReadRecords

open Modules (DeclRef TyTok TyRef Inst frame component)
open L3.SourceRecord (token)

theorem frame_injective {α : Type} {write : α → List Char → List Char}
    (element : ∀ x y a b, write x a = write y b → x = y ∧ a = b) :
    ∀ (xs ys : List α) (a b : List Char), frame write xs a = frame write ys b → xs = ys ∧ a = b
  | [], [], a, b, e => by simp only [frame, List.cons.injEq, true_and] at e; exact ⟨rfl, e⟩
  | [], _ :: _, _, _, e => by simp [frame] at e
  | _ :: _, [], _, _, e => by simp [frame] at e
  | x :: xs, y :: ys, a, b, e => by
    simp only [frame, List.cons.injEq, true_and] at e
    obtain ⟨rfl, e⟩ := element x y _ _ e
    obtain ⟨rfl, rfl⟩ := frame_injective element xs ys a b e
    exact ⟨rfl, rfl⟩

theorem component_injective {x y : String} {a b : List Char} (e : component x a = component y b) : x = y ∧ a = b := by
  obtain ⟨c, t⟩ := frame_injective (write := List.cons) (fun _ _ _ _ h => List.cons.inj h) x.toList y.toList a b e
  exact ⟨String.toList_injective c, t⟩

theorem natChars_injective {m n : Nat} {a b : List Char} (e : natChars m a = natChars n b) : m = n ∧ a = b := by
  obtain ⟨c, t⟩ := component_injective e
  exact ⟨Nat.repr_inj.mp c, t⟩

/-- A declaration's key starts with a colon, and a prelude name with its
module's. -/
theorem text_injective : ∀ {r s : DeclRef}, r.text = s.text → r = s
  | .decl m x, .decl n y, e => by
    obtain ⟨rfl, rfl⟩ := L3.Names.key_injective (show Modules.declarationKey m x = Modules.declarationKey n y from e)
    rfl
  | .prel x, .prel y, e => by
    have e : "prelude::" ++ x ++ "" = "prelude::" ++ y ++ "" := e
    have chars := congrArg String.toList e
    simp only [String.toList_append, List.append_assoc] at chars
    have chars := List.append_cancel_left chars
    simp only [show "".toList = [] from rfl, List.append_nil] at chars
    rw [String.toList_injective chars]
  | .decl m x, .prel y, e => by
    have chars := congrArg List.head? (congrArg String.toList e)
    simp [DeclRef.text, Modules.declarationKey, String.toList_append, toString] at chars
  | .prel x, .decl n y, e => by
    have chars := congrArg List.head? (congrArg String.toList e)
    simp [DeclRef.text, Modules.declarationKey, String.toList_append, toString] at chars

theorem token_injective (x y : TyTok) (a b : List Char) (e : tokenChars x a = tokenChars y b) : x = y ∧ a = b := by
  cases x <;> cases y <;> simp only [tokenChars, List.cons.injEq, true_and] at e <;>
    first
    | (exact absurd e.1 (by decide))
    | skip
  · obtain ⟨rfl, rfl⟩ := natChars_injective e
    exact ⟨rfl, rfl⟩
  · obtain ⟨rfl, e⟩ := component_injective e
    obtain ⟨rfl, rfl⟩ := natChars_injective e
    exact ⟨rfl, rfl⟩
  · obtain ⟨rfl, rfl⟩ := natChars_injective e
    exact ⟨rfl, rfl⟩
  · obtain ⟨rfl, e⟩ := component_injective e
    obtain ⟨rfl, rfl⟩ := natChars_injective e
    exact ⟨rfl, rfl⟩
  · obtain ⟨rfl, rfl⟩ := natChars_injective e
    exact ⟨rfl, rfl⟩
  · obtain ⟨r, e⟩ := component_injective e
    obtain ⟨rfl, e⟩ := natChars_injective e
    obtain ⟨rfl, rfl⟩ := natChars_injective e
    rw [text_injective r]
    exact ⟨rfl, rfl⟩

mutual
theorem instance_injective : ∀ (i j : Inst) (a b : List Char), instanceChars i a = instanceChars j b → i = j ∧ a = b
  | ⟨f, tys, fns⟩, ⟨g, uys, gns⟩, a, b, e => by
    simp only [instanceChars] at e
    obtain ⟨r, e⟩ := component_injective e
    obtain ⟨rfl, e⟩ := frame_injective (write := typeChars)
      (fun x y a b => frame_injective token_injective x y a b) tys uys _ _ e
    obtain ⟨rfl, rfl⟩ := instances_injective fns gns a b e
    rw [text_injective r]
    exact ⟨rfl, rfl⟩

theorem instances_injective : ∀ (is js : List Inst) (a b : List Char),
    instancesChars is a = instancesChars js b → is = js ∧ a = b
  | [], [], a, b, e => by simp only [instancesChars, List.cons.injEq, true_and] at e; exact ⟨rfl, e⟩
  | [], _ :: _, _, _, e => by simp [instancesChars] at e
  | _ :: _, [], _, _, e => by simp [instancesChars] at e
  | i :: is, j :: js, a, b, e => by
    simp only [instancesChars, List.cons.injEq, true_and] at e
    obtain ⟨rfl, e⟩ := instance_injective i j _ _ e
    obtain ⟨rfl, rfl⟩ := instances_injective is js a b e
    exact ⟨rfl, rfl⟩
end

theorem instanceName_chars (i : Inst) : (instanceName i).toList = '@' :: instanceChars i [] := by
  unfold instanceName
  rw [String.toList_ofList]

theorem instanceName_injective {i j : Inst} (e : instanceName i = instanceName j) : i = j := by
  have chars := congrArg String.toList e
  rw [instanceName_chars, instanceName_chars] at chars
  exact (instance_injective i j [] [] (List.cons.inj chars).2).1

/-- A name that starts with another character is no instance's. -/
theorem instanceName_apart (i : Inst) {s : String} (h : s.toList.head? ≠ some '@') : instanceName i ≠ s := by
  intro e
  apply h
  rw [← e, instanceName_chars]
  rfl

/-- No declaration writes an instance's name. -/
theorem instanceName_written (i : Inst) {s : String} (h : token [.ident, .typeid, .opname] s = true) :
    instanceName i ≠ s :=
  instanceName_apart i (L3.name_start h)

/-- The machine's own names start with `%` or `$`. -/
theorem instanceName_machine (i : Inst) (s : String) :
    instanceName i ≠ "%" ++ s ∧ instanceName i ≠ "$" ++ s :=
  ⟨instanceName_apart i (by simp [String.toList_append]), instanceName_apart i (by simp [String.toList_append])⟩

theorem unitName_injective {entry i j : Inst} (e : unitName entry i = unitName entry j) : i = j := by
  unfold unitName at e
  split at e
  · rename_i hi
    split at e
    · rename_i hj
      rw [hi, hj]
    · exact absurd e.symm (instanceName_apart j (by decide))
  · split at e
    · exact absurd e (instanceName_apart i (by decide))
    · exact instanceName_injective e

/-- The entry alone is `main`. -/
theorem unitName_main {entry i : Inst} : unitName entry i = "main" ↔ i = entry := by
  unfold unitName
  constructor
  · intro e
    split at e
    · assumption
    · exact absurd e (instanceName_apart i (by decide))
  · intro e
    rw [ite_eq_left e]

end Kernel.ReadRecords
