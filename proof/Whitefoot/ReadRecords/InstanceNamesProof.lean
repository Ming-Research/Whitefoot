module

import Std.Data.String.ToNat
public import Whitefoot.ReadRecords.InstanceNames
public import Whitefoot.TypeProof.BoundaryNames
public import Whitefoot.TypeProof.Names

/-!
# Two instances with one name are one instance (FN-6)

Every part of an instance's name stands in a frame its reader leaves whole,
so the name gives back the instance. The first character is `@`, so it is no
declaration's name and no name of the machine.
-/

@[expose] public section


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
    obtain ⟨rfl, e'⟩ := element x y _ _ e
    obtain ⟨rfl, rfl⟩ := frame_injective element xs ys a b e'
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
    have chars := congrArg String.toList e
    simp only [DeclRef.text, toString, String.toList_append, List.append_cancel_left_eq] at chars
    rw [String.toList_injective chars]
  | .decl m x, .prel y, e => by
    have chars := congrArg List.head? (congrArg String.toList e)
    simp [DeclRef.text, Modules.declarationKey, String.toList_append, toString] at chars
  | .prel x, .decl n y, e => by
    have chars := congrArg List.head? (congrArg String.toList e)
    simp [DeclRef.text, Modules.declarationKey, String.toList_append, toString] at chars

theorem token_injective (x y : TyTok) (a b : List Char) (e : tokenChars x a = tokenChars y b) : x = y ∧ a = b := by
  cases x <;> cases y <;> (simp only [tokenChars] at e; have parts := List.cons.inj e) <;>
    first
    | exact absurd parts.1 (by decide)
    | (replace e := parts.2; clear parts)
  · obtain ⟨rfl, rfl⟩ := natChars_injective e
    exact ⟨rfl, rfl⟩
  · obtain ⟨rfl, e'⟩ := component_injective e
    obtain ⟨rfl, rfl⟩ := natChars_injective e'
    exact ⟨rfl, rfl⟩
  · obtain ⟨rfl, rfl⟩ := natChars_injective e
    exact ⟨rfl, rfl⟩
  · obtain ⟨rfl, e'⟩ := component_injective e
    obtain ⟨rfl, rfl⟩ := natChars_injective e'
    exact ⟨rfl, rfl⟩
  · obtain ⟨rfl, rfl⟩ := natChars_injective e
    exact ⟨rfl, rfl⟩
  · obtain ⟨r, e1⟩ := component_injective e
    obtain ⟨rfl, e2⟩ := natChars_injective e1
    obtain ⟨rfl, rfl⟩ := natChars_injective e2
    rw [text_injective r]
    exact ⟨rfl, rfl⟩

mutual
theorem instance_injective : ∀ (i j : Inst) (a b : List Char), instanceChars i a = instanceChars j b → i = j ∧ a = b
  | ⟨f, tys, fns⟩, ⟨g, uys, gns⟩, a, b, e => by
    simp only [instanceChars] at e
    obtain ⟨r, e1⟩ := component_injective e
    obtain ⟨rfl, e2⟩ := frame_injective (write := typeChars)
      (fun x y a b => frame_injective token_injective x y a b) tys uys _ _ e1
    obtain ⟨rfl, rfl⟩ := instances_injective fns gns a b e2
    rw [text_injective r]
    exact ⟨rfl, rfl⟩

theorem instances_injective : ∀ (is js : List Inst) (a b : List Char),
    instancesChars is a = instancesChars js b → is = js ∧ a = b
  | [], [], a, b, e => by simp only [instancesChars, List.cons.injEq, true_and] at e; exact ⟨rfl, e⟩
  | [], _ :: _, _, _, e => by simp [instancesChars] at e
  | _ :: _, [], _, _, e => by simp [instancesChars] at e
  | i :: is, j :: js, a, b, e => by
    simp only [instancesChars, List.cons.injEq, true_and] at e
    obtain ⟨rfl, e'⟩ := instance_injective i j _ _ e
    obtain ⟨rfl, rfl⟩ := instances_injective is js a b e'
    exact ⟨rfl, rfl⟩
end

private def peel : List Char → Option (Char × List Char)
  | [] => none
  | c :: cs => if c = '~' then
      match cs with
      | [] => none
      | k :: ks => some ([' ', '#', '?', '^', '&', '~', '$'][k.toNat - '0'.toNat]?.getD '~', ks)
    else some (c,cs)

private theorem peel_key (c : Char) (xs : List Char) :
    peel (keyChar c ++ xs) = some (c,xs) := by
  unfold keyChar
  repeat' split
  all_goals first | subst c; rfl | simp [peel, *]

theorem key_inj {xs ys : List Char} (e : xs.flatMap keyChar = ys.flatMap keyChar) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons c cs =>
      have h := congrArg peel e
      rw [List.flatMap_cons, peel_key] at h
      cases h
  | cons c cs ih =>
    have h := congrArg peel e
    rw [List.flatMap_cons, peel_key] at h
    cases ys with
    | nil => cases h
    | cons a as' =>
      rw [List.flatMap_cons, peel_key, Option.some.injEq, Prod.mk.injEq] at h
      rw [h.1, ih h.2]

theorem key_safe (xs : List Char) (k : Char) (hk : k ∈ xs.flatMap keyChar) :
    k ∉ [' ', '#', '?', '^', '&'] := by
  obtain ⟨c,_,h⟩ := List.mem_flatMap.mp hk
  unfold keyChar at h
  repeat' split at h
  all_goals simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  all_goals first | (rcases h with rfl | rfl <;> decide) | (subst k; simp_all)

theorem instance_second (i : Inst) (tail : List Char := []) :
    ∃ c rest, instanceChars i tail = c :: rest ∧ (c = '+' ∨ c = '.') := by
  obtain ⟨fn, tys, fns⟩ := i
  rw [instanceChars, Modules.component]
  cases fn.text.toList with
  | nil => exact ⟨_, _, rfl, .inr rfl⟩
  | cons => exact ⟨_, _, rfl, .inl rfl⟩

theorem instance_unmarked (i : Inst) {tail : List Char} (cs : List Char) : instanceChars i tail ≠ '~' :: cs := by
  obtain ⟨c, rest, h, rfl | rfl⟩ := instance_second i tail <;> simp [h]

theorem safeFrame_inj {xs ys : List Char}
    (left : ∀ cs, xs ≠ '~' :: cs) (right : ∀ cs, ys ≠ '~' :: cs)
    (h : safeFrame xs = safeFrame ys) : xs = ys := by
  unfold safeFrame at h
  split at h <;> split at h
  · exact key_inj (List.cons.inj h).2
  · exact (right _ h.symm).elim
  · exact (left _ h).elim
  · exact h

theorem component_unmarked (s : String) (cs : List Char) : component s [] ≠ '~' :: cs := by
  unfold component
  cases s.toList <;> simp [frame]

theorem safeInstance_inj {i j : Inst} (h : safeInstance i = safeInstance j) :
    instanceChars i [] = instanceChars j [] :=
  safeFrame_inj (instance_unmarked i) (instance_unmarked j) h

/-- Preserve the old spelling whenever its payload meets the generated
token restriction of Tok.given. -/
theorem safeFrame_unchanged (xs : List Char)
    (ok : xs.all (fun c => c != '#' && c != '^' && c != '$') = true) :
    safeFrame xs = xs := by
  unfold safeFrame
  split
  · rename_i bad
    obtain ⟨c, mem, hit⟩ := List.any_eq_true.mp bad
    have free := List.all_eq_true.mp ok c mem
    have member := List.contains_iff_mem.mp hit
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl <;> contradiction
  · rfl

theorem instanceName_unchanged (i : Inst)
    (ok : (instanceChars i []).all (fun c => c != '#' && c != '^' && c != '$') = true) :
    instanceName i = String.ofList ('@' :: instanceChars i []) := by
  rw [instanceName, safeInstance, safeFrame_unchanged _ ok]

theorem instanceName_chars (i : Inst) : (instanceName i).toList = '@' :: safeInstance i := by
  unfold instanceName
  rw [String.toList_ofList]

theorem instanceName_injective {i j : Inst} (e : instanceName i = instanceName j) : i = j := by
  have chars := congrArg String.toList e
  rw [instanceName_chars, instanceName_chars] at chars
  exact (instance_injective i j [] [] (safeInstance_inj (List.cons.inj chars).2)).1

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
