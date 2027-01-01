module

public import Whitefoot.ReadProgram.Names
public import Whitefoot.ReadRecords.InstanceNamesProof
public import Whitefoot.Rows

/-!
# Two constants or two types with one name are one (CONST-2, TYPE-2)
-/

@[expose] public section


namespace Kernel.ReadProgram

open ReadRecords (component_injective instance_injective text_injective instanceChars instanceName instanceName_chars)

open ReadRecords (keyChar key_inj key_safe)

theorem constantName_chars (c : ConstId) : (constantName c).toList = match c with
    | .named r => '@' :: 'c' :: (Modules.component r.text []).flatMap keyChar
    | .parameter i x => '@' :: 'g' :: (Modules.component x (instanceChars i [])).flatMap keyChar := by
  cases c <;> simp [constantName]

theorem constantName_injective {a b : ConstId} (e : constantName a = constantName b) : a = b := by
  have chars := congrArg String.toList e
  rw [constantName_chars, constantName_chars] at chars
  cases a with
  | named r =>
    cases b with
    | named s =>
      simp only [List.cons.injEq, true_and] at chars
      rw [text_injective (component_injective (key_inj chars)).1]
    | parameter i x => simp at chars
  | parameter i x =>
    cases b with
    | named s => simp at chars
    | parameter j y =>
      simp only [List.cons.injEq, true_and] at chars
      obtain ⟨rfl, rest⟩ := component_injective (key_inj chars)
      rw [(instance_injective i j [] [] rest).1]

theorem constantName_safe (c : ConstId) (k : Char) (hk : k ∈ (constantName c).toList) :
    k ∉ [' ', '#', '?', '^', '&'] := by
  rw [constantName_chars] at hk
  cases c <;> simp only [List.mem_cons] at hk <;> rcases hk with rfl | rfl | h
  all_goals first | decide | exact key_safe _ _ h

theorem constantName_head (c : ConstId) : (constantName c).toList.head? = some '@' := by
  rw [constantName_chars]
  cases c <;> rfl

/-- A name that starts with another character is no constant's. No written
name starts with `@`, and neither does a binding's, which is its written name
with its position. -/
theorem constantName_apart (c : ConstId) {s : String} (h : s.toList.head? ≠ some '@') : constantName c ≠ s :=
  fun e => h (e ▸ constantName_head c)

/-- No declaration writes a constant's name. -/
theorem constantName_written (c : ConstId) {s : String}
    (h : L3.SourceRecord.token [.ident, .typeid, .opname] s = true) : constantName c ≠ s :=
  constantName_apart c (L3.name_start h)

theorem constantName_instance (c : ConstId) (i : Modules.Inst) : constantName c ≠ instanceName i := by
  intro e
  have chars := congrArg String.toList e
  rw [constantName_chars, instanceName_chars] at chars
  have forms : ∃ k ks, ReadRecords.safeInstance i = k :: ks ∧ (k = '~' ∨ k = '+' ∨ k = '.') := by
    unfold ReadRecords.safeInstance ReadRecords.safeFrame
    split
    · exact ⟨_, _, rfl, .inl rfl⟩
    · obtain ⟨x, rest, form, which⟩ := ReadRecords.instance_second i
      exact ⟨x, rest, form, .inr which⟩
  obtain ⟨k, ks, h, w⟩ := forms
  rw [h] at chars
  cases c <;> simp only [List.cons.injEq, true_and] at chars <;>
    rcases w with rfl | rfl | rfl <;> exact absurd chars.1 (by decide)

theorem constantName_unit (c : ConstId) (entry i : Modules.Inst) : constantName c ≠ ReadRecords.unitName entry i := by
  unfold ReadRecords.unitName
  split
  · exact constantName_apart c (by decide)
  · exact constantName_instance c i

/-- Two declared types with one name are one, a prelude type's name being one
that a source can write. -/
theorem nominalName_injective {a b : DeclId} (pa : ∀ n, a = .prelude n → n.toList.head? ≠ some '@')
    (pb : ∀ n, b = .prelude n → n.toList.head? ≠ some '@') (e : nominalName a = nominalName b) : a = b := by
  have chars := congrArg String.toList e
  cases a with
  | prelude n =>
    cases b with
    | prelude m => exact congrArg _ e
    | host p =>
      refine absurd ?_ (pa n rfl)
      rw [show n = nominalName (.host p) from e]
      simp [nominalName]
    | program m x =>
      refine absurd ?_ (pa n rfl)
      rw [show n = nominalName (.program m x) from e]
      simp [nominalName]
  | host p =>
    cases b with
    | prelude m =>
      refine absurd ?_ (pb m rfl)
      rw [show m = nominalName (.host p) from e.symm]
      simp [nominalName]
    | host q =>
      simp only [nominalName, String.toList_ofList, List.cons.injEq, true_and] at chars
      rw [(component_injective chars).1]
    | program m x => simp [nominalName] at chars
  | program m x =>
    cases b with
    | prelude n =>
      refine absurd ?_ (pb n rfl)
      rw [show n = nominalName (.program m x) from e.symm]
      simp [nominalName]
    | host q => simp [nominalName] at chars
    | program n y =>
      simp only [nominalName, String.toList_ofList, List.cons.injEq, true_and] at chars
      have same := ReadRecords.safeFrame_inj (ReadRecords.component_unmarked _)
        (ReadRecords.component_unmarked _) chars
      obtain ⟨rfl, rfl⟩ := L3.Names.key_injective (component_injective same).1
      rfl

theorem constantName_nominal (c : ConstId) (d : DeclId)
    (prelude : ∀ n, d = .prelude n → n.toList.head? ≠ some '@') :
    constantName c ≠ nominalName d := by
  cases d with
  | prelude n => exact constantName_apart c (prelude n rfl)
  | host path | program _ path =>
    intro eq
    have chars := congrArg String.toList eq
    rw [constantName_chars] at chars
    cases c <;> simp [nominalName] at chars

theorem nominalName_unchanged (m : Modules.ModId) (n : String)
    (ok : (Modules.component (Modules.declarationKey m n) []).all
      (fun c => c != '#' && c != '^' && c != '$') = true) :
    nominalName (.program m n) =
      String.ofList ('@' :: 'n' :: Modules.component (Modules.declarationKey m n) []) := by
  rw [nominalName, ReadRecords.safeFrame_unchanged _ ok]

/-- A local's key keeps the initial letter of its written name. -/
theorem constantName_binder (c : ConstId) {x : String} (h : L3.SourceRecord.token [.ident] x = true)
    (pos : SPos) : constantName c ≠ binderName x pos := by
  have written : L3.SourceRecord.token [.ident, .typeid, .opname] x = true := by
    unfold L3.SourceRecord.token at h ⊢
    split at h <;> simp_all
  obtain ⟨_, _, start, _⟩ := L3.ident_start h
  apply constantName_apart
  simpa only [binderName, String.toList_append, start, List.cons_append, List.head?_cons] using L3.name_start written

/-- A source variant is selected by the pair in a construction path.
An arm gets the first component from the scrutinee's type. -/
theorem variantName_injective {a b : DeclId} {v w : String}
    (pa : ∀ n, a = .prelude n → n.toList.head? ≠ some '@')
    (pb : ∀ n, b = .prelude n → n.toList.head? ≠ some '@')
    (e : (nominalName a, v) = (nominalName b, w)) : (a, v) = (b, w) :=
  by rw [nominalName_injective pa pb (Prod.mk.inj e).1, (Prod.mk.inj e).2]

end Kernel.ReadProgram
