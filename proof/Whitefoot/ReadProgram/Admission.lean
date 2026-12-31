module

import all Init.Data.Repr
public import Whitefoot.ReadProgram.OperationSpellings
public import Whitefoot.ReadProgram.ScalarReading
public import Whitefoot.CallProof.Graph

/-! # Written operation keys and expanded literals -/

@[expose] public section


namespace Kernel.ReadProgram.Laws

theorem splitWord (w rest : List Char) (clear : ' ' ∉ w)
    {xs : List (List Char)} (tail : splitAtSpaces rest = [] :: xs) :
    splitAtSpaces (w ++ rest) = w :: xs := by
  induction w with
  | nil => exact tail
  | cons c w ih =>
    simp only [List.mem_cons, not_or] at clear
    simp only [List.cons_append, splitAtSpaces, ih clear.2, ite_eq_right (show ¬(c == ' ') = true from
      fun e => clear.1 (eq_of_beq e).symm)]

theorem splitWords (w : String) (args : List String)
    (clear : ∀ s ∈ w :: args, ' ' ∉ s.toList) :
    splitAtSpaces (rowKeyOf w args).toList = (w :: args).map String.toList := by
  induction args generalizing w with
  | nil =>
    simpa [rowKeyOf] using splitWord w.toList [] (clear w (by simp)) (xs := []) rfl
  | cons a args ih =>
    have tail := ih a (fun s h => clear s (List.mem_cons_of_mem _ h))
    unfold rowKeyOf at tail ⊢
    rw [String.intercalate_cons_cons, String.toList_append, String.toList_append, List.append_assoc]
    apply splitWord _ _ (clear w List.mem_cons_self)
    change splitAtSpaces (' ' :: (" ".intercalate (a :: args)).toList) = _
    rw [splitAtSpaces, tail]
    rfl

theorem numericKey {name : String} {op : Op} {args : List String}
    (family : OpFamily.ofSpelling? name = some (.op op))
    (numeric : ∀ s ∈ args, (numTyNamed? s).isSome = true) :
    rowKeyParts (rowKeyOf name args) = (name, args) := by
  have clear : ∀ s ∈ name :: args, ' ' ∉ s.toList := by
    intro s mem
    rcases List.mem_cons.mp mem with rfl | m
    · have names : OpFamily.all.all (fun f => !f.spelling.toList.contains ' ') = true := by decide +kernel
      have h := List.all_eq_true.mp names _ (List.mem_of_find?_eq_some family)
      have e : (OpFamily.op op).spelling = s := by
        have test := List.find?_some family
        exact eq_of_beq test
      simpa [e] using h
    · have names : NumTy.all.all (fun t => !(tyName t.ty).toList.contains ' ') = true := by decide +kernel
      obtain ⟨_, hs⟩ := Option.isSome_iff_exists.mp (numeric s m)
      obtain ⟨t, ht, _⟩ := Option.map_eq_some_iff.mp hs
      have h := List.all_eq_true.mp names _ (List.mem_of_find?_eq_some ht)
      have e : tyName t.ty = s := by
        have test := List.find?_some ht
        exact eq_of_beq test
      simpa [e] using h
  unfold rowKeyParts
  simp [splitWords name args clear, List.map_map, Function.comp_def]

variable (b : Built) (o : Outer) (sel : Selected)
local notation "prm" => rowInputs b o sel
local notation "src" => b.source

theorem StateReading.rowKeys_of_numeric
    (numeric : ∀ f ∈ (src).fns, ∀ p ∈ typedExprs f, ∀ ck name, p.2.kids = [.node "call" ck] →
      resolveCall prm src (.node "call" ck) = .operation name →
      ∀ s ∈ callTargs ck, (numTyNamed? s).isSome = true) :
    ∀ f ∈ (src).fns, ∀ p ∈ typedExprs f, ∀ ck name, p.2.kids = [.node "call" ck] →
      resolveCall prm src (.node "call" ck) = .operation name →
      rowKeyParts (rowKeyOf name (callTargs ck)) = (name, callTargs ck) := by
  intro f hf p hp ck name kids call
  have args := numeric f hf p hp ck name kids call
  unfold resolveCall at call
  split at call
  · rename_i c _
    obtain ⟨_, family⟩ := rowSpelling b o sel (calleePath (c.tokens.length * 4 + 8) c) name call
    exact numericKey family args
  · cases call

end Kernel.ReadProgram.Laws

namespace Kernel.ReadProgram.Laws

/-- FN-11 covers every number in the body's statement list, including
statements after a return. -/
theorem statementReached {T K : Type} [DecidableEq T] [TypeSys T] [ContractReads K]
    {prog : Prog T K} {states : String → Nat → OverlapAt T} {name : String}
    {f : Fn T K} {body : BodyView T} (ok : Accepted prog states)
    (found : prog.fn? name = some f) (read : f.body = some body)
    {i : Nat} (mem : i ∈ body.statements) : i ∈ reachableVertices body := by
  have check := (CallProof.accepted_body ok found read).1
  unfold fn11Check at check
  dsimp only at check
  split at check
  · cases check
  · rename_i h
    simpa using List.find?_eq_none.mp h i mem

variable (b : Built) (o : Outer) (p : RowParams) (I : ChapterInput)
local notation "sp" => stateParams b o p I
local notation "σ" => I.chapterSetting

/-- Bounds must hold after const substitution, including any character
converted to an integer and any rounded float. -/
def InFormat : Owned → Bool
  | .int bits signed z => inRange bits signed z
  | .float bits x => [FloatFmt.f32, FloatFmt.f64].any fun f => f.width == bits && isFloatValue f x
  | _ => true

theorem StateReading.literals_of_format
    (legal : ∀ d ∈ b.source.decls, ∀ t ∈ d.tokens, ∀ v, literalValue t = .ok v → InFormat v = true)
    (d : Tree) (hd : d ∈ b.source.decls) (t : Tok) (ht : t ∈ d.tokens) (v : Owned) (ty : MT)
    (read : literalValue t = .ok v) (lit : (sp).litTy v = some ty) : (σ).typed v ty = true := by
  have h := legal d hd t ht v read
  change literalType v = some ty at lit
  cases v <;> cases lit
  · rename_i bits signed z
    change (true && (bits == bits && signed == signed && inRange bits signed z)) = true
    simpa using (show inRange bits signed z = true from h)
  · rename_i bits x
    change (true && (bits == bits && InFormat (.float bits x))) = true
    simpa using h
  · rfl

end Kernel.ReadProgram.Laws
