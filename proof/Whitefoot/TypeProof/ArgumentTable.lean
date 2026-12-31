module

import all Init.ShareCommon
public import Whitefoot.WrittenArguments

/-! # Correctness of computations on shared argument lists -/

@[expose] public section


namespace Kernel.L3
namespace ArgumentTable

inductive Ready : List Argument → Prop where
  | nil : Ready []
  | cons {a xs} : Ready xs → a.children ⊆ xs → Ready (a :: xs)

structure Extends (xs ys : List Argument) : Prop where
  ready : Ready ys
  keeps : xs ⊆ ys

theorem Extends.trans {xs ys zs} (h : Extends xs ys) (k : Extends ys zs) :
    Extends xs zs := ⟨k.ready, fun _ h' => k.keeps (h.keeps h')⟩

theorem cons_ready {a : Argument} {xs ys} (h : Extends xs ys) (hc : a.children ⊆ ys) :
    Extends xs (a :: ys) ∧ a ∈ a :: ys :=
  ⟨⟨.cons h.ready hc, fun _ hx => List.mem_cons_of_mem _ (h.keeps hx)⟩, List.mem_cons_self⟩

theorem visit_constant (c : CArg) (xs : List Argument) :
    visit (.constant c) xs = visitConst c xs := by
  cases c <;> rfl

private theorem visitConst_ready (c : CArg) (xs : List Argument) (h : Ready xs) :
    Extends xs (visitConst c xs) ∧ Argument.constant c ∈ visitConst c xs := by
  induction c generalizing xs with
  | op o x y left right =>
    rw [visitConst]
    split
    · exact ⟨⟨h, fun _ h' => h'⟩, by assumption⟩
    obtain ⟨l, hx⟩ := left xs h
    obtain ⟨r, hy⟩ := right _ l.ready
    refine cons_ready (l.trans r) ?_
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact r.keeps hx
    · rw [List.mem_singleton.mp hb]
      exact hy
  | _ =>
    rw [visitConst]
    · split
      · exact ⟨⟨h, fun _ h' => h'⟩, by assumption⟩
      · exact cons_ready ⟨h, fun _ h' => h'⟩ (by simp [Argument.children])
    all_goals simp

mutual
theorem visit_ready (a : Argument) (xs : List Argument) (h : Ready xs) :
    Extends xs (visit a xs) ∧ a ∈ visit a xs := by
  cases a with
  | constant c =>
    rw [visit_constant]
    exact visitConst_ready c xs h
  | nominal d cs | function d cs =>
    obtain ⟨ext, hc⟩ := visitList_ready cs xs h
    rw [visit]
    split
    · exact ⟨⟨h, fun _ h' => h'⟩, by assumption⟩
    · exact cons_ready ext hc
  | _ =>
    rw [visit]
    · split
      · exact ⟨⟨h, fun _ h' => h'⟩, by assumption⟩
      · exact cons_ready ⟨h, fun _ h' => h'⟩ (by simp [Argument.children])
    all_goals simp

theorem visitList_ready (as xs : List Argument) (h : Ready xs) :
    Extends xs (visitList as xs) ∧ as ⊆ visitList as xs := by
  cases as with
  | nil => exact ⟨⟨h, fun _ h' => h'⟩, by simp⟩
  | cons a as =>
    obtain ⟨first, ha⟩ := visit_ready a xs h
    obtain ⟨rest, hs⟩ := visitList_ready as _ first.ready
    rw [visitList]
    refine ⟨first.trans rest, ?_⟩
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact rest.keeps ha
    · exact hs hb
end

theorem order_ready (xs : List Argument) : Ready (order xs) ∧ xs ⊆ order xs :=
  let h := visitList_ready xs [] .nil
  ⟨h.1.ready, h.2⟩

variable {α : Type}

theorem get_compute (base : α) (step : Argument → (Argument → α) → α)
    (spec : Argument → α)
    (correct : ∀ a f, (∀ b ∈ a.children, f b = spec b) → step a f = spec a)
    {xs : List Argument} (h : Ready xs) :
    ∀ a ∈ xs, get base (compute base step xs) a = spec a := by
  induction h with
  | nil => simp
  | @cons x xs _ hc ih =>
    intro a ha
    rw [compute, get]
    split
    · subst a
      exact correct _ _ fun b hb => ih b (hc hb)
    · exact ih _ ((List.mem_cons.mp ha).resolve_left (by assumption))

private theorem all_closed (xs : List Argument) : xs.all Argument.closed = closedArgs xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [closedArgs, ih]

theorem closed_roots (xs : List Argument) : (closedTable xs).roots = xs := (rfl)

theorem closed_correct (xs : List Argument) :
    ∀ a ∈ xs, get false (closedTable xs).table a = a.closed := by
  have h := order_ready xs
  have step : ∀ a : Argument, ∀ f : Argument → Bool,
      (∀ b ∈ a.children, f b = b.closed) → close a f = a.closed := by
    intro a f hf
    cases a with
    | constant c =>
      cases c with
      | op o x y =>
        rw [close, hf (.constant x) (by simp [Argument.children]),
          hf (.constant y) (by simp [Argument.children])] <;> rfl
      | _ => rfl
    | nominal d cs | function d cs =>
      rw [close, Argument.closed, ← all_closed]
      apply Bool.eq_iff_iff.mpr
      simp only [List.all_eq_true]
      exact ⟨fun t b hb => (hf b hb).symm.trans (t b hb), fun t b hb => (hf b hb).trans (t b hb)⟩
    | _ => rfl
  exact fun a ha => get_compute false close Argument.closed step h.1 a (h.2 ha)

theorem check_eq (ks ds : List Kind) (xs : List Argument) (i : Nat) (a : Argument) (ha : a ∈ xs) :
    check ks ds (get false (closedTable xs).table) i a = admitted ks ds i a := by
  simp only [check, admitted, closed_correct xs a ha] <;> rfl

private theorem at_index {b : Argument} {xs : List Argument} (h : b ∈ xs) :
    xs[index b xs]? = some b := by
  induction xs with
  | nil => cases h
  | cons a xs ih =>
    rw [index]
    split
    · subst b
      rfl
    · rw [List.getElem?_cons_succ]
      exact ih ((List.mem_cons.mp h).resolve_left (by assumption))

private theorem recover_children (xs cs : List Argument) (h : cs ⊆ xs) :
    (cs.map (fun b => index b xs)).mapM (fun i => xs[i]?) = some cs := by
  induction cs with
  | nil => rfl
  | cons b cs ih =>
    rw [List.map_cons, List.mapM_cons, at_index (h List.mem_cons_self),
        ih (fun _ hm => h (List.mem_cons_of_mem b hm))] <;> rfl

def withChildren : Label → List Argument → Option Argument
  | .operator o, [.constant x, .constant y] => some (.constant (.op o x y))
  | .operator _, _ => none
  | .argument (.nominal d _), cs => some (.nominal d cs)
  | .argument (.function r _), cs => some (.function r cs)
  | .argument a, _ => some a

private theorem label_children (a : Argument) :
    withChildren (label a) a.children = some a := by
  cases a with
  | constant c => cases c <;> rfl
  | _ => rfl

def recoverRows : List Row → Option (List Argument)
  | [] => some []
  | (a, ids) :: rest => do
    let xs ← recoverRows rest
    let prior := xs.reverse
    let cs ← ids.mapM (fun i => prior[i]?)
    let root ← withChildren a cs
    return root :: xs

def recover (rs : List Row) : Option Argument := do
  let xs ← recoverRows rs.reverse
  xs.head?

private theorem recover_rows {xs : List Argument} (h : Ready xs) :
    recoverRows (rows xs) = some xs := by
  induction h with
  | nil => rfl
  | @cons a xs _ hc ih =>
    have hc' : a.children ⊆ xs.reverse := fun _ hb => List.mem_reverse.mpr (hc hb)
    rw [rows, recoverRows, ih]
    change (do
      let cs ← (a.children.map (fun b => index b xs.reverse)).mapM (fun i => xs.reverse[i]?)
      let root ← withChildren (label a) cs
      return root :: xs) = some (a :: xs)
    rw [recover_children _ _ hc']
    change (do
      let root ← withChildren (label a) a.children
      return root :: xs) = some (a :: xs)
    rw [label_children] <;> rfl

/-- FN-6's compact payload retains the full argument, including the order
and multiplicity of repeated actuals. -/
theorem recover_compact (a : Argument) : recover (compact a) = some a := by
  unfold recover compact
  rw [List.reverse_reverse, recover_rows (order_ready [a]).1]
  change (visit a []).head? = some a
  cases a with
  | constant c => cases c <;> rfl
  | _ => rfl

end ArgumentTable

namespace Discovery
open ArgumentTable

private theorem map_substitute (env cs : List Argument) (f : Argument → Option Argument)
    (h : ∀ a ∈ cs, f a = substitute env a) : cs.mapM f = substituteList env cs := by
  induction cs with
  | nil => rfl
  | cons a cs ih =>
    rw [List.mapM_cons, substituteList, h a List.mem_cons_self, ih (fun b hb => h b (List.mem_cons_of_mem a hb))]

private theorem filter_same {xs : List Argument} {f g : Argument → Option Argument}
    (h : ∀ a ∈ xs, f a = g a) : xs.filterMap f = xs.filterMap g := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.filterMap_cons, h a List.mem_cons_self, ih (fun b hb => h b (List.mem_cons_of_mem a hb))]

theorem rename_lookup (env xs : List Argument) (a : Argument) (ha : a ∈ xs) :
    get none (compute none (renameStep env) (order xs)) a = substitute env a := by
  have h := order_ready xs
  have step : ∀ a : Argument, ∀ f : Argument → Option Argument,
      (∀ b ∈ a.children, f b = substitute env b) → renameStep env a f = substitute env a := by
    intro a f hf
    cases a with
    | constant c =>
      cases c with
      | op o x y =>
        rw [renameStep, hf (.constant x) (by simp [Argument.children]),
          hf (.constant y) (by simp [Argument.children])] <;> rfl
      | _ => rfl
    | nominal d cs | function d cs =>
      rw [renameStep, substitute, map_substitute env cs f hf]
    | _ => rfl
  exact get_compute none (renameStep env) (substitute env) step h.1 a (h.2 ha)

theorem renamed_eq (env xs : List Argument) :
    (renamed env xs).1 = xs.filterMap (substitute env) := by
  change xs.filterMap (get none (compute none (renameStep env) (order xs))) = _
  exact filter_same (rename_lookup env xs)

end Discovery
end Kernel.L3
