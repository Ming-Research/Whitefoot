import Whitefoot.WrittenArguments

/-! # Correctness of computations on shared argument lists -/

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

mutual
theorem visit_ready (a : Argument) (xs : List Argument) (h : Ready xs) :
    Extends xs (visit a xs) ∧ a ∈ visit a xs := by
  cases a with
  | nominal d cs | function d cs =>
    obtain ⟨ext, hc⟩ := visitList_ready cs xs h
    rw [visit]
    exact cons_ready ext hc
  | _ =>
    rw [visit]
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

theorem closed_correct (xs : List Argument) :
    ∀ a ∈ xs, get false (closedTable xs) a = a.closed := by
  have h := order_ready xs
  have step : ∀ a : Argument, ∀ f : Argument → Bool,
      (∀ b ∈ a.children, f b = b.closed) → close a f = a.closed := by
    intro a f hf
    cases a <;> try rfl
    all_goals
      rename_i d cs
      rw [close, Argument.closed, ← all_closed]
      apply Bool.eq_iff_iff.mpr
      simp only [List.all_eq_true]
      exact ⟨fun t b hb => (hf b hb).symm.trans (t b hb), fun t b hb => (hf b hb).trans (t b hb)⟩
  exact fun a ha => get_compute false close Argument.closed step h.1 a (h.2 ha)

theorem check_eq (ks ds : List Kind) (xs : List Argument) (i : Nat) (a : Argument) (ha : a ∈ xs) :
    check ks ds (get false (closedTable xs)) i a = admitted ks ds i a := by
  simp only [check, admitted, closed_correct xs a ha] <;> rfl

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

theorem renamed_eq (env xs : List Argument) :
    (renamed env xs).1 = xs.filterMap (substitute env) := by
  have h := order_ready xs
  have step : ∀ a : Argument, ∀ f : Argument → Option Argument,
      (∀ b ∈ a.children, f b = substitute env b) → renameStep env a f = substitute env a := by
    intro a f hf
    cases a <;> try rfl
    all_goals
      rename_i d cs
      rw [renameStep, substitute, map_substitute env cs f hf]
  unfold renamed
  apply filter_same
  exact fun a ha =>
    get_compute none (renameStep env) (substitute env) step h.1 a (h.2 ha)

end Discovery
end Kernel.L3
