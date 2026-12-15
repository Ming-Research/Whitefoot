import Whitefoot.TypeProof.Interface

/-! # Finitely many instances (#1061)

Part L3's piece 13: `InstancesFinite` and `PartTypesFinite`, proved from
the statements of the pieces they read (#1050's `ExpandedArguments`,
#1060's `WrittenEdges`, #1059's `ViewOf`) and part L13's
`AcceptedGraphAcyclic`, each taken as a premise.

This file holds the parts that read the module model: the bound unit
before and after typing, and the successors the composition walks.
-/

namespace Kernel
namespace L3
open Modules (DeclRef Site Params Inst)

/-! ## Equality of the instance keys

The composition removes repeated successors by the derived `BEq` of
`Inst`; each of the types it is made of compares field by field. -/

theorem modId_eq_of_beq {a b : Modules.ModId} (h : (a == b) = true) : a = b := by
  rcases a with ⟨p1, q1⟩
  rcases b with ⟨p2, q2⟩
  first
  | (have h2 : (p1 == p2 && q1 == q2) = true := h
     simp only [Bool.and_eq_true, beq_iff_eq] at h2
     rw [h2.1, h2.2])
  | (have h2 : (true && p1 == p2 && q1 == q2) = true := h
     simp only [Bool.true_and, Bool.and_eq_true, beq_iff_eq] at h2
     rw [h2.1, h2.2])
  | (have h2 : (p1 == p2 && (q1 == q2 && true)) = true := h
     simp only [Bool.and_true, Bool.and_eq_true, beq_iff_eq] at h2
     rw [h2.1, h2.2])

theorem modId_beq_refl (a : Modules.ModId) : (a == a) = true := by
  rcases a with ⟨p1, q1⟩
  first
  | exact (show (p1 == p1 && q1 == q1) = true by simp)
  | exact (show (true && p1 == p1 && q1 == q1) = true by simp)
  | exact (show (p1 == p1 && (q1 == q1 && true)) = true by simp)

instance : LawfulBEq Modules.ModId where
  eq_of_beq h := modId_eq_of_beq h
  rfl := modId_beq_refl _

theorem declRef_eq_of_beq {a b : DeclRef} (h : (a == b) = true) : a = b := by
  cases a with
  | decl m1 n1 =>
    cases b with
    | decl m2 n2 =>
      first
      | (have h2 : (m1 == m2 && n1 == n2) = true := h
         simp only [Bool.and_eq_true, beq_iff_eq] at h2
         rw [h2.1, h2.2])
      | (have h2 : (true && m1 == m2 && n1 == n2) = true := h
         simp only [Bool.true_and, Bool.and_eq_true, beq_iff_eq] at h2
         rw [h2.1, h2.2])
      | (have h2 : (m1 == m2 && (n1 == n2 && true)) = true := h
         simp only [Bool.and_true, Bool.and_eq_true, beq_iff_eq] at h2
         rw [h2.1, h2.2])
    | prel n2 =>
      have h2 : (DeclRef.decl m1 n1 == DeclRef.prel n2) = false := rfl
      rw [h2] at h
      cases h
  | prel n1 =>
    cases b with
    | decl m2 n2 =>
      have h2 : (DeclRef.prel n1 == DeclRef.decl m2 n2) = false := rfl
      rw [h2] at h
      cases h
    | prel n2 =>
      first
      | (have h2 : (n1 == n2) = true := h
         rw [eq_of_beq h2])
      | (have h2 : (true && n1 == n2) = true := h
         simp only [Bool.true_and, beq_iff_eq] at h2
         rw [h2])
      | (have h2 : (n1 == n2 && true) = true := h
         simp only [Bool.and_true, beq_iff_eq] at h2
         rw [h2])

theorem declRef_beq_refl (a : DeclRef) : (a == a) = true := by
  cases a with
  | decl m n =>
    first
    | exact (show (m == m && n == n) = true by simp)
    | exact (show (true && m == m && n == n) = true by simp)
    | exact (show (m == m && (n == n && true)) = true by simp)
  | prel n =>
    first
    | exact (show (n == n) = true by simp)
    | exact (show (true && n == n) = true by simp)
    | exact (show (n == n && true) = true by simp)

instance : LawfulBEq DeclRef where
  eq_of_beq h := declRef_eq_of_beq h
  rfl := declRef_beq_refl _

theorem tyTok_eq_of_beq {a b : Modules.TyTok} (h : (a == b) = true) : a = b := by
  cases a with
  | param k1 =>
    cases b with
    | param k2 =>
      first
      | (have h2 : (k1 == k2) = true := h
         rw [eq_of_beq h2])
      | (have h2 : (true && k1 == k2) = true := h
         simp only [Bool.true_and, beq_iff_eq] at h2
         rw [h2])
      | (have h2 : (k1 == k2 && true) = true := h
         simp only [Bool.and_true, beq_iff_eq] at h2
         rw [h2])
    | head _ _ => exact absurd h (by intro h'; cases h')
    | const _ => exact absurd h (by intro h'; cases h')
  | head n1 a1 =>
    cases b with
    | head n2 a2 =>
      first
      | (have h2 : (n1 == n2 && a1 == a2) = true := h
         simp only [Bool.and_eq_true, beq_iff_eq] at h2
         rw [h2.1, h2.2])
      | (have h2 : (true && n1 == n2 && a1 == a2) = true := h
         simp only [Bool.true_and, Bool.and_eq_true, beq_iff_eq] at h2
         rw [h2.1, h2.2])
      | (have h2 : (n1 == n2 && (a1 == a2 && true)) = true := h
         simp only [Bool.and_true, Bool.and_eq_true, beq_iff_eq] at h2
         rw [h2.1, h2.2])
    | param _ => exact absurd h (by intro h'; cases h')
    | const _ => exact absurd h (by intro h'; cases h')
  | const c1 =>
    cases b with
    | const c2 =>
      first
      | (have h2 : (c1 == c2) = true := h
         rw [eq_of_beq h2])
      | (have h2 : (true && c1 == c2) = true := h
         simp only [Bool.true_and, beq_iff_eq] at h2
         rw [h2])
      | (have h2 : (c1 == c2 && true) = true := h
         simp only [Bool.and_true, beq_iff_eq] at h2
         rw [h2])
    | param _ => exact absurd h (by intro h'; cases h')
    | head _ _ => exact absurd h (by intro h'; cases h')

theorem tyTok_beq_refl (a : Modules.TyTok) : (a == a) = true := by
  cases a with
  | param k =>
    first
    | exact (show (k == k) = true by simp)
    | exact (show (true && k == k) = true by simp)
    | exact (show (k == k && true) = true by simp)
  | head n k =>
    first
    | exact (show (n == n && k == k) = true by simp)
    | exact (show (true && n == n && k == k) = true by simp)
    | exact (show (n == n && (k == k && true)) = true by simp)
  | const k =>
    first
    | exact (show (k == k) = true by simp)
    | exact (show (true && k == k) = true by simp)
    | exact (show (k == k && true) = true by simp)

instance : LawfulBEq Modules.TyTok where
  eq_of_beq h := tyTok_eq_of_beq h
  rfl := tyTok_beq_refl _

theorem fnRef_eq_of_beq {a b : Modules.FnRef} (h : (a == b) = true) : a = b := by
  rcases a with ⟨f1, t1⟩
  rcases b with ⟨f2, t2⟩
  first
  | (have h2 : (f1 == f2 && t1 == t2) = true := h
     simp only [Bool.and_eq_true, beq_iff_eq] at h2
     rw [h2.1, h2.2])
  | (have h2 : (true && f1 == f2 && t1 == t2) = true := h
     simp only [Bool.true_and, Bool.and_eq_true, beq_iff_eq] at h2
     rw [h2.1, h2.2])
  | (have h2 : (f1 == f2 && (t1 == t2 && true)) = true := h
     simp only [Bool.and_true, Bool.and_eq_true, beq_iff_eq] at h2
     rw [h2.1, h2.2])

theorem fnRef_beq_refl (a : Modules.FnRef) : (a == a) = true := by
  rcases a with ⟨f, t⟩
  first
  | exact (show (f == f && t == t) = true by simp)
  | exact (show (true && f == f && t == t) = true by simp)
  | exact (show (f == f && (t == t && true)) = true by simp)

instance : LawfulBEq Modules.FnRef where
  eq_of_beq h := fnRef_eq_of_beq h
  rfl := fnRef_beq_refl _

theorem inst_eq_of_beq {a b : Inst} (h : (a == b) = true) : a = b := by
  rcases a with ⟨f1, t1, g1⟩
  rcases b with ⟨f2, t2, g2⟩
  first
  | (have h2 : (f1 == f2 && (t1 == t2 && g1 == g2)) = true := h
     simp only [Bool.and_eq_true, beq_iff_eq] at h2
     rw [h2.1, h2.2.1, h2.2.2])
  | (have h2 : (f1 == f2 && t1 == t2 && g1 == g2) = true := h
     simp only [Bool.and_eq_true, beq_iff_eq] at h2
     rw [h2.1.1, h2.1.2, h2.2])
  | (have h2 : (true && f1 == f2 && t1 == t2 && g1 == g2) = true := h
     simp only [Bool.true_and, Bool.and_eq_true, beq_iff_eq] at h2
     rw [h2.1.1, h2.1.2, h2.2])
  | (have h2 : (f1 == f2 && (t1 == t2 && (g1 == g2 && true))) = true := h
     simp only [Bool.and_true, Bool.and_eq_true, beq_iff_eq] at h2
     rw [h2.1, h2.2.1, h2.2.2])

theorem inst_beq_refl (a : Inst) : (a == a) = true := by
  rcases a with ⟨f, t, g⟩
  first
  | exact (show (f == f && (t == t && g == g)) = true by simp)
  | exact (show (f == f && t == t && g == g) = true by simp)
  | exact (show (true && f == f && t == t && g == g) = true by simp)
  | exact (show (f == f && (t == t && (g == g && true))) = true by simp)

instance : LawfulBEq Inst where
  eq_of_beq h := inst_eq_of_beq h
  rfl := inst_beq_refl _

/-! ## Successors -/

theorem mem_foldl_dedup {α : Type} [BEq α] [LawfulBEq α] (x : α) :
    ∀ (l acc : List α),
      x ∈ l.foldl (fun acc y => if acc.contains y then acc else acc ++ [y]) acc ↔ x ∈ acc ∨ x ∈ l
  | [], acc => by simp
  | y :: l, acc => by
    rw [List.foldl_cons, mem_foldl_dedup x l]
    by_cases h : acc.contains y = true
    · simp only [h, ↓reduceIte]
      have hy : y ∈ acc := by simpa using h
      constructor
      · rintro (h1 | h1)
        · exact Or.inl h1
        · exact Or.inr (List.mem_cons_of_mem _ h1)
      · rintro (h1 | h1)
        · exact Or.inl h1
        · rcases List.mem_cons.mp h1 with h2 | h2
          · exact Or.inl (h2 ▸ hy)
          · exact Or.inr h2
    · simp only [h, ↓reduceIte]
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · rintro ((h1 | h1) | h1)
        · exact Or.inl h1
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr h1)
      · rintro (h1 | h1 | h1)
        · exact Or.inl (Or.inl h1)
        · exact Or.inl (Or.inr h1)
        · exact Or.inr h1

theorem mem_dedup {α : Type} [BEq α] [LawfulBEq α] (x : α) (l : List α) :
    x ∈ Modules.dedup l ↔ x ∈ l := by
  unfold Modules.dedup
  rw [mem_foldl_dedup x l []]
  simp

theorem mem_succsOf {pr : Params} {p : Modules.Program} {i j : Inst} :
    j ∈ Modules.succsOf pr p i ↔ ∃ site, Modules.CallStep.inst j site ∈ Modules.callsOf pr p i := by
  unfold Modules.succsOf
  rw [mem_dedup, List.mem_filterMap]
  constructor
  · rintro ⟨c, hc, hf⟩
    cases c with
    | inst k s =>
      cases hf
      exact ⟨s, hc⟩
    | op _ _ _ => cases hf
  · rintro ⟨s, hs⟩
    exact ⟨_, hs, rfl⟩

/-- `ViewOf` relates the composition's calls to `Requests` at each
reachable instance; the successors forget the site and repeats. -/
theorem successors_of_view {enc : Encoding} {pr : Params} {l3 : L3Params} {p : Modules.Program} {r : DeclRef}
    (hv : ViewOf enc pr l3 p) (he : Entry pr l3 p r) : Successors enc pr l3 p r := by
  intro i hi j
  have hc := (hv r he i hi).2.2.2.2.2.2.1
  rw [mem_succsOf]
  constructor
  · rintro ⟨s, hs⟩
    obtain ⟨dst, hreq, hj⟩ := (hc j s).mp hs
    exact ⟨dst, ⟨s, hreq⟩, hj⟩
  · rintro ⟨dst, ⟨s, hreq⟩, hj⟩
    exact ⟨s, (hc j s).mpr ⟨dst, hreq, hj⟩⟩

/-! ## The bound unit before and after typing -/

theorem unitModules_of_not_ok {p : Modules.Program} (h : ∀ u, Modules.boundUnit p ≠ .ok u) :
    p.unitModules = [] := by
  unfold Modules.Program.unitModules
  cases hb : Modules.boundUnit p with
  | ok u => exact absurd hb (h u)
  | reject r => rfl
  | input w => rfl

theorem typed_records_of_unit_empty (pr : Params) (l3 : L3Params) (p : Modules.Program) (h : p.unitModules = []) :
    (p.typed pr l3).records = p.records := by
  unfold Modules.Program.typed
  simp only [h, List.find?_nil]
  generalize p.records = rs
  induction rs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨f, r⟩ := x
    simp only [List.map_cons, ih]

/-- Typing fills the records of the bound unit's modules; with no bound
unit it fills none, and the program is unchanged. -/
theorem typed_of_unit_empty (pr : Params) (l3 : L3Params) (p : Modules.Program) (h : p.unitModules = []) :
    p.typed pr l3 = p := by
  have e : p.typed pr l3 = { p with records := (p.typed pr l3).records } := rfl
  rw [e, typed_records_of_unit_empty pr l3 p h]

/-- The module judgments read the typed program's bound unit; the
statements read the source program's, which then forms too. -/
theorem typedUnitOk {pr : Params} {l3 : L3Params} {p : Modules.Program} {u : Modules.BoundUnit}
    (h : Modules.boundUnit (p.typed pr l3) = .ok u) : ∃ u', Modules.boundUnit p = .ok u' := by
  cases hb : Modules.boundUnit p with
  | ok u' => exact ⟨u', rfl⟩
  | reject r =>
    have hu : p.unitModules = [] := by unfold Modules.Program.unitModules; rw [hb]
    rw [typed_of_unit_empty pr l3 p hu, hb] at h
    cases h
  | input w =>
    have hu : p.unitModules = [] := by unfold Modules.Program.unitModules; rw [hb]
    rw [typed_of_unit_empty pr l3 p hu, hb] at h
    cases h

end L3
end Kernel
