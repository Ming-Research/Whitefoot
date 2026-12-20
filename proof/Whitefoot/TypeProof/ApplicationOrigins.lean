import Whitefoot.TypeProof.ArgumentChecks
import Whitefoot.TypeProof.ConstSources
import Whitefoot.TypeProof.SelectedItems

/-! # From an expanded nominal to its written arguments -/

namespace Kernel.L3

open Modules (TyW WTok Site)

-- A nominal cannot occur in either operand of a constant expression.
-- Every other descent into a subterm selects a particular list index.
theorem Subterm.nominalPath {a id xs} (sub : Subterm a (.nominal id xs)) :
    ∃ path, ChildPath a path (.nominal id xs) := by
  suffices ∀ {x y}, Subterm x y → y = .nominal id xs →
      ∃ path, ChildPath x path (.nominal id xs) from this sub rfl
  intro x y h
  induction h with
  | self => rintro rfl; exact ⟨[], .self _⟩
  | nominal d ys it _ mem _ ih =>
    intro eq
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨path, step⟩ := ih eq
    exact ⟨i :: path, .nominal d ys i it path _ hi step⟩
  | function r ys it _ mem _ ih =>
    intro eq
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨path, step⟩ := ih eq
    exact ⟨i :: path, .function r ys i it path _ hi step⟩
  | left | right => intro eq; cases eq

namespace ApplicationReports

/-- A split already read from the record survives changing the unused
suffix. In particular a child may be read alone, even in a short parent. -/
theorem retake {fuel n : Nat} {ts rest : TyW} {ws : List TyW}
    (h : takeItems fuel n ts = some (ws, rest)) :
    ws.length = n ∧ ∀ (suffix : TyW) (k : Nat), ws.flatten.length ≤ k →
      takeItems k n (ws.flatten ++ suffix) = some (ws, suffix) := by
  induction fuel generalizing n ts ws rest with
  | zero =>
    cases n <;> simp [takeItems] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, fun _ _ _ => by simp [takeItems]⟩
  | succ fuel ih =>
    cases n with
    | zero =>
      simp [takeItems] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, fun _ _ _ => by simp [takeItems]⟩
    | succ n =>
      cases ts with
      | nil => contradiction
      | cons tok more =>
        simp only [takeItems] at h
        split at h
        · contradiction
        next subs r first =>
          split at h
          · contradiction
          next others tail later =>
            cases h
            obtain ⟨_, headRead⟩ := ih first
            obtain ⟨count, tailRead⟩ := ih later
            refine ⟨by rw [List.length_cons, count], ?_⟩
            intro suffix k enough
            simp only [List.flatten_cons, List.cons_append, List.length_cons,
              List.length_append] at enough
            cases k with
            | zero => omega
            | succ k =>
              simp only [List.flatten_cons, List.cons_append, List.append_assoc, takeItems,
                headRead (others.flatten ++ suffix) k (by omega), tailRead suffix k (by omega)]

private theorem nominalInput {sc pt site ws ys} (e : Expands sc pt site ws ys) :
    ∀ q n (rest : TyW) id xs, ws = [WTok.name q n :: rest] → ys = [.nominal id xs] →
      groupTarget sc pt site q = none →
      ∃ items ts cs, takeItems (rest.length + 1) n rest = some (items, []) ∧
        elabTy sc pt site (.name q n :: rest) = .ok (.named id ts cs) ∧
        Expands sc pt site items xs := by
  induction e with
  | append _ _ _ _ _ _ _ _ tail ih _ =>
    intro q n rest id xs eq output plain
    obtain ⟨rfl, rfl⟩ := List.cons.inj eq
    cases tail
    rw [List.append_nil] at output
    exact ih q n rest id xs rfl output plain
  | atom _ _ _ _ _ _ _ _ ne part =>
    intro q n rest id xs _ eq
    cases eq
    rw [typePart] at part
    cases part
    exact (ne _ _ _ rfl).elim
  | nominal _ _ _ _ _ _ _ _ _ _ _ _ take read args _ =>
    intro q n rest id xs eq out _
    cases eq
    cases out
    exact ⟨_, _, _, take, read, args⟩
  | binding _ _ _ _ _ _ _ _ _ _ _ _ selected _ _ _ _ _ _ _ _ _ =>
    intro q n rest id xs eq _ plain
    cases eq
    rw [plain] at selected
    contradiction
  | group _ _ _ _ _ _ _ _ _ _ _ selected _ _ =>
    intro q n rest id xs eq _ plain
    cases eq
    rw [plain] at selected
    contradiction
  | _ => intro q n rest id xs eq; cases eq

/-- The named type and its ordered children come from this token's own
expansion. No successful elaboration of the enclosing root is needed. -/
theorem nominalChildren {o : ArgumentPosition} {q items id xs}
    (token : NominalToken o q items id xs) :
    Expands o.sc o.pt o.site items xs ∧
      ∃ found, lookup o.sc (typeNameUse q o.pt o.site) = .ok found ∧
        namedTy found [] o.sc = .named id [] [] := by
  obtain ⟨_, _, _, _, _, _, plain, splitItems, read⟩ := token
  rw [group_site] at plain
  obtain ⟨children, ts, cs, take, ty, expanded⟩ :=
    nominalInput read q items.length items.flatten id xs rfl rfl
      ((group_site _ _ _ _).trans plain)
  have alone := (retake splitItems).2 [] (items.flatten.length + 1) (by omega)
  rw [List.append_nil, take] at alone
  cases alone
  obtain ⟨found, args, lookupEq, named⟩ := elabTy_name ty
  refine ⟨expanded, found, lookupEq, ?_⟩
  cases found with
  | «local» => cases named
  | target dst cls =>
    cases dst with
    | decl => cases named; rfl
    | prelude n dom =>
      by_cases run : n = "Run"
      · subst n; cases named
      · simp [namedTy, run] at named ⊢
        exact named.1.symm
    | _ => cases named

end ApplicationReports
end Kernel.L3
