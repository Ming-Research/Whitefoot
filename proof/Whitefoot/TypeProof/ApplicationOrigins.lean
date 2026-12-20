import Whitefoot.TypeProof.ArgumentChecks
import Whitefoot.TypeProof.ConstSources
import Whitefoot.TypeProof.Generated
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
  | left _ _ _ _ _ ih | right _ _ _ _ _ ih =>
    intro eq
    obtain ⟨_, path⟩ := ih eq
    cases path

namespace ApplicationReports

open GeneratedProof (Head)

/-! ## The member signature before forwarding -/

-- A forwarded binder renames a parameter. It cannot supply the head of
-- an application, including at an intermediate step of a child path.
theorem noForwardHead (sc : NameScope) (gi : Nat) (g : Modules.Generic)
    (d : Head) (ys : List Argument) : d.term ys ∉ forwards sc gi g := by
  intro mem
  rcases List.mem_append.mp mem with param | member
  · obtain ⟨b, _, eq⟩ := List.mem_map.mp param
    change (if Modules.isTypeId b then Argument.typeParam (typeParamIndex sc.d b)
      else .constant (.param (constParamIndex sc.d b))) = d.term ys at eq
    split at eq <;> cases d <;> cases eq
  · obtain ⟨⟨i, n⟩, _, eq⟩ := List.mem_filterMap.mp member
    change (if n.startsWith s!"#{gi}." then some (Argument.fnParam i) else none) =
      some (d.term ys) at eq
    split at eq <;> cases d <;> cases eq

private theorem forwardedHead {sc : NameScope} {gi : Nat} {g : Modules.Generic}
    {a : Argument} (d : Head) (ys : List Argument)
    (h : substitute (forwards sc gi g) a = some (d.term ys)) :
    ∃ zs, a = d.term zs ∧ substituteList (forwards sc gi g) zs = some ys :=
  (GeneratedProof.subst_head (d := d) (bs := ys) h).resolve_left (noForwardHead sc gi g d ys)

/-- Recover the very same indices, even when two parameters are sent
to identical arguments in the receiving declaration. -/
private theorem originalPath {sc : NameScope} {gi : Nat} {g : Modules.Generic}
    {a b t path id xs} (steps : ChildPath a path t) (last : t = .nominal id xs)
    (sub : substitute (forwards sc gi g) b = some a) :
    ∃ before, ChildPath b path (.nominal id before) ∧
      substituteList (forwards sc gi g) before = some xs := by
  induction steps generalizing b with
  | self =>
    rw [last] at sub
    obtain ⟨before, rfl, args⟩ := forwardedHead (.nominal id) xs sub
    exact ⟨before, .self _, args⟩
  | nominal d ys i y path _ hit _ ih =>
    obtain ⟨zs, rfl, args⟩ := forwardedHead (.nominal d) ys sub
    obtain ⟨x, hx, child⟩ := (GeneratedProof.substituted_args args).2 i y hit
    obtain ⟨before, rest, inside⟩ := ih last child
    exact ⟨before, .nominal d zs i x path _ hx rest, inside⟩
  | function r ys i y path _ hit _ ih =>
    obtain ⟨zs, rfl, args⟩ := forwardedHead (.function r) ys sub
    obtain ⟨x, hx, child⟩ := (GeneratedProof.substituted_args args).2 i y hit
    obtain ⟨before, rest, inside⟩ := ih last child
    exact ⟨before, .function r zs i x path _ hx rest, inside⟩

private theorem originalKinds (law : ArgumentSubstitution) {as' xs ys : List Argument}
    (sub : substituteList as' xs = some ys) : xs.map Argument.kind = ys.map Argument.kind := by
  induction xs generalizing ys with
  | nil => rw [substituteList] at sub; cases sub; rfl
  | cons x xs ih =>
    obtain ⟨y, zs, first, rest, rfl⟩ := subst_cons sub
    rw [List.map_cons, List.map_cons, (law _ _ _ first).1, ih rest]

theorem beforeForward (law : ArgumentSubstitution) {sc : NameScope} {gi : Nat}
    {g : Modules.Generic} {a b path id xs}
    (sub : substitute (forwards sc gi g) b = some a)
    (steps : ChildPath a path (.nominal id xs)) :
    ∃ before, ChildPath b path (.nominal id before) ∧
      substitute (forwards sc gi g) (.nominal id before) = some (.nominal id xs) ∧
      before.map Argument.kind = xs.map Argument.kind := by
  obtain ⟨before, original, args⟩ := originalPath steps rfl sub
  refine ⟨before, original, ?_, originalKinds law args⟩
  rw [substitute, args, Option.map_some]

/-! ## The local token judgment -/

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
      · simp [namedTy] at named ⊢
        exact named.1.symm
    | _ => cases named

end ApplicationReports
end Kernel.L3
