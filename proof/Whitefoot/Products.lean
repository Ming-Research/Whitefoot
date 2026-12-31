module

public import Whitefoot.RelProofs

/-!
# Products by a constant expression (REL-2)

At a symbolic instance a const generic is a constant whose integer nothing
fixes, so a product by an expression that names one is no multiple by an
integer. REL-2 says what such a product is: a sum of terms, each an integer
times values that are no integers, distributed where one factor is a single
term and one value of the two sums where neither is. `Term.products` is that
sum, and `productsExact` that it has the value the term has, whatever integer
each value is.
-/

@[expose] public section


namespace Kernel

/-- A sum of terms, each an integer and the values it multiplies. -/
abbrev Monomials := List (Int × List Term)

namespace Monomials

/-- The factors `ys` less one that is `x`, if there is one. -/
def takeFactor (x : Term) : List Term → Option (List Term)
  | [] => none
  | y :: ys => if x.beq y then some ys else (takeFactor x ys).map (y :: ·)

/-- Whether two products have the same factors, in any order. -/
def sameFactors : List Term → List Term → Bool
  | [], ys => ys.isEmpty
  | x :: xs, ys =>
    match takeFactor x ys with
    | some rest => sameFactors xs rest
    | none => false

/-- A sum with one more term; two terms with the same factors are one, and a
term with the integer zero is none. -/
def add (t : Int × List Term) : Monomials → Monomials
  | [] => if t.1 == 0 then [] else [t]
  | u :: rest =>
    if sameFactors t.2 u.2 then
      if t.1 + u.1 == 0 then rest else (t.1 + u.1, u.2) :: rest
    else u :: add t rest

/-- The sum of two sums. -/
def plus (xs ys : Monomials) : Monomials := xs.foldr add ys

/-- A sum with each term multiplied by one term. -/
def times (t : Int × List Term) (ys : Monomials) : Monomials :=
  ys.map fun u => (t.1 * u.1, t.2 ++ u.2)

/-- The product of two sums whose own factors are `whole`: distributed where
one is a single term, and otherwise one value of the two. -/
def product (whole : List Term) : Monomials → Monomials → Monomials
  | [], _ => []
  | _ :: _, [] => []
  | [x], y :: ys => times x (y :: ys)
  | x :: x' :: xs, [y] => times y (x :: x' :: xs)
  | _ :: _ :: _, _ :: _ :: _ => [(1, whole)]

/-- The integer a product of factors is where `ev` gives each value's. -/
def factorsVal (ev : Term → Int) : List Term → Int
  | [] => 1
  | x :: xs => ev x * factorsVal ev xs

/-- The integer a sum is where `ev` gives each value's. -/
def val (ev : Term → Int) : Monomials → Int
  | [] => 0
  | t :: rest => t.1 * factorsVal ev t.2 + val ev rest

end Monomials

-- spec REL-2 925ca5c8a9cda859
/-- A term of a relation as a sum of terms: an integer constant, a sum, a
difference, a product of two factors, or a value of its own. Two factors that
are sums are compared as they are written. -/
def Term.products (σ : RelSetting) : Term → Monomials
  | .lit _ _ z => Monomials.add (z, []) []
  | .name x =>
    match (σ.constant x).bind (·.2) with
    | some z => Monomials.add (z, []) []
    | none => [(1, [.name x])]
  | .add a b => Monomials.plus (Term.products σ a) (Term.products σ b)
  | .sub a b => Monomials.plus (Term.products σ a) (Monomials.times (-1, []) (Term.products σ b))
  | .mul a b => Monomials.product [a, b] (Term.products σ a) (Term.products σ b)
  | t => [(1, [t])]

/-- `ev` reads terms as integers: a constant as its integer, and `+`, `-` and
`*` as the mathematical operations [REL-2]. -/
structure ReadsIntegers (σ : RelSetting) (ev : Term → Int) : Prop where
  lit : ∀ b s z, ev (.lit b s z) = z
  const : ∀ x z, (σ.constant x).bind (·.2) = some z → ev (.name x) = z
  add : ∀ a b, ev (.add a b) = ev a + ev b
  sub : ∀ a b, ev (.sub a b) = ev a - ev b
  mul : ∀ a b, ev (.mul a b) = ev a * ev b

/-- REL-2: a term's sum of terms has the term's value, whatever integer each
value that is no constant has. -/
def ProductsExact : Prop :=
  ∀ (σ : RelSetting) (ev : Term → Int), ReadsIntegers σ ev →
    ∀ t : Term, Monomials.val ev (t.products σ) = ev t

namespace Monomials

variable (ev : Term → Int)

theorem factorsVal_append : ∀ xs ys : List Term,
    factorsVal ev (xs ++ ys) = factorsVal ev xs * factorsVal ev ys
  | [], ys => by simp [factorsVal]
  | x :: xs, ys => by
    show ev x * factorsVal ev (xs ++ ys) = ev x * factorsVal ev xs * factorsVal ev ys
    rw [factorsVal_append xs ys, Int.mul_assoc]

theorem takeFactor_val {x : Term} : ∀ {ys r : List Term}, takeFactor x ys = some r →
    factorsVal ev ys = ev x * factorsVal ev r
  | [], _, h => by simp [takeFactor] at h
  | y :: ys, r, h => by
    cases hb : x.beq y with
    | true =>
      have e : x = y := rel_term_beq_eq x y hb
      have hr : ys = r := by simpa [takeFactor, hb] using h
      subst e
      subst hr
      rfl
    | false =>
      cases ht : takeFactor x ys with
      | none => simp [takeFactor, hb, ht] at h
      | some r' =>
        have hr : y :: r' = r := by simpa [takeFactor, hb, ht] using h
        subst hr
        show ev y * factorsVal ev ys = ev x * (ev y * factorsVal ev r')
        rw [takeFactor_val ht, Int.mul_left_comm]

theorem sameFactors_val : ∀ {xs ys : List Term}, sameFactors xs ys = true →
    factorsVal ev xs = factorsVal ev ys
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [sameFactors] at h
  | x :: xs, ys, h => by
    cases ht : takeFactor x ys with
    | none => simp [sameFactors, ht] at h
    | some r =>
      have h' : sameFactors xs r = true := by simpa [sameFactors, ht] using h
      show ev x * factorsVal ev xs = factorsVal ev ys
      rw [takeFactor_val ev ht, sameFactors_val h']

theorem add_val (t : Int × List Term) : ∀ xs : Monomials,
    val ev (add t xs) = t.1 * factorsVal ev t.2 + val ev xs
  | [] => by
    by_cases h : t.1 = 0
    · simp [add, val, h]
    · simp [add, val, h]
  | u :: rest => by
    cases hs : sameFactors t.2 u.2 with
    | false =>
      have e : add t (u :: rest) = u :: add t rest := by simp [add, hs]
      rw [e]
      show u.1 * factorsVal ev u.2 + val ev (add t rest) =
        t.1 * factorsVal ev t.2 + (u.1 * factorsVal ev u.2 + val ev rest)
      rw [add_val t rest, Int.add_left_comm]
    | true =>
      have hp := sameFactors_val ev hs
      by_cases h : t.1 + u.1 = 0
      · have e : add t (u :: rest) = rest := by simp [add, hs, h]
        rw [e]
        show val ev rest = t.1 * factorsVal ev t.2 + (u.1 * factorsVal ev u.2 + val ev rest)
        rw [hp, ← Int.add_assoc, ← Int.add_mul, h, Int.zero_mul, Int.zero_add]
      · have e : add t (u :: rest) = (t.1 + u.1, u.2) :: rest := by simp [add, hs, h]
        rw [e]
        show (t.1 + u.1) * factorsVal ev u.2 + val ev rest =
          t.1 * factorsVal ev t.2 + (u.1 * factorsVal ev u.2 + val ev rest)
        rw [hp, ← Int.add_assoc, ← Int.add_mul]

theorem plus_val : ∀ xs ys : Monomials, val ev (plus xs ys) = val ev xs + val ev ys
  | [], ys => by
    show val ev ys = 0 + val ev ys
    rw [Int.zero_add]
  | t :: xs, ys => by
    show val ev (add t (plus xs ys)) = t.1 * factorsVal ev t.2 + val ev xs + val ev ys
    rw [add_val, plus_val xs ys, Int.add_assoc]

theorem times_val (t : Int × List Term) : ∀ ys : Monomials,
    val ev (times t ys) = t.1 * factorsVal ev t.2 * val ev ys
  | [] => by simp [times, val]
  | u :: rest => by
    have ih := times_val t rest
    show t.1 * u.1 * factorsVal ev (t.2 ++ u.2) + val ev (times t rest) =
      t.1 * factorsVal ev t.2 * (u.1 * factorsVal ev u.2 + val ev rest)
    rw [factorsVal_append, ih, Int.mul_add]
    congr 1
    rw [Int.mul_assoc, Int.mul_assoc, Int.mul_left_comm u.1]

theorem product_val {whole : List Term} : ∀ {xs ys : Monomials},
    factorsVal ev whole = val ev xs * val ev ys → val ev (product whole xs ys) = val ev xs * val ev ys
  | [], ys, _ => by simp [product, val]
  | _ :: _, [], _ => by simp [product, val]
  | [x], y :: ys, _ => by
    have e : val ev [x] = x.1 * factorsVal ev x.2 := by simp [val]
    rw [e]
    exact times_val ev x (y :: ys)
  | x :: x' :: xs, [y], _ => by
    have e : val ev [y] = y.1 * factorsVal ev y.2 := by simp [val]
    rw [e, Int.mul_comm]
    exact times_val ev y (x :: x' :: xs)
  | x :: x' :: xs, y :: y' :: ys, h => by
    rw [← h]
    show 1 * factorsVal ev whole + 0 = factorsVal ev whole
    rw [Int.one_mul, Int.add_zero]

end Monomials

open Monomials in
theorem products_val {σ : RelSetting} {ev : Term → Int} (h : ReadsIntegers σ ev) :
    ∀ t : Term, Monomials.val ev (t.products σ) = ev t
  | .lit b s z => by
    show val ev (Monomials.add (z, []) []) = _
    rw [add_val, h.lit]
    simp [factorsVal, val]
  | .name x => by
    cases hc : (σ.constant x).bind (·.2) with
    | none => simp [Term.products, hc, val, factorsVal]
    | some z =>
      have e : Term.products σ (.name x) = Monomials.add (z, []) [] := by simp [Term.products, hc]
      rw [e, add_val, h.const x z hc]
      simp [factorsVal, val]
  | .add a b => by
    show val ev (plus (a.products σ) (b.products σ)) = _
    rw [plus_val, products_val h a, products_val h b, h.add]
  | .sub a b => by
    show val ev (plus (a.products σ) (Monomials.times (-1, []) (b.products σ))) = _
    rw [plus_val, times_val, products_val h a, products_val h b, h.sub]
    show ev a + -1 * 1 * ev b = ev a - ev b
    omega
  | .mul a b => by
    have ha := products_val h a
    have hb := products_val h b
    show val ev (Monomials.product [a, b] (a.products σ) (b.products σ)) = _
    rw [product_val, ha, hb, h.mul]
    rw [ha, hb]
    simp [factorsVal]
  | .flt .. => by simp [Term.products, val, factorsVal]
  | .entry _ => by simp [Term.products, val, factorsVal]
  | .field .. => by simp [Term.products, val, factorsVal]
  | .payload .. => by simp [Term.products, val, factorsVal]
  | .deref _ => by simp [Term.products, val, factorsVal]
  | .index .. => by simp [Term.products, val, factorsVal]
  | .measure .. => by simp [Term.products, val, factorsVal]
  | .row .. => by simp [Term.products, val, factorsVal]

/-- REL-2 (`ProductsExact`). -/
theorem productsExact : ProductsExact := fun _ _ h t => products_val h t

end Kernel
