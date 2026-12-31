module

public import Whitefoot.QuotientProof
public import Whitefoot.OpMeaning

/-! # The clause of the unsigned division family [OP-17]

The recognizer sees the shape at zero. The table proves the implication
at every natural number. Use the latter at the integer bound by the clause,
including on the selected payload of a checked result. -/

@[expose] public section


namespace Kernel.QuotientProof

def divisionAt (x y result : Term) (j : Nat) : ResultFact :=
  .whenG (rLe (.sub x (.mul (tK ((j : Int) + 1)) y)) (tK (-1)))
    (.plain (rLe result (tK j)))

def division := divisionAt (tOpd 0) (tOpd 1) tR

def idx : String := "%quotient bound"

def clause (a b q : Term) : RangeClause :=
  { name := "", binders := [⟨idx, tK 0, tK (2 ^ 64)⟩],
    guards := [rLe (.sub a (.mul (.add (.name idx) (tK 1)) b)) (tK (-1))],
    concl := [rLe q (.name idx)] }

/-- Forms produced by termOf and result selection, with the temporary
binder excluded from all names. -/
inductive Argument : Term → Prop where
  | literal (w : Nat) (s : Bool) (z : Int) : Argument (.lit w s z)
  | named {x : String} : x ≠ "%quotient bound" → Argument (.name x)
  | payload {x : String} : x ≠ "%quotient bound" → Argument (.payload (.name x) "Ok" "value")
  | binary {op : String} {a b : Term} : Argument a → Argument b →
      Argument (.row op [] (.cons a (.cons b .nil)))

variable {ρ : RelSetting} {fr : RelFrame ρ} {a b q : Term}

private theorem admissible {t : Term} (arg : Argument t) :
    CertSubstOk [idx] t ∧ CertTyOk [idx] t := by
  induction arg with
  | literal => exact ⟨trivial, trivial⟩
  | named fresh => exact ⟨trivial, by simpa [CertTyOk, idx] using fresh⟩
  | payload fresh =>
    exact ⟨⟨trivial, by simpa [Term.isBoundIn, idx] using fresh⟩,
      by simpa [CertTyOk, idx] using fresh⟩
  | binary _ _ left right =>
    exact ⟨⟨⟨left.1, right.1, trivial⟩, left.2, right.2, trivial⟩, left.2, right.2, trivial⟩

theorem Argument.unchanged {t : Term} (arg : Argument t) (z : Int) :
    evalVal ρ (fr.bind idx z) t = evalVal ρ fr t := by
  have agree : CertAgree ρ fr [idx] [(idx, z)] [(idx, tK z)] :=
    cert_agree_cons (x := idx) (v := tK z) (z := z) cert_agree_nil (by simp) rfl
  have same : t.substMany [(idx, tK z)] = t := by
    induction arg with
    | literal => rfl
    | named fresh | payload fresh =>
      simp [Term.substMany, List.lookup, idx, beq_eq_false_iff_ne.mpr fresh]
    | binary _ _ left right => simp only [Term.substMany, Terms.substMany, left, right]
  exact (cert_subst_term agree t (admissible arg).1).1.trans (congrArg (evalVal ρ fr) same)

theorem Argument.subst_ok {t : Term} (arg : Argument t) :
    CertSubstOk ["%quotient bound"] t := (admissible arg).1

theorem clause_positions (ha : CertSubstOk ["%quotient bound"] a)
    (hb : CertSubstOk ["%quotient bound"] b) (hq : CertSubstOk ["%quotient bound"] q) :
    ∀ r ∈ (clause a b q).guards ++ (clause a b q).concl, CertRelOk ["%quotient bound"] r := by
  intro r hr
  simp only [clause, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
    or_false] at hr
  rcases hr with rfl | rfl
  · exact ⟨⟨ha, ⟨⟨trivial, trivial⟩, hb⟩⟩, trivial⟩
  · exact ⟨hq, trivial⟩

theorem clause_ok (ha : Argument a) (hb : Argument b) (hq : Argument q) :
    ∀ r ∈ (clause a b q).guards ++ (clause a b q).concl, CertRelOk ["%quotient bound"] r :=
  clause_positions ha.subst_ok hb.subst_ok hq.subst_ok

variable {inv : Inventory} {ctx : List Bound} {lay : Layouts} {env : FactEnv}

/-- At each value of the binder, the terms of the clause need only have
the values the table's terms have. -/
theorem division_under {x y resultTerm : Term}
    (table : ResultFact.Holds inv ctx lay (.family (divisionAt x y resultTerm)) env)
    (va : ∀ z, evalVal ρ (fr.bind idx z) a = evalVal _ (factFrame inv ctx lay env) x)
    (vb : ∀ z, evalVal ρ (fr.bind idx z) b = evalVal _ (factFrame inv ctx lay env) y)
    (vq : ∀ z, evalVal ρ (fr.bind idx z) q = evalVal _ (factFrame inv ctx lay env) resultTerm) :
    holdsRange ρ fr (clause a b q) := by
  refine ⟨0, (2 : Int) ^ 64, rfl, rfl, ?_⟩
  intro z lower _ r hr
  obtain rfl := List.mem_singleton.mp hr
  intro _ guards
  have guard := guards _ List.mem_cons_self
  have value : evalVal ρ (fr.bind idx z) (.name idx) = some (.int z) :=
    cert_evalVal_name_in (pre := [(idx, z)]) (f := fr) (by simp [List.lookup])
  have next : evalVal ρ (fr.bind idx z) (.add (.name idx) (tK 1)) =
      some (.int (z + 1)) := by
    rw [evalVal, value]
    rfl
  have nat : (z.toNat : Int) = z := Int.toNat_of_nonneg lower
  have premise : relHolds inv ctx lay env
      (rLe (.sub x (.mul (tK ((z.toNat : Int) + 1)) y)) (tK (-1))) := by
    change evalRel ρ (fr.bind idx z)
      (.cmp .le (.sub a (.mul (.add (.name idx) (tK 1)) b)) (tK (-1))) = some true at guard
    rw [evalRel, evalVal, evalVal, next, va z, vb z] at guard
    rw [nat]
    exact guard
  have result : relHolds inv ctx lay env (rLe resultTerm (tK z.toNat)) := table z.toNat premise
  rw [nat] at result
  change evalRel ρ (fr.bind idx z) (.cmp .le q (.name idx)) = some true
  rw [evalRel, vq z, value]
  exact result

theorem division_holds {x y resultTerm : Term}
    (table : ResultFact.Holds inv ctx lay (.family (divisionAt x y resultTerm)) env)
    (ha : Argument a) (hb : Argument b) (hq : Argument q)
    (va : evalVal ρ fr a = evalVal _ (factFrame inv ctx lay env) x)
    (vb : evalVal ρ fr b = evalVal _ (factFrame inv ctx lay env) y)
    (vq : evalVal ρ fr q = evalVal _ (factFrame inv ctx lay env) resultTerm) :
    holdsRange ρ fr (clause a b q) :=
  division_under table (fun z => (ha.unchanged z).trans va) (fun z => (hb.unchanged z).trans vb)
    fun z => (hq.unchanged z).trans vq

variable {occ : Occurrence} {v : String} {c : RangeClause}

theorem checked_publication {z : Owned}
    (table : ResultFact.Holds inv ctx lay (.onOk (.family division)) env)
    (route : (List.lookup "r" env).map (·.1) = some (okValue z))
    (ha : Argument a) (hb : Argument b) (fresh : v ≠ "%quotient bound")
    (va : evalVal ρ fr a = evalVal _ (factFrame inv ctx lay (okEnv env z)) (tOpd 0))
    (vb : evalVal ρ fr b = evalVal _ (factFrame inv ctx lay (okEnv env z)) (tOpd 1))
    (vq : evalVal ρ fr (.payload (.name v) "Ok" "value") =
      evalVal _ (factFrame inv ctx lay (okEnv env z)) tR)
    (published : (Stated.range c, some (v, "Ok")) ∈
      resultClauses occ v [a, b] [] false (.onOk (.family division))) :
    holdsRange ρ fr c := by
  change (Stated.range c, some (v, "Ok")) ∈
    [(Stated.range (clause a b (.payload (.name v) "Ok" "value")), some (v, "Ok"))] at published
  obtain rfl := Stated.range.inj (Prod.mk.inj (List.mem_singleton.mp published)).1
  exact division_holds (x := tOpd 0) (y := tOpd 1) (resultTerm := tR)
    (table z route) ha hb (.payload fresh) va vb vq

theorem plain_publication
    (table : ResultFact.Holds inv ctx lay (.family division) env)
    (ha : Argument a) (hb : Argument b) (fresh : v ≠ "%quotient bound")
    (va : evalVal ρ fr a = evalVal _ (factFrame inv ctx lay env) (tOpd 0))
    (vb : evalVal ρ fr b = evalVal _ (factFrame inv ctx lay env) (tOpd 1))
    (vq : evalVal ρ fr (.name v) = evalVal _ (factFrame inv ctx lay env) tR)
    (published : (Stated.range c, none) ∈
      resultClauses occ v [a, b] [] false (.family division)) :
    holdsRange ρ fr c := by
  change (Stated.range c, (none : Option (String × String))) ∈
    [(Stated.range (clause a b (.name v)), none)] at published
  obtain rfl := Stated.range.inj (Prod.mk.inj (List.mem_singleton.mp published)).1
  exact division_holds (x := tOpd 0) (y := tOpd 1) (resultTerm := tR)
    table ha hb (.named fresh) va vb vq

end Kernel.QuotientProof

namespace Kernel.QuotientProof

def quotient (a b : Term) : Term := .row "/" [] (.cons a (.cons b .nil))

def power (t : IntTy) (b : Term) : Term := .row "ishl" [] (.cons (tOne t) (.cons b .nil))

variable {a b : Term}

/-- The remainder row publishes the quotient of its operands, even though
that quotient has no stored result name of its own. -/
theorem remainder_clauses (v : String) (occ : Occurrence) :
    resultClauses occ v [a, b] [] false
      ((ResultFact.family division).substMany [("r", quotient (tOpd 0) (tOpd 1))]) =
      [(.range (clause a b (quotient a b)), none)] := by
  rfl

theorem shift_clauses (t : IntTy) (v : String) (occ : Occurrence) :
    resultClauses occ v [a, b] [] false
      ((ResultFact.family division).substMany
        [("r", quotient (tOpd 0) (power t (tOpd 1))), ("b", power t (tOpd 1))]) =
      [(.range (clause a (power t b) (quotient a (power t b))), none)] := by
  rfl

variable {inv : Inventory} {ctx : List Bound} {lay : Layouts} {env : FactEnv}
    {ρ : RelSetting} {fr : RelFrame ρ}

/-- The second operand is the divisor for remainder and the power for
right shift. Both occurrences use the same value in the same frame. -/
theorem nested_holds {divisor : Term}
    (table : ResultFact.Holds inv ctx lay
      (.family (divisionAt (tOpd 0) divisor (quotient (tOpd 0) divisor))) env)
    (ha : Argument a) (hb : Argument b)
    (va : evalVal ρ fr a = evalVal _ (factFrame inv ctx lay env) (tOpd 0))
    (vb : evalVal ρ fr b = evalVal _ (factFrame inv ctx lay env) divisor)
    (vq : evalVal ρ fr (quotient a b) =
      evalVal _ (factFrame inv ctx lay env) (quotient (tOpd 0) divisor)) :
    holdsRange ρ fr (clause a b (quotient a b)) :=
  division_holds table ha hb (.binary ha hb) va vb vq

theorem shift_holds (t : IntTy)
    (table : ResultFact.Holds inv ctx lay ((ResultFact.family division).substMany
      [("r", quotient (tOpd 0) (power t (tOpd 1))), ("b", power t (tOpd 1))]) env)
    (ha : Argument a) (hb : Argument b)
    (va : evalVal ρ fr a = evalVal _ (factFrame inv ctx lay env) (tOpd 0))
    (vp : evalVal ρ fr (power t b) = evalVal _ (factFrame inv ctx lay env) (power t (tOpd 1)))
    (vq : evalVal ρ fr (quotient a (power t b)) =
      evalVal _ (factFrame inv ctx lay env) (quotient (tOpd 0) (power t (tOpd 1)))) :
    holdsRange ρ fr (clause a (power t b) (quotient a (power t b))) :=
  nested_holds (divisor := power t (tOpd 1)) table ha (.binary (.literal ..) hb) va vp vq

end Kernel.QuotientProof
