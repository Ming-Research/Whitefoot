module

public import Whitefoot.StateProof.Growing
public import Whitefoot.StateProof.Extend.ValuesFor
public import Whitefoot.StateProof.Selections
public import Whitefoot.StateProof.JoinStages
public import Whitefoot.StateProof.JudgedViews
public import Whitefoot.QuotientProof
public import Whitefoot.SoloTable
public import Whitefoot.OpMeaning

/-! # Publishing the unsigned division family [OP-17]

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
      simp [Term.substMany, List.lookup, idx, fresh]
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

theorem division_holds {x y resultTerm : Term}
    (table : ResultFact.Holds inv ctx lay (.family (divisionAt x y resultTerm)) env)
    (ha : Argument a) (hb : Argument b) (hq : Argument q)
    (va : evalVal ρ fr a = evalVal _ (factFrame inv ctx lay env) x)
    (vb : evalVal ρ fr b = evalVal _ (factFrame inv ctx lay env) y)
    (vq : evalVal ρ fr q = evalVal _ (factFrame inv ctx lay env) resultTerm) :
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
    rw [evalRel, evalVal, evalVal, next, ha.unchanged z, hb.unchanged z, va, vb] at guard
    rw [nat]
    exact guard
  have result : relHolds inv ctx lay env (rLe resultTerm (tK z.toNat)) := table z.toNat premise
  rw [nat] at result
  change evalRel ρ (fr.bind idx z) (.cmp .le q (.name idx)) = some true
  rw [evalRel, hq.unchanged z, vq, value]
  exact result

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

variable {σ : StateSetting} {j : String} {fork first : State σ} {inputs : List (State σ)}
    {remaining live : List (Nat × State σ)} {f : Fact}

theorem join_origin (mem : f ∈ (joinBase j fork inputs remaining live first).facts) :
    f ∈ first.facts ∨ ∃ i st, (i, st) ∈ live ∧ ∃ g ∈ st.facts,
      f = { g with cond := { join := j, input := i } :: g.cond } := by
  rcases List.mem_append.mp mem with common | arm
  · exact .inl (List.mem_filter.mp common).1
  obtain ⟨⟨i, st⟩, member, mapped⟩ := List.mem_flatMap.mp arm
  obtain ⟨g, kept, eq⟩ := List.mem_map.mp mapped
  exact .inr ⟨i, st, member, g, (List.mem_filter.mp kept).1, eq.symm⟩

theorem published_join (base : Published first.facts)
    (arms : ∀ i st, (i, st) ∈ live → Published st.facts) :
    Published (joinBase j fork inputs remaining live first).facts := by
  intro fact mem c x q found
  rcases join_origin mem with common | ⟨i, st, member, g, kept, rfl⟩
  · exact base fact common c x q found
  · exact arms i st member g kept c x q found

theorem published_add {s : State σ} (old : Published s.facts)
    (newFact : Published [f]) :
    Published (s.addFact f.id f.cond f.stated f.source f.route).facts := by
  unfold State.addFact
  split
  · exact old
  intro g mem
  rcases List.mem_append.mp mem with prev | added
  · exact old g prev
  · exact newFact g added

theorem published_clause {a b q : Term} (ha : Argument a) (hb : Argument b) (hq : Argument q)
    (id : String) (cond : Cond) (route : Option (String × String)) :
    Published [⟨id, cond, .range (clause a b q), .row, route⟩] := by
  intro g mem c x t found
  obtain rfl := List.mem_singleton.mp mem
  change some (clause a b q, idx, q) = some (c, x, t) at found
  cases found
  exact ⟨rfl, clause_ok ha hb hq⟩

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

namespace Kernel.QuotientProof

/-- The branch from a table fact to a published family, before operand
substitution. Record guards even though quotientClause reads only the
family itself. A semantic application must justify the branch. -/
inductive FamilyAt : ResultFact → Bool → (Nat → ResultFact) → Bool → Prop where
  | leaf (make ok) : FamilyAt (.family make) ok make ok
  | enabled {f ok make out} : FamilyAt f ok make out → FamilyAt (.whenC true f) ok make out
  | guarded {f ok make out} (g : Rel) : FamilyAt f ok make out → FamilyAt (.whenG g f) ok make out
  | success {f make out} (ok : Bool) : FamilyAt f true make out → FamilyAt (.onOk f) ok make out

def instantiate (v : String) (args : List Term) (ok : Bool) (make : Nat → ResultFact) :=
  let r := if ok then Term.payload (.name v) "Ok" "value" else .name v
  let subst := ("r", r) :: args.zipIdx.map fun (t, i) => (opdName i, t)
  fun j => (make j).substMany subst

theorem result_origin (occ : Occurrence) (v : String) (args : List Term) (guards : List Rel)
    (ok : Bool) (fact : ResultFact) {c : RangeClause} {route : Option (String × String)}
    (hit : (Stated.range c, route) ∈ resultClauses occ v args guards ok fact)
    (bound : c.binders ≠ []) :
    ∃ make out, FamilyAt fact ok make out ∧
      quotientClause (instantiate v args out make) = some c ∧
      route = (if out then some (v, "Ok") else none) := by
  induction fact generalizing guards ok with
  | whenC enabled f ih =>
    cases enabled with
    | false => simp [resultClauses] at hit
    | true =>
      obtain ⟨make, out, path, picked, routed⟩ := ih guards ok hit
      exact ⟨make, out, .enabled path, picked, routed⟩
  | whenG g f ih =>
    obtain ⟨make, out, path, picked, routed⟩ := ih (guards ++ resultParts g) ok hit
    exact ⟨make, out, .guarded g path, picked, routed⟩
  | onOk f ih =>
    obtain ⟨make, out, path, picked, routed⟩ := ih guards true hit
    exact ⟨make, out, .success ok path, picked, routed⟩
  | family make _ =>
    change (Stated.range c, route) ∈
      (quotientClause (instantiate v args ok make)).toList.map
        (fun d => (Stated.range d, if ok then some (v, "Ok") else none)) at hit
    obtain ⟨d, mem, eq⟩ := List.mem_map.mp hit
    cases eq
    exact ⟨make, ok, .leaf make ok, Option.mem_toList.mp mem, rfl⟩
  | plain r =>
    simp only [resultClauses, ResultFact.substMany] at hit
    split at hit
    · obtain ⟨_, _, eq⟩ := List.mem_map.mp hit
      cases eq
    · cases List.mem_singleton.mp hit
      exact False.elim (bound rfl)

private theorem generated_bounds {make : Nat → ResultFact} {c : RangeClause}
    (picked : quotientClause make = some c) :
    c.binders = [⟨"%quotient bound", tK 0, tK (2^64)⟩] := by
  unfold quotientClause at picked
  split at picked
  · cases picked
    rfl
  · cases picked

theorem result_bounds (occ : Occurrence) (v : String) (args : List Term) (fs : List ResultFact)
    {c : RangeClause} {route : Option (String × String)}
    (hit : (Stated.range c, route) ∈ fs.flatMap (resultClauses occ v args [] false))
    (bound : c.binders ≠ []) :
    c.binders = [⟨"%quotient bound", tK 0, tK (2^64)⟩] ∧
      (route = none ∨ route = some (v, "Ok")) := by
  obtain ⟨fact, _, fromFact⟩ := List.mem_flatMap.mp hit
  obtain ⟨_, out, _, picked, routed⟩ := result_origin occ v args [] false fact fromFact bound
  refine ⟨generated_bounds picked, ?_⟩
  cases out
  · exact .inl routed
  · exact .inr routed

#print axioms result_origin
#print axioms result_bounds

end Kernel.QuotientProof

namespace Kernel.QuotientProof

variable {σ : StateSetting}

private theorem added {st : State σ} {f : Fact} {id : String} {cond : Cond}
    {s : Stated} {source : FactSource} {route : Option (String × String)}
    (hit : f ∈ (st.addFact id cond s source route).facts) :
    f ∈ st.facts ∨ f = ⟨id, cond, s, source, route⟩ := by
  unfold State.addFact at hit
  split at hit
  · exact .inl hit
  · simpa only [List.mem_append, List.mem_singleton] using hit

abbrev ResultEntry := Stated × Option (String × String)

def putResult (name : String) (x : ResultEntry × Nat) (out : State σ) :
    Id (ForInStep (State σ)) :=
  let ((s, route), i) := x
  if !out.facts.any (fun f => f.plain && route.isNone && f.stated.same s) then
    pure (.yield (out.addFact s!"{name}:result{i}" [] s .row route))
  else pure (.yield out)

def putApplication (name v : String) (x : (Cond × Term) × Nat) (out : State σ) :
    Id (ForInStep (State σ)) :=
  let ((cond, app), i) := x
  pure (.yield (out.addFact s!"{name}:application{i}" cond (.rel (rEq (.name v) app)) .row))

private theorem from_results (name : String) (xs : List (ResultEntry × Nat)) (st : State σ)
    (f : Fact) (hit : f ∈ (Id.run (forIn xs st (putResult name))).facts) :
    f ∈ st.facts ∨ ∃ i, ((f.stated, f.route), i) ∈ xs ∧ f.id = s!"{name}:result{i}" ∧
      f.cond = [] ∧ f.source = .row := by
  induction xs generalizing st with
  | nil => exact .inl hit
  | cons x xs ih =>
    obtain ⟨⟨s, route⟩, i⟩ := x
    have tail (t : State σ) (h : f ∈ (Id.run (forIn xs t (putResult name))).facts)
        (kept : f ∈ t.facts → f ∈ st.facts ∨ f = ⟨s!"{name}:result{i}", [], s, .row, route⟩) :
        f ∈ st.facts ∨ ∃ j, ((f.stated, f.route), j) ∈ ((s, route), i) :: xs ∧
          f.id = s!"{name}:result{j}" ∧ f.cond = [] ∧ f.source = .row := by
      rcases ih t h with old | ⟨j, mem, rest⟩
      · rcases kept old with prev | rfl
        · exact .inl prev
        · exact .inr ⟨i, List.mem_cons_self, rfl, rfl, rfl⟩
      · exact .inr ⟨j, List.mem_cons_of_mem _ mem, rest⟩
    rw [List.forIn_cons] at hit
    simp only [putResult] at hit
    split at hit
    · exact tail (st.addFact s!"{name}:result{i}" [] s .row route) hit added
    · exact tail st hit Or.inl

private theorem before_applications (name v : String) (xs : List ((Cond × Term) × Nat))
    (st : State σ) (f : Fact) (c : RangeClause) (shape : f.stated = .range c)
    (hit : f ∈ (Id.run (forIn xs st (putApplication name v))).facts) : f ∈ st.facts := by
  induction xs generalizing st with
  | nil => exact hit
  | cons x xs ih =>
    obtain ⟨⟨cond, app⟩, i⟩ := x
    rw [List.forIn_cons] at hit
    have prev := ih (st.addFact s!"{name}:application{i}" cond (.rel (rEq (.name v) app)) .row) hit
    rcases added prev with old | eq
    · exact old
    · rw [eq] at shape
      cases shape

/-- Read back the exact index that generated a fresh range. The old
facts of a colliding insertion can only enter via the first alternative
of from_results. An application contributes a relation, never a range. -/
theorem row_origin {src : Source} (st : SiteState src) (name r : String) (args : List String)
    (ty : (siteStateSetting src).Ty) (occ : Occurrence) (row : ScalarRow) (result : Ty)
    (read : readOccurrence (σ := siteStateSetting src) MT.ownedTy? st r args = some occ)
    (selected : occ.op.select? (Inventory.of []) [] occ.targs occ.tys = some (row, result))
    (f : Fact) (c : RangeClause) (shape : f.stated = .range c)
    (hit : f ∈ (siteAct st (.row name r args ty)).facts)
    (fresh : f ∉ (st.perform (.row name r args ty)).facts)
    (absent : f ∉ (st.perform (.own name (.owned result))).facts) :
    let next := st.perform (.row name r args ty)
    let enriched := allIntervals st args occ
    let given := (row.stepFacts enriched.op enriched.ctx).flatMap
      (resultClauses enriched (next.canon name) (args.map st.termOf) [] false)
    ∃ i, given[i]? = some (.range c, f.route) ∧ f.id = s!"{name}:result{i}" ∧
      f.cond = [] ∧ f.source = .row := by
  intro next enriched given
  let v := next.canon name
  let apps := resultApplications st r (args.map st.termOf)
  let mid := Id.run (forIn given.zipIdx next (putResult name))
  simp only [siteAct, read, selected] at hit
  split at hit
  · exact False.elim (fresh hit)
  split at hit
  · exact False.elim (absent hit)
  split at hit
  · exact False.elim (fresh hit)
  have prev := before_applications name v apps.zipIdx mid f c shape hit
  rcases from_results name given.zipIdx next f prev with old | ⟨i, mem, rest⟩
  · exact False.elim (fresh old)
  · rw [shape] at mem
    exact ⟨i, List.mem_zipIdx_iff_getElem?.mp mem, rest⟩

theorem row_bounds {src : Source} (st : SiteState src) (name r : String) (args : List String)
    (ty : (siteStateSetting src).Ty) (occ : Occurrence) (row : ScalarRow) (result : Ty)
    (read : readOccurrence (σ := siteStateSetting src) MT.ownedTy? st r args = some occ)
    (selected : occ.op.select? (Inventory.of []) [] occ.targs occ.tys = some (row, result))
    (f : Fact) (c : RangeClause) (shape : f.stated = .range c) (bound : c.binders ≠ [])
    (hit : f ∈ (siteAct st (.row name r args ty)).facts)
    (fresh : f ∉ (st.perform (.row name r args ty)).facts)
    (absent : f ∉ (st.perform (.own name (.owned result))).facts) :
    c.binders = [⟨"%quotient bound", tK 0, tK (2^64)⟩] ∧ f.cond = [] ∧ f.source = .row ∧
    (f.route = none ∨ f.route = some ((st.perform (.row name r args ty)).canon name, "Ok")) := by
  obtain ⟨i, entry, _, cond, source⟩ :=
    row_origin st name r args ty occ row result read selected f c shape hit fresh absent
  have mem := List.mem_of_getElem? entry
  obtain ⟨bounds, route⟩ := result_bounds (allIntervals st args occ)
    ((st.perform (.row name r args ty)).canon name) (args.map st.termOf)
    (row.stepFacts (allIntervals st args occ).op (allIntervals st args occ).ctx) mem bound
  exact ⟨bounds, cond, source, route⟩

#print axioms row_origin
#print axioms row_bounds

end Kernel.QuotientProof

namespace Kernel.QuotientProof

variable {σ : StateSetting} {f : Fact}

private theorem before_value (st : State σ) (name : String) (v : SVal) (ty : σ.Ty)
    (source : f.source = .row) (hit : f ∈ (st.addValue name v ty).facts) : f ∈ st.facts := by
  rcases StateProof.Growing.addValue_facts_mem st name v ty hit with old | typed
  · exact old
  · cases source.symm.trans typed.2.1

private theorem before_relations (name : String) (rels : List (Rel × Nat)) (st : State σ)
    {c : RangeClause} (shape : f.stated = .range c)
    (hit : f ∈ (rels.foldl (fun s (rel, i) =>
      s.addFact s!"{name}:row{i}" [] (.rel rel) .row) st).facts) : f ∈ st.facts := by
  induction rels generalizing st with
  | nil => exact hit
  | cons x xs ih =>
    obtain ⟨rel, i⟩ := x
    have prev := ih (st.addFact s!"{name}:row{i}" [] (.rel rel) .row) hit
    rcases added prev with old | eq
    · exact old
    · rw [eq] at shape
      cases shape

/-- Ordinary application publishes type facts and relations. Reusing a
prior application changes only aliases. -/
theorem before_applyRow (st : State σ) (name r : String) (args : List String) (ty : σ.Ty)
    {c : RangeClause} (source : f.source = .row) (shape : f.stated = .range c)
    (hit : f ∈ (st.applyRow name r args ty).facts) : f ∈ st.facts := by
  unfold State.applyRow at hit
  split at hit
  · rwa [StateProof.alias_facts] at hit
  · exact before_value st name (.row r (args.map st.canon)) ty source
      (before_relations name _ _ shape hit)

private theorem before_fold {α : Type} {step : State σ → α → State σ}
    (prior : ∀ s x, f ∈ (step s x).facts → f ∈ s.facts)
    {xs : List α} {st : State σ} (hit : f ∈ (xs.foldl step st).facts) : f ∈ st.facts := by
  induction xs generalizing st with
  | nil => exact hit
  | cons x xs ih => exact prior st x (ih (st := step st x) hit)

private theorem before_measure_read {st : State σ} {name x m : String} {linked : Bool}
    (row : f.source = .row) (hit : f ∈ (st.measureRead name x m linked).facts) :
    f ∈ st.facts := by
  unfold State.measureRead at hit
  dsimp only at hit
  split at hit
  · apply before_value st name (.measure (st.canon x) m) (σ.int 64 false) row
    refine before_fold ?_ hit
    rintro s ⟨r, i⟩ mem
    rcases added mem with old | rfl
    · exact old
    · cases row
  · exact hit

private theorem before_measure_queue {st : State σ} {fuel : Nat} {todo : List (String × String)}
    (row : f.source = .row) (hit : f ∈ (st.measuresRead fuel todo).facts) :
    f ∈ st.facts := by
  induction fuel generalizing st todo with
  | zero => exact hit
  | succ n ih =>
    cases todo with
    | nil => exact hit
    | cons pair rest =>
      obtain ⟨y, m⟩ := pair
      rw [State.measuresRead] at hit
      split at hit
      · exact before_measure_read row (ih hit)
      · exact ih hit

/-- The queue can grow while reading measures. Both that walk and the
final restatement preserve the exact earlier row, including its route,
identifier and accumulated join conditions. -/
theorem before_measures {st : State σ} (row : f.source = .row)
    (hit : f ∈ st.readMeasures.facts) : f ∈ st.facts := by
  unfold State.readMeasures at hit
  split at hit
  · exact hit
  · unfold State.measuresRestated at hit
    refine before_measure_queue row (before_fold ?_ hit)
    intro s g mem
    cases kind : g.stated with
    | range c => simpa only [kind] using mem
    | rel r =>
      simp only [kind] at mem
      split at mem
      · rcases added mem with old | rfl
        · exact old
        · cases row
      · exact mem

theorem published_measures {st : State σ} (old : Published st.facts) :
    Published st.readMeasures.facts := by
  intro g mem c x q found
  exact old g (before_measures (recognized found).1 mem) c x q found

#print axioms published_measures

theorem row_introduced {src : Source} (st : SiteState src) (name r : String) (args : List String)
    (ty : (siteStateSetting src).Ty) (f : Fact) (c : RangeClause)
    (source : f.source = .row) (shape : f.stated = .range c)
    (hit : f ∈ (siteAct st (.row name r args ty)).facts) (newFact : f ∉ st.facts) :
    ∃ occ row result,
      readOccurrence (σ := siteStateSetting src) MT.ownedTy? st r args = some occ ∧
      occ.op.select? (Inventory.of []) [] occ.targs occ.tys = some (row, result) ∧
      f ∉ (st.perform (.row name r args ty)).facts ∧
      f ∉ (st.perform (.own name (.owned result))).facts := by
  have fresh : f ∉ (st.perform (.row name r args ty)).facts :=
    fun mem => newFact (before_applyRow st name r args ty source shape mem)
  cases read : readOccurrence (σ := siteStateSetting src) MT.ownedTy? st r args with
  | none =>
    simp only [siteAct, read] at hit
    exact False.elim (fresh hit)
  | some occ =>
    cases selected : occ.op.select? (Inventory.of []) [] occ.targs occ.tys with
    | none =>
      simp only [siteAct, read, selected] at hit
      exact False.elim (fresh hit)
    | some pair =>
      obtain ⟨row, result⟩ := pair
      exact ⟨occ, row, result, rfl, selected, fresh,
        fun mem => newFact (before_value st name .own (.owned result) source mem)⟩

#print axioms row_introduced

/-- Every row fact survives with its original identifier, conditions and
result route when traced backwards across this transfer. -/
def RowsFrom (st t : State σ) : Prop := ∀ g ∈ t.facts, g.source = .row → g ∈ st.facts

namespace RowsFrom

open StateProof

variable {st t u : State σ}

theorem refl (s : State σ) : RowsFrom s s := fun _ mem _ => mem

theorem trans (h : RowsFrom st t) (k : RowsFrom t u) : RowsFrom st u :=
  fun g mem row => h g (k g mem row) row

theorem same (eq : t.facts = st.facts) : RowsFrom st t := by
  intro g mem _
  rwa [eq] at mem

theorem value (s : State σ) (x : String) (sv : SVal) (ty : σ.Ty) :
    RowsFrom s (s.addValue x sv ty) :=
  fun _ mem row => before_value s x sv ty row mem

theorem alias (s : State σ) (site x : String) (ty : σ.Ty) :
    RowsFrom s ((s.alias site x).addTypeFacts site x ty) := by
  intro g mem row
  rcases Growing.addTypeFacts_mem _ _ _ _ mem with old | typed
  · rwa [alias_facts] at old
  · cases row.symm.trans typed.2.1

theorem readVer (s : State σ) (name ver : String) (path : SPath) :
    RowsFrom s (s.readVer name ver path) := by
  unfold State.readVer
  dsimp only
  split
  · exact refl _
  · split
    · exact alias _ _ _ _
    · exact value _ _ _ _

theorem readInto (s : State σ) (name root : String) (path : SPath) :
    RowsFrom s (s.readInto name root path) := by
  unfold State.readInto
  split
  · split
    · exact readVer _ _ _ _
    · split
      · exact value _ _ _ _
      · exact refl _
  · exact refl _

theorem write (st : State σ) (root : String) (path : SPath) (edit : WriteKind) (ver : String) :
    RowsFrom st (st.write root path edit ver) := by
  unfold State.write
  repeat' split
  all_goals first | exact refl _ | exact same (addNode_facts st ver _ _)

theorem addSame (st : State σ) (x : String) (sv : SVal) (ty : σ.Ty) :
    RowsFrom st (st.addSame x sv ty) := by
  unfold State.addSame
  split
  · exact alias _ _ _ _
  · exact value _ _ _ _

theorem place (st : State σ) (x root : String) (path : SPath) :
    RowsFrom st (st.readPlace x root path) := by
  unfold State.readPlace
  split
  · exact readInto _ _ _ _
  · split
    · exact value _ _ _ _
    · exact refl _

theorem readThrough (st : State σ) (x ref : String) (path : SPath) :
    RowsFrom st (st.readThrough x ref path) := by
  unfold State.readThrough
  dsimp only [Id.run, pure, bind]
  repeat' split
  all_goals first | exact refl _ | exact readVer _ _ _ _ | exact alias _ _ _ _ | exact value _ _ _ _

theorem measured (st : State σ) (x root : String) (path : SPath) (m : String) :
    RowsFrom st (st.readMeasured x root path m) := by
  unfold State.readMeasured
  split
  · exact place _ _ _ _
  · split
    · exact refl _
    · split
      · exact refl _
      · dsimp only
        split
        · exact same (alias_facts _ _ _)
        · exact same (addNode_facts _ _ _ _)

theorem measuredThrough (st : State σ) (x ref : String) (path : SPath) (m : String) :
    RowsFrom st (st.readMeasuredThrough x ref path m) := by
  unfold State.readMeasuredThrough
  split
  · exact readThrough _ _ _ _
  · split
    · exact refl _
    · split
      · exact same (alias_facts _ _ _)
      · exact same (addNode_facts _ _ _ _)

theorem measure (s : State σ) (name x m : String) :
    RowsFrom s (s.measureOf name x m) := by
  intro g hit row
  unfold State.measureOf at hit
  dsimp only at hit
  split at hit
  · refine addSame s name (.measure (s.canon x) m) (σ.int 64 false) g ?_ row
    refine before_fold ?_ hit
    rintro a ⟨r, i⟩ mem
    rcases added mem with old | rfl
    · exact old
    · cases row
  · exact hit

theorem range (s : State σ) (name len : String) (ts : List RefTarget) (ty : σ.Ty)
    (extent : Term) :
    RowsFrom s (((s.addValue name (.ref ts) ty).addValue len (.extent name) (σ.int 64 false)).addFact
      s!"{name}:formation" [] (.rel (.cmp .eq (.name len) extent)) .formation) := by
  intro g mem row
  rcases added mem with old | rfl
  · exact before_value s name (.ref ts) ty row
      (before_value _ len (.extent name) (σ.int 64 false) row old)
  · cases row

open StateProof.Extend

private theorem leg (s : State σ) (m : ReadMap) (x ref : String) (t : RefTarget)
    (target : σ.Ty) (atEntry activation : Bool) (ver name : String) :
    RowsFrom s (s.mapLeg m x ref t target atEntry activation ver name).1 := by
  unfold State.mapLeg
  dsimp only
  split
  · exact refl _
  split
  · exact refl _
  split
  · exact same (addNode_facts _ _ _ _)
  split
  · exact same (addNode_facts _ _ _ _)
  split
  · exact same (addNode_facts _ _ _ _)
  split
  · exact same (addNode_facts _ _ _ _)
  split
  · exact same (addNode_facts _ _ _ _)
  · exact readVer _ _ _ _

private theorem selections (s : State σ) (m : ReadMap) (x ref : String) (t : RefTarget)
    (entry : Option (String × String)) (name : String) (activation : Bool) :
    RowsFrom s (s.mapSelections m x ref t entry name activation).1 := by
  cases hv : s.rootVer t.root with
  | none =>
    unfold State.mapSelections
    rw [hv]
    exact refl _
  | some ver =>
    cases hr : (s.tyOf (s.canon ref)).bind σ.referent with
    | none =>
      unfold State.mapSelections
      rw [hv, hr]
      exact refl _
    | some target =>
      have now := leg s m x ref t target false activation ver name
      generalize e1 : s.mapLeg m x ref t target false activation ver name = r1 at now
      have initial : RowsFrom r1.1 (entryLeg r1.1 r1.2.1 x ref t target entry activation).1 := by
        cases entry with
        | none => exact refl _
        | some pair =>
          obtain ⟨ev, en⟩ := pair
          exact leg _ _ _ _ _ _ true activation ev en
      generalize e2 : entryLeg r1.1 r1.2.1 x ref t target entry activation = r2 at initial
      have len : RowsFrom r2.1 (capturedLength r2.1 ref t r1.2.2 r2.2.2).1 := by
        unfold capturedLength
        split
        · exact refl _
        · intro g mem row
          unfold lengthRead at mem
          dsimp only at mem
          rcases Growing.addTypeFacts_mem _ _ _ _ mem with old | typed
          · rwa [lengthNode_facts] at old
          · cases row.symm.trans typed.2.1
      generalize e3 : capturedLength r2.1 ref t r1.2.2 r2.2.2 = r3 at len
      rw [(StateProof.Extend.mapSelections_eq hv hr e1 e2 e3 rfl rfl rfl).1]
      refine ((now.trans initial).trans len).trans (same ?_)
      rw [guardRead_facts, guardRead_facts, guardRead_facts]

private theorem alternatives (s : State σ) (m : ReadMap) (x ref : String)
    (ev : String → Option String) : RowsFrom s (s.mapAlternatives m x ref ev).1 := by
  have len (ts : List RefTarget) (isRange : Bool) (r : State σ × ReadMap) :
      (alternativeLength x ref ts isRange r).1.facts = r.1.facts := by
    obtain ⟨a, b⟩ := r
    unfold alternativeLength
    dsimp only
    split
    · rfl
    · exact (guardRead_facts _ _ _).trans (lengthNode_facts _ _)
  apply same
  rw [StateProof.Extend.mapAlternatives_eq]
  split
  · rfl
  split
  · rfl
  · dsimp only
    rw [len, List.foldl_cons, List.foldl_cons, List.foldl_nil]
    exact (alternativeStep_grow _ _ _ _ _ _ _ true).2.2.1.trans
      (alternativeStep_grow _ _ _ _ _ _ _ false).2.2.1

private theorem name_step (ev : String → Option String) (acc : State σ × ReadMap) (x : String) :
    RowsFrom acc.1 (nameStep ev acc x).1 := by
  obtain ⟨s, m⟩ := acc
  unfold nameStep
  dsimp only
  cases s.names.lookup x with
  | none => exact refl _
  | some r =>
    dsimp only
    cases s.rootVer r with
    | none => exact refl _
    | some ver =>
      dsimp only
      split
      · exact refl _
      · refine (readInto s (s.readKey ver []) r []).trans ?_
        split
        · split
          · exact selections _ _ _ _ _ _ _ _
          · exact refl _
        · exact alternatives _ _ _ _ _

/-- Mapping a clause's names can introduce typed reads, but no operation rows. -/
theorem valuesFor (s : State σ) (xs : List String) (ev : String → Option String)
    (requests : Option (List ReadUse)) : RowsFrom s (s.valuesFor xs ev requests).1 := by
  have walk (ys : List String) (acc : State σ × ReadMap) :
      RowsFrom acc.1 (ys.foldl (nameStep ev) acc).1 := by
    induction ys generalizing acc with
    | nil => exact refl _
    | cons x ys ih => exact (name_step ev acc x).trans (ih _)
  rw [valuesFor_eq]
  exact walk _ _

theorem mapped (s : State σ) (id : String) (body : Stated) (m : ReadMap)
    (src : FactSource) (other : src ≠ .row) (route : Option (String × String) := none) :
    RowsFrom s (s.addMapped id body m src route) := by
  unfold State.addMapped
  split
  · unfold State.addRead
    split
    · intro g mem row
      rcases added mem with old | rfl
      · exact old
      · exact False.elim (other row)
    · exact refl _
  · exact refl _

theorem localInvariant (derive : State σ → Obligation → Bool) (s : State σ)
    (inv : LocalInvariant) (site : String) :
    RowsFrom s (State.localInvariant derive s inv site) := by
  unfold State.localInvariant
  split
  · let body := Stated.rel inv.rel
    let r := s.valuesFor body.names (requests := some body.readUses)
    exact (valuesFor s body.names (fun _ => none) (some body.readUses)).trans
      (mapped r.1 site body r.2 .invariant (by decide))
  · exact refl _

private theorem roots (sig : EntrySig σ) : RowsFrom ({} : State σ) (entryRoots σ sig) := by
  intro g mem row
  unfold entryRoots at mem
  refine before_fold ?_ mem
  rintro s ⟨x, ty, isRef⟩ hit
  dsimp only at hit
  split at hit
  · split at hit
    · dsimp only [State.setRoot] at hit
      rw [addNode_facts] at hit
      have prior := before_value _ _ _ _ row hit
      simpa only [State.setRoot, addNode_facts] using prior
    · exact hit
  · dsimp only [State.setRoot] at hit
    rwa [addNode_facts] at hit

private theorem clauses (s : State σ) (m : ReadMap) (ls : List Stated) (id : Nat → String) :
    RowsFrom s (ls.zipIdx.foldl (fun st (body, i) => st.addMapped (id i) body m .entry) s) := by
  intro g mem row
  refine before_fold ?_ mem
  rintro a ⟨body, i⟩ hit
  exact mapped a (id i) body m .entry (by decide) none g hit row

theorem entry (sig : EntrySig σ) : RowsFrom ({} : State σ) (stateAtEntry σ sig) := by
  let s := entryRoots σ sig
  let uses := entryUses σ sig
  let names := ((entryClauses σ sig).flatMap Stated.names ++ uses.map (·.root)).eraseDups
  let r := s.valuesFor names s.rootVer (some uses)
  have reads := (roots sig).trans (valuesFor s names s.rootVer (some uses))
  have req := reads.trans (clauses r.1 r.2 sig.contract.requires (fun i => s!"entry requirement {i}"))
  exact req.trans (clauses _ r.2 (entryInvariants σ sig) (fun i => s!"entry invariant {i}"))

end RowsFrom

namespace RowsFrom

open StateProof

private theorem folded {α β : Type} (state : α → State σ) (step : α → β → α)
    (keep : ∀ a b, RowsFrom (state a) (state (step a b))) (xs : List β) (a : α) :
    RowsFrom (state a) (state (xs.foldl step a)) := by
  induction xs generalizing a with
  | nil => exact refl _
  | cons x xs ih => exact (keep a x).trans (ih _)

private theorem binding (j : String) (fork : State σ) (rem : List (Nat × State σ))
    (a : JoinPlaced σ) (root : String) (ty : σ.Ty) :
    RowsFrom a.1 (bindingPlace j fork rem a root ty).1 := by
  unfold bindingPlace
  dsimp only
  repeat' split
  all_goals first | exact refl _ | exact readInto _ _ _ _

private theorem length (j : String) (fork : State σ) (rem : List (Nat × State σ))
    (root : String) (a : JoinPlaced σ) : RowsFrom a.1 (lengthPlace j fork rem root a).1 := by
  unfold lengthPlace
  dsimp only
  split
  · split
    · exact (readInto a.1 (a.1.unused (joinedVer j root ++ " value")) root []).trans (value _ _ _ _)
    · exact refl _
  · exact refl _

private theorem measuredPlace (j : String) (fork : State σ) (rem : List (Nat × State σ))
    (root : String) (a : JoinPlaced σ) (pm : SPath × String) :
    RowsFrom a.1 (measurePlace j fork rem root a pm).1 := by
  unfold measurePlace
  dsimp only
  split
  · intro g mem row
    exact readInto a.1 (a.1.unused (joinedVer j root ++ SPath.key pm.1 ++ " value"))
      root pm.1 g (before_measure_read row mem) row
  · exact refl _

private theorem places (j : String) (fork : State σ) (rem : List (Nat × State σ))
    (joined : List (String × String)) (s : State σ) :
    RowsFrom s (joinPlaces j fork rem joined s).1 := by
  refine folded Prod.fst (joinPlace j fork rem) ?_ joined (s, [], [])
  intro a rv
  unfold joinPlace
  split
  · rename_i ty _
    have b := binding j fork rem a rv.1 ty
    have l := length j fork rem rv.1 (bindingPlace j fork rem a rv.1 ty)
    exact (b.trans l).trans (folded Prod.fst (measurePlace j fork rem rv.1)
      (measuredPlace j fork rem rv.1)
      (measuredPlaces rem rv.1 ty) _)
  · exact refl _

private theorem parts (fork : State σ) (rem : List (Nat × State σ)) (s : State σ)
    (ver : JoinedVer σ) : RowsFrom s (verParts σ fork rem s ver) := by
  have placed : RowsFrom s (verPlaced rem s ver).1 := by
    unfold verPlaced
    refine folded Prod.fst (placePart ver.1) ?_ _ (s, [])
    intro a k
    unfold placePart
    dsimp only
    repeat' split
    all_goals first | exact refl _ | exact same (addNode_facts _ _ _ _)
  unfold verParts
  split
  · exact refl _
  · refine placed.trans (folded id (addPart ver.1) ?_
      (verBounds σ fork rem ver (verPlaced rem s ver)).zipIdx (verPlaced rem s ver).1)
    intro t b g mem row
    change g ∈ (addPart ver.1 t b).facts at mem
    unfold addPart State.addRead at mem
    split at mem
    · rcases added mem with old | rfl
      · exact old
      · cases row
    · exact mem

theorem joined (j : String) (fork : State σ) (inputs : List (State σ)) :
    RowsFrom (joinWhole σ j fork inputs) (join σ j fork inputs) :=
  folded id (verParts σ fork (joinRemaining σ inputs)) (parts fork (joinRemaining σ inputs))
    (joinedVers j (joinWhole σ j fork inputs)) (joinWhole σ j fork inputs)

theorem placed (j : String) (fork : State σ) (inputs : List (State σ)) (first : State σ) :
    RowsFrom (joinBase j fork inputs (joinRemaining σ inputs) (liveInputs σ inputs) first)
      (JoinStages.placesOf j fork inputs first).1 := by
  let roots := joinedRoots (liveInputs σ inputs) first
  have versions := JoinStages.joinVersions_made j inputs roots
    (joinBase j fork inputs (joinRemaining σ inputs) (liveInputs σ inputs) first)
  exact (same versions.facts).trans (places j fork (joinRemaining σ inputs)
    (declaredOrder first roots) (JoinStages.versionsOf j fork inputs first))

end RowsFrom

/-- The fork supplies rows only for an empty join. Otherwise retain the
live input index and exactly the literal, if any, added to the row. -/
theorem joined_origin (j : String) (fork : State σ) (inputs : List (State σ))
    (mem : f ∈ (join σ j fork inputs).facts) (row : f.source = .row) :
    (inputs = [] ∧ f ∈ fork.facts) ∨
      ∃ i s, (i, s) ∈ liveInputs σ inputs ∧ inputs[i]? = some s ∧ ∃ g ∈ s.facts,
        f = g ∨ f = { g with cond := { join := j, input := i } :: g.cond } := by
  have prior := RowsFrom.joined j fork inputs f mem row
  by_cases empty : inputs = []
  · subst inputs
    exact .inl ⟨rfl, prior⟩
  obtain ⟨i, first, live, _, _, _, facts⟩ :=
    StateProof.JoinStages.join_grows (j := j) (fork := fork) empty
  rcases facts f prior with placed | bound
  · have base := RowsFrom.placed j fork inputs first f placed row
    right
    rcases join_origin base with common | ⟨k, s, hit, g, old, eq⟩
    · exact ⟨i, first, live, StateProof.JoinStages.mem_liveInputs live, f, common, .inl rfl⟩
    · exact ⟨k, s, hit, StateProof.JoinStages.mem_liveInputs hit, g, old, .inr eq⟩
  · cases row.symm.trans bound.1

theorem published_joined (j : String) (fork : State σ) (inputs : List (State σ))
    (base : inputs = [] → Published fork.facts)
    (arms : ∀ i s, (i, s) ∈ liveInputs σ inputs → Published s.facts) :
    Published (join σ j fork inputs).facts := by
  intro g mem c x q found
  rcases joined_origin j fork inputs mem (recognized found).1 with
    ⟨empty, old⟩ | ⟨i, s, hit, _, original, old, eq⟩
  · exact base empty g old c x q found
  · rcases eq with eq | eq <;> rw [eq] at found <;> exact arms i s hit original old c x q found

#print axioms joined_origin
#print axioms published_joined

/-- Entry contributes only reads, requirements and type invariants. -/
theorem published_entry {src : Source} (derive : SiteState src → Obligation → Bool)
    (lookup : SPt → Option (SiteState src)) (sig : EntrySig (siteStateSetting src))
    {st : SiteState src} (made : siteTransfer derive lookup (.entry sig) = some st) :
    Published st.facts := by
  change some (stateAtEntry _ sig).readMeasures = some st at made
  cases made
  apply published_measures
  intro g mem c x q found
  have bad : g ∈ ([] : List Fact) := RowsFrom.entry sig g mem (recognized found).1
  cases bad

#print axioms RowsFrom.valuesFor
#print axioms published_entry

/-- A recognized family absent before this action comes from the selected
row. Its route is structural and does not establish that the payload exists. -/
theorem new_family {src : Source} (st : SiteState src) (name r : String) (args : List String)
    (ty : (siteStateSetting src).Ty) {c : RangeClause} {x : String} {q : Term}
    (hit : f ∈ (siteAct st (.row name r args ty)).facts) (fresh : f ∉ st.facts)
    (selected : rowFamily f = some (c, x, q)) :
    c.binders = [⟨x, tK 0, tK (2^64)⟩] ∧ f.cond = [] ∧
    (f.route = none ∨ f.route = some ((st.perform (.row name r args ty)).canon name, "Ok")) := by
  obtain ⟨source, shape⟩ := recognized selected
  have bound : c.binders ≠ [] := by
    intro empty
    simp [rowFamily, source, shape, empty] at selected
  obtain ⟨occ, row, result, read, chosen, ordinary, own⟩ :=
    row_introduced st name r args ty f c source shape hit fresh
  obtain ⟨bounds, cond, _, route⟩ :=
    row_bounds st name r args ty occ row result read chosen f c shape bound hit ordinary own
  refine ⟨?_, cond, route⟩
  simp only [rowFamily, source, shape, bounds] at selected
  split at selected
  · cases selected
    exact bounds
  · cases selected

#print axioms new_family

section Table

variable {src : Source} (code : SrcCode (siteStateSetting src))
  (derive : SiteState src → Obligation → Bool)

/-- An earlier dependency contains the same row up to branch conditions.
This structural comparison does not say which branch was taken. -/
def EarlierRow (pre : List SPt) (point : SPt) (fact : Fact) : Prop :=
  ∃ d ∈ (SymCode.into code point).deps, ∃ s,
    (SoloTable.prefixTable code derive pre).lookup d = some s ∧
      ∃ g ∈ s.facts, ∃ extra : Cond, fact = { g with cond := extra ++ g.cond }

/-- Locate a change from absent to present inside one action list.
The prefix is evaluated on this edge's input, including any earlier actions. -/
private theorem action_origin (s : SiteState src) (acts : List (Act (siteStateSetting src)))
    (absent : f ∉ s.facts) (present : f ∈ (siteActs s acts).facts) :
    ∃ (before : List (Act (siteStateSetting src))) act after, acts = before ++ act :: after ∧
      f ∉ (siteActs s before).facts ∧ f ∈ (siteAct (siteActs s before) act).facts := by
  induction acts generalizing s with
  | nil => exact False.elim (absent present)
  | cons a acts ih =>
    by_cases hit : f ∈ (siteAct s a).facts
    · exact ⟨[], a, acts, rfl, absent, hit⟩
    obtain ⟨before, act, after, eq, missing, found⟩ := ih (siteAct s a) hit present
    exact ⟨a :: before, act, after, congrArg (List.cons a) eq, missing, found⟩

/-- On a step or invariant edge, a row with no matching predecessor must
appear during the incoming actions. This identifies a structural insertion,
without selecting the branch of a concrete execution. -/
theorem edge_origin {pre : List SPt} {point pred : SPt} {acts : List (Act (siteStateSetting src))}
    {raw : SiteState src}
    (edge : SymCode.into code point = .step pred acts ∨
      ∃ inv site, SymCode.into code point = .invariant pred acts inv site)
    (made : siteTransferRule derive (fun d => (SoloTable.prefixTable code derive pre).lookup d)
      (SymCode.into code point) = some raw)
    (mem : f ∈ raw.facts) (row : f.source = .row) (fresh : ¬ EarlierRow code derive pre point f) :
    ∃ s, (SoloTable.prefixTable code derive pre).lookup pred = some s ∧
      ∃ (before : List (Act (siteStateSetting src))) act after, acts = before ++ act :: after ∧
        f ∉ (siteActs s before).facts ∧ f ∈ (siteAct (siteActs s before) act).facts := by
  have dep : pred ∈ (SymCode.into code point).deps := by
    rcases edge with eq | ⟨inv, site, eq⟩ <;> rw [eq] <;> exact List.mem_cons_self
  have incoming : ∃ s, (SoloTable.prefixTable code derive pre).lookup pred = some s ∧
      f ∈ (siteActs s acts).facts := by
    rcases edge with eq | ⟨inv, site, eq⟩
    · rw [eq] at made
      change ((SoloTable.prefixTable code derive pre).lookup pred).map
        (fun s => siteActs s acts) = some raw at made
      obtain ⟨s, found, rfl⟩ := Option.map_eq_some_iff.mp made
      exact ⟨s, found, mem⟩
    · rw [eq] at made
      change (((SoloTable.prefixTable code derive pre).lookup pred).map
        (fun s => siteActs s acts)).map (fun s => State.localInvariant derive s inv site) =
          some raw at made
      obtain ⟨t, got, rfl⟩ := Option.map_eq_some_iff.mp made
      obtain ⟨s, found, rfl⟩ := Option.map_eq_some_iff.mp got
      exact ⟨s, found, RowsFrom.localInvariant derive _ inv site f mem row⟩
  obtain ⟨s, found, present⟩ := incoming
  refine ⟨s, found, action_origin s acts ?_ present⟩
  intro old
  exact fresh ⟨pred, dep, s, found, f, old, [], rfl⟩

#print axioms edge_origin

/-- Recover the incoming action at the same index used by the join. A
conditional copy alone cannot count as an insertion. The index identifies
the structural input, without asserting that execution took it. -/
theorem join_edge_origin {pre : List SPt} {point fork : SPt} {j : String}
    {ins : List (SPt × List (Act (siteStateSetting src)))} {raw : SiteState src}
    (edge : SymCode.into code point = .join j fork ins)
    (made : siteTransferRule derive (fun d => (SoloTable.prefixTable code derive pre).lookup d)
      (SymCode.into code point) = some raw)
    (mem : f ∈ raw.facts) (row : f.source = .row) (fresh : ¬ EarlierRow code derive pre point f) :
    ∃ i p acts s g, ins[i]? = some (p, acts) ∧
      (SoloTable.prefixTable code derive pre).lookup p = some s ∧
      g ∈ (siteActs s acts).facts ∧
      (f = g ∨ f = { g with cond := { join := j, input := i } :: g.cond }) ∧
      ∃ (before : List (Act (siteStateSetting src))) act after, acts = before ++ act :: after ∧
        g ∉ (siteActs s before).facts ∧ g ∈ (siteAct (siteActs s before) act).facts := by
  let lookup := fun d => (SoloTable.prefixTable code derive pre).lookup d
  let run := fun (e : SPt × List (Act (siteStateSetting src))) =>
    (lookup e.1).map fun s => siteActs s e.2
  rw [edge] at made
  change (lookup fork).bind (fun base => (ins.mapM run).bind fun inputs =>
    some (join _ j base inputs)) = some raw at made
  obtain ⟨base, forkFound, made⟩ := Option.bind_eq_some_iff.mp made
  obtain ⟨inputs, built, result⟩ := Option.bind_eq_some_iff.mp made
  have eq : join _ j base inputs = raw := Option.some.inj result
  rw [← eq] at mem
  rcases joined_origin j base inputs mem row with
    ⟨_, old⟩ | ⟨i, t, _, atInput, g, present, copy⟩
  · have dep : fork ∈ (SymCode.into code point).deps := by
      rw [edge]
      exact List.mem_cons_self
    exact False.elim (fresh ⟨fork, dep, base, forkFound, f, old, [], rfl⟩)
  obtain ⟨⟨p, acts⟩, atEdge, applied⟩ := Kernel.mapM_get built atInput
  change (lookup p).map (fun s => siteActs s acts) = some t at applied
  obtain ⟨s, found, rfl⟩ := Option.map_eq_some_iff.mp applied
  refine ⟨i, p, acts, s, g, atEdge, found, present, copy, action_origin s acts ?_ present⟩
  intro old
  have dep : p ∈ (SymCode.into code point).deps := by
    rw [edge]
    exact List.mem_cons_of_mem _ (List.mem_map_of_mem (f := Prod.fst) (List.mem_of_getElem? atEdge))
  apply fresh
  refine ⟨p, dep, s, found, g, old, ?_⟩
  rcases copy with same | guarded
  · exact ⟨[], same⟩
  · exact ⟨[{ join := j, input := i }], guarded⟩

#print axioms join_edge_origin

/-- Some transfer in the table outputs this row before reading measures
and has no matching input row. Its prefix distinguishes repeated points.
The witness ranges over the entire order, independently of any later
lookup or execution path. -/
def FirstRow (fact : Fact) : Prop :=
  fact.source = .row ∧ ∃ pre point rest, code.order = pre ++ point :: rest ∧
    ∃ raw, siteTransferRule derive (fun d => (SoloTable.prefixTable code derive pre).lookup d)
      (SymCode.into code point) = some raw ∧ fact ∈ raw.facts ∧
        ¬ EarlierRow code derive pre point fact

/-- A structural dependency chain for one lookup. Each link uses the
predecessor state visible immediately before that transfer. A matching
row may still be on an inactive arm or coincide with a new publication. -/
inductive RowPath (c : SrcCode (siteStateSetting src))
    (deriveAt : SiteState src → Obligation → Bool) :
    List SPt → SPt → SiteState src → Fact → Fact → Cond → Prop where
  | first {pre : List SPt} {point : SPt} {rest : List SPt} {raw : SiteState src} {g : Fact}
      (order : c.order = pre ++ point :: rest)
      (made : siteTransferRule deriveAt (fun d => (SoloTable.prefixTable c deriveAt pre).lookup d)
        (SymCode.into c point) = some raw)
      (source : g.source = FactSource.row) (mem : g ∈ raw.facts)
      (fresh : ¬ EarlierRow c deriveAt pre point g) :
      RowPath c deriveAt (pre ++ [point]) point raw.readMeasures g g []
  | link {pre : List SPt} {point d : SPt} {rest : List SPt} {raw s : SiteState src} {old g original : Fact} {suffix : Cond} (extra : Cond)
      (order : c.order = pre ++ point :: rest)
      (made : siteTransferRule deriveAt (fun q => (SoloTable.prefixTable c deriveAt pre).lookup q)
        (SymCode.into c point) = some raw)
      (mem : g ∈ raw.facts) (dep : d ∈ (SymCode.into c point).deps)
      (found : (SoloTable.prefixTable c deriveAt pre).lookup d = some s)
      (present : old ∈ s.facts) (same : g = { old with cond := extra ++ old.cond })
      (prior : RowPath c deriveAt pre d s old original suffix) :
      RowPath c deriveAt (pre ++ [point]) point raw.readMeasures g original (extra ++ suffix)
  | keep {pre : List SPt} {point d : SPt} {s : SiteState src} {g original : Fact} {extra : Cond}
      (prior : RowPath c deriveAt pre d s g original extra)
      (unchanged : d ≠ point ∨ siteTransfer deriveAt
        (fun q => (SoloTable.prefixTable c deriveAt pre).lookup q) (SymCode.into c point) = none) :
      RowPath c deriveAt (pre ++ [point]) d s g original extra

theorem table_path {p : SPt} {st : SiteState src}
    (hit : (siteStatesOf code derive).lookup p = some st)
    (mem : f ∈ st.facts) (row : f.source = .row) :
    ∃ original : Fact, ∃ extra : Cond, RowPath code derive code.order p st f original extra ∧
      FirstRow code derive original ∧ f = { original with cond := extra ++ original.cond } := by
  let P := fun (pre : List SPt) (d : SPt) (s : SiteState src) => ∀ g ∈ s.facts, g.source = .row →
    ∃ original : Fact, ∃ extra : Cond, RowPath code derive pre d s g original extra ∧
      FirstRow code derive original ∧ g = { original with cond := extra ++ original.cond }
  refine SoloTable.indexed_induction code derive P ?_ ?_ hit f mem row
  · intro pre point d s ih unchanged g member source
    obtain ⟨original, extra, path, first, eq⟩ := ih g member source
    exact ⟨original, extra, .keep path unchanged, first, eq⟩
  intro pre point rest order out lookup ih made g member source
  unfold siteTransfer at made
  obtain ⟨raw, produced, rfl⟩ := Option.map_eq_some_iff.mp made
  have prior := before_measures source member
  by_cases earlier : EarlierRow code derive pre point g
  · obtain ⟨d, dep, s, found, old, present, extra, rfl⟩ := earlier
    obtain ⟨initial, suffix, path, first, rfl⟩ := ih d dep s found old present source
    exact ⟨initial, extra ++ suffix, .link extra order produced prior dep found present rfl path,
      first, by simp only [List.append_assoc]⟩
  · exact ⟨g, [], .first order produced source prior earlier,
      ⟨source, pre, point, rest, order, raw, produced, prior, earlier⟩, rfl⟩

theorem table_origin {p : SPt} {st : SiteState src}
    (hit : (siteStatesOf code derive).lookup p = some st)
    (mem : f ∈ st.facts) (row : f.source = .row) :
    ∃ original : Fact, ∃ extra : Cond, FirstRow code derive original ∧
      f = { original with cond := extra ++ original.cond } := by
  obtain ⟨original, extra, _, first, eq⟩ := table_path code derive hit mem row
  exact ⟨original, extra, first, eq⟩

theorem family_path {p : SPt} {st t : SiteState src} {c : RangeClause} {x : String} {q : Term}
    (hit : (siteStatesOf code derive).lookup p = some st) (rows : RowsFrom st t)
    (mem : f ∈ t.facts) (family : rowFamily f = some (c, x, q)) :
    ∃ original : Fact, ∃ extra : Cond, RowPath code derive code.order p st f original extra ∧
      rowFamily original = some (c, x, q) := by
  have source := (recognized family).1
  obtain ⟨original, extra, path, _, rfl⟩ := table_path code derive hit (rows f mem source) source
  exact ⟨original, extra, path, family⟩

#print axioms family_path

/-- A recognized family has a table witness with the same recognizer
output, up to additional conditions on the record. The conclusion retains
neither a dependency path to the lookup nor evidence of an active arm. -/
theorem family_origin {p : SPt} {st t : SiteState src} {c : RangeClause} {x : String} {q : Term}
    (hit : (siteStatesOf code derive).lookup p = some st) (rows : RowsFrom st t)
    (mem : f ∈ t.facts) (family : rowFamily f = some (c, x, q)) :
    ∃ original : Fact, ∃ extra : Cond, FirstRow code derive original ∧
      f = { original with cond := extra ++ original.cond } ∧
      rowFamily original = some (c, x, q) := by
  have source := (recognized family).1
  obtain ⟨original, extra, first, rfl⟩ := table_origin code derive hit (rows f mem source) source
  exact ⟨original, extra, first, rfl, family⟩

/-- Only families introduced by a raw transfer need a new bounds proof.
All later copies use that same clause, even through nested joins. -/
theorem published_table {p : SPt} {st : SiteState src}
    (hit : (siteStatesOf code derive).lookup p = some st)
    (initial : ∀ g, FirstRow code derive g → Published [g]) :
    Published st.facts := by
  intro fact mem c x q selected
  obtain ⟨g, extra, first, rfl⟩ := table_origin code derive hit mem (recognized selected).1
  exact initial g first g List.mem_cons_self c x q selected

#print axioms family_origin
#print axioms table_origin
#print axioms published_table

end Table

end Kernel.QuotientProof
