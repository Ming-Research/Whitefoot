module

import all Init.Data.String.TakeDrop
import all Init.Data.String.Slice
import all Init.Data.String.Pattern.String
import all Init.Data.String.Pattern.Basic
import all Whitefoot.ArrayRows
import all Init.Data.String.Defs
import all Init.Data.Repr
import all Init.Data.ToString.Extra
public import Whitefoot.SecondCaseStatements

/-!
# Ownership from covered arrivals

An affirmative answer uses the state, the obligation and the named frame of
one recorded prefix. The second program restricts these answers to its two
subscripts. Its chapter 7 conclusions apply to any realization with these
premises, in particular the lowering in the fixtures.
-/

@[expose] public section


namespace Kernel

/-- Use the same prefix for coverage, local derivation and translation. -/
theorem provesHoldsOfCover : ProvesHoldsOfCover := by
  intro C P T _ _ _ _ σ r c env tc prog derives heads stAt nodeOf val pr fromState covered sound agree values headers
  intro m s strand f fn j running point v keys q yes
  apply Query.answer_of_holds
  obtain ⟨⟨prior, ex⟩, all⟩ := covered m s strand f running (Option.isSome_iff_exists.2 ⟨_, point⟩)
  have cov := all prior ex
  cases ha : r.aligned nodeOf stAt m s f prior with
  | none => rw [ha] at cov; exact False.elim cov
  | some data =>
    obtain ⟨k, i, st, a⟩ := data
    rw [ha] at cov
    have he := ha
    unfold ArrivalReading.aligned at he
    have point : nodeOf f.point = some (fn, j) := point
    rw [point] at he
    cases hs : stAt fn j with
    | none => simp [hs] at he
    | some state =>
      cases hw : (arrivalRecords r.joinOf r.preds r.opens (fromStart (m :: prior)))[prior.length]? with
      | none => simp [hw] at he
      | some w =>
        cases hr : r.readAt w s f m with
        | none => simp [hw, hr] at he
        | some arrival =>
          simp [hs, hw, hr] at he
          obtain ⟨hk, hi, hst, ha'⟩ := he
          subst k i st a
          obtain ⟨b, hb, branch⟩ := prOfStates_yes hs (fromState fn j q yes)
          rcases branch with ⟨o, ho, hd⟩ | ⟨ho, clause, hq, hd⟩
          · exact agree m s strand f running prior ex fn j state arrival ha b q o hb yes ho
              (sound m s strand f running prior ex fn j state arrival ha b q o hb yes ho hd
                (ArrivalAt.models_of_covers cov)) v keys
          · obtain ⟨u, hu, hh⟩ :=
              headers m s strand f running prior ex fn j state arrival ha b q clause hb yes ho hq
            exact hh (values m s strand f running prior ex fn j state arrival ha b q clause hb yes ho hq hd u hu)
              v keys

/-- The node filter only restricts the answers of the state derivation. -/
theorem secondCase_fromState (fn j : Nat) (q : Query String) (yes : secondCasePr fn j q = true) :
    prOfStates secondCaseDerives noHeads secondCaseProg secondCaseStateAt fn j q = true :=
  (Bool.and_eq_true_iff.mp yes).2

/-- Check all first-event places, so the selection premises also cover
any additional index that an edit might introduce. -/
def selections : Bool :=
  (List.range secondCaseProg.length).all fun fn =>
    match secondCaseProg[fn]? with
    | none => false
    | some b => (List.range b.nodes.length).all fun j =>
      match b.nodes[j]? with
      | none => false
      | some n => n.evs.head?.toList.all fun e => e.places.all fun p =>
        boundedIn (secondCasePr fn j) p && variantsProved (secondCasePr fn j) p &&
          stepsTyped secondCaseCells b p && !namesPart p

set_option maxRecDepth 100000 in
private theorem selections_ok : selections = true := by decide +kernel

private theorem selection_at {fn j : Nat} {b : Body String} {nd : Node String}
    (hb : secondCaseProg[fn]? = some b) (hn : b.nodes[j]? = some nd)
    {e : Ev String} (he : e ∈ nd.evs.head?.toList) {p : RPlace String} (hp : p ∈ e.places) :
    boundedIn (secondCasePr fn j) p = true ∧ variantsProved (secondCasePr fn j) p = true ∧
    stepsTyped secondCaseCells b p = true ∧ namesPart p = false := by
  have h := selections_ok
  unfold selections at h
  have hf := List.all_eq_true.mp h fn (List.mem_range.mpr (List.getElem?_eq_some_iff.mp hb).1)
  simp only [hb] at hf
  have hj := List.all_eq_true.mp hf j (List.mem_range.mpr (List.getElem?_eq_some_iff.mp hn).1)
  simp only [hn] at hj
  have checks := List.all_eq_true.mp (List.all_eq_true.mp hj e he) p hp
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at checks
  exact ⟨checks.1.1.1, checks.1.1.2, checks.1.2, checks.2⟩

/-- The three chapter 7 statements at a frame of a realization. The selection
checks hold for this program independently of the other conjuncts of its
acceptance judgment. -/
theorem secondCase_owns {C P : Type} [Code C P] [PointReading P] (holes : NoHoleObserved) (live : ConsumedNotReused)
    (refs : ValidReferenceExists) {c : C} {env : Env} {nodeOf : NodeMap P String}
    {val : Machine P → Frame P → Valuation} {m : Machine P} {st : Strand P} {f : Frame P} {fn j : Nat}
    (runs : (secondCaseRealized c env nodeOf val).runs m st f fn j) :
    (∀ (b : Body String) (nd : Node String), secondCaseProg[fn]? = some b → b.nodes[j]? = some nd →
      ∀ e ∈ nd.evs.head?.toList, ∀ p ∈ e.places, ∀ (base : RPlace String) (t : String) (i : Sym),
        p = base.extend [.index t i] → ∀ sel, resolvePlace secondCaseCells b (val m f) m.store f.readAct p = some sel →
          ∀ q ∈ sel.places, m.store.holds q = true) ∧
    (∀ (a : AState String) (x : String), (secondCaseRealized c env nodeOf val).stateAt fn j = some a →
      x ∈ a.live → m.store.holds (Place.binding f.readAct x) = true) ∧
    (∀ (an : Analysis String) (r : String), (secondCaseRealized c env nodeOf val).analysis fn = some an →
      staticValid an j r = true → ∀ q ∈ heldTargets m.store (.binding f.readAct r), m.store.placeExists q = true) := by
  let R := secondCaseRealized c env nodeOf val
  refine ⟨?_, live C P String R m st f fn j runs, refs C P String R m st f fn j runs⟩
  intro b nd hb hn e he p hp base t i hi
  obtain ⟨bound, variants, typed, parts⟩ := selection_at hb hn he hp
  exact holes C P String R m st f fn j runs b nd hb hn e he p hp base t i hi bound variants typed parts

/-- Apply the three chapter 7 statements at the frame that supplied the
answers. -/
theorem secondCaseOwnership : SecondCaseOwnership := by
  intro C P _ _ _ c env nodeOf val _accepted holes live refs bridge real covered sound agree
  intro m s st f fn j reach none_ passed record clean running point
  have answers := bridge C P String secondCaseStateSetting secondCaseReading c env secondCaseCells
    secondCaseProg secondCaseDerives noHeads secondCaseStateAt nodeOf val secondCasePr
    secondCase_fromState covered sound agree
      (localValuesSound_noHeads _ _ _ _ _ _ _) (headersAgree_noHeads _ _ _ _ _ _ _ _ _)
  exact secondCase_owns holes live refs ⟨.of_realizes real (fun u _ => answers u) reach none_ record clean rfl passed, ⟨s, running⟩, point⟩

end Kernel
