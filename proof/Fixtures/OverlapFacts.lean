import Fixtures.OverlapFacts.Early
import Fixtures.OverlapFacts.InOrder
import Fixtures.OverlapFacts.Recorded
import Fixtures.OverlapFacts.Site
import Whitefoot.ConcurrencyProof.Serial

/-!
# What SAFE-2 asks of two calls that ensure what they write

The program is the first overlap case with a postcondition on `store`, that
the slot holds the value. Its two calls, which write `left` and `right`, may
overlap [PAR-1], and the state at the second call records of the first one's
postcondition that `left` holds 3.

- In the execution that overlaps the calls the second member arrives while
  `left` is still 0, and no valuation makes the state cover that arrival
  (`overlapped_not_covered`): a promise about every execution is false of
  this program (`every_execution_false`).
- SAFE-2 asks nothing of that execution (`asks_nothing_of_overlapped`): it
  asks of exactly the executions that overlap no members (`factsHoldAt_iff`).
- It still asks of every execution in order (`asks_in_order`).
  `OverlapFacts/InOrder.lean` runs one: the second member arrives with `left`
  3, each arrival is covered, and a state that keeps `left` as it was before
  the first call is refused.
-/

namespace Kernel.OverlapFacts

open ReadyArrivalsProof

/-! ## The executions -/

theorem machines_execution {c : SiteCode} {env : Env} :
    ∀ (n : Nat) (ms : List (Machine SourcePt)), Execution c env ms →
      Execution c env (OverlapStatesProbe.machines c env n ms)
  | 0, _, h => h
  | _ + 1, [], h => h.elim
  | n + 1, m :: rest, h => by
    have e : OverlapStatesProbe.machines c env (n + 1) (m :: rest) =
        match stepBy c env m [] with
        | some m' => OverlapStatesProbe.machines c env n (m' :: m :: rest)
        | none => m :: rest := rfl
    rw [e]
    split
    · rename_i m' hs
      exact machines_execution n (m' :: m :: rest) (Execution.cons_strand hs h)
    · exact h

theorem overlapped_execution : Execution storedCode overlapTaken overlapped := machines_execution _ _ rfl

theorem noneTaken_iff {ms : List (Machine SourcePt)} :
    OverlapStatesProbe.noneTaken ms = true ↔ ∀ m ∈ ms, NoneTaken m := by
  simp [OverlapStatesProbe.noneTaken, NoneTaken, List.all_eq_true]

theorem overlapped_takes : ¬ ∀ m ∈ overlapped, NoneTaken m := fun h => by
  have none := noneTaken_iff.mpr h
  rw [overlapped_noneTaken] at none
  cases none

/-- An execution in order takes no permission. -/
theorem untaken {env : Env} {ms : List (Machine SourcePt)} (ex : Execution storedCode env.inOrder ms) :
    ∀ m ∈ ms, NoneTaken m := by
  intro m hm
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp (List.mem_reverse.mpr hm)
  exact Levels.untaken (execution_reaches ex i m hi)

/-! ## A recorded equation the store does not meet -/

section Refute

variable {σ : StateSetting}

theorem evalNode_literal {v : SValuation} {memo : List (String × Option Held)} {T : String → Option σ.Ty}
    {n : SNode σ} {b : Nat} {s : Bool} {k : Int} (hk : n.kind = .val (.lit (.int b s k))) {w : Owned}
    (h : evalNode σ v memo T n = some (.owned w)) : w = .int b s k := by
  obtain ⟨name, kind, ty⟩ := n
  simp only at hk
  subst hk
  change Option.filter (fun t => inTypeRange σ t ty) (some (Held.owned (.int b s k))) = some (.owned w) at h
  simp only [Option.filter] at h
  split at h
  · cases h
    rfl
  · cases h

theorem literalOf_content {v : SValuation} {T : String → Option σ.Ty} :
    ∀ (ns : List (SNode σ)) {x : String} {k : Int} {w : Owned}, literalOf ns x = some k →
      contentIn (contentsOf σ v T ns) x = some (.owned w) → ∃ b s, w = .int b s k
  | [], _, _, _, h, _ => by simp [literalOf] at h
  | n :: ns, x, k, w, h, hx => by
    have e : contentsOf σ v T (n :: ns) =
        (n.name, evalNode σ v (contentsOf σ v T ns) T n) :: contentsOf σ v T ns := rfl
    rw [e, contentIn_cons] at hx
    unfold literalOf at h
    split at h
    · rename_i hxn
      rw [ite_eq_left hxn] at hx
      split at h
      · rename_i b s z hk
        cases h
        exact ⟨b, s, evalNode_literal hk hx⟩
      · cases h
    · rename_i hxn
      rw [ite_eq_right hxn] at hx
      exact literalOf_content ns h hx

end Refute

theorem evalVal_name {f : RelFrame setting.toRelSetting} (hb : f.bound = []) {x : String} {w : Val}
    (h : evalVal setting.toRelSetting f (.name x) = some w) :
    ∃ e o, f.lookup x = some e ∧ e.held = .owned o ∧ Val.ofOwned o = w := by
  simp only [evalVal, hb, List.lookup] at h
  cases hl : f.lookup x with
  | none =>
    simp only [hl] at h
    have hk : setting.toRelSetting.constant x = none := rfl
    simp [constRead, hk] at h
  | some e =>
    simp only [hl] at h
    cases hh : e.held with
    | owned v =>
      simp only [hh, Option.some.injEq] at h
      exact ⟨e, v, rfl, hh, h⟩
    | ref _ => simp [hh] at h
    | range _ _ => simp [hh] at h

/-- Two names an equation that holds compares: where the second is an
integer, the first is the same one. -/
theorem equal_names {f : RelFrame setting.toRelSetting} (hb : f.bound = []) {x y : String}
    (h : evalRel setting.toRelSetting f (.cmp .eq (.name x) (.name y)) = some true) :
    ∃ e e' o o', f.lookup x = some e ∧ e.held = .owned o ∧ f.lookup y = some e' ∧ e'.held = .owned o' ∧
      ∀ k, Val.ofOwned o' = .int k → Val.ofOwned o = .int k := by
  cases ha : evalVal setting.toRelSetting f (.name x) with
  | none => simp [evalRel, ha] at h
  | some va =>
    cases hc : evalVal setting.toRelSetting f (.name y) with
    | none => cases va <;> simp [evalRel, ha, hc] at h
    | some vb =>
      obtain ⟨e, o, hl, hh, ea⟩ := evalVal_name hb ha
      obtain ⟨e', o', hl', hh', eb⟩ := evalVal_name hb hc
      refine ⟨e, e', o, o', hl, hh, hl', hh', fun k hk => ?_⟩
      rw [eb] at hk
      subst hk
      cases va with
      | int i =>
        have same : i = k := by simpa [evalRel, ha, hc, Cmp.eval] using h
        rw [ea, same]
      | other t => simp [evalRel, ha, hc] at h

/-- Where a state records that a root equals a literal and covers an arrival,
an integer the store holds at the root's place is that literal. -/
theorem recorded_value {st : State setting} {a : ArrivalAt setting} {r : String} {k : Int}
    (h : records st r k = true) (hc : Covers setting st a) {b : Nat} {s : Bool} {z : Int}
    (hz : (a.place r).bind a.store.get? = some (.owned (.int b s z))) : z = k := by
  unfold records at h
  obtain ⟨ordinary, h⟩ := Bool.and_eq_true_iff.mp h
  have ordinary : st.formal? r = none := Option.isNone_iff_eq_none.mp ordinary
  split at h
  case h_2 => cases h
  rename_i ver hr
  obtain ⟨f, hf, h⟩ := List.any_eq_true.mp h
  obtain ⟨hp, h⟩ := Bool.and_eq_true_iff.mp h
  split at h
  case h_2 => cases h
  rename_i x y hs
  obtain ⟨h, last⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hx, hy⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hvx, hrx⟩ := Bool.and_eq_true_iff.mp hx
  obtain ⟨hvy, hry⟩ := Bool.and_eq_true_iff.mp hy
  obtain ⟨whole, lit⟩ := Bool.and_eq_true_iff.mp last
  have lit : literalOf st.nodes y = some k := eq_of_beq lit
  obtain ⟨v, _, _, _, hroots, hfacts⟩ := hc
  obtain ⟨p, hpl, agree⟩ := hroots (r, ver) (mem_of_rootLookup hr)
  simp only [RootAgreement, ordinary] at agree
  have hpl : a.place r = some p := hpl
  rw [hpl] at hz
  have stored : contentIn (contentsOf setting v st.tyOf st.nodes) ver = some (.owned (.int b s z)) :=
    agree.1.symm.trans hz
  have holds := FactsHold.plain hfacts hf hp
  rw [hs] at holds
  obtain ⟨e, e', o, o', hl, hh, hl', hh', same⟩ := equal_names rfl holds
  have hcx := frameOf_lookup hl (FactsHold.readPlain_content hfacts hvx hrx)
  rw [hh] at hcx
  have hcy := frameOf_lookup hl' (FactsHold.readPlain_content hfacts hvy hry)
  rw [hh'] at hcy
  have hver := readsWhole_content (v := v) (T := st.tyOf) st.nodes whole hcx
  rw [stored] at hver
  cases hver
  obtain ⟨b', s', ho'⟩ := literalOf_content (v := v) (T := st.tyOf) st.nodes lit hcy
  subst ho'
  have equal : Val.int z = Val.int k := same k rfl
  cases equal
  rfl

theorem leftHolds_spec {z : Int} {a : ArrivalAt setting} (h : leftHolds z a = true) :
    ∃ b s, (a.place (binderName "left" [0])).bind a.store.get? = some (.owned (.int b s z)) := by
  unfold leftHolds at h
  split at h
  · rename_i b s x hx
    have same : x = z := eq_of_beq h
    subst same
    exact ⟨b, s, hx⟩
  · cases h

/-! ## The second member's entry -/

/-- The overlapped execution arrives at the second call while `left` is still
0, and no valuation makes the state there cover that arrival. -/
theorem overlapped_not_covered :
    ∃ x ∈ arrivals overlapped, atSecond x.1 = true ∧ leftHolds 0 x.2 = true ∧ ¬ Covered x := by
  obtain ⟨x, hx, h⟩ := List.any_eq_true.mp second_arrives_early
  obtain ⟨second, left⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨x, hx, second, left, ?_⟩
  intro ⟨st, hst, hc⟩
  have point : SPt.of x.1 = secondPoint := of_decide_eq_true (Bool.and_eq_true_iff.mp second).1
  rw [point] at hst
  have recorded := second_records
  rw [hst] at recorded
  obtain ⟨b, s, hz⟩ := leftHolds_spec left
  have wrong : (0 : Int) = 3 := recorded_value (Option.some.inj recorded) hc hz
  cases wrong

/-- So the recorded facts do not hold at every arrival of every execution. -/
theorem every_execution_false : ¬ ∀ ms, Execution storedCode overlapTaken ms → ∀ x ∈ arrivals ms, Covered x := by
  intro h
  obtain ⟨x, hx, _, _, no⟩ := overlapped_not_covered
  exact no (h overlapped overlapped_execution x hx)

/-! ## What SAFE-2 asks -/

/-- A reader that reads every program as this one. The other views are those
of `SafetyControls.reader`, which SAFE-2's conclusion does not read. -/
def reader : Reader :=
  { SafetyControls.reader storedBase with
    sites := fun _ => overlapCaseSites
    setting := fun _ => setting
    stateParams := fun _ => stateParams
    derives := fun _ => derives
    history := fun _ => ValidityDigest.ofTrace
    bindings := fun _ => []
    declaration := fun _ _ => none
    hostArguments := fun _ _ _ _ => []
    inputTy := fun _ _ => none }

/-- What SAFE-2 reads of an execution of the code: its arrivals, as the
source's statements have them. -/
def readArrivals (ms : List (Machine SourcePt)) : List (SourcePt × ArrivalAt setting) :=
  arrivals (ms.map (Machine.asStatements storedCode))

/-- SAFE-2 checks source arrivals on exactly the executions that overlap no members. -/
theorem factsHoldAt_iff (p : SourceProgram) (env : Env) :
    reader.FactsHoldAt p env {} ↔
      ∀ ms, Execution storedCode env ms → (∀ m ∈ ms, NoneTaken m) →
        ∀ x ∈ readArrivals ms, reader.InSource p x.1 → Covered x :=
  ⟨fun h ms ex => h ms ((executionFrom_start ms).mpr ex), fun h ms ex => h ms ((executionFrom_start ms).mp ex)⟩

/-- SAFE-2 asks nothing of the overlapped execution: it holds of the program
wherever every other execution's arrivals are covered. -/
theorem asks_nothing_of_overlapped (p : SourceProgram)
    (h : ∀ ms, Execution storedCode overlapTaken ms → ms ≠ overlapped → ∀ x ∈ readArrivals ms, Covered x) :
    reader.FactsHoldAt p overlapTaken {} :=
  (factsHoldAt_iff p overlapTaken).mpr fun ms ex takes x hx _ =>
    h ms ex (fun e => overlapped_takes (e ▸ takes)) x hx

/-- Of an environment that overlaps nothing SAFE-2 asks every execution. -/
theorem asks_in_order (p : SourceProgram) (env : Env) :
    reader.FactsHoldAt p env.inOrder {} ↔
      ∀ ms, Execution storedCode env.inOrder ms →
        ∀ x ∈ readArrivals ms, reader.InSource p x.1 → Covered x :=
  (factsHoldAt_iff p env.inOrder).trans
    ⟨fun h ms ex => h ms ex (untaken ex), fun h ms ex _ => h ms ex⟩

end Kernel.OverlapFacts
