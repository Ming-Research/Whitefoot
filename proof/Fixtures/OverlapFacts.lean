import Fixtures.OverlapStates
import Fixtures.SafetyControls
import Whitefoot.SecondCaseState
import Whitefoot.StateTypesProof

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
- It still asks of the execution in order (`asks_in_order`), where the second
  member arrives with `left` 3. Each arrival of that execution is covered by
  the state its own run gives, and a state that keeps `left` as it was before
  the first call is refused there (`OverlapStatesProbe.controlsOf`).
-/

namespace Kernel.OverlapFacts

/-! ## The program and its states -/

/-- The first overlap case with a postcondition on `store`. -/
def storedLines : List String :=
  overlapCaseLines.flatMap fun l =>
    if l == "fn store(slot: &u64, value: u64) -> result: unit writes(slot) {" then
      ["fn store(slot: &u64, value: u64) -> result: unit writes(slot) contract {", "  ensures slot^ == value;", "} {"]
    else [l]

/-- The items of its derivation tree, as a literal. -/
def storedItems : List CTree := lit% CTree.ofTreeList (judgedItems (linesBytes storedLines))

/-- The program as the judgments and the rows read it. -/
def storedSource : Source := readSource (.node "program" (CTree.toTreeList storedItems))

def storedBase : SourceCodeK := { source := storedSource, params := overlapCaseParams }

/-- Its code with the site of its two calls. -/
def storedCode : SiteCode := ⟨storedBase, overlapCaseSites⟩

/-- The site is the one the judgment derives. -/
theorem sites_derived : sitesOf overlapCaseParams storedSource = overlapCaseSites := by decide +kernel

/-- The second whole program's setting, with the row of `store`. -/
def setting : StateSetting :=
  { secondCaseStateSetting with
    rowPaths := fun _ _ => []
    rowWrites := fun fn => if fn == "store" then [("slot", secondCaseWhole)] else [] }

instance : DecidableEq setting.Ty := inferInstanceAs (DecidableEq secondCaseStateSetting.Ty)

/-- What the symbolic code reads of the program, as the second whole
program's reads it. -/
def stateParams : SourceStateParams setting where
  entry f := ((secondCaseStateParams storedSource).entry f).map fun s =>
    { fn := s.fn, params := s.params, contract := s.contract, ctx := s.ctx, ranges := s.ranges }
  declared n := (secondCaseDeclared storedSource n).map fun d =>
    { params := d.params, contract := d.contract, resultTy := d.resultTy, ctx := d.ctx }
  litTy := firstCaseLitTy
  exprTy := secondCaseExprTy storedSource
  refOf := firstCaseRefOf
  stateOf := fun _ => none
  headerInvariants _ _ := []
  localInvariant _ _ := none
  rowReading st r args := (readOccurrence MT.ownedTy? st r args).map (.occurrence (Inventory.of []) [])

def sym : SrcCode setting := srcCode overlapCaseParams stateParams storedSource

def derives : State setting → Obligation → Bool := ObligationProblem.derives

/-- The program's arrivals in an execution, as SAFE-2 reads them. -/
def arrivals (ms : List (Machine SourcePt)) : List (SourcePt × ArrivalAt setting) :=
  arrivalsOf setting (fun _ => ()) sym.joinOf sym.preds sym.opens referentBinding (fromStart ms)

/-- Whether the recorded state of an arrival's point covers it. -/
def Covered (x : SourcePt × ArrivalAt setting) : Prop :=
  ∃ st, stateAt sym derives (SPt.of x.1) = some st ∧ Covers setting st x.2

/-- The execution that overlaps the two calls, up to their launch, newest
machine first. -/
def overlapped : List (Machine SourcePt) :=
  OverlapStatesProbe.machines storedCode overlapTaken 40 [Machine.start storedCode]

/-- The execution in order. -/
def ordered : List (Machine SourcePt) :=
  OverlapStatesProbe.machines storedCode {} 200 [Machine.start storedCode]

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

theorem ordered_execution : Execution storedCode {} ordered := machines_execution _ _ rfl

theorem noneTaken_iff {ms : List (Machine SourcePt)} :
    OverlapStatesProbe.noneTaken ms = true ↔ ∀ m ∈ ms, NoneTaken m := by
  simp [OverlapStatesProbe.noneTaken, NoneTaken, List.all_eq_true]

theorem overlapped_takes : ¬ ∀ m ∈ overlapped, NoneTaken m := fun h =>
  absurd (noneTaken_iff.mpr h) (by decide +kernel)

theorem ordered_takes_none : ∀ m ∈ ordered, NoneTaken m := noneTaken_iff.mp (by decide +kernel)

/-! ## A recorded equation the store does not meet -/

section Refute

variable {σ : StateSetting}

/-- The integer of the first node named `x`, where that is an integer literal. -/
def literalOf : List (SNode σ) → String → Option Int
  | [], _ => none
  | n :: ns, x =>
    if x == n.name then
      match n.kind with
      | .val (.lit (.int _ _ k)) => some k
      | _ => none
    else literalOf ns x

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
      rw [if_pos hxn] at hx
      split at h
      · rename_i b s z hk
        cases h
        exact ⟨b, s, evalNode_literal hk hx⟩
      · cases h
    · rename_i hxn
      rw [if_neg hxn] at hx
      exact literalOf_content ns h hx

end Refute

/-- Whether a state records, under no condition, that a value read whole from
an ordinary root's version equals a literal, where the arrival's store holds
another integer at the root's place. -/
def refutes (st : State setting) (a : ArrivalAt setting) : Bool :=
  st.roots.any fun r => (st.formal? r.1).isNone &&
    match (a.place r.1).bind a.store.get? with
    | some (.owned (.int _ _ z)) =>
      st.facts.any fun f => f.plain &&
        match f.stated with
        | .rel (.cmp .eq (.name x) (.name y)) =>
          (st.isVal x && st.readPlain x) && (st.isVal y && st.readPlain y) &&
            (readsWhole st.nodes x r.2 && (literalOf st.nodes y).any (· != z))
        | _ => false
    | _ => false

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

/-- No valuation makes a state cover an arrival it refutes. -/
theorem not_covers {st : State setting} {a : ArrivalAt setting} (h : refutes st a = true) : ¬ Covers setting st a := by
  intro hc
  obtain ⟨⟨r, ver⟩, hr, h⟩ := List.any_eq_true.mp h
  obtain ⟨ordinary, h⟩ := Bool.and_eq_true_iff.mp h
  have ordinary : st.formal? r = none := Option.isNone_iff_eq_none.mp ordinary
  split at h
  case h_2 => cases h
  rename_i b s z hz
  obtain ⟨f, hf, h⟩ := List.any_eq_true.mp h
  obtain ⟨hp, h⟩ := Bool.and_eq_true_iff.mp h
  split at h
  case h_2 => cases h
  rename_i x y hs
  obtain ⟨h, last⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hx, hy⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hvx, hrx⟩ := Bool.and_eq_true_iff.mp hx
  obtain ⟨hvy, hry⟩ := Bool.and_eq_true_iff.mp hy
  obtain ⟨whole, other⟩ := Bool.and_eq_true_iff.mp last
  obtain ⟨v, _, _, _, hroots, hfacts⟩ := hc
  obtain ⟨p, hpl, agree⟩ := hroots (r, ver) hr
  simp only [RootAgreement, ordinary] at agree
  have hpl : a.place r = some p := hpl
  have hz : (a.place r).bind a.store.get? = some (.owned (.int b s z)) := hz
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
  cases lit : literalOf st.nodes y with
  | none =>
    rw [lit] at other
    cases other
  | some k =>
    rw [lit] at other
    have other : (k != z) = true := other
    obtain ⟨b', s', ho'⟩ := literalOf_content (v := v) (T := st.tyOf) st.nodes lit hcy
    subst ho'
    have equal : Val.int z = Val.int k := same k rfl
    cases equal
    simp at other

/-! ## The second member's entry -/

/-- The entry of the second call, as a member of the site. -/
def atSecond (p : SourcePt) : Bool := p.fn == "main" && p.pos == [3] && p.phase == 0 && p.caller.isSome

/-- Whether `left` holds an integer at an arrival. -/
def leftHolds (z : Int) (a : ArrivalAt setting) : Bool :=
  match (a.place (binderName "left" [0])).bind a.store.get? with
  | some (.owned (.int _ _ x)) => x == z
  | _ => false

theorem second_arrives_early :
    ((arrivals overlapped).any fun x => (atSecond x.1 && leftHolds 0 x.2) &&
      (stateAt sym derives (SPt.of x.1)).any (refutes · x.2)) = true := by decide +kernel

/-- The overlapped execution arrives at the second call while `left` is still
0, and no valuation makes the state there cover that arrival. -/
theorem overlapped_not_covered :
    ∃ x ∈ arrivals overlapped, atSecond x.1 = true ∧ leftHolds 0 x.2 = true ∧ ¬ Covered x := by
  obtain ⟨x, hx, h⟩ := List.any_eq_true.mp second_arrives_early
  obtain ⟨h, refuted⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨second, left⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨x, hx, second, left, ?_⟩
  intro ⟨st, hst, hc⟩
  rw [hst] at refuted
  exact not_covers refuted hc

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
    history := fun _ _ => ()
    declaration := fun _ _ => none
    hostArguments := fun _ _ _ _ => []
    inputTy := fun _ _ => none }

/-- SAFE-2 asks of exactly the executions that overlap no members. -/
theorem factsHoldAt_iff (p : SourceProgram) (env : Env) :
    reader.FactsHoldAt p env {} ↔
      ∀ ms, Execution storedCode env ms → (∀ m ∈ ms, NoneTaken m) → ∀ x ∈ arrivals ms, Covered x :=
  ⟨fun h ms ex => h ms ((executionFrom_start ms).mpr ex), fun h ms ex => h ms ((executionFrom_start ms).mp ex)⟩

/-- SAFE-2 asks nothing of the overlapped execution: it holds of the program
wherever every other execution's arrivals are covered. -/
theorem asks_nothing_of_overlapped (p : SourceProgram)
    (h : ∀ ms, Execution storedCode overlapTaken ms → ms ≠ overlapped → ∀ x ∈ arrivals ms, Covered x) :
    reader.FactsHoldAt p overlapTaken {} :=
  (factsHoldAt_iff p overlapTaken).mpr fun ms ex takes =>
    h ms ex fun e => overlapped_takes (e ▸ takes)

theorem second_arrives_in_order :
    ((arrivals ordered).any fun x => atSecond x.1 && leftHolds 3 x.2) = true := by decide +kernel

/-- SAFE-2 asks of the execution in order: the second call's arrival, where
`left` holds 3, is covered. -/
theorem asks_in_order (p : SourceProgram) (h : reader.FactsHoldAt p {} {}) :
    ∃ x ∈ arrivals ordered, atSecond x.1 = true ∧ leftHolds 3 x.2 = true ∧ Covered x := by
  obtain ⟨x, hx, at_⟩ := List.any_eq_true.mp second_arrives_in_order
  obtain ⟨second, left⟩ := Bool.and_eq_true_iff.mp at_
  exact ⟨x, hx, second, left, (factsHoldAt_iff p {}).mp h ordered ordered_execution ordered_takes_none x hx⟩

/-! ## The execution in order is covered -/

/-- The program, its code and its states, for the checks of a run in order. -/
def subject : OverlapStatesProbe.Subject setting :=
  { code := storedCode
    F := { src := storedSource, sym, derives, hist := fun _ => (), referent := referentBinding }
    states := statesOf sym derives }

#eval show IO Unit from do
  let bad := OverlapStatesProbe.checkOf "the calls that ensure what they write" subject
      (OverlapStatesProbe.member "main" [2] ++ OverlapStatesProbe.member "main" [3]) ++
    OverlapStatesProbe.controlsOf subject
  unless bad.isEmpty do throw (IO.userError ("\n".intercalate bad))

end Kernel.OverlapFacts
