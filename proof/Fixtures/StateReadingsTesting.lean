import Whitefoot.StateReadingProof
import Whitefoot.DescribeStatements

/-!
# Readings of effect rows and contracts that are not the source's
-/

namespace StateReadingsTesting

open Kernel

/-! ## A postcondition no declaration writes -/

/-- `0 == 1`. -/
def falsity : Ensures := { route := none, body := .rel (.cmp .eq (.lit 8 false 0) (.lit 8 false 1)) }

/-- The first case's reading with `0 == 1` as a postcondition of
`std::process::exit_status`, which `main` calls and appendix B declares with no
contract. -/
def postulated : SourceStateParams firstCaseStateSetting :=
  let sp := stateParamsOf firstCaseParams firstCaseSource
  { sp with
    declared := fun name =>
      if name == "std::process::exit_status" then
        (sp.declared name).map fun d => { d with contract := { d.contract with ensures := [falsity] } }
      else sp.declared name }

theorem noContract : ∀ d ∈ firstCaseSource.decls, d.prod = "fn_decl" →
    (d.kids.find? (·.prod == "contract_block")).isNone = true ∧
      (readFn d).results = [((firstCaseResult firstCaseSource (readFn d).name).map Prod.fst).getD ""] := by
  decide +kernel

theorem noHostName : ∀ f ∈ firstCaseSource.fns, f.name ≠ "std::process::exit_status" := by
  decide +kernel

theorem postulated_types : TypesRead firstCaseSource firstCaseParams postulated := by
  refine TypesRead.of_facts (typeAt := firstTypeAt)
    (rootTy := fun f b => List.lookup b (firstCaseBindings firstCaseParams firstCaseSource f)) (known := firstRows)
    { signatures := by decide +kernel, expressions := by decide +kernel, borrows := by decide +kernel
      passed := by decide +kernel, rows := by decide +kernel, objects := by decide +kernel
      noOther := by decide +kernel, single := by decide +kernel }
    firstRows_typed (fun _ _ h o => firstCaseStateOf_handles h o) (fun _ h => litTy_unit h) ?_ ?_
  · intro ty h
    rw [litTy_word (z := 1) h]
    exact word_one
  · intro ty w z h hw applied
    exact firstCaseTypes_read.next ty w z h hw applied

/-- No reading of the program: a caller is told `0 == 1` after a call whose
declaration promises nothing [CALL-6, PRE-1]. -/
example (bound : List (String × Owned)) : True := by
  fail_if_success
    have : StateReading firstCaseSource firstCaseParams postulated bound := by
      have true_ := firstCaseReading bound
      exact { true_ with
        types := postulated_types
        declared := by
          intro f hf d hd
          have same : postulated.declared f.name = (stateParamsOf firstCaseParams firstCaseSource).declared f.name := by
            show (if (f.name == "std::process::exit_status") = true then _ else _) = _
            exact ite_eq_right (by simpa using noHostName f hf)
          exact true_.declared f hf d (same ▸ hd) }
  trivial

/-! ## An effect row the source does not write -/

/-- The second case's setting, in which no function writes through a
reference. The source declares `fill` with `writes(values)`. -/
def unwritten : StateSetting := { secondCaseStateSetting with rowWrites := fun _ => [] }

instance : DecidableEq unwritten.Ty := inferInstanceAs (DecidableEq MT)

/-- The second case's reading over that setting, all else as it was. -/
def unwriting : SourceStateParams unwritten :=
  let sp := secondCaseStateParams secondCaseSource
  { entry := fun f => (sp.entry f).map fun sig => { fn := sig.fn, params := sig.params, contract := sig.contract, ctx := {} }
    declared := fun name => (sp.declared name).map fun d =>
      { params := d.params, contract := d.contract, resultTy := d.resultTy, ctx := d.ctx }
    litTy := sp.litTy
    exprTy := sp.exprTy
    refOf := sp.refOf
    stateOf := fun _ => none
    headerInvariants := fun _ _ => []
    localInvariant := fun _ _ => none
    rowReading := fun st r args =>
      if (rowKeyParts r).1 == "array_filled" then
        match (rowKeyParts r).2, args, args.head?.bind fun x => st.tyOf (st.canon x) with
        | ["u64", "4"], [_], some ty => if MT.isInt ty 64 false then some .always else none
        | _, _, _ => none
      else (readOccurrence MT.ownedTy? st r args).map (.occurrence (Inventory.of []) []) }

theorem unwriting_types : TypesRead secondCaseSource secondCaseParams unwriting := by
  refine TypesRead.of_facts (typeAt := secondTypeAt)
    (rootTy := fun f b => List.lookup b (secondCaseBindings secondCaseSource f)) (known := secondRows)
    { signatures := by decide +kernel, expressions := by decide +kernel, borrows := by decide +kernel
      passed := by decide +kernel, rows := by decide +kernel, objects := by decide +kernel
      noOther := by decide +kernel, single := by decide +kernel }
    secondRows_typed (fun _ _ h => absurd h (by simp [unwriting])) (fun _ h => secondCase_unit h) ?_ ?_
  · intro ty h
    rw [litTy_word (z := 1) h]
    exact word_one
  · intro ty w z h hw applied
    exact secondCaseTypes_read.next ty w z h hw applied

/-- No reading of the program: a caller is told that `fill` changes nothing it
passes, and the source's row says it may [EFF-1, EFF-5]. -/
example (bound : List (String × Owned)) : True := by
  fail_if_success
    have : StateReading secondCaseSource secondCaseParams unwriting bound := by
      have true_ := secondCaseReadingTrue bound
      exact {
        table := true_.table
        operation := true_.operation
        occurrence := by
          refine ⟨MT.ownedTy?, ?_, ?_⟩
          · intro t bits signed w ht hw
            cases ownedTy_some ht
            exact mtTyped_int hw
          · intro st r args inv bounds occ h
            unfold unwriting at h
            dsimp only at h
            split at h
            · split at h
              · split at h <;> exact absurd h (by simp)
              · exact absurd h (by simp)
            · exact occurrence_of_map h
        always := by
          intro st r args h ws hl hw
          unfold unwriting at h
          dsimp only at h
          split at h
          · rename_i hrow
            split at h
            · rename_i x ty htargs hty
              split at h
              · rename_i hint
                obtain ⟨w, rfl⟩ := List.length_eq_one_iff.mp hl
                have hty : st.tyOf (st.canon x) = some ty := hty
                obtain ⟨ty', hty', hw'⟩ := hw x w (by simp)
                rw [hty] at hty'
                cases hty'
                have htyEq : ty = MT.owned (.int 64 false) := isInt_eq hint
                subst htyEq
                obtain ⟨z, rfl⟩ := mtTyped_int hw'
                show ((secondCaseParams.operation (rowKeyParts r).1 (rowKeyParts r).2 [.int 64 false z]).toOption).isSome = true
                rw [eq_of_beq hrow, htargs]
                rfl
              · exact absurd h (by simp)
            · exact absurd h (by simp)
          · exact (not_always_of_map h).elim
        derived := true_.derived
        functions := true_.functions
        functionKeys := true_.functionKeys
        keys := true_.keys
        entry := by
          intro f hf
          obtain ⟨sig, he, h⟩ := true_.entry f hf
          exact ⟨{ fn := sig.fn, params := sig.params, contract := sig.contract, ctx := {} }, by
            show ((secondCaseStateParams secondCaseSource).entry f).map _ = _
            rw [he]; rfl, h⟩
        contract := by
          intro d hd hp hr
          have h := true_.contract d hd hp hr
          refine ⟨?_, h.2⟩
          rw [← h.1]
          show (((secondCaseStateParams secondCaseSource).entry (readFn d)).map _).map _ = _
          cases (secondCaseStateParams secondCaseSource).entry (readFn d) <;> rfl
        declared := by
          intro f hf d hd
          have hd' : ((secondCaseStateParams secondCaseSource).declared f.name).map _ = some d := hd
          obtain ⟨d0, h0, rfl⟩ := Option.map_eq_some_iff.mp hd'
          obtain ⟨sig, he, h⟩ := true_.declared f hf d0 h0
          exact ⟨{ fn := sig.fn, params := sig.params, contract := sig.contract, ctx := {} }, by
            show ((secondCaseStateParams secondCaseSource).entry f).map _ = _
            rw [he]; rfl, h⟩
        literals := true_.literals
        types := unwriting_types
        references := true_.references
        states := fun _ _ h => absurd h (by simp [unwriting])
        carried := ⟨true_.carried.1, fun _ _ => rfl⟩
        headers := by
          intro f hf x hx
          obtain ⟨hs, _, h, none_⟩ := true_.headers f hf x hx
          have empty : hs = [] := List.map_eq_nil_iff.mp none_.symm
          subst empty
          exact ⟨[], fun _ => none, h, rfl⟩
        locals := by
          intro f hf x hx
          have h := true_.locals f hf x hx
          split at h
          · obtain ⟨_, _, _, no⟩ := h
            exact absurd no (by simp [secondCaseStateParams])
          · rename_i hne
            rw [ite_eq_right hne]
            rfl
        constants := fun x ty z h => true_.constants x ty z h }
  trivial

end StateReadingsTesting
