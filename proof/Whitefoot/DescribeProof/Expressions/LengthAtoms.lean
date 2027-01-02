module

public import Whitefoot.DescribeProof.Expressions.LengthGuards
public import Whitefoot.DescribeProof.Forms.ScrutineeRead
public import Whitefoot.DescribeProof.HeldReferences.Parameters
public import Whitefoot.StateProof.Join

/-!
# Counts for staged operands (#2272)

A read of a synthetic formal root has a non-reference type, even if
the parameter has since been assigned. A copied binding instead needs
the count of the store at the read.
-/

@[expose] public section


namespace Kernel.DescribeProof

open FormsProof _root_.Kernel.DescribeProof.Formed StateProof StateProof.Growing StateProof.Extend StateProof.ValueActs
open HeldReferences

variable {σ : StateSetting} {st : State σ} {name root : String} {path : SPath}
  {rd : ActReads σ} {fuel : Nat} {xs : List (Act σ)}

theorem OperandCount.read (laws : StateLaws σ) (entry : HasEntry st)
    (formed : (Act.read name root path : Act σ).formedIn st = true) :
    OperandCount st [.read name root path] name := by
  by_cases ordinary : path = [] ∧ st.formal? root = none
  · obtain ⟨rfl, own⟩ := ordinary
    exact OperandCount.copy laws entry.1 own formed
  intro a b prior out _ taken w holds _ h value
  obtain ⟨_, _, _, cover, _, step, output⟩ := from_one taken w holds
  have val := (read_source_version laws entry.1 formed output).1.2
  obtain ⟨ty, u, typed, along, type⟩ := RootTypes.value_read laws (wellFormed_iff.1 entry.1) formed
  have plain : σ.referent u = none := by
    by_cases empty : path = []
    · subst path
      cases Option.some.inj (show some ty = some u from along)
      obtain ⟨d, formal⟩ := Option.ne_none_iff_exists'.mp (fun h => ordinary ⟨rfl, h⟩)
      obtain ⟨well, _, hf, nodes, known⟩ := entry
      obtain ⟨ver, hv, ht⟩ := Option.bind_eq_some_iff.1 typed
      have ref := (capture_types_of_entry laws hf well cover nodes known root ver d ty hv formal ht).2
      obtain ⟨t, _, refers⟩ := Option.bind_eq_some_iff.1 ref
      exact laws.referent_not_reference t ty refers
    · exact path_no_referent laws along empty
  have valid := step.2.2.2.2.2.2 _ _ ((output.2 _ val).trans value) type
  cases h with
  | owned | ref => trivial
  | range =>
    have some_ := (Bool.and_eq_true_iff.1 valid).2
    simp [plain] at some_

/-- In a state satisfying the word law the range check on a measure
node must reject a reference. Otherwise it would also accept -1. -/
theorem OperandCount.measure (laws : StateLaws σ) (well : st.WellFormed = true)
    {p base : Tree} {how : MeasureRead} (made : measureActs rd name fuel p base how = some xs)
    (formed : st.actsFormed xs = true) (read : (st.applyAll xs).readsVal name = true) :
    OperandCount st xs name := by
  intro a b prior out _ _ w _ _ h value
  have wf := wellFormed_iff.1 well
  have type := RootTypes.measure_value laws made wf formed
  have after := RootTypes.applyAll_wf laws wf formed
  obtain ⟨n, mem, eq, sv, kind⟩ := isVal_mem (show (st.applyAll xs).isVal _ = true from read)
  rw [← eq] at value
  have range := JoinCovered.content_ranged after.wellFormed mem kind value
  unfold RootTypes.valueTy at type
  rw [← eq] at type
  rw [Option.some.inj ((tyOf_of_mem after.nodup mem).symm.trans type)] at range
  cases h with
  | owned | ref => trivial
  | range =>
    have bad : inTypeRange σ (.owned (.int 64 false (-1))) (σ.int 64 false) = true := by
      unfold inTypeRange at range ⊢
      cases r : σ.range (σ.int 64 false) with
      | some pair => cases pair; simp [r] at range
      | none =>
        cases k : σ.variants (σ.int 64 false) with
        | none => rfl
        | some vs => cases vs with
          | nil => rfl
          | cons => simp [r, k] at range
    exact False.elim (Bool.false_ne_true (laws.count_range (-1) bad))

theorem OperandCount.move (laws : StateLaws σ) (entry : HasEntry st) {ver : String}
    (formed : st.actsFormed [.read name root [], .write root [] .consumed ver] = true) :
    OperandCount st [.read name root [], .write root [] .consumed ver] name := by
  intro a b prior out counts taken w holds _ h value
  obtain ⟨one, more⟩ := RootTypes.formed_cons formed
  let T := st.perform (.read name root [])
  let act : Act σ := .write root [] .consumed ver
  obtain ⟨mid, inputs, read, write⟩ := taken_split [.read name root []] taken
  obtain ⟨v, hv, cover, keeps⟩ := fromAct_keeps (from_one write w holds)
  obtain ⟨_, _, _, _, _, _, output⟩ := from_one read v hv
  have has := (read_source_version laws entry.1 one output).1.1
  have wt : WF T := RootTypes.perform_wf laws (wellFormed_iff.1 entry.1) one
  have ok : act.formedIn T = true := RootTypes.formed_one more
  obtain ⟨extendsT, next⟩ := (transfersExtend σ (fun _ _ => false) laws).2.1 T act wt.wellFormed ok
  have named : Known T name := main_known laws entry.1 (act := .read name root []) rfl one
  have same := (RootTypes.keeps_act laws wt ok).names.canon named
  change contentIn (evalAll σ w (T.perform act)) ((T.perform act).canon name) = some h at value
  rw [same, HeldReferences.content_kept wt.wellFormed next extendsT.1.1
    keeps has] at value
  exact OperandCount.read laws entry one counts read v hv cover h value

private theorem last_count {ys : List (Act σ)} (laws : StateLaws σ) (entry : HasEntry st)
    (ops : OperandActs (xs ++ ys)) (formed : st.actsFormed (xs ++ ys) = true)
    (last : HasEntry (st.applyAll xs) → (st.applyAll xs).actsFormed ys = true →
      OperandCount (st.applyAll xs) ys name) : OperandCount st (xs ++ ys) name := by
  obtain ⟨front, back⟩ := RootTypes.formed_append formed
  exact OperandCount.after (last (entry.acts laws front) back) (KeepsCounts.operands (fun a ha => ops a (List.mem_append_left _ ha)))

theorem OperandCount.atom (laws : StateLaws σ) (entry : HasEntry st) {a : Tree} {x : String}
    (gives : atomActs rd name fuel a = some (xs, x)) (formed : st.actsFormed xs = true)
    (read : (st.applyAll xs).readsVal x = true) : OperandCount st xs x := by
  have ops := atom_operands gives
  cases fuel with
  | zero => unfold atomActs at gives; cases gives
  | succ fuel =>
    unfold atomActs at gives
    split at gives
    · split at gives
      · obtain ⟨_, _, is⟩ := Option.map_eq_some_iff.1 gives
        cases is
        intro _ _ _ _ _ _ _ _ _ h value
        rw [last_literal laws entry.1 (pre := []) formed value]
        trivial
      · cases gives
    · split at gives
      · obtain ⟨⟨_, _⟩, found, is⟩ := Option.map_eq_some_iff.1 gives
        cases is
        exact OperandCount.run laws entry.1 found formed
      · split at gives
        · obtain ⟨⟨as, p⟩, _, gives⟩ := Option.bind_eq_some_iff.1 gives
          obtain ⟨⟨bs, q⟩, _, gives⟩ := Option.bind_eq_some_iff.1 gives
          obtain ⟨all, made, gives⟩ := Option.bind_eq_some_iff.1 gives
          obtain ⟨same, named⟩ := Prod.mk.inj (Option.some.inj gives)
          subst x
          subst xs
          unfold selectingActs at made
          obtain ⟨_, _, made⟩ := Option.bind_eq_some_iff.1 made
          obtain ⟨_, _, made⟩ := Option.bind_eq_some_iff.1 made
          obtain ⟨map, _, made⟩ := Option.bind_eq_some_iff.1 made
          obtain ⟨_, _, made⟩ := Option.bind_eq_some_iff.1 made
          obtain ⟨keys, _, made⟩ := Option.bind_eq_some_iff.1 made
          obtain ⟨ty, _, made⟩ := Option.bind_eq_some_iff.1 made
          cases made
          rw [List.append_cons] at ops formed ⊢
          exact last_count laws entry ops formed fun e ok => OperandCount.entries laws e.1 (RootTypes.formed_one ok)
        · obtain ⟨⟨as, q⟩, _, gives⟩ := Option.bind_eq_some_iff.1 gives
          obtain ⟨_, _, gives⟩ := Option.bind_eq_some_iff.1 gives
          split at gives
          · obtain ⟨⟨_, _⟩, _, gives⟩ := Option.bind_eq_some_iff.1 gives
            obtain ⟨⟨_, _⟩, _, gives⟩ := Option.bind_eq_some_iff.1 gives
            cases gives
            unfold descriptorActs at ops formed ⊢
            rw [List.append_cons] at ops formed ⊢
            exact last_count laws entry ops formed fun e ok => OperandCount.ranged laws e.1 (RootTypes.formed_one ok)
          obtain ⟨form, one, gives⟩ := Option.bind_eq_some_iff.1 gives
          cases gives
          exact last_count laws entry ops formed fun e ok => OperandCount.forming laws e.1 one (RootTypes.formed_one ok)
    · cases gives
    · split at gives
      · obtain ⟨_, _, is⟩ := Option.map_eq_some_iff.1 gives
        cases is
        exact OperandCount.read laws entry (RootTypes.formed_one formed)
      obtain ⟨⟨as, q⟩, _, gives⟩ := Option.bind_eq_some_iff.1 gives
      dsimp only at gives
      split at gives
      · split at gives
        · cases gives
          exact last_count laws entry ops formed fun e ok => OperandCount.move laws e ok
        · cases gives
      · cases gives
    · split at gives
      · obtain ⟨_, found, is⟩ := Option.map_eq_some_iff.1 gives
        cases is
        exact OperandCount.measure laws entry.1 found formed read
      · obtain ⟨⟨as, q⟩, _, gives⟩ := Option.bind_eq_some_iff.1 gives
        obtain ⟨act, reading, gives⟩ := Option.bind_eq_some_iff.1 gives
        cases gives
        rw [State.applyAll_append] at read
        refine last_count laws entry ops formed ?_
        intro e ok
        unfold PlaceAt.reading at reading
        split at reading
        · cases reading
          exact OperandCount.read laws e (RootTypes.formed_one ok)
        · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 reading
          exact OperandCount.through read
    · cases gives

/-- Each earlier held operand contributes a count at its own declaration.
The entry nodes it needs are retained across all previous declarations. -/
theorem part_move_at_entry (laws : StateLaws σ) (entry : HasEntry st)
    {pos : SPos} {nm : String → String} {move : PartMove}
    (made : partMoveActs rd fuel pos move nm = some xs) (formed : st.actsFormed xs = true) :
    LengthStages rd st xs := by
  refine part_move_stages laws made entry.1 formed ?_
  intro item _ S cut _ as x y r ver gives ok read
  obtain ⟨before, after, rfl, rfl⟩ := cut
  obtain ⟨binder, operand⟩ := item
  obtain ⟨acts, v, atom, eq, _⟩ := heldActs_some gives
  obtain ⟨rfl, last⟩ := List.append_inj' eq rfl
  cases (List.cons.inj last).1
  exact OperandCount.atom laws (entry.acts laws (RootTypes.formed_append formed).1) atom ok read

end Kernel.DescribeProof
