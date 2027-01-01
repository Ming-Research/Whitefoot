module

public import Whitefoot.OwnProofs.RowSteps

/-!
# The store at the accesses of a row

What an access leaves of the other roots, what a claim holds, and the store after
the last access.
-/

@[expose] public section

namespace Kernel

namespace RowPrefixReferencesProof

private theorem put_other {s t : Store} {p : Place} {value : Option Held} {r : Root}
    (write : s.put p value = some t) (other : r ≠ p.root) : t.root? r = s.root? r := by
  obtain ⟨q, path⟩ := p
  cases path with
  | nil =>
    rw [Store.put_root] at write
    cases write
    exact Store.root?_setRoot_other _ _ other
  | cons i rest =>
    simp only [Store.put] at write
    split at write <;> try contradiction
    all_goals
      obtain ⟨v, _, hv⟩ := Option.map_eq_some_iff.mp write
      subst t
      exact Store.root?_setRoot_other _ _ other

section

variable {C P Ty : Type} [Code C P] [DecidableEq Ty] {d : RowInput C P Ty}

theorem advance_other {r : StrandReach} {row next : Row P} {s t : Store}
    {access : Access} {records : List RowEvent} {root : Root}
    (advance : RowAdvance r row s access records next t) (other : root ≠ access.place.root) :
    t.root? root = s.root? root := by
  cases advance with
  | read => rfl
  | consume _ _ _ write | write _ _ write => exact put_other write other
  | claim _ _ _ _ write =>
    split at write
    · cases write; rfl
    · exact put_other write other

theorem name_not_special {name : String} (written : machineName name = false) :
    isEntryName name = false := by
  have noDollar : name.startsWith "$" = false := (Bool.or_eq_false_iff.mp written).1
  have absent (cs : List Char) (h : name.toList = '$' :: cs) : False := by
    have yes : name.startsWith "$" = true := String.startsWith_string_iff.mpr ⟨cs, by simpa using h.symm⟩
    rw [yes] at noDollar
    cases noDollar
  apply Bool.eq_false_iff.mpr
  intro yes
  have pref := beq_iff_eq.mp yes
  cases h : name.toList with
  | nil => simp [h] at pref
  | cons ch cs =>
    rw [h] at pref
    have eq : ch = '$' := by simpa using (congrArg List.head? pref)
    exact absent cs (eq ▸ h)

theorem first_tail {c : Ctx Ty} {a st : AState Ty} {es : List (Ev Ty)} {args : List (Arg Ty)}
    (first : tailCallArgs c a es = some (st, args)) :
    ∃ pre fn writes dest post, es = pre ++ .call fn args writes dest true :: post ∧
      st = pre.foldl (fun state e => (evStep c state e).1) a := by
  induction es generalizing a with
  | nil => cases first
  | cons e es ih =>
    have later (rest : tailCallArgs c (evStep c a e).1 es = some (st, args)) :
        ∃ pre fn writes dest post, e :: es = pre ++ .call fn args writes dest true :: post ∧
          st = pre.foldl (fun state e => (evStep c state e).1) a := by
      obtain ⟨pre, fn, writes, dest, post, events, state⟩ := ih rest
      exact ⟨e :: pre, fn, writes, dest, post, congrArg (List.cons e) events, state⟩
    cases e <;> try exact later first
    case call fn supplied writes dest tail =>
      cases tail
      · exact later first
      · have eq : (a, supplied) = (st, args) := Option.some.inj first
        cases eq
        exact ⟨[], fn, writes, dest, es, rfl, rfl⟩

theorem claim_owned (x : RowAccess d.toRowRun) (h : Held) (claim : x.access.claim = true)
    (mem : .access x.access (some h) ∈ x.added) : h.targets = none := by
  obtain ⟨tail, final⟩ := own_execRow_extends _ _ _ _ _ _ _ x.rest
  have checked := d.claims x.access (some h) (by simp [final, mem]) claim
  cases h <;> simp_all [Held.targets]

/-- The cut after every access of the row is the store the row leaves: no
step of a row but its access changes the store. -/
theorem final_snapshot (d : RowInput C P Ty) :
    d.snapshot (RowEvent.accesses d.events).length = some d.store := by
  obtain ⟨_, path⟩ : ∃ row,
      RowPrefix d.st.reach d.start d.m.store row d.store d.events :=
    execRow_induction d.st.reach d.start d.m.store
      d.store d.events d.ctl d.result
      (fun s es => ∃ row, RowPrefix d.st.reach d.start d.m.store row s es)
      ⟨_, .entry⟩ (fun path step _ _ => ⟨_, .step path step⟩)
  exact path.storeBefore

end

end RowPrefixReferencesProof

end Kernel
