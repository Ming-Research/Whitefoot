module

public import Whitefoot.ConcurrencyProof.FrameReads

/-!
# Where a row's runs from two stores part (#779)

A row runs from two stores alike up to the first access of a place they
disagree on, which both runs make (`splits`).

Nothing here formalizes a sentence of the specification: it is proof
machinery over part L1's machine.
-/

@[expose] public section


namespace Kernel.RowSplits

open FrameReads

variable {P : Type} {r : StrandReach}

/-- Two runs of one row make the same events and end with the same control, or
both access, after the same events, a place the two stores disagree on. -/
theorem splits (row : Row P) {a b a' b' : Store} {acc evs evs' : List RowEvent} {ctl ctl' : Control P}
    (ok : execRow r row a acc = .ok a' evs ctl) (ok' : execRow r row b acc = .ok b' evs' ctl') :
    (evs' = evs ∧ ctl' = ctl) ∨ ∃ (pre : List RowEvent) (z : Access) (v v' : Option Held) (post post' : List RowEvent),
      evs = pre ++ .access z v :: post ∧ evs' = pre ++ .access z v' :: post' ∧ ¬ Reads a b z.place := by
  induction row generalizing a b acc with
  | read p k ih =>
    simp only [execRow] at ok ok'
    split at ok <;> try contradiction
    rename_i h d g
    split at ok' <;> try contradiction
    rename_i h' d' g'
    by_cases at_ : Reads a b (p.redirectBy r.redirect)
    · have one : h = h' := Option.some.inj (g.symm.trans (at_.get.trans g'))
      subst one
      exact ih h ok ok'
    · obtain ⟨more, hm⟩ := own_execRow_extends r _ _ _ _ _ _ ok
      obtain ⟨more', hm'⟩ := own_execRow_extends r _ _ _ _ _ _ ok'
      exact .inr ⟨acc, { kind := .read, place := p.redirectBy r.redirect }, none, none, more, more',
        by rw [hm, List.append_assoc, List.singleton_append],
        by rw [hm', List.append_assoc, List.singleton_append], at_⟩
  | consume p k mark ih =>
    simp only [execRow] at ok ok'
    split at ok <;> try contradiction
    rename_i h t d g put
    split at ok' <;> try contradiction
    rename_i h' u d' g' put'
    by_cases at_ : Reads a b (p.redirectBy r.redirect)
    · have one : h = h' := Option.some.inj (g.symm.trans (at_.get.trans g'))
      subst one
      rcases ih h ok ok' with same | ⟨pre, z, v, v', post, post', eq, eq', no⟩
      · exact .inl same
      · exact .inr ⟨pre, z, v, v', post, post', eq, eq',
          fun hq => no (hq.put put put' (defined_exists d) (defined_exists d'))⟩
    · obtain ⟨more, hm⟩ := own_execRow_extends r _ _ _ _ _ _ ok
      obtain ⟨more', hm'⟩ := own_execRow_extends r _ _ _ _ _ _ ok'
      exact .inr ⟨acc, { kind := .consume, place := p.redirectBy r.redirect, updateTarget := mark },
        if mark then some h else none, if mark then some h' else none, more, more',
        by rw [hm, List.append_assoc, List.singleton_append],
        by rw [hm', List.append_assoc, List.singleton_append], at_⟩
  | write p v next ih =>
    simp only [execRow] at ok ok'
    split at ok <;> try contradiction
    rename_i t d put
    split at ok' <;> try contradiction
    rename_i u d' put'
    by_cases at_ : Reads a b (p.redirectBy r.redirect)
    · rcases ih ok ok' with same | ⟨pre, z, w, w', post, post', eq, eq', no⟩
      · exact .inl same
      · exact .inr ⟨pre, z, w, w', post, post', eq, eq',
          fun hq => no (hq.put put put' (defined_exists d) (defined_exists d'))⟩
    · obtain ⟨more, hm⟩ := own_execRow_extends r _ _ _ _ _ _ ok
      obtain ⟨more', hm'⟩ := own_execRow_extends r _ _ _ _ _ _ ok'
      obtain ⟨tail, ht⟩ : ∃ tail, RowEvent.ofWrite { kind := .write, place := p.redirectBy r.redirect }
          (p.redirectBy r.redirect) v = .access { kind := .write, place := p.redirectBy r.redirect } none :: tail := by
        unfold RowEvent.ofWrite
        split <;> exact ⟨_, rfl⟩
      rw [ht] at hm hm'
      exact .inr ⟨acc, { kind := .write, place := p.redirectBy r.redirect }, none, none, tail ++ more, tail ++ more',
        by rw [hm, List.append_assoc, List.cons_append],
        by rw [hm', List.append_assoc, List.cons_append], at_⟩
  | claim p update k ih =>
    simp only [execRow] at ok ok'
    split at ok <;> try contradiction
    rename_i old d g
    split at ok' <;> try contradiction
    rename_i old' d' g'
    by_cases at_ : Reads a b (p.redirectBy r.redirect)
    · have one : old = old' := Option.some.inj (g.symm.trans (at_.get.trans g'))
      subst one
      cases changed : update old with
      | none =>
        simp only [changed] at ok ok'
        exact ih old ok ok'
      | some new =>
        simp only [changed] at ok ok'
        split at ok <;> try contradiction
        rename_i t put
        split at ok' <;> try contradiction
        rename_i u put'
        rcases ih old ok ok' with same | ⟨pre, z, v, v', post, post', eq, eq', no⟩
        · exact .inl same
        · exact .inr ⟨pre, z, v, v', post, post', eq, eq',
            fun hq => no (hq.put put put' (defined_exists d) (defined_exists d'))⟩
    · have first : ∃ v more, evs =
          acc ++ .access { kind := .write, place := p.redirectBy r.redirect, claim := true } v :: more := by
        split at ok
        · obtain ⟨more, hm⟩ := own_execRow_extends r _ _ _ _ _ _ ok
          exact ⟨none, more, by rw [hm, List.append_assoc, List.singleton_append]⟩
        · rename_i new _
          split at ok <;> try contradiction
          obtain ⟨more, hm⟩ := own_execRow_extends r _ _ _ _ _ _ ok
          exact ⟨some new, more, by rw [hm, List.append_assoc, List.singleton_append]⟩
      have second : ∃ v more, evs' = acc ++
          .access { kind := .write, place := p.redirectBy r.redirect, claim := true } v :: more := by
        split at ok'
        · obtain ⟨more, hm⟩ := own_execRow_extends r _ _ _ _ _ _ ok'
          exact ⟨none, more, by rw [hm, List.append_assoc, List.singleton_append]⟩
        · rename_i new _
          split at ok' <;> try contradiction
          obtain ⟨more, hm⟩ := own_execRow_extends r _ _ _ _ _ _ ok'
          exact ⟨some new, more, by rw [hm, List.append_assoc, List.singleton_append]⟩
      obtain ⟨v, more, hm⟩ := first
      obtain ⟨v', more', hm'⟩ := second
      exact .inr ⟨acc, _, v, v', more, more', hm, hm', at_⟩
  | outside why => simp [execRow] at ok
  | finish c =>
    simp only [execRow, RowResult.ok.injEq] at ok ok'
    obtain ⟨_, rfl, rfl⟩ := ok
    obtain ⟨_, rfl, rfl⟩ := ok'
    exact .inl ⟨rfl, rfl⟩

end Kernel.RowSplits
