module

public import Whitefoot.DescribeProof.Forms.Eaten
public import Whitefoot.DescribeProof.Forms.Returning.Aside
public import Whitefoot.DescribeProof.RootTypes.Evaluated

/-!
# References before dispatching an outcome (#2124)

An exchange can write through a reference, but its result is unit. A
propagated value has a variant, so its evaluation can only have read or
consumed operands. Each reference still held was there before evaluation.
-/

@[expose] public section


namespace Kernel.FormsProof

open DescribeProof DescribeProof.Formed StateProof StateProof.Growing StateProof.ValueActs

variable {σ : StateSetting}

private theorem eating_flat {l : List (List (Act σ) × String)} (h : ∀ x ∈ l, Eating x.1) :
    Eating (l.flatMap (·.1)) := by
  intro a mem
  obtain ⟨x, hx, mem⟩ := List.mem_flatMap.1 mem
  exact h x hx a mem

private theorem evaluation_or_unit {prm : RowParams} {sp : SourceStateParams σ} {src : Source}
    {rd : ActReads σ} {truth : σ.Ty} {fuel : Nat} {name x : String} {e : Tree} {acts : List (Act σ)}
    (h : exprActs prm sp src rd truth fuel name e = some (acts, x)) :
    Eating acts ∨ ∃ before ty, acts = before ++ [.lit x .unit ty] := by
  have atom := (walks_eat rd fuel).atom
  have operands : ∀ (as : List Tree),
      Gives ((as.zipIdx).mapM fun (a, i) => atomActs rd s!"{name} operand {i}" fuel a)
        fun parts => ∀ y ∈ parts, Eating y.1 := fun as => gives_mapM _ fun ⟨_, _⟩ _ => atom _ _
  unfold exprActs at h
  dsimp only at h
  split at h
  · obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    exact .inl (eating_append (eating_append (atom _ _ a ha) (atom _ _ b hb)) (eating_one rfl))
  · exact .inl (atom_eats h)
  · obtain ⟨parts, hp, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    exact .inl (eating_append (eating_flat (operands _ parts hp)) (eating_one rfl))
  · split at h
    · split at h
      · cases h
      · obtain ⟨parts, hp, h⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
        cases h
        exact .inl (eating_append (eating_flat (operands _ parts hp)) (eating_one rfl))
    · obtain ⟨⟨_, _⟩, _, h⟩ := Option.bind_eq_some_iff.1 h
      dsimp only at h
      unfold exchangeActs at h
      obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨⟨as, _⟩, _, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨⟨bs, _⟩, _, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨ty, _, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨r1, _, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨r2, _, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨w1, _, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨w2, _, h⟩ := Option.bind_eq_some_iff.1 h
      cases h
      exact .inr ⟨as ++ bs ++ [r1, r2, w1, w2], ty, by simp⟩
    · obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
      cases h
      exact .inl (eating_one rfl)
    · obtain ⟨parts, hp, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
      cases h
      exact .inl (eating_append (eating_flat (operands _ parts hp)) (eating_one rfl))
    · cases h
  · cases h

theorem outcome_eats (laws : StateLaws σ) {st : State σ} (wf : st.WellFormed = true)
    {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {rd : ActReads σ} {truth : σ.Ty}
    {fuel : Nat} {name x : String} {e : Tree} {acts : List (Act σ)}
    (h : exprActs prm sp src rd truth fuel name e = some (acts, x)) (formed : st.actsFormed acts = true)
    {v : SValuation} {w : Owned}
    (value : contentIn (evalAll σ v (st.applyAll acts)) ((st.applyAll acts).canon x) = some (.owned w))
    {ty : σ.Ty} {result : Option σ.Ty} (read : OutcomeRead σ prm src ty result w) : Eating acts := by
  rcases evaluation_or_unit h with eats | ⟨before, t, rfl⟩
  · exact eats
  obtain ⟨_, tag, parts, _, rfl, _⟩ := read
  have wf := Extend.wellFormed_iff.1 wf
  obtain ⟨_, fresh, eq⟩ := RootTypes.last_formed laws wf formed
  have final := RootTypes.applyAll_wf laws wf formed
  rw [eq] at value final
  let u := st.applyAll before
  have wf' : (u.addValue x (.lit .unit) t).WellFormed = true := final.wellFormed
  obtain ⟨new, alias_, _⟩ := fresh_parts (show u.fresh x = true from fresh)
  have mem : (⟨x, .val (.lit .unit), t⟩ : SNode σ) ∈ (u.addValue x (.lit .unit) t).nodes := by
    rw [addValue_new_nodes u x _ t new]
    exact List.mem_cons_self
  have shown := node_content wf' v mem
  rw [evalNode_val rfl] at shown
  change contentIn (evalAll σ v (u.addValue x (.lit .unit) t)) x =
    Option.filter (fun h => inTypeRange σ h t) (some (.owned .unit)) at shown
  change contentIn (evalAll σ v (u.addValue x (.lit .unit) t)) ((u.addValue x (.lit .unit) t).canon x) = _ at value
  rw [addValue_canon_self (Option.isNone_iff_eq_none.mp alias_) _ _, shown] at value
  cases test : inTypeRange σ (.owned .unit) t <;> simp [Option.filter, test] at value

theorem Spares.after_eating {st : State σ} {a b : ArrivalAt σ} {act : ActId} {x : String}
    (spares : Spares st act a x) (laws : StateLaws σ) {acts : List (Act σ)} {prior out : SValuation → Prop}
    (taken : ActsTaken σ st acts a b prior out) (wf : st.WellFormed = true)
    (formed : st.actsFormed acts = true) (some_ : ∃ v, prior v ∧ CoversUnder σ st a v)
    (eating : Eating acts) : Spares (st.applyAll acts) act b x := by
  intro r mem q at_ held got refers
  obtain ⟨⟨r', mem', eq⟩, place, old, _⟩ :=
    acts_comes laws taken wf formed some_ eating r mem q at_ held got refers
  rw [← eq]
  exact spares r' mem' q (by rw [eq]; exact place) held old refers

end Kernel.FormsProof
