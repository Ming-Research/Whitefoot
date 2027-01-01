module

public import Whitefoot.DescribeProof.LedBindings

/-!
# Sources of handles and guard offsets at atomic entry (#2191)

The handles are evaluated in the outer scope. The guard uses the
row reading that includes the newly bound states.
-/

@[expose] public section


namespace Kernel.LedAlike

open DescribeProof

variable {σ : StateSetting} {f : SourceFn} {rd : ActReads σ} {sp : SourceStateParams σ}
  {fuel : Nat} {tag : Nat → String → String}

theorem handle_sources {inner : List (String × String)} (source : EvaluationSources f rd) :
    ∀ l : List (Tree × Nat), ∀ as_, handleReads inner rd fuel tag l = some as_ → PathSources f as_
  | [], _, h => by rw [handleReads] at h; cases h; exact .nil
  | (t, i) :: rest, _, h => by
    rw [handleReads] at h
    obtain ⟨⟨acts, q⟩, made, h⟩ := Option.bind_eq_some_iff.1 h
    dsimp only at h
    split at h
    · obtain ⟨_, hr, restRead⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨_, tail, eq⟩ := Option.bind_eq_some_iff.mp restRead
      cases eq
      rw [← List.singleton_append, ← List.append_assoc]
      exact PathSources.append (((evaluated source fuel).place _ _ _ made).1.snoc
        (reading_source source made _ _ hr)) (handle_sources source rest _ tail)
    · cases h

theorem state_sources :
    ∀ l : List ((Tree × String × String) × Nat), ∀ as_,
      stateBinds sp rd tag l = some as_ →
      (∀ t ∈ l, ∀ y ∈ f.params, t.1.2.2 ≠ y) → PathSources f as_
  | [], _, h, _ => by rw [stateBinds] at h; cases h; exact .nil
  | ((target, x, binder), i) :: rest, _, h, apart => by
    rw [stateBinds] at h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
    dsimp only at h
    obtain ⟨more, tail, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    refine PathSources.append ?_ (state_sources rest _ tail fun t ht => apart t (List.mem_cons_of_mem _ ht))
    refine .prepend (fun _ _ h => by cases h) (PathSources.append (as := [_]) (bs := [_])
      (.away ?_) (.short (fun _ _ h => by cases h)))
    intro _ _ hit y param eq
    cases hit
    exact apart _ List.mem_cons_self y param (StateProof.referentName_inj eq)

theorem guard_sources {prm : RowParams} {src : Source} {consts} {pt : SourcePt}
    (reads : StateReading src prm sp consts) (hf : f ∈ src.fns) (entry : pt.phase = 0) {s : Tree}
    (hs : stmtAt f.body pt.pos = some s) (is : s.stmt.prod = "atomic_stmt")
    {b bs} (bound : atomicBindings s.stmt pt.pos = b :: bs) :
    EvaluationSources f (guardReadsAt sp f pt.pos s.stmt (RootTypes.scopeReads prm sp src f pt.pos)) := by
  have nonempty : (atomicTargets s.stmt).isEmpty = false := by
    refine Bool.eq_false_iff.2 fun empty => ?_
    rw [atomicBindings, List.isEmpty_iff.1 empty] at bound
    cases bound
  apply evaluation_row reads hf (pt := { pt with caller := none }) (tree := s.stmt) (n := s.stmt.tokens.length * 4 + 8)
    (pos := pt.pos ++ [0, 0]) (w := id)
  rw [rowReads, hs]
  apply List.mem_cons_of_mem
  apply List.mem_append_right
  have entry : ({ pt with caller := none } : SourcePt).sourcePhase = 0 := entry
  simp only [guardRead_entry entry is nonempty, guardedReads_entry entry]
  exact List.mem_cons_self

end Kernel.LedAlike
