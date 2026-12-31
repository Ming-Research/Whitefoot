module

public import Whitefoot.DescribeProof.KnownReferents.AtomicSyntax
public import Whitefoot.DescribeProof.KnownReferents.Atomic

/-!
# The preheader of a counted loop and the opening of an atomic block (part L8, #2193)

Neither statement moves a part. Bounds and handles are evaluated in
the original scope. The guard uses the bindings just declared.
-/

@[expose] public section


namespace Kernel.DescribeProof.KnownReferents

open RootTypes (Own Back stmt_derived root_of found_prod noMove written_none scopeReads)

variable {σ : StateSetting} {src : Source} {prm : RowParams} {sp : SourceStateParams σ}
  {consts : List (String × Owned)} {f : SourceFn} {q : SPos} {m : PartMove} {rd : ActReads σ}
  {s s0 fb g a : Tree} {x : String} {fuel : Nat} {acts : List (Act σ)} {tag : Nat → String → String}

theorem handle_walks {inner : List (String × String)} {F : Fixes} {A : Tree → Prop} (I : Inputs F rd A) :
    ∀ l : List (Tree × Nat), (∀ t ∈ l, PathInput F rd A true t.1) →
      ∀ as_, handleReads inner rd fuel tag l = some as_ → Walks F as_
  | [], _, _, h => by rw [handleReads] at h; cases h; exact .nil
  | (t, i) :: rest, all, _, h => by
    rw [handleReads] at h
    obtain ⟨⟨_, _⟩, made, h⟩ := Option.bind_eq_some_iff.1 h
    dsimp only at h
    split at h
    · obtain ⟨_, hr, restRead⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨_, tail, eq⟩ := Option.bind_eq_some_iff.mp restRead
      cases eq
      have w := (evaluations I fuel).place _ _ (all _ List.mem_cons_self) _ made
      exact w.1.append (.calm (reading_calm _ _ _ hr)
        (handle_walks I rest (fun y hy => all y (List.mem_cons_of_mem _ hy)) _ tail))
    · cases h

variable (reads : StateReading src prm sp consts) (hf : f ∈ src.fns)
  (hs : stmtAt f.body q = some s0)
include reads hf hs

theorem counted_clear (b : Back s0 m s) (is : s.prod = "for_stmt") (one : bindsIn s 0 = [x]) :
    ¬(sourceFixes (prm.storage src) sp f).Whole (binderName x (q ++ [0])) := by
  have eq := (RootTypes.same_back b (.inl is)).2
  have original := b.prod.symm.trans is
  apply no_counted reads hf hs original
  rw [← one, ← eq]
  unfold bindsIn
  dsimp only
  rw [RootTypes.stmt_same (s := s0.stmt) (by rw [original]; decide)]

theorem counted_atom (b : Back s0 m s) (is : s.prod = "for_stmt")
    (found : s.kids.find? (·.prod == "for_binding") = some fb) (mem : a ∈ fb.kids.filter (·.prod == "atom")) :
    Operand f q m a := by
  obtain ⟨same, eq⟩ := RootTypes.same_back b (.inl is)
  have original := b.prod.symm.trans is
  have found0 : s0.stmt.kids.find? (·.prod == "for_binding") = some fb := by rw [eq]; exact found
  have R := root_of (stmt_derived reads hf hs)
  have own : Own s0.stmt fb := by
    refine RootTypes.own_child R.small (Own.self (t := s0.stmt) (by rw [original]; decide))
      (List.mem_of_find?_eq_some found0) (by rw [found_prod found0]; decide) ?_
    unfold Listed.nestedIn
    rw [found_prod found0, original] <;> rfl
  obtain ⟨inside, atom⟩ := List.mem_filter.1 mem
  have kind := eq_of_beq atom
  refine .atom kind ?_
  rw [same]
  exact stmt_seen reads hf hs (by rw [original]; decide) (by rw [original]; decide)
    (own.kid R inside (by rw [kind]; decide))

theorem atomic_handles {inner : List (String × String)} (is : s0.stmt.prod = "atomic_stmt")
    (made : handleReads inner (scopeReads prm sp src f q) fuel tag ((atomicTargets s0.stmt).map (·.2)).zipIdx = some acts) :
    Walks (sourceFixes (prm.storage src) sp f) acts := by
  have names := scope_names reads hf q
  refine handle_walks (source_inputs reads hf names) _ ?_ _ made
  intro t ht
  obtain ⟨seen, kind⟩ := handle_seen reads hf hs is (zipped_mem ht)
  exact read_input reads hf names (by rw [written_none rfl]; exact seen) (by rw [written_none rfl]; exact kind)

theorem atomic_guard (is : s0.stmt.prod = "atomic_stmt") (guard_ : atomicGuard? s0.stmt = some g)
    {name v : String}
    (made : exprActs prm sp src (guardReadsAt sp f q s0.stmt (scopeReads prm sp src f q)) σ.truth fuel name g =
      some (acts, v)) : Walks (sourceFixes (prm.storage src) sp f) acts := by
  have names := guard_names reads hf hs is (scope_names reads hf q) rfl
  obtain ⟨seen, kind⟩ := guard_seen reads hf hs is guard_
  have args : Args (Operand f (q ++ [0, 0]) noMove) g :=
    seen_args .nil (by rw [written_none rfl]; exact seen) kind
  exact expr_walks (source_inputs reads hf names) args made

omit hs in
theorem close_states (formal : FormalRoots sp f) (s : Tree) (q : SPos) :
    Walks (sourceFixes (prm.storage src) sp f) ((atomicBindings s q).map fun b => Act.leave (σ := σ) (referentName b.2)) := by
  refine walks_all fun a ha => ?_
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
  obtain ⟨_, _, rfl⟩ := List.mem_map.1 hb
  exact state_leave reads hf formal _ _

end Kernel.DescribeProof.KnownReferents
