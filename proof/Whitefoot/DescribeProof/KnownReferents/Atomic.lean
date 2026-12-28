import Whitefoot.DescribeProof.KnownReferents.Source

/-!
# An atomic statement's bindings (part L8, #2193)

The statement reads its handles before binding any reference. Each binding
then has its own state root, which no parameter names, and its own index in
the statement. The index gives the version name on every visit.
-/

namespace Kernel.DescribeProof.KnownReferents

open StateProof

variable {σ : StateSetting} {src : Source} {prm : RowParams} {sp : SourceStateParams σ}
  {consts : List (String × Owned)} {f : SourceFn} {q : SPos} {s : Tree} {x : String}

/-- All the roots that have a formal capture are referents of parameters. -/
def FormalRoots (sp : SourceStateParams σ) (f : SourceFn) : Prop :=
  ∀ e ∈ (sourceFixes sp f).known, e.2.parameter ∈ f.params ∧ e.1 = referentName e.2.parameter ∧ e.2.params = f.params

theorem local_keys {α β : Type} {g : α → List β} {a : α} :
    ∀ {l : List α}, (l.flatMap g).Nodup → a ∈ l → (g a).Nodup
  | [], _, h => by cases h
  | b :: bs, keys, h => by
    rw [List.flatMap_cons, List.nodup_append] at keys
    rcases List.mem_cons.1 h with rfl | h
    · exact keys.1
    · exact local_keys keys.2.1 h

theorem atomic_index : ∀ {l : List String} {i : Nat}, l.Nodup → l[i]? = some x → l.idxOf x = i
  | [], _, _, h => by simp at h
  | a :: l, 0, _, h => by
    have eq : a = x := by simpa using h
    subst a
    simp
  | a :: l, i + 1, nd, h => by
    have h : l[i]? = some x := by simpa using h
    have ne : a ≠ x := fun eq => (List.nodup_cons.1 nd).1 (eq ▸ List.mem_of_getElem? h)
    rw [List.idxOf_cons, beq_eq_false_iff_ne.2 ne, ite_eq_right Bool.false_ne_true,
      atomic_index (List.nodup_cons.1 nd).2 h]

/-- The names of an atomic statement's bindings are in the order of its targets. -/
private theorem target_names (is : s.stmt.prod = "atomic_stmt") : bindsIn s 0 = (atomicTargets s.stmt).map (·.1) := by
  unfold bindsIn
  dsimp only
  rw [is]
  rfl

/-- An atomic statement's bindings have names of their own. -/
theorem atomic_names (keys : (bindingRoots f).Nodup) (hs : stmtAt f.body q = some s)
    (is : s.stmt.prod = "atomic_stmt") :
    ((atomicTargets s.stmt).map fun t => binderName t.1 (q ++ [0])).Nodup := by
  have blocks : 0 < (blocksOf s).length := by simp [blocksOf, valueForm?, formBlocks, is]
  unfold bindingRoots at keys
  have here := local_keys (List.nodup_append.1 keys).2.1 (mem_bodyPositions hs)
  simp only [hs] at here
  have nd := local_keys (List.nodup_append.1 (List.nodup_append.1 here).1).2.1 (List.mem_range.2 blocks)
  change ((bindsIn s 0).map fun x => binderName x (q ++ [0])).Nodup at nd
  rw [target_names is, List.map_map] at nd
  exact nd

theorem atomic_version (keys : (bindingRoots f).Nodup) (hs : stmtAt f.body q = some s)
    (is : s.stmt.prod = "atomic_stmt") {y : Tree × String × String} {i : Nat}
    (mem : (y, i) ∈ (((atomicTargets s.stmt).map (·.2)).zip (atomicBindings s.stmt q)).zipIdx) :
    AtStmt f y.2.2 q ∧ Version f y.2.2 (atomicTag q i "binding") := by
  have blocks : 0 < (blocksOf s).length := by simp [blocksOf, valueForm?, formBlocks, is]
  have binding := RootTypes.bound_target (zipped_mem mem)
  have names := target_names is
  have site : AtStmt f y.2.2 q :=
    ⟨s, y.2.1, hs, .inr ⟨0, blocks, by rw [names]; exact List.mem_map.2 ⟨_, binding.1, rfl⟩, binding.2⟩⟩
  refine ⟨site, .inr ⟨q, s, site, hs, ?_⟩⟩
  have nd : ((bindsIn s 0).map (binderName · (q ++ [0]))).Nodup := by
    rw [names, List.map_map]
    exact atomic_names keys hs is
  have got : ((bindsIn s 0).map (binderName · (q ++ [0])))[i]? = some y.2.2 := by
    have pair := List.mk_mem_zipIdx_iff_getElem?.1 mem
    have projected := congrArg (Option.map (fun a : Tree × String × String => a.2.2)) pair
    rw [names, List.map_map]
    unfold atomicBindings at projected
    rw [List.zip_map', List.getElem?_map, Option.map_map] at projected
    rw [List.getElem?_map]
    exact projected
  rw [atomic_index nd got, is, beq_self_eq_true, ite_eq_left rfl]

variable (reads : StateReading src prm sp consts) (hf : f ∈ src.fns) (formal : FormalRoots sp f)
include reads hf formal

theorem state_apart (x : String) (p : SPos) :
    ∀ e ∈ (sourceFixes sp f).known, e.1 ≠ referentName (binderName x p) := by
  intro e he eq
  obtain ⟨param, is, _⟩ := formal e he
  exact RootTypes.param_binder reads hf param x p (referentName_inj (is.symm.trans eq))

theorem local_leave (x : String) (p : SPos) : Calm (sourceFixes sp f) (Act.leave (σ := σ) (binderName x p)) := by
  refine ⟨fun pass => RootTypes.param_binder reads hf pass.1 x p rfl, fun e he eq => ?_, ?_⟩
  · exact RootTypes.binder_no_referent x _ p (eq.symm.trans (formal e he).2.1)
  · intro e he mem
    obtain ⟨param, _, params⟩ := formal e he
    rw [params] at mem
    exact RootTypes.param_binder reads hf (List.mem_cons.1 mem |>.elim (fun eq => eq.symm ▸ param) id) x p rfl

theorem state_leave (x : String) (p : SPos) :
    Calm (sourceFixes sp f) (Act.leave (σ := σ) (referentName (binderName x p))) := by
  refine ⟨fun pass => ?_, state_apart reads hf formal x p, ?_⟩
  · exact RootTypes.binding_no_referent reads hf (List.mem_append_left _ pass.1) _ rfl
  · intro e he mem
    obtain ⟨param, _, params⟩ := formal e he
    rw [params] at mem
    have root : referentName (binderName x p) ∈ f.params :=
      (List.mem_cons.1 mem).elim (fun eq => eq.symm ▸ param) id
    exact RootTypes.binding_no_referent reads hf (List.mem_append_left _ root) _ rfl

theorem state_capture (x : String) (p : SPos) :
    (sourceFixes sp f).capture (referentName (binderName x p)) = .plain := by
  unfold Fixes.capture
  cases h : (sourceFixes sp f).known.lookup (referentName (binderName x p)) with
  | none => rfl
  | some d => exact absurd rfl (state_apart reads hf formal x p _ (mem_of_lookup _ h))

/-- A state and the reference to it are introduced together. -/
theorem atomic_binds {rd : ActReads σ} (hs : stmtAt f.body q = some s) (is : s.stmt.prod = "atomic_stmt") :
    ∀ (l : List ((Tree × String × String) × Nat)) {acts : List (Act σ)},
      stateBinds sp rd (atomicTag q) l = some acts →
      (∀ y ∈ l, y ∈ (((atomicTargets s.stmt).map (·.2)).zip (atomicBindings s.stmt q)).zipIdx) →
      Walks (sourceFixes sp f) acts
  | [], _, h, _ => by
    rw [stateBinds] at h
    cases h
    exact .nil
  | ((target, x, binder), i) :: rest, _, h, all => by
    rw [stateBinds] at h
    obtain ⟨hty, _, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨sty, _, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨rty, _, h⟩ := Option.bind_eq_some_iff.1 h
    dsimp only at h
    obtain ⟨more, hr, h⟩ := Option.bind_eq_some_iff.1 h
    obtain rfl := Option.some.inj h
    have mem := all _ List.mem_cons_self
    obtain ⟨site, version⟩ := atomic_version (reads.keys f hf) hs is mem
    have eq : binder = binderName x (q ++ [0]) := (RootTypes.bound_target (zipped_mem mem)).2
    subst binder
    have later := atomic_binds hs is rest hr (fun y hy => all y (List.mem_cons_of_mem _ hy))
    refine .calm ⟨no_referent reads hf _, state_apart reads hf formal _ _⟩
      (.pair (no_referent reads hf _) ⟨_, _, _, _, rfl, fun _ _ => version,
        .inl ⟨_, _, rfl, state_capture reads hf formal _ _, ?_⟩⟩ later)
    intro R point
    rcases Points.localOrigin reads hf point site hs with ⟨_, eq⟩ | ⟨_, ⟨bad, _⟩, _⟩
    · exact eq
    · rw [is] at bad
      exact absurd bad (by decide)

end Kernel.DescribeProof.KnownReferents
