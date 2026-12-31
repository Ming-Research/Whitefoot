module

public import Whitefoot.DescribeProof.KnownReferents.Atomic

/-!
# What can leave scope on an edge (part L8, #2193)

Only a local name can leave. The roots before each statement include all
parameters and no referent root. This also holds at a join site, where
`siteScope` uses the scope at the join rather than at the starting call.
The edge from phase 5 to 6 keeps the very same scope.
-/

@[expose] public section


namespace Kernel.DescribeProof.KnownReferents

variable {σ : StateSetting} {src : Source} {prm : RowParams} {sp : SourceStateParams σ}
  {consts : List (String × Owned)} {f : SourceFn} {q : SPos} {r : String} {ph : Nat}

def Local (r : String) : Prop := ∃ x q, r = binderName x q

def Locals (l : List String) : Prop := ∀ r ∈ l, Local r

theorem bound_locals (s : Tree) (k : Nat) (pos : SPos) : Locals ((boundIn s k pos).map (·.2)) := by
  intro r hr
  obtain ⟨_, h, rfl⟩ := List.mem_map.1 hr
  obtain ⟨x, _, rfl⟩ := List.mem_map.1 h
  exact ⟨x, pos, rfl⟩

theorem capture_locals (pos : SPos) : Locals (countedCaptures pos) := by
  intro r hr
  rcases List.mem_cons.1 hr with rfl | hr
  · exact ⟨"#upper", pos, rfl⟩
  · cases List.mem_singleton.1 hr
    exact ⟨"#lower", pos, rfl⟩

theorem after_locals (names : List String) (pos : SPos) : Locals (names.map (binderName · pos)) := by
  intro r hr
  obtain ⟨x, _, rfl⟩ := List.mem_map.1 hr
  exact ⟨x, pos, rfl⟩

section Nonlocal

variable (outer : ¬Local r)
include outer

theorem skip_locals {l : List String} (h : Locals l) (rest : List String) : r ∈ l ++ rest ↔ r ∈ rest :=
  List.mem_append.trans (or_iff_right fun mem => outer (h r mem))

theorem before_params (b : SPos) (i : Nat) : ∀ ss j env,
    r ∈ (letsBefore ss b j i env).map (·.2) ↔ r ∈ env.map (·.2)
  | [], _, _ => Iff.rfl
  | s :: ss, j, env => by
    rw [letsBefore]
    split
    · rw [before_params b i ss, List.map_append, List.map_map]
      exact skip_locals outer (after_locals _ _) _
    · rfl

theorem in_params (keeps : Tree → SPos → List (String × String))
    (local_ : ∀ s p, Locals ((keeps s p).map (·.2))) : ∀ pos ss b env,
    r ∈ (scopeIn keeps ss b pos env).map (·.2) ↔ r ∈ env.map (·.2)
  | [], _, _, _ => Iff.rfl
  | [i], _, _, _ => before_params outer _ i _ _ _
  | i :: k :: rest, ss, b, env => by
    rw [scopeIn]
    dsimp only
    split
    · next s _ =>
      have step : r ∈ ((boundIn s k (b ++ [i, k]) ++
          (keeps s (b ++ [i]) ++ letsBefore ss b 0 i env)).map (·.2)) ↔ r ∈ env.map (·.2) := by
        rw [List.map_append, List.map_append, skip_locals outer (bound_locals _ _ _),
          skip_locals outer (local_ _ _), before_params outer]
      split
      · exact (in_params keeps local_ rest _ _ _).trans step
      · exact step
    · exact before_params outer _ _ _ _ _

theorem before_iff (f : SourceFn) (q : SPos) : r ∈ rootsBefore f q ↔ r ∈ f.params := by
  unfold rootsBefore
  dsimp only
  refine (in_params outer _ ?_ q f.body [] _).trans ?_
  · intro s p
    split
    · rw [List.map_map]
      simpa [Function.comp_def] using capture_locals p
    · exact fun _ h => by cases h
  · simp

theorem point_iff (f : SourceFn) (q : SPos) (ph : Nat) : r ∈ scopeOfPoint f q ph ↔ r ∈ f.params := by
  unfold scopeOfPoint
  dsimp only
  refine (skip_locals outer ?_ _).trans (before_iff outer f q)
  split
  · split
    · exact fun x hx => (List.mem_append.1 hx).elim (bound_locals _ _ _ x) (capture_locals _ x)
    · split
      · exact bound_locals _ _ _
      · exact after_locals _ _
  · exact fun _ h => by cases h

theorem site_iff (f : SourceFn) (q : SPos) (x : String) :
    r ∈ siteScope f q x ↔ r ∈ f.params ∧ (blockAt f.body q.dropLast).isSome = true := by
  unfold siteScope
  dsimp only
  split
  · next h => simp [h]
  · next ss h =>
    split
    · simp [before_iff outer, h]
    · simp [point_iff outer, h]

theorem scope_only (f : SourceFn) (q : SPos) (ph : Nat) :
    r ∈ pointScopeBy posInfo f q ph → r ∈ f.params := by
  have site : ∀ p i, posInfo f p = some i → r ∈ i.site → r ∈ f.params := by
    intro p i h
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 h
    dsimp only
    split
    · exact fun mem => ((site_iff outer _ _ _).1 mem).1
    · exact fun mem => by cases mem
  have here : ∀ p i, posInfo f p = some i → r ∈ i.here → r ∈ f.params := by
    intro p i h
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 h
    exact (point_iff outer f p 0).1
  have header : ∀ p i, posInfo f p = some i → r ∈ i.header → r ∈ f.params := by
    intro p i h
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 h
    exact (point_iff outer f p 2).1
  unfold pointScopeBy
  dsimp only
  repeat' split
  all_goals first
    | exact (point_iff outer _ _ _).1
    | exact site _ _ (by assumption)
    | exact here _ _ (by assumption)
    | exact header _ _ (by assumption)
    | (rw [skip_locals outer (bound_locals _ _ _)]
       exact fun mem => here _ _ (by assumption) (List.mem_of_mem_drop mem))

end Nonlocal

/-- Phases 5 and 6 read the scope of the join site. -/
def AtSite (f : SourceFn) (q : SPos) (ph : Nat) : Prop :=
  ph = 5 ∨ ph = 6 → ∀ s, stmtAt f.body q = some s →
    (spawnBinding? s).isSome = true ∧ (blockAt f.body q.dropLast).isSome = true

variable (reads : StateReading src prm sp consts) (hf : f ∈ src.fns)
include reads hf

theorem param_scope (param : r ∈ f.params) (site : AtSite f q ph) : r ∈ pointScopeBy posInfo f q ph := by
  have outer : ¬Local r := fun ⟨x, p, e⟩ => RootTypes.param_binder reads hf param x p e
  have point := fun p k => (point_iff outer f p k).2 param
  have here : ∀ p i, posInfo f p = some i → r ∈ i.here ∧ r ∈ i.header := by
    intro p i h
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 h
    exact ⟨point p 0, point p 2⟩
  unfold pointScopeBy
  split
  · split
    · next i h =>
      split
      · exact (here q i h).2
      · apply List.mem_append_right
        split
        · obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.1 h
          have self := RootTypes.stmt_same (RootTypes.stmt_bare_at reads hf hs)
          change r ∈ (scopeOfPoint f q 0).drop (bindsAfter s.stmt).length
          have same : bindsAfter s.stmt = bindsAfter s := by unfold bindsAfter; rw [self]
          rw [same, scopeOfPoint]
          simp only [hs, show ¬ (0 : Nat) ≥ 2 by decide, decide_false, Bool.and_false, Bool.false_eq_true, ite_false]
          rw [List.drop_left' (by simp)]
          exact (before_iff outer f q).2 param
        · exact (here q i h).1
    · exact point _ _
  · split
    · next a _ =>
      dsimp only
      split
      · next i h =>
        split
        · exact (here a i h).2
        · exact (here a i h).1
      · exact point _ _
    · split
      · next i h =>
        split
        · next join =>
          obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.1 h
          obtain ⟨spawn, block⟩ := site (by simpa using join) s hs
          obtain ⟨⟨x, ck⟩, found⟩ := Option.isSome_iff_exists.1 spawn
          have self := RootTypes.stmt_same (RootTypes.stmt_bare_at reads hf hs)
          have hit : spawnBinding? s.stmt = some (x, ck) := by
            unfold spawnBinding? at found ⊢
            rw [self]
            exact found
          dsimp only
          rw [hit]
          exact (site_iff outer _ _ _).2 ⟨param, block⟩
        · split
          · exact (here q i h).2
          · exact (here q i h).1
      · exact point _ _

/-- No parameter leaves on the way to a point, including the phase-zero
arrival where a statement's own bindings are still absent. -/
theorem leaving_local {from_ : SPos} {phase : Nat} {est : List String} (local_ : Locals est)
    (site : AtSite f q ph ∨ (from_ = q ∧ phase = 5 ∧ ph = 6)) :
    Locals (leavingRootsBy posInfo f from_ phase q ph est) := by
  intro root h
  by_cases loc : Local root
  · exact loc
  unfold leavingRootsBy at h
  dsimp only at h
  obtain ⟨mem, out⟩ := List.mem_filter.1 h
  have present : root ∈ pointScopeBy posInfo f from_ phase := by
    split at mem
    · exact absurd (local_ _ mem) loc
    · rcases List.mem_append.1 mem with mem | mem
      · exact absurd (local_ _ mem) loc
      repeat' split at mem
      all_goals first
        | exact mem
        | exact List.mem_of_mem_drop mem
        | (rcases List.mem_append.1 mem with mem | mem
           · exact (List.takeWhile_sublist _).subset mem
           · rcases List.mem_cons.1 mem with eq | mem
             · exact False.elim (loc ⟨_, _, eq⟩)
             · exact List.mem_of_mem_drop mem)
  have param := scope_only loc f from_ phase present
  rw [Bool.not_eq_true'] at out
  apply False.elim
  refine Bool.noConfusion (out.symm.trans (List.contains_iff_mem.2 ?_))
  split
  · split
    · next i hi =>
      obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 hi
      refine List.mem_filter.2 ⟨(point_iff loc _ _ _).2 param, ?_⟩
      have ne : ∀ xs : List String, root ∉ xs.map (binderName · q) := fun xs mem => loc (after_locals xs q _ mem)
      rw [Bool.not_eq_true']
      exact Bool.eq_false_iff.2 fun mem => ne _ (List.contains_iff_mem.1 mem)
    · exact (before_iff loc _ _).2 param
  · rcases site with site | ⟨rfl, rfl, rfl⟩
    · exact param_scope reads hf param site
    · cases info : posInfo f from_ with
      | none => simpa [pointScopeBy, info, leavePhase] using (point_iff loc f from_ 6).2 param
      | some i => simpa [pointScopeBy, info, leavePhase] using present

/-- What a return releases is a binding, not what a parameter refers to. -/
theorem return_apart (s : Tree) (pos : SPos) (phase : Nat) :
    ∀ r ∈ returnScope posInfo f s pos phase [], ∀ y, r ≠ referentName y := by
  intro r h y
  have mem : r ∈ pointScopeBy posInfo f pos phase := (List.mem_filter.1 h).1
  by_cases loc : Local r
  · obtain ⟨x, p, rfl⟩ := loc
    exact RootTypes.binder_no_referent x y p
  · exact RootTypes.binding_no_referent reads hf (List.mem_append_left _ (scope_only loc f pos phase mem)) y

theorem leaves_walk (formal : FormalRoots sp f) {l : List String} (h : Locals l) :
    Walks (sourceFixes (prm.storage src) sp f) (l.map (Act.leave (σ := σ))) := by
  apply walks_all
  intro a ha
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 ha
  obtain ⟨x, p, rfl⟩ := h r hr
  exact local_leave reads hf formal x p

end Kernel.DescribeProof.KnownReferents
