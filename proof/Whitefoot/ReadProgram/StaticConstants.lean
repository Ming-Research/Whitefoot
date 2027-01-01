module

public import Whitefoot.ReadProgram.Constants
public import Whitefoot.TypeProof.InitializerValues

/-! # Static storage of the values the reader installs [CONST-2] -/

@[expose] public section

namespace Kernel.ReadProgram.StaticConstants

open L3

private def Static (v : Owned) : Prop := v.handles = [] ∧ v.allocations = 0

private def StaticEnv (env : ConstEnv) : Prop := ∀ e ∈ env, Static e.2.2

private theorem parts {vs : List Owned} (all : ∀ v ∈ vs, Static v) :
    (Kernel.Parts.ofList (vs.map some)).handles = [] ∧
    (Kernel.Parts.ofList (vs.map some)).allocations = 0 := by
  induction vs with
  | nil => exact ⟨rfl, rfl⟩
  | cons v vs ih =>
    obtain ⟨first, more⟩ := List.forall_mem_cons.mp all
    obtain ⟨hs, n⟩ := ih more
    simp [Kernel.Parts.ofList, Kernel.Parts.handles, Kernel.Parts.allocations, first.1, first.2, hs, n]

private theorem array {vs : List Owned} (all : ∀ v ∈ vs, Static v) : Static (.fullArray vs) := by
  obtain ⟨hs, n⟩ := parts all
  simp [Static, Owned.fullArray, Owned.arrayParts, Owned.handles, Owned.allocations,
    Kernel.Parts.handles, Kernel.Parts.allocations, u64V, hs, n]

private theorem aggregate {vs : List Owned} {tag : Nat} (all : ∀ v ∈ vs, Static v) :
    Static (.agg false tag (Kernel.Parts.ofList (vs.map some))) := by
  obtain ⟨hs, n⟩ := parts all
  simp [Static, Owned.handles, Owned.allocations, hs, n]

variable {inv : Inventory} {env : ConstEnv} {t : Ty} {v : Owned}

private def Sound (inv : Inventory) (env : ConstEnv) (c : CValue) : Prop :=
  ∀ t v, evalCV inv env c t = .ok v → Static v

private theorem elements {cs : List CValue} {vs : List Owned} (ih : ∀ c ∈ cs, Sound inv env c)
    (ok : evalList inv env cs t = .ok vs) :
    ∀ v ∈ vs, Static v := by
  induction cs generalizing vs with
  | nil =>
    rw [evalList] at ok
    cases ok
    simp
  | cons c cs rest =>
    rw [evalList] at ok
    cases head : evalCV inv env c t <;> rw [head] at ok <;> try contradiction
    cases tail : evalList inv env cs t <;> rw [tail] at ok <;> try contradiction
    cases ok
    obtain ⟨hc, hcs⟩ := List.forall_mem_cons.mp ih
    exact List.forall_mem_cons.mpr ⟨hc _ _ head, rest hcs tail⟩

private theorem fields {cs : List CValue} {ts : List Ty} {vs : List Owned} {fault : CFault}
    (ih : ∀ c ∈ cs, Sound inv env c)
    (ok : evalFields inv env cs ts fault = .ok vs) :
    ∀ v ∈ vs, Static v := by
  induction cs generalizing ts vs with
  | nil =>
    cases ts <;> rw [evalFields] at ok <;> cases ok
    simp
  | cons c cs rest =>
    cases ts with
    | nil => simp [evalFields] at ok
    | cons t ts =>
      rw [evalFields] at ok
      cases head : evalCV inv env c t <;> rw [head] at ok <;> try contradiction
      cases tail : evalFields inv env cs ts fault <;> rw [tail] at ok <;> try contradiction
      cases ok
      obtain ⟨hc, hcs⟩ := List.forall_mem_cons.mp ih
      exact List.forall_mem_cons.mpr ⟨hc _ _ head, rest hcs tail⟩

private theorem mapped {xs : Except CFault (List Owned)} {g : List Owned → Owned}
    (ok : xs.map g = .ok v) : ∃ vs, xs = .ok vs ∧ v = g vs := by
  cases xs with
  | error => contradiction
  | ok vs => cases ok; exact ⟨vs, rfl, rfl⟩

private theorem eval (seed : StaticEnv env) (c : CValue) : Sound inv env c := by
  refine @CValue.rec (Sound inv env) (fun cs => ∀ x ∈ cs, Sound inv env x)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ c
  · intro n suffix t v ok
    cases t <;> rw [evalCV] at ok <;> try contradiction
    split at ok <;> cases ok
    exact ⟨rfl, rfl⟩
  · intro text bits t v ok
    cases t <;> rw [evalCV] at ok <;> try contradiction
    split at ok <;> try contradiction
    rename_i x val
    split at ok <;> try contradiction
    cases ok
    obtain ⟨shape, _, found⟩ := Option.bind_eq_some_iff.mp val
    unfold floatLiteralValue? at found
    split at found <;> try contradiction
    split at found <;> cases found <;> exact ⟨rfl, rfl⟩
  · intro t v ok
    cases t <;> rw [evalCV] at ok <;> cases ok
    exact ⟨rfl, rfl⟩
  · intro text t v ok
    simp only [evalCV] at ok
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    cases ok
    apply array
    intro w mem
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp mem
    exact ⟨rfl, rfl⟩
  · intro name t v ok
    rw [evalCV] at ok
    split at ok <;> try contradiction
    rename_i key ty x get
    split at ok <;> try contradiction
    cases ok
    exact seed _ (List.mem_of_find?_eq_some get)
  · intro items ih t v ok
    rw [evalCV] at ok
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    obtain ⟨vs, done, rfl⟩ := mapped ok
    exact array (elements ih done)
  · intro names values _ t v ok
    simp [evalCV] at ok
  · intro ty variant names values ih t v ok
    simp only [evalCV] at ok
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    · split at ok <;> try contradiction
      obtain ⟨vs, done, rfl⟩ := mapped ok
      exact aggregate (fields ih done)
    · split at ok <;> try contradiction
      split at ok <;> try contradiction
      obtain ⟨vs, done, rfl⟩ := mapped ok
      exact aggregate (fields ih done)
  · intro x h
    contradiction
  · intro x xs first rest
    exact List.forall_mem_cons.mpr ⟨first, rest⟩

private theorem evaluate (seed : StaticEnv env) {items : List ConstItem} :
    StaticEnv (evalConsts inv env items) := by
  unfold evalConsts
  apply Resolution.preserveConstEnv seed
  intro e _ _ start
  apply Resolution.preserveConstEnv start
  intro current c _ typed
  split
  · exact typed
  split
  · split
    · rename_i v ok
      intro x hx
      rcases List.mem_append.mp hx with prev | last
      · exact typed _ prev
      · obtain rfl := List.mem_singleton.mp last
        exact eval typed c.value _ _ ok
    · exact typed
  · exact typed

private theorem visible {pr : Modules.Params} {l3 : L3Params} {p : Modules.Program}
    {m : Modules.ModId} {ds : List (Modules.FileId × Modules.DeclView)}
    {other : Modules.ModId → ConstEnv} (seed : ∀ n, StaticEnv (other n)) :
    StaticEnv (constProgramWith pr l3 p m ds other).visible := by
  intro entry mem
  obtain ⟨⟨_, _, r⟩, _, value⟩ := List.mem_filterMap.mp mem
  dsimp only at value
  split at value <;> try contradiction
  rename_i n k target cls get
  split at value <;> try contradiction
  obtain ⟨⟨key, ty, w⟩, found, rfl⟩ := Option.map_eq_some_iff.mp value
  exact seed n (key, ty, w) (List.mem_of_find?_eq_some found)

private theorem interfaces (pr : Modules.Params) (l3 : L3Params) (p : Modules.Program)
    (inv : Inventory) (depth : Nat) : ∀ n, StaticEnv (interfaceConstEnv pr l3 p inv depth n) := by
  induction depth with
  | zero => intro n x h; cases h
  | succ d ih =>
    intro n
    rw [interfaceConstEnv]
    exact evaluate (visible ih)

private theorem named (b : Parts) (m : Modules.ModId) : ∀ c ∈ namedConstants b m, Static c.value := by
  intro c mem
  obtain ⟨⟨x, ty, w⟩, he, found⟩ := List.mem_filterMap.mp mem
  dsimp only at found
  split at found <;> try contradiction
  cases found
  have seed := interfaces b.given.modules b.given.types b.raw b.inv (interfaceDepth b.raw)
  exact evaluate (visible seed) (x, ty, w) he

private theorem parameter (b : Parts) (i : Modules.Inst) : ∀ c ∈ parameterConstants b i, Static c.value := by
  intro c mem
  unfold parameterConstants at mem
  split at mem <;> try contradiction
  split at mem <;> try contradiction
  obtain ⟨⟨x, arg⟩, _, found⟩ := List.mem_filterMap.mp mem
  cases arg <;> simp only at found <;> try contradiction
  obtain ⟨ty, _, value⟩ := Option.bind_eq_some_iff.mp found
  cases ty <;> cases value
  exact ⟨rfl, rfl⟩

theorem staticValues (b : Parts) :
    (constantsOf b).all (fun c => !c.value.releaseWork) = true := by
  apply List.all_eq_true.mpr
  intro c mem
  unfold constantsOf at mem
  have h : Static c.value := by
    rcases List.mem_append.mp mem with left | right
    · split at left <;> try contradiction
      obtain ⟨m, _, hm⟩ := List.mem_flatMap.mp left
      exact named b m c hm
    · obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp right
      exact parameter b i c hi
  simp [Owned.releaseWork, h.1, h.2]

#print axioms staticValues

end Kernel.ReadProgram.StaticConstants
