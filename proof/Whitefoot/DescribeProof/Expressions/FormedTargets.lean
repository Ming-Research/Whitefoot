module

public import Whitefoot.DescribeProof.Expressions.FoundForms
public import Whitefoot.DescribeProof.Expressions.ReadRoutes
public import Whitefoot.StateProof.EntriesWord

/-!
# What a reference to a part takes of the selected target (part L8, #2226)

A reference formed below what another refers to is computed from the target
the other selects (`refPart_taken`). Two facts of that target are asked for.

- `selected_projection`: it records the reference its root's paths are selected
  through. A run a parameter was passed whole is the one that need not.
- `formed_part_keys`: the key sets `partKeys` reads from it are those of the other
  reference. The other's value was given by the target, or handed on by a copy
  or a join from a value that was, so its key sets are the ones of the
  reference the target's path was selected through, or of the run an element
  or a length was taken of (`target_keys`).

Neither asks where the acts that found the place end, what act forms the
reference, or what the new reference is named.
-/

@[expose] public section


namespace Kernel

namespace FormsProof

open StateProof StateProof.Growing

variable {σ : StateSetting}

/-- A target that is no run's records the projection its root has. `known` is
what `Fixed.proj` says of a selected target. -/
theorem selected_projection {st : State σ} {t : RefTarget}
    (known : ((∃ m, t.capture = .formal m) ∧ t.path = [] ∧ (st.projectionOf t.root).isSome = true) ∨
      t.projection = st.projectionOf t.root)
    (one : t.capture.isRun = false) : t.projection = st.projectionOf t.root := by
  refine known.resolve_left ?_
  rintro ⟨⟨m, formal⟩, _⟩
  rw [formal] at one
  cases one

/-- The key sets of `h` are those of what the target's own path is selected
through: the reference its root records, or the run an element or a length was
taken of. -/
structure KeysThrough (memo : List (String × Option Held)) (t : RefTarget) (h : Held) : Prop where
  plain : t.capture = .plain → ∀ c, t.projection = some c →
    ((contentIn memo c).map Held.selectors).getD [] = h.selectors
  element : ∀ run below, t.capture = .element run below →
    ((contentIn memo run).map Held.selectors).getD [] = h.selectors

theorem KeysThrough.alike {memo : List (String × Option Held)} {t u : RefTarget} {h : Held} (was : KeysThrough memo u h)
    (same : u.capture = t.capture ∧ u.projection = t.projection) : KeysThrough memo t h :=
  ⟨fun plain c projection => was.plain (same.1.trans plain) c (same.2.trans projection),
    fun run below element => was.element run below (same.1.trans element)⟩

theorem KeysThrough.keyed {memo : List (String × Option Held)} {t : RefTarget} {g h : Held} (was : KeysThrough memo t g)
    (same : h.selectors = g.selectors) : KeysThrough memo t h :=
  ⟨fun plain c projection => (was.plain plain c projection).trans same.symm,
    fun run below element => (was.element run below element).trans same.symm⟩

theorem same_selectors {g h : Held} (same : sameHeld (some h) (some g) = true) : h.selectors = g.selectors := by
  cases h <;> cases g <;> simp [sameHeld, Held.same, Held.selectors] at same ⊢ <;> simp [same]

/-- What a target gives has the key sets of what it was selected through. -/
theorem given_keys {t : RefTarget} {v : SValuation} {memo : List (String × Option Held)}
    {tyOf : String → Option σ.Ty} {name : String} {h : Held} (given : t.given σ v memo tyOf name = some h) :
    KeysThrough memo t h := by
  constructor
  · intro plain c projection
    unfold RefTarget.given at given
    simp only [plain, projection, Capture.isRun, Capture.mode?, Option.isSome_none, Capture.isSaved,
      Bool.false_eq_true, ite_false, bne_self_eq_false] at given
    obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.1 given
    rfl
  · intro run below element
    have other : (Capture.element run below != .plain) = true := by simp
    unfold RefTarget.given at given
    simp only [element, Capture.isRun, Capture.mode?, Option.isSome_none, Capture.isSaved, Bool.false_eq_true,
      ite_false, other, ite_true, Capture.source] at given
    split at given
    · cases given
      rfl
    · obtain ⟨_, number, rfl⟩ := Option.map_eq_some_iff.1 given
      exact number_keys number

theorem ver_evaluated {v : SValuation} {memo : List (String × Option Held)} {tyOf : String → Option σ.Ty}
    {n : SNode σ} {k : Ver} (kind : n.kind = .ver k) : evalNode σ v memo tyOf n = nodeContent σ v memo tyOf n := by
  obtain ⟨_, _, _⟩ := n
  cases kind
  rfl

/-- The value a reference has carries the key sets of the target it selects,
through every copy and join it was handed on by. The selected targets agree
in what they were selected through. -/
theorem target_keys {st : State σ} (well : st.WellFormed = true) {v : SValuation} :
    ∀ (n : Nat) (x : String) (t : RefTarget) (h : Held), t ∈ st.targetsOf n x →
      t.selected v (evalAll σ v st) = true →
      (∀ u ∈ st.targetsOf n x, u.selected v (evalAll σ v st) = true →
        u.capture = t.capture ∧ u.projection = t.projection) →
      contentIn (evalAll σ v st) (st.canon x) = some h → KeysThrough (evalAll σ v st) t h
  | 0, _, _, _, mem, _, _, _ => (List.not_mem_nil mem).elim
  | n + 1, x, t, h, mem, chosen, alone, content => by
    obtain ⟨node, inside, named⟩ := node_of_has (Iterations.has_of_content content)
    have found : st.node? (st.canon x) = some node := by
      rw [← named]
      exact node?_of_mem (wf_parts well).1 inside
    have paths : st.targetsOf (n + 1) x = State.targetInputs node.kind id fun c y =>
        if c.isEmpty then st.targetsOf n y else (st.targetsOf n y).map fun t => { t with cond := c ++ t.cond } := by
      show st.targetsVia (fun _ => true) (n + 1) x = _
      rw [State.targetsVia, found]
      rfl
    rw [← named] at content
    rcases node_kinds st node with ⟨ts, kind⟩ | ⟨y, _, kind⟩ | ⟨j, ins, kind⟩ | ⟨_, none_⟩
    · have stored : st.targetsOf (n + 1) x = ts := by
        rw [paths]
        rcases kind with kind | kind <;> rw [kind] <;> rfl
      rw [stored] at mem alone
      cases first : ts.find? (RefTarget.selected v (evalAll σ v st)) with
      | none => exact absurd chosen (List.find?_eq_none.1 first t mem)
      | some u =>
        have same := alone u (List.mem_of_find?_eq_some first) (List.find?_some first)
        rcases kind with kind | kind
        · have gives := val_content well inside kind content
          unfold nodeContent at gives
          rw [kind] at gives
          dsimp only at gives
          rw [first] at gives
          dsimp only at gives
          split at gives
          · next both =>
            have agree := (Bool.and_eq_true_iff.1 both).2
            rw [gives] at agree
            cases given : u.given σ v (evalAll σ v st) st.tyOf node.name with
            | none =>
              rw [given] at agree
              cases agree
            | some g =>
              rw [given] at agree
              exact ((given_keys given).alike same).keyed (same_selectors agree)
          · cases gives
        · have gives := val_content well inside kind content
          unfold nodeContent at gives
          rw [kind] at gives
          dsimp only at gives
          rw [first] at gives
          exact (given_keys gives).alike same
    · have stored : st.targetsOf (n + 1) x = st.targetsOf n y := by
        rw [paths]
        rcases kind with kind | kind | ⟨o, kind⟩ <;> rw [kind] <;> rfl
      have read : contentIn (evalAll σ v st) y = some h := by
        rcases kind with kind | kind | ⟨o, kind⟩
        · have gives := val_content well inside kind content
          unfold nodeContent at gives
          rw [kind] at gives
          exact gives
        all_goals
          have gives := content
          rw [node_content well v inside, ver_evaluated kind] at gives
          unfold nodeContent at gives
          rw [kind] at gives
          exact gives
      rw [stored] at mem alone
      refine target_keys well n y t h mem chosen alone ?_
      rw [canon_of_has well (Iterations.has_of_content read)]
      exact read
    · have stored : st.targetsOf (n + 1) x = ins.zipIdx.flatMap fun (y, i) =>
          (st.targetsOf n y).map fun u => { u with cond := [⟨j, i⟩] ++ u.cond } := by
        rw [paths, kind]
        rfl
      rw [stored] at mem alone
      obtain ⟨⟨y, i⟩, input, mem⟩ := List.mem_flatMap.1 mem
      obtain ⟨u, below, rfl⟩ := List.mem_map.1 mem
      obtain ⟨holds, choice⟩ := Bool.and_eq_true_iff.1 chosen
      have holds : v.holds ([⟨j, i⟩] ++ u.cond) = true := holds
      rw [holds_append, Bool.and_eq_true] at holds
      have took : v.took j = some i := holds_iff.1 holds.1 ⟨j, i⟩ List.mem_cons_self
      have taken : ins[i]? = some y := List.mem_zipIdx_iff_getElem?.1 input
      have read : contentIn (evalAll σ v st) y = some h := by
        have gives := content
        rw [node_content well v inside, ver_evaluated kind] at gives
        unfold nodeContent at gives
        rw [kind] at gives
        dsimp only at gives
        rw [took] at gives
        dsimp only at gives
        rw [taken] at gives
        exact gives
      have was : KeysThrough (evalAll σ v st) u h := by
        refine target_keys well n y u h below ?_ (fun w listed selected => ?_) ?_
        · show (v.holds u.cond && choiceHolds (evalAll σ v st) u.choice) = true
          rw [holds.2]
          exact choice
        · refine alone { w with cond := [⟨j, i⟩] ++ w.cond }
            (List.mem_flatMap.2 ⟨(y, i), input, List.mem_map.2 ⟨w, listed, rfl⟩⟩) ?_
          obtain ⟨own, other⟩ := Bool.and_eq_true_iff.1 selected
          show (v.holds ([⟨j, i⟩] ++ w.cond) && choiceHolds (evalAll σ v st) w.choice) = true
          rw [holds_append, holds.1, own, other]
          rfl
        · rw [canon_of_has well (Iterations.has_of_content read)]
          exact read
      exact was.alike ⟨rfl, rfl⟩
    · rw [paths, none_] at mem
      cases mem

/-- The key sets a reference formed below what `ref` refers to is given are
those of `ref`, where the value of its own it is formed with has them. -/
theorem formed_part_keys {st : State σ} (well : st.WellFormed = true) {v : SValuation} {ref : String} {t : RefTarget}
    {keys : List Place}
    (one : (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)) = [t])
    (projection : t.capture.isRun = false → t.capture.isSaved = false → t.projection = st.projectionOf t.root)
    (held : (contentIn (evalAll σ v st) (st.canon ref)).map Held.selectors = some keys) {own : Option Held}
    (input : (own.map Held.selectors).getD [] = keys) :
    partKeys st (evalAll σ v st) (st.canon ref) own t = keys := by
  obtain ⟨mem, chosen⟩ : t ∈ st.targetsOf st.nodes.length ref ∧ t.selected v (evalAll σ v st) = true :=
    List.mem_filter.1 (by rw [one]; exact List.mem_cons_self)
  obtain ⟨h, content, rfl⟩ := Option.map_eq_some_iff.1 held
  have carried := target_keys well _ ref t h mem chosen (fun u inside selected => by
    have listed : u ∈ (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)) :=
      List.mem_filter.2 ⟨inside, selected⟩
    rw [one] at listed
    rw [List.mem_singleton.1 listed]
    exact ⟨rfl, rfl⟩) content
  have whole : ((contentIn (evalAll σ v st) (st.canon ref)).map Held.selectors).getD [] = h.selectors := by
    rw [content]
    rfl
  unfold partKeys
  cases capture : t.capture with
  | plain =>
    show keysHeld (st.projectionOf t.root) (evalAll σ v st) own = _
    rw [← projection (by rw [capture]; rfl) (by rw [capture]; rfl)]
    exact keysHeld_eq (fun c eq => carried.plain capture c eq) input
  | element run below => exact carried.element run below capture
  | _ => exact whole

end FormsProof

end Kernel
