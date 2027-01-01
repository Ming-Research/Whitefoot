module

public import Whitefoot.StateProof.Selections

/-!
# The one target a read through a reference selects (part L8, #2181)

`State.targetsOf` lists a reference value's targets by walking the state's nodes
down each input of each join. A read through the reference takes them from
`State.readTargets`, which visits each node once: a node several routes lead to
has one entry, under the conditions all of them have, and the inputs a join left
out give none. `readTargets_selected` is that at an arrival the two select the
same target under the active join records.
-/

@[expose] public section


namespace Kernel

namespace StateProof.ReadKey

open Growing

variable {σ : StateSetting}

/-- A node of a state follows the inputs its kind names, with as many steps
as the state has nodes. -/
theorem targetsOf_node_of {t : State σ} (hself : ∀ y, t.has y = true → t.canon y = y)
    (hdis : noRepeat (t.nodes.map (·.name)) = true) (hold : readsOlder t.nodes = true) {n : SNode σ}
    (hn : n ∈ t.nodes) :
    t.targetsOf t.nodes.length n.name = State.targetInputs n.kind id fun c y =>
      if c.isEmpty then t.targetsOf t.nodes.length y
      else (t.targetsOf t.nodes.length y).map fun u => { u with cond := c ++ u.cond } := by
  obtain ⟨pre, older, hns⟩ := List.append_of_mem hn
  obtain ⟨k, hk⟩ : ∃ k, t.nodes.length = k + 1 := by
    rw [hns, List.length_append, List.length_cons]
    exact ⟨pre.length + older.length, by omega⟩
  have hsuf : ∀ (a b : List (SNode σ)), readsOlder (a ++ b) = true → readsOlder b = true := by
    intro a
    induction a with
    | nil => exact fun _ h => h
    | cons x a ih => exact fun b h => ih b (readsOlder_cons h).2
  have hreads : ∀ y ∈ n.reads, ∃ m ∈ older, m.name = y := by
    rw [hns] at hold
    exact (readsOlder_cons (hsuf pre _ hold)).1
  have reach : ∀ y ∈ n.reads, t.targetsVia (fun _ => true) k y = t.targetsVia (fun _ => true) t.nodes.length y := by
    intro y hy
    obtain ⟨m, hmo, rfl⟩ := hreads y hy
    obtain ⟨p2, o2, ho⟩ := List.append_of_mem hmo
    have hlen : o2.length < older.length := by
      rw [ho, List.length_append, List.length_cons]
      omega
    have hlen2 : older.length ≤ k := by
      have h := congrArg List.length hns
      rw [hk, List.length_append, List.length_cons] at h
      omega
    exact targets_same (t := t) (s := t) (holds := fun _ => true) (fun _ _ => rfl) (fun y hy => ⟨hself y hy, hself y hy⟩)
      hdis hold (o2.length + 1) (pre ++ n :: p2) m o2 (by simp [hns, ho])
      (Nat.lt_succ_self _) k t.nodes.length (by omega) (by omega)
  have hstart : t.targetsOf t.nodes.length n.name = State.targetInputs n.kind id fun c y =>
      if (!(fun _ : Cond => true) c) = true then [] else
      if c.isEmpty then t.targetsVia (fun _ => true) k y
      else (t.targetsVia (fun _ => true) k y).map fun u => { u with cond := c ++ u.cond } := by
    unfold State.targetsOf
    rw [hk]
    conv =>
      lhs
      unfold State.targetsVia
    rw [hself _ (has_of_mem hn), node?_of_mem hdis hn]
    first
      | done
      | rfl
  rw [hstart]
  unfold State.targetsOf
  have follow : ∀ (c : Cond) (y : String), y ∈ n.reads →
      (if (!(fun _ : Cond => true) c) = true then [] else
        if c.isEmpty = true then t.targetsVia (fun _ => true) k y
        else (t.targetsVia (fun _ => true) k y).map fun u => { u with cond := c ++ u.cond }) =
      (if c.isEmpty = true then t.targetsVia (fun _ => true) t.nodes.length y
        else (t.targetsVia (fun _ => true) t.nodes.length y).map fun u => { u with cond := c ++ u.cond }) := by
    intro c y hy
    rw [reach y hy]
    exact ite_eq_right (show ¬ (!true) = true from Bool.false_ne_true)
  obtain ⟨nm, kind, ty⟩ := n
  unfold State.targetInputs
  dsimp only
  split
  · rfl
  · rfl
  · exact follow _ _ List.mem_cons_self
  · exact follow _ _ List.mem_cons_self
  · exact follow _ _ (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self))
  · apply flatMap_same
    rintro ⟨y, i⟩ hy
    exact follow _ _ (mem_of_mem_zipIdx hy)
  · rfl

theorem targetsOf_node {t : State σ} (hw : t.WellFormed = true) {n : SNode σ} (hn : n ∈ t.nodes) :
    t.targetsOf t.nodes.length n.name = State.targetInputs n.kind id fun c y =>
      if c.isEmpty then t.targetsOf t.nodes.length y
      else (t.targetsOf t.nodes.length y).map fun u => { u with cond := c ++ u.cond } := by
  refine targetsOf_node_of (fun y hy => ?_) (wf_parts hw).1 (wf_parts hw).2.1 hn
  obtain ⟨m, hm, rfl⟩ := node_of_has hy
  exact wf_canon hw m hm

end StateProof.ReadKey

namespace StateProof.CallReads

open Growing

variable {σ : StateSetting}

/-- The paths of a name are those of the value it stands for. -/
theorem targetsOf_canon {st : State σ} {r : String} (h : st.canon (st.canon r) = st.canon r) (n : Nat) :
    st.targetsOf n (st.canon r) = st.targetsOf n r := by
  unfold State.targetsOf
  cases n with
  | zero => rfl
  | succ n =>
    unfold State.targetsVia
    rw [h]

end StateProof.CallReads

namespace StateProof.Extend

/-- Each element a map gives comes from one of the list. -/
theorem mapM_mem {α β : Type} {f : α → Option β} : ∀ (l : List α) {r : List β}, l.mapM f = some r →
    ∀ b ∈ r, ∃ a ∈ l, f a = some b
  | [], r, h, b, hb => by
    simp at h
    subst h
    cases hb
  | c :: l, r, h, b, hb => by
    rw [List.mapM_cons] at h
    cases hc : f c with
    | none => simp [hc] at h
    | some d =>
      cases hs : l.mapM f with
      | none => simp [hc, hs] at h
      | some s =>
        simp [hc, hs] at h
        subst h
        rcases List.mem_cons.1 hb with hb | hb
        · exact ⟨c, List.mem_cons_self, by rw [hb]; exact hc⟩
        · obtain ⟨a, ha, he⟩ := mapM_mem l hs b hb
          exact ⟨a, List.mem_cons_of_mem _ ha, he⟩

end StateProof.Extend

namespace FormsProof

open StateProof StateProof.Growing StateProof.ReadKey StateProof.CallReads

variable {σ : StateSetting}

theorem holds_append (v : SValuation) (c d : Cond) : v.holds (c ++ d) = (v.holds c && v.holds d) := by
  unfold SValuation.holds
  exact List.all_append

theorem holds_iff {v : SValuation} {c : Cond} : v.holds c = true ↔ ∀ w ∈ c, v.took w.join = some w.input := by
  unfold SValuation.holds
  simp [List.all_eq_true]

/-! ## Following the joins -/

theorem follow_none (took : String → Option Nat) : ∀ l : List (String × RefJoin),
    l.foldl (RefJoin.follow took) none = none
  | [] => rfl
  | _ :: l => follow_none took l

theorem follow_other {took : String → Option Nat} {x : String} {e : String × RefJoin} (other : x ≠ e.1) :
    RefJoin.follow took (some x) e = some x := by
  have ne : (x == e.1) = false := by simpa using other
  show (if (x == e.1) = true then _ else some x) = some x
  rw [ne]
  rfl

theorem follow_past {took : String → Option Nat} {x : String} : ∀ {l : List (String × RefJoin)},
    (∀ e ∈ l, x ≠ e.1) → l.foldl (RefJoin.follow took) (some x) = some x
  | [], _ => rfl
  | e :: l, other => by
    rw [List.foldl_cons, follow_other (other e List.mem_cons_self)]
    exact follow_past fun d inside => other d (List.mem_cons_of_mem _ inside)

theorem follow_here {took : String → Option Nat} {x : String} {j : RefJoin} :
    RefJoin.follow took (some x) (x, j) = (took j.choice).bind fun i => j.inputs.lookup i := by
  simp [RefJoin.follow]

/-- A step of the walk that keeps the joins a value's routes pass. -/
def reachStep : List String × List (String × RefJoin) → String × RefJoin → List String × List (String × RefJoin) :=
  fun (needed, reachable) (name, j) =>
    if needed.contains name then
      ((needed ++ j.inputs.map (·.2)).eraseDups, (name, j) :: reachable)
    else (needed, reachable)

/-- The joins kept lead each needed name where all of them do. -/
theorem reach_follow (took : String → Option Nat) : ∀ (l : List (String × RefJoin)) (needed : List String)
    (reached : List (String × RefJoin)), ∃ more, (l.foldl reachStep (needed, reached)).2 = more ++ reached ∧
      ∀ x ∈ needed, more.reverse.foldl (RefJoin.follow took) (some x) = l.foldl (RefJoin.follow took) (some x)
  | [], _, _ => ⟨[], rfl, fun _ _ => rfl⟩
  | (name, j) :: l, needed, reached => by
    rw [List.foldl_cons]
    cases c : needed.contains name with
    | true =>
      have step : reachStep (needed, reached) (name, j) =
          ((needed ++ j.inputs.map (·.2)).eraseDups, (name, j) :: reached) := by
        simp only [reachStep, c, ite_true]
      rw [step]
      obtain ⟨more, eq, leads⟩ := reach_follow took l (needed ++ j.inputs.map (·.2)).eraseDups ((name, j) :: reached)
      refine ⟨more ++ [(name, j)], by rw [eq, List.append_assoc]; rfl, fun x inside => ?_⟩
      rw [List.reverse_append, List.reverse_singleton, List.singleton_append, List.foldl_cons, List.foldl_cons]
      by_cases same : x = name
      · subst same
        rw [follow_here]
        cases next : (took j.choice).bind fun i => j.inputs.lookup i with
        | none => rw [follow_none, follow_none]
        | some y =>
          refine leads y (List.mem_eraseDups.2 (List.mem_append_right _ ?_))
          obtain ⟨i, _, found⟩ := Option.bind_eq_some_iff.1 next
          clear next leads eq step
          generalize j.inputs = inputs at found ⊢
          induction inputs with
          | nil => simp at found
          | cons a rest ih =>
            obtain ⟨k, b⟩ := a
            rw [List.lookup_cons] at found
            cases same : i == k with
            | true =>
              rw [same] at found
              cases found
              exact List.mem_cons_self
            | false =>
              rw [same] at found
              exact List.mem_cons_of_mem _ (ih found)
      · rw [follow_other (e := (name, j)) same]
        exact leads x (List.mem_eraseDups.2 (List.mem_append_left _ inside))
    | false =>
      have step : reachStep (needed, reached) (name, j) = (needed, reached) := by
        simp only [reachStep, c, Bool.false_eq_true, ite_false]
      rw [step]
      obtain ⟨more, eq, leads⟩ := reach_follow took l needed reached
      refine ⟨more, eq, fun x inside => ?_⟩
      have other : x ≠ name := by
        intro same
        rw [same, ← List.contains_iff_mem] at inside
        rw [inside] at c
        cases c
      rw [List.foldl_cons, follow_other (e := (name, j)) other]
      exact leads x inside

/-! ## Merging the routes to a node -/

/-- No node has two entries. -/
def Keyed (l : List (String × Cond)) : Prop := (l.map (·.1)).Nodup

/-- A node has an entry whose conditions hold. -/
def Holding (v : SValuation) (o : String) (l : List (String × Cond)) : Prop := ∃ c, (o, c) ∈ l ∧ v.holds c = true

theorem keyed_one {l : List (String × Cond)} (keyed : Keyed l) {o : String} {c d : Cond} (first : (o, c) ∈ l)
    (second : (o, d) ∈ l) : c = d := by
  induction l with
  | nil => cases first
  | cons a l ih =>
    obtain ⟨apart, keyed⟩ := List.nodup_cons.1 (show (a.1 :: l.map (·.1)).Nodup from keyed)
    rcases List.mem_cons.1 first with rfl | first'
    · rcases List.mem_cons.1 second with same | second'
      · exact (Prod.mk.inj same).2.symm
      · exact absurd (List.mem_map.2 ⟨_, second', rfl⟩) apart
    · rcases List.mem_cons.1 second with rfl | second'
      · exact absurd (List.mem_map.2 ⟨_, first', rfl⟩) apart
      · exact ih keyed first' second'

theorem holds_filter {v : SValuation} {c : Cond} {p : Took → Bool} (h : v.holds c = true) : v.holds (c.filter p) = true :=
  holds_iff.2 fun w inside => holds_iff.1 h w (List.mem_filter.1 inside).1

theorem lookup_none_out {l : List (String × Cond)} {o : String} (h : l.lookup o = none) : ∀ c, (o, c) ∉ l := by
  induction l with
  | nil => exact fun _ inside => by cases inside
  | cons a l ih =>
    obtain ⟨k, d⟩ := a
    rw [List.lookup_cons] at h
    cases same : o == k with
    | true => rw [same] at h; cases h
    | false =>
      rw [same] at h
      intro c inside
      rcases List.mem_cons.1 inside with eq | inside
      · cases eq
        simp at same
      · exact ih h c inside

theorem merge_spec (v : SValuation) {l : List (String × Cond)} (keyed : Keyed l) (k : String) (c : Cond) :
    Keyed (State.mergeOrigin l (k, c)) ∧ (∀ o, Holding v o l → Holding v o (State.mergeOrigin l (k, c))) ∧
      (v.holds c = true → Holding v k (State.mergeOrigin l (k, c))) := by
  unfold State.mergeOrigin
  dsimp only
  cases found : l.lookup k with
  | none =>
    dsimp only
    have out := lookup_none_out found
    refine ⟨?_, fun o ⟨d, inside, holds⟩ => ⟨d, List.mem_append_left _ inside, holds⟩,
      fun holds => ⟨c, List.mem_append_right _ List.mem_cons_self, holds⟩⟩
    unfold Keyed
    rw [List.map_append, List.nodup_append]
    refine ⟨keyed, by simp, fun a left b right => ?_⟩
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at right
    subst right
    obtain ⟨⟨o, d⟩, inside, rfl⟩ := List.mem_map.1 left
    intro same
    dsimp only at same
    subst same
    exact out d inside
  | some old =>
    dsimp only
    have here := StateProof.mem_of_lookup _ found
    have changed : ∀ e ∈ l, (if (e.1 == k) = true then (e.1, old.filter c.contains) else e) ∈
        l.map fun e => if (e.1 == k) = true then (e.1, old.filter c.contains) else e :=
      fun e inside => List.mem_map.2 ⟨e, inside, rfl⟩
    have own := changed _ here
    simp only [beq_self_eq_true, ite_true] at own
    refine ⟨?_, fun o ⟨d, inside, holds⟩ => ?_, fun holds => ⟨_, own, ?_⟩⟩
    · unfold Keyed
      rw [List.map_map]
      have same : (Prod.fst ∘ fun e : String × Cond => if (e.1 == k) = true then (e.1, old.filter c.contains) else e) =
          Prod.fst := by
        funext e
        simp only [Function.comp]
        split <;> rfl
      rw [same]
      exact keyed
    · by_cases eq : o = k
      · subst eq
        have one := keyed_one keyed inside here
        subst one
        exact ⟨_, own, holds_filter holds⟩
      · have ne : (o == k) = false := by simpa using eq
        have kept := changed _ inside
        simp only [ne, Bool.false_eq_true, ite_false] at kept
        exact ⟨d, kept, holds⟩
    · refine holds_iff.2 fun w inside => holds_iff.1 holds w ?_
      exact List.contains_iff_mem.1 (List.mem_filter.1 inside).2

/-- What a fold of merges keeps and adds. -/
theorem merges_spec (v : SValuation) (literal : Took) : ∀ (new l : List (String × Cond)), Keyed l →
    Keyed (new.foldl (fun origins (source, cond) => State.mergeOrigin origins (source, literal :: cond)) l) ∧
      (∀ o, Holding v o l →
        Holding v o (new.foldl (fun origins (source, cond) => State.mergeOrigin origins (source, literal :: cond)) l)) ∧
      ∀ o c, (o, c) ∈ new → v.holds (literal :: c) = true →
        Holding v o (new.foldl (fun origins (source, cond) => State.mergeOrigin origins (source, literal :: cond)) l)
  | [], _, keyed => ⟨keyed, fun _ h => h, fun _ _ inside => by cases inside⟩
  | (k, d) :: new, l, keyed => by
    obtain ⟨keyed1, keeps1, adds1⟩ := merge_spec v keyed k (literal :: d)
    obtain ⟨keyed2, keeps2, adds2⟩ := merges_spec v literal new _ keyed1
    rw [List.foldl_cons]
    refine ⟨keyed2, fun o h => keeps2 o (keeps1 o h), fun o c inside holds => ?_⟩
    rcases List.mem_cons.1 inside with same | inside
    · cases same
      exact keeps2 _ (adds1 holds)
    · exact adds2 o c inside holds

/-- The conditions of the nodes the inputs of a join lead to. -/
def liveConditions (j : String) (live : List (Nat × State.ReadOrigins)) : List (String × Cond) :=
  live.foldl (fun origins (i, input) =>
    input.conditions.foldl
      (fun origins (source, cond) => State.mergeOrigin origins (source, ⟨j, i⟩ :: cond)) origins) []

theorem live_spec (v : SValuation) (j : String) (live : List (Nat × State.ReadOrigins)) :
    Keyed (liveConditions j live) ∧ ∀ i input o c, (i, input) ∈ live → (o, c) ∈ input.conditions →
      v.holds (⟨j, i⟩ :: c) = true → Holding v o (liveConditions j live) := by
  unfold liveConditions
  suffices all : ∀ (live : List (Nat × State.ReadOrigins)) (l : List (String × Cond)), Keyed l →
      Keyed (live.foldl (fun origins (i, input) => input.conditions.foldl
        (fun origins (source, cond) => State.mergeOrigin origins (source, ⟨j, i⟩ :: cond)) origins) l) ∧
      (∀ o, Holding v o l → Holding v o (live.foldl (fun origins (i, input) => input.conditions.foldl
        (fun origins (source, cond) => State.mergeOrigin origins (source, ⟨j, i⟩ :: cond)) origins) l)) ∧
      ∀ i input o c, (i, input) ∈ live → (o, c) ∈ input.conditions → v.holds (⟨j, i⟩ :: c) = true →
        Holding v o (live.foldl (fun origins (i, input) => input.conditions.foldl
          (fun origins (source, cond) => State.mergeOrigin origins (source, ⟨j, i⟩ :: cond)) origins) l) by
    have h := all live [] (by unfold Keyed; exact List.nodup_nil)
    exact ⟨h.1, h.2.2⟩
  intro live
  induction live with
  | nil => exact fun l keyed => ⟨keyed, fun _ h => h, fun _ _ _ _ inside => by cases inside⟩
  | cons a live ih =>
    obtain ⟨k, first⟩ := a
    intro l keyed
    obtain ⟨keyed1, keeps1, adds1⟩ := merges_spec v ⟨j, k⟩ first.conditions l keyed
    obtain ⟨keyed2, keeps2, adds2⟩ := ih _ keyed1
    rw [List.foldl_cons]
    refine ⟨keyed2, fun o h => keeps2 o (keeps1 o h), fun i input o c inside listed holds => ?_⟩
    rcases List.mem_cons.1 inside with same | inside
    · cases same
      exact keeps2 _ (adds1 o c listed holds)
    · exact adds2 i input o c inside listed holds

/-! ## A node's entry -/

/-- The inputs of a joined version that have an entry and that the join keeps. -/
def liveRouteInputs (st : State σ) (j : String) (ins : List String) (prior : String → Option State.ReadOrigins) :
    List (Nat × State.ReadOrigins) :=
  let known := st.joins.filter (·.2.1 == j)
  ins.zipIdx.filterMap fun (name, i) => do
    guard (!(known.any fun e => e.1.isEmpty) || known.any (fun e => e.2.2.contains i))
    let source ← prior name
    return (i, source)

/-- What a node adds to the entries of the older ones. -/
def originStep (st : State σ) : SNode σ → List (String × State.ReadOrigins) × List (String × RefJoin) →
    List (String × State.ReadOrigins) × List (String × RefJoin) := fun node acc =>
  let (memo, joins) := acc
  let prior := fun x => memo.lookup (st.canon x)
  match node.kind with
  | .ver (.joined j ins) =>
    let live := liveRouteInputs st j ins prior
    if live.isEmpty then acc else
      let inputs := live.map fun (i, input) => (i, input.source)
      ((node.name, { source := node.name, conditions := liveConditions j live }) :: memo,
        (node.name, { choice := j, inputs }) :: joins)
  | _ =>
    match State.targetInputs node.kind
        (fun ts => if ts.isEmpty then [] else [{ source := node.name, conditions := [(node.name, [])] }])
        (fun _ x => (prior x).toList) with
    | [source] => ((node.name, source) :: memo, joins)
    | _ => acc

/-- The targets the node of an entry stores, under the entry's conditions. -/
def storedTargets (st : State σ) : String × Cond → List (String × RefTarget) := fun (name, cond) =>
  match st.node? name with
  | some node => State.targetInputs node.kind
      (fun ts => ts.map fun t => (name, { t with cond := cond ++ t.cond })) (fun _ _ => [])
  | none => []

/-- Whether the state's joins keep each input a target's conditions name. -/
def entered (st : State σ) (routes : State.RouteTable) : String × RefTarget → Bool := fun (name, t) =>
  State.routeAllows routes name t.cond && st.joins.all fun (whenEntered, j, inputs) =>
    !(whenEntered.all t.cond.contains) ||
      t.cond.all fun choice => choice.join != j || inputs.contains choice.input

theorem readTargets_eq (st : State σ) (ref : String) :
    st.readTargets ref = ((st.nodes.foldr (originStep st) ([], [])).1.lookup (st.canon ref)).bind fun selected =>
      let sel : RefSelection :=
        { root := selected.source, joins := ((st.nodes.foldr (originStep st) ([], [])).2.foldl reachStep ([selected.source], [])).2.reverse }
      let ts := selected.conditions.flatMap (storedTargets st)
      some (sel, ts.filter (entered st (st.routeTable sel ts))) := rfl

/-- The nodes that a reference value's walk stops at, goes on from, or finds
nothing at. -/
theorem node_kinds (st : State σ) (n : SNode σ) :
    (∃ ts, n.kind = .val (.summary ts) ∨ n.kind = .val (.ref ts)) ∨
    (∃ y, y ∈ n.reads ∧ (n.kind = .val (.read y []) ∨ n.kind = .ver (.value y) ∨
      ∃ o, n.kind = .ver (.write o [] (.value y)))) ∨
    (∃ j ins, n.kind = .ver (.joined j ins)) ∨
    ((∀ acc, originStep st n acc = acc) ∧
      ∀ (s : List RefTarget → List RefTarget) (g : Cond → String → List RefTarget), State.targetInputs n.kind s g = []) := by
  obtain ⟨name, kind, ty⟩ := n
  cases kind with
  | val sv =>
    cases sv with
    | summary ts => exact .inl ⟨ts, .inl rfl⟩
    | ref ts => exact .inl ⟨ts, .inr rfl⟩
    | read y p =>
      cases p with
      | nil => exact .inr (.inl ⟨y, List.mem_cons_self, .inl rfl⟩)
      | cons _ _ => exact .inr (.inr (.inr ⟨fun _ => rfl, fun _ _ => rfl⟩))
    | _ => exact .inr (.inr (.inr ⟨fun _ => rfl, fun _ _ => rfl⟩))
  | ver k =>
    cases k with
    | value y => exact .inr (.inl ⟨y, List.mem_cons_self, .inr (.inl rfl)⟩)
    | joined j ins => exact .inr (.inr (.inl ⟨j, ins, rfl⟩))
    | write o p w =>
      cases p with
      | nil =>
        cases w with
        | value y => exact .inr (.inl ⟨y, List.mem_cons_of_mem _ List.mem_cons_self, .inr (.inr ⟨o, rfl⟩)⟩)
        | _ => exact .inr (.inr (.inr ⟨fun _ => rfl, fun _ _ => rfl⟩))
      | cons _ _ => exact .inr (.inr (.inr ⟨fun _ => rfl, fun _ _ => rfl⟩))
    | _ => exact .inr (.inr (.inr ⟨fun _ => rfl, fun _ _ => rfl⟩))

theorem lookup_one {β : Type} {k : Nat} {b : β} : ∀ {l : List (Nat × β)}, (k, b) ∈ l → (∀ d, (k, d) ∈ l → d = b) →
    l.lookup k = some b
  | [], inside, _ => by cases inside
  | (i, d) :: l, inside, one => by
    rw [List.lookup_cons]
    cases same : k == i with
    | true =>
      have eq : k = i := by simpa using same
      subst eq
      rw [one d List.mem_cons_self]
    | false =>
      rcases List.mem_cons.1 inside with eq | inside
      · cases eq
        simp at same
      · exact lookup_one inside fun e listed => one e (List.mem_cons_of_mem _ listed)

/-! ## The entry of a reference whose targets select one -/

section Entries

variable (st : State σ) (v : SValuation) (memo : List (String × Option Held))

/-- The entry `s` leads the arrival to a node that stores the target `t`, under
more conditions, and selects no other of the node's targets. -/
def LeadsTo (joins : List (String × RefJoin)) (s : State.ReadOrigins) (t : RefTarget) : Prop :=
  ∃ o c node ts t0 b, joins.foldl (RefJoin.follow v.took) (some s.source) = some o ∧ (o, c) ∈ s.conditions ∧
    v.holds c = true ∧ st.node? o = some node ∧ (node.kind = .val (.summary ts) ∨ node.kind = .val (.ref ts)) ∧
    ts.filter (RefTarget.selected v memo) = [t0] ∧ t = { t0 with cond := b ++ t0.cond }

/-- What the entries of the nodes `l` are. -/
structure Entries (l : List (SNode σ)) (acc : List (String × State.ReadOrigins) × List (String × RefJoin)) : Prop where
  named : ∀ x s, acc.1.lookup x = some s → x ∈ l.map (·.name) ∧ s.source ∈ l.map (·.name) ∧ Keyed s.conditions
  joined : ∀ e ∈ acc.2, e.1 ∈ l.map (·.name)
  leads : ∀ x ∈ l.map (·.name), ∀ t,
    (st.targetsOf st.nodes.length x).filter (RefTarget.selected v memo) = [t] → v.choosesIn st →
      ∃ s, acc.1.lookup x = some s ∧ LeadsTo st v memo acc.2 s t

variable {st v memo}

/-- An entry added for a new node leaves those of the older ones. -/
theorem Entries.add {l : List (SNode σ)} {acc : List (String × State.ReadOrigins) × List (String × RefJoin)} {n : SNode σ}
    (E : Entries st v memo l acc) (new : n.name ∉ l.map (·.name)) {s : State.ReadOrigins}
    {joins : List (String × RefJoin)} (more : joins = acc.2 ∨ ∃ j, joins = (n.name, j) :: acc.2)
    (source : s.source ∈ (n :: l).map (·.name)) (keyed : Keyed s.conditions)
    (leads : ∀ t, (st.targetsOf st.nodes.length n.name).filter (RefTarget.selected v memo) = [t] →
      v.choosesIn st → LeadsTo st v memo joins s t) :
    Entries st v memo (n :: l) ((n.name, s) :: acc.1, joins) := by
  refine ⟨fun x s' found => ?_, fun e inside => ?_, fun x inside t one kept => ?_⟩
  · dsimp only at found
    rw [List.lookup_cons] at found
    cases same : x == n.name with
    | true =>
      rw [same] at found
      cases found
      have eq : x = n.name := by simpa using same
      exact ⟨by rw [eq]; exact List.mem_cons_self, source, keyed⟩
    | false =>
      rw [same] at found
      obtain ⟨a, b, c⟩ := E.named x s' found
      exact ⟨List.mem_cons_of_mem _ a, List.mem_cons_of_mem _ b, c⟩
  · dsimp only at inside
    rcases more with rfl | ⟨j, rfl⟩
    · exact List.mem_cons_of_mem _ (E.joined e inside)
    · rcases List.mem_cons.1 inside with rfl | inside
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (E.joined e inside)
  · by_cases eq : x = n.name
    · subst eq
      exact ⟨s, by simp, leads t one kept⟩
    · have old : x ∈ l.map (·.name) := by
        rcases List.mem_cons.1 (show x ∈ n.name :: l.map (·.name) from inside) with same | old
        · exact absurd same eq
        · exact old
      obtain ⟨s', found, o, c, node, ts, t0, b, follow, rest⟩ := E.leads x old t one kept
      have ne : (x == n.name) = false := by simpa using eq
      refine ⟨s', by rw [List.lookup_cons, ne]; exact found, o, c, node, ts, t0, b, ?_, rest⟩
      rcases more with rfl | ⟨j, rfl⟩
      · exact follow
      · dsimp only
        rw [List.foldl_cons, follow_other (e := (n.name, j)) ?_]
        · exact follow
        · intro same
          exact new (by rw [← show s'.source = n.name from same]; exact (E.named x s' found).2.1)

/-- A node with no entry leaves those of the older ones. -/
theorem Entries.pass {l : List (SNode σ)} {acc : List (String × State.ReadOrigins) × List (String × RefJoin)} {n : SNode σ}
    (E : Entries st v memo l acc)
    (none_ : ∀ t, (st.targetsOf st.nodes.length n.name).filter (RefTarget.selected v memo) = [t] →
      v.choosesIn st → False) : Entries st v memo (n :: l) acc := by
  refine ⟨fun x s found => ?_, fun e inside => List.mem_cons_of_mem _ (E.joined e inside), fun x inside t one kept => ?_⟩
  · obtain ⟨a, b, c⟩ := E.named x s found
    exact ⟨List.mem_cons_of_mem _ a, List.mem_cons_of_mem _ b, c⟩
  · rcases List.mem_cons.1 (show x ∈ n.name :: l.map (·.name) from inside) with rfl | old
    · exact (none_ t one kept).elim
    · exact E.leads x old t one kept

/-- A target selected under one more input is selected without it, and the
arrival took the input. -/
theorem selected_input {w : Took} {u : RefTarget} :
    RefTarget.selected v memo { u with cond := [w] ++ u.cond } =
      (decide (v.took w.join = some w.input) && RefTarget.selected v memo u) := by
  unfold RefTarget.selected
  dsimp only
  rw [holds_append]
  have one : v.holds [w] = decide (v.took w.join = some w.input) := by
    unfold SValuation.holds
    rw [List.all_cons, List.all_nil, Bool.and_true]
    exact Bool.eq_iff_iff.2 (by simp)
  rw [one, Bool.and_assoc]

/-- The one target selected of a joined version is one of the input taken. -/
theorem joined_one {T : String → List RefTarget} {j : String} {ins : List String} {t : RefTarget}
    (one : (ins.zipIdx.flatMap fun (y, i) => (T y).map fun u => { u with cond := [⟨j, i⟩] ++ u.cond }).filter
      (RefTarget.selected v memo) = [t]) :
    ∃ y i u, (y, i) ∈ ins.zipIdx ∧ v.took j = some i ∧ (T y).filter (RefTarget.selected v memo) = [u] ∧
      t = { u with cond := [⟨j, i⟩] ++ u.cond } := by
  have inside : t ∈ (ins.zipIdx.flatMap fun (y, i) => (T y).map fun u => { u with cond := [⟨j, i⟩] ++ u.cond }).filter
      (RefTarget.selected v memo) := by
    rw [one]
    exact List.mem_singleton_self t
  obtain ⟨listed, chosen⟩ := List.mem_filter.1 inside
  obtain ⟨⟨y, i⟩, input, listed⟩ := List.mem_flatMap.1 listed
  obtain ⟨u, below, rfl⟩ := List.mem_map.1 listed
  rw [selected_input, Bool.and_eq_true, decide_eq_true_eq] at chosen
  obtain ⟨took, chosen⟩ := chosen
  refine ⟨y, i, u, input, took, ?_, rfl⟩
  obtain ⟨before, after, split⟩ := List.append_of_mem input
  rw [split, List.flatMap_append, List.flatMap_cons, List.filter_append, List.filter_append] at one
  have mapped : ((T y).map fun u => { u with cond := [(⟨j, i⟩ : Took)] ++ u.cond }).filter (RefTarget.selected v memo) =
      ((T y).filter (RefTarget.selected v memo)).map fun u => { u with cond := [(⟨j, i⟩ : Took)] ++ u.cond } := by
    rw [List.filter_map]
    congr 1
    refine List.filter_congr fun x _ => ?_
    show RefTarget.selected v memo { x with cond := [(⟨j, i⟩ : Took)] ++ x.cond } = _
    rw [selected_input]
    simp [took]
  have count := congrArg List.length one
  simp only [mapped, List.length_append, List.length_map, List.length_cons, List.length_nil] at count
  have member : u ∈ (T y).filter (RefTarget.selected v memo) := List.mem_filter.2 ⟨below, chosen⟩
  cases l : (T y).filter (RefTarget.selected v memo) with
  | nil => rw [l] at member; cases member
  | cons a rest =>
    rw [l] at member count
    cases rest with
    | nil => rw [List.mem_singleton.1 member]
    | cons _ _ =>
      simp only [List.length_cons] at count
      omega

theorem zipIdx_same {ins : List String} {y z : String} {i : Nat} (first : (y, i) ∈ ins.zipIdx)
    (second : (z, i) ∈ ins.zipIdx) : y = z := by
  have a := List.mem_zipIdx_iff_getElem?.1 first
  have b := List.mem_zipIdx_iff_getElem?.1 second
  dsimp only at a b
  rw [a] at b
  exact Option.some.inj b

/-- What one more node's step leaves. -/
theorem Entries.step (well : st.WellFormed = true) {n : SNode σ} {l : List (SNode σ)}
    {acc : List (String × State.ReadOrigins) × List (String × RefJoin)} (mem : n ∈ st.nodes)
    (older : ∀ y ∈ n.reads, y ∈ l.map (·.name)) (new : n.name ∉ l.map (·.name)) (inside : ∀ m ∈ l, m ∈ st.nodes)
    (E : Entries st v memo l acc) : Entries st v memo (n :: l) (originStep st n acc) := by
  have paths := targetsOf_node well mem
  have own : ∀ y ∈ n.reads, st.canon y = y := by
    intro y read
    obtain ⟨m, listed, rfl⟩ := List.mem_map.1 (older y read)
    exact wf_canon well m (inside m listed)
  rcases node_kinds st n with ⟨ts, kind⟩ | ⟨y, read, kind⟩ | ⟨j, ins, kind⟩ | ⟨step, none_⟩
  · have paths : st.targetsOf st.nodes.length n.name = ts := by
      rw [paths]
      rcases kind with kind | kind <;> rw [kind] <;> rfl
    cases ts with
    | nil =>
      have step : originStep st n acc = acc := by
        unfold originStep
        rcases kind with kind | kind <;> rw [kind] <;> rfl
      rw [step]
      refine E.pass fun t one _ => ?_
      rw [paths] at one
      cases one
    | cons t1 ts =>
      have step : originStep st n acc =
          ((n.name, { source := n.name, conditions := [(n.name, [])] }) :: acc.1, acc.2) := by
        unfold originStep
        rcases kind with kind | kind <;> rw [kind] <;> rfl
      rw [step]
      refine E.add new (.inl rfl) List.mem_cons_self (by unfold Keyed; simp) fun t one _ => ?_
      rw [paths] at one
      refine ⟨n.name, [], n, t1 :: ts, t, [], follow_past fun e listed same => ?_, List.mem_cons_self, rfl,
        node?_of_mem (wf_parts well).1 mem, kind, one, rfl⟩
      exact new (by rw [show n.name = e.1 from same]; exact E.joined e listed)
  · have paths : st.targetsOf st.nodes.length n.name = st.targetsOf st.nodes.length y := by
      rw [paths]
      rcases kind with kind | kind | ⟨o, kind⟩ <;> rw [kind] <;> rfl
    have step : originStep st n acc = match acc.1.lookup y with
        | some s => ((n.name, s) :: acc.1, acc.2)
        | none => acc := by
      unfold originStep
      rcases kind with kind | kind | ⟨o, kind⟩ <;> rw [kind] <;> dsimp only [State.targetInputs] <;>
        rw [own y read] <;> cases acc.1.lookup y <;> rfl
    rw [step]
    cases found : acc.1.lookup y with
    | none =>
      dsimp only
      refine E.pass fun t one kept => ?_
      rw [paths] at one
      obtain ⟨s, found', _⟩ := E.leads y (older y read) t one kept
      rw [found] at found'
      cases found'
    | some s =>
      dsimp only
      obtain ⟨_, source, keyed⟩ := E.named y s found
      refine E.add new (.inl rfl) (List.mem_cons_of_mem _ source) keyed fun t one kept => ?_
      rw [paths] at one
      obtain ⟨s', found', leads⟩ := E.leads y (older y read) t one kept
      rw [found] at found'
      cases found'
      exact leads
  · have reads : n.reads = ins := by
      unfold SNode.reads
      rw [kind]
    have paths : st.targetsOf st.nodes.length n.name = ins.zipIdx.flatMap fun (y, i) =>
        (st.targetsOf st.nodes.length y).map fun u => { u with cond := [⟨j, i⟩] ++ u.cond } := by
      rw [paths, kind]
      rfl
    have live_mem : ∀ i s, (i, s) ∈ liveRouteInputs st j ins (fun x => acc.1.lookup (st.canon x)) →
        ∃ y, (y, i) ∈ ins.zipIdx ∧ acc.1.lookup y = some s := by
      intro i s listed
      unfold liveRouteInputs at listed
      obtain ⟨⟨y, k⟩, input, eq⟩ := List.mem_filterMap.1 listed
      obtain ⟨_, _, eq⟩ := Option.bind_eq_some_iff.1 eq
      obtain ⟨s', found, eq⟩ := Option.bind_eq_some_iff.1 eq
      cases Option.some.inj eq
      have read : y ∈ n.reads := by
        rw [reads]
        exact List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.1 input)
      dsimp only at found
      rw [own y read] at found
      exact ⟨y, input, found⟩
    have taken : ∀ t, (st.targetsOf st.nodes.length n.name).filter (RefTarget.selected v memo) = [t] →
        v.choosesIn st → ∃ i s u, v.took j = some i ∧
          (i, s) ∈ liveRouteInputs st j ins (fun x => acc.1.lookup (st.canon x)) ∧ LeadsTo st v memo acc.2 s u ∧
          t = { u with cond := [⟨j, i⟩] ++ u.cond } := by
      intro t one kept
      rw [paths] at one
      obtain ⟨y, i, u, input, took, below, rfl⟩ := joined_one one
      have read : y ∈ n.reads := by
        rw [reads]
        exact List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.1 input)
      obtain ⟨s, found, leads⟩ := E.leads y (older y read) u below kept
      refine ⟨i, s, u, took, ?_, leads, rfl⟩
      unfold liveRouteInputs
      refine List.mem_filterMap.2 ⟨(y, i), input, ?_⟩
      have keeps : (!((st.joins.filter (·.2.1 == j)).any fun e => e.1.isEmpty) ||
          (st.joins.filter (·.2.1 == j)).any (fun e => e.2.2.contains i)) = true := by
        cases h : (st.joins.filter (·.2.1 == j)).any (fun e => e.1.isEmpty) with
        | false => rfl
        | true =>
          obtain ⟨e, listed, empty⟩ := List.any_eq_true.1 h
          obtain ⟨mem, same⟩ := List.mem_filter.1 listed
          obtain ⟨k, has, atK⟩ := kept e mem (by rw [List.isEmpty_iff.1 empty]; rfl)
          rw [show e.2.1 = j by simpa using same, took] at atK
          cases atK
          rw [Bool.or_eq_true]
          exact .inr (List.any_eq_true.2 ⟨e, listed, List.contains_iff_mem.2 has⟩)
      dsimp only
      rw [keeps, own y read, found]
      rfl
    have step : originStep st n acc =
        if (liveRouteInputs st j ins (fun x => acc.1.lookup (st.canon x))).isEmpty then acc else
          ((n.name, { source := n.name,
                      conditions := liveConditions j (liveRouteInputs st j ins (fun x => acc.1.lookup (st.canon x))) }) :: acc.1,
            (n.name, { choice := j,
                       inputs := (liveRouteInputs st j ins (fun x => acc.1.lookup (st.canon x))).map
                         fun (i, input) => (i, input.source) }) :: acc.2) := by
      unfold originStep
      rw [kind]
    rw [step]
    generalize lives : liveRouteInputs st j ins (fun x => acc.1.lookup (st.canon x)) = live at live_mem taken ⊢
    cases empty : live.isEmpty with
    | true =>
      rw [ite_eq_left rfl]
      refine E.pass fun t one kept => ?_
      obtain ⟨i, s, _, _, listed, _⟩ := taken t one kept
      rw [List.isEmpty_iff.1 empty] at listed
      cases listed
    | false =>
      rw [ite_eq_right Bool.false_ne_true]
      obtain ⟨keyed, holding⟩ := live_spec v j live
      refine E.add new (.inr ⟨_, rfl⟩) List.mem_cons_self keyed fun t one kept => ?_
      obtain ⟨i, s, u, took, listed, ⟨o, c, node, ts, t0, b, follow, entry, holds, rest, kind0, only, eq⟩, rfl⟩ :=
        taken t one kept
      have holds' : v.holds (⟨j, i⟩ :: c) = true := by
        have both := holds_append v [⟨j, i⟩] c
        rw [holds] at both
        rw [show (⟨j, i⟩ :: c : Cond) = [⟨j, i⟩] ++ c from rfl, both, Bool.and_true]
        exact holds_iff.2 fun w here => by rw [List.mem_singleton.1 here]; exact took
      obtain ⟨c', entry', holds''⟩ := holding i s o c listed entry holds'
      refine ⟨o, c', node, ts, t0, [⟨j, i⟩] ++ b, ?_, entry', holds'', rest, kind0, only, ?_⟩
      · dsimp only
        rw [List.foldl_cons, follow_here]
        dsimp only
        rw [took, Option.bind_some, lookup_one (b := s.source) (List.mem_map.2 ⟨(i, s), listed, rfl⟩) ?_]
        · exact follow
        · intro d other
          obtain ⟨⟨k, s'⟩, listed', same⟩ := List.mem_map.1 other
          cases same
          obtain ⟨y, input, found⟩ := live_mem _ _ listed
          obtain ⟨z, input', found'⟩ := live_mem _ _ listed'
          obtain rfl := zipIdx_same input input'
          rw [found] at found'
          cases found'
          rfl
      · rw [eq]
        simp only [List.append_assoc]
  · rw [step]
    refine E.pass fun t one _ => ?_
    rw [paths, none_] at one
    cases one

theorem entries_all (well : st.WellFormed = true) : ∀ (l before : List (SNode σ)), st.nodes = before ++ l →
    Entries st v memo l (l.foldr (originStep st) ([], []))
  | [], _, _ => ⟨fun _ _ found => by simp at found, fun _ inside => (List.not_mem_nil inside).elim,
      fun _ inside => (List.not_mem_nil inside).elim⟩
  | n :: l, before, eq => by
    have ih := entries_all well l (before ++ [n]) (by rw [eq, List.append_assoc]; rfl)
    have once := (wf_parts well).1
    have ordered := (wf_parts well).2.1
    rw [eq] at ordered
    rw [eq, List.map_append] at once
    have ordered : readsOlder (n :: l) = true := by
      clear eq once ih
      induction before with
      | nil => exact ordered
      | cons a before ih => exact ih (readsOlder_cons ordered).2
    rw [List.foldr_cons]
    refine ih.step well (by rw [eq]; exact List.mem_append_right _ List.mem_cons_self) (fun y read => ?_)
      (noRepeat_cons (noRepeat_suffix _ once)).1
      (fun m listed => by rw [eq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ listed))
    obtain ⟨m, listed, name⟩ := (readsOlder_cons ordered).1 y read
    exact List.mem_map.2 ⟨m, listed, name⟩

end Entries

/-! ## Restrictions common to the routes reaching a source -/

def Avoids (v : SValuation) (cs : List Cond) : Prop :=
  ∀ c ∈ cs, v.holds c ≠ true

def ReachedBy (v : SValuation) (table : State.RouteTable) (x : String) : Prop :=
  ∃ cs, table.lookup x = some cs ∧ Avoids v cs

private theorem avoids_exclusions {st : State σ} {v : SValuation}
    (chooses : v.choosesIn st) (choices : Cond) : Avoids v (st.exclusions choices) := by
  intro c hc held
  obtain ⟨⟨g, j, ins⟩, listed, hc⟩ := List.mem_flatMap.1 hc
  obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hc
  have pair : (w.join == j && !ins.contains w.input) = true := (List.mem_filter.1 hw).2
  rw [Bool.and_eq_true] at pair
  obtain ⟨same, missing⟩ := pair
  have guardHeld : v.holds g = true := holds_iff.2 fun u hu =>
    holds_iff.1 held u (List.mem_cons_of_mem _ hu)
  obtain ⟨i, hi, took⟩ := chooses _ listed guardHeld
  have atW := holds_iff.1 held w List.mem_cons_self
  dsimp only at hi took
  rw [show w.join = j by simpa using same, took] at atW
  have has : ins.contains w.input = true := List.contains_iff_mem.2 ((Option.some.inj atW) ▸ hi)
  rw [has] at missing
  cases missing

private theorem avoids_edge {v : SValuation} {cs : List Cond} {w : Took}
    (safe : Avoids v cs) (took : v.took w.join = some w.input) :
    Avoids v (State.specializeRoute w cs) := by
  intro d hd held
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hd
  obtain ⟨listed, compatible⟩ := List.mem_filter.1 hc
  apply safe c listed
  refine holds_iff.2 fun u hu => ?_
  by_cases same : u.join = w.join
  · have inp : u.input = w.input := by
      simpa [same] using List.all_eq_true.1 compatible u hu
    rw [same, inp, took]
  · exact holds_iff.1 held u (List.mem_filter.2 ⟨hu, by simpa using same⟩)

private theorem reached_keep {v : SValuation} {table : State.RouteTable} {x : String}
    (old : ReachedBy v table x) (y : String) (ds : List Cond) :
    ReachedBy v (State.addRoute table y ds) x := by
  unfold State.addRoute
  split
  · exact old
  obtain ⟨cs, found, safe⟩ := old
  by_cases same : x = y
  · subst y
    rw [found]
    refine ⟨cs.filter (fun c => ds.any fun d => d.all c.contains && c.all d.contains), by simp, ?_⟩
    exact fun c hc => safe c (List.mem_filter.1 hc).1
  · have ne : (x == y) = false := by simpa using same
    exact ⟨cs, by rw [List.lookup_cons, ne]; exact found, safe⟩

private theorem reached_add {v : SValuation} {ds : List Cond} (safe : Avoids v ds)
    (table : State.RouteTable) (x : String) : ReachedBy v (State.addRoute table x ds) x := by
  have possible : ds.any List.isEmpty = false := by
    cases h : ds.any List.isEmpty with
    | false => rfl
    | true =>
      obtain ⟨c, hc, empty⟩ := List.any_eq_true.1 h
      exact (safe c hc (by rw [List.isEmpty_iff.1 empty]; rfl)).elim
  unfold State.addRoute
  rw [possible, ite_eq_right Bool.false_ne_true]
  cases table.lookup x with
  | none => exact ⟨ds, by simp, safe⟩
  | some old =>
    refine ⟨old.filter (fun c => ds.any fun d => d.all c.contains && c.all d.contains), by simp, ?_⟩
    intro c hc held
    obtain ⟨d, hd, both⟩ := List.any_eq_true.1 (List.mem_filter.1 hc).2
    rw [Bool.and_eq_true] at both
    apply safe d hd
    exact holds_iff.2 fun w hw => holds_iff.1 held w
      (List.contains_iff_mem.1 (List.all_eq_true.1 both.1 w hw))

def sendRoute (j : String) (cs : List Cond) (t : State.RouteTable) (edge : Nat × String) :=
  State.addRoute t edge.2 (State.specializeRoute ⟨j, edge.1⟩ cs)

private theorem send_keep {v : SValuation} {x : String} (j : String) (cs : List Cond) :
    ∀ (edges : List (Nat × String)) (t : State.RouteTable), ReachedBy v t x →
      ReachedBy v (edges.foldl (sendRoute j cs) t) x
  | [], _, h => h
  | _ :: es, _, h => send_keep j cs es _ (reached_keep h _ _)

private theorem send_taken {v : SValuation} {j : String} {i : Nat} {cs : List Cond} {y : String}
    (safe : Avoids v cs) (took : v.took j = some i) :
    ∀ (edges : List (Nat × String)) (t : State.RouteTable), edges.lookup i = some y →
      ReachedBy v (edges.foldl (sendRoute j cs) t) y
  | [], _, h => by cases h
  | (k, z) :: es, t, h => by
    rw [List.lookup_cons] at h
    cases eq : i == k with
    | true =>
      rw [eq] at h
      have zy : z = y := Option.some.inj h
      subst y
      have same : i = k := by simpa using eq
      subst k
      exact send_keep j cs es _ (reached_add (avoids_edge (w := ⟨j, i⟩) safe took) t z)
    | false =>
      rw [eq] at h
      exact send_taken safe took es _ h

private theorem route_follow {v : SValuation} {o : String} :
    ∀ (l : List (String × RefJoin)) (table : State.RouteTable) (x : String), ReachedBy v table x →
      l.foldl (RefJoin.follow v.took) (some x) = some o →
      ReachedBy v (l.foldl State.routeStep table) o
  | [], _, _, h, eq => by cases eq; exact h
  | (name, j) :: l, table, x, h, eq => by
    rw [List.foldl_cons] at eq ⊢
    by_cases same : x = name
    · subst x
      obtain ⟨cs, found, safe⟩ := h
      rw [follow_here] at eq
      cases e : (v.took j.choice).bind (fun i => j.inputs.lookup i) with
      | none => rw [e, follow_none] at eq; cases eq
      | some y =>
        rw [e] at eq
        obtain ⟨i, took, hy⟩ := Option.bind_eq_some_iff.1 e
        refine route_follow l _ y ?_ eq
        unfold State.routeStep
        dsimp only
        rw [found]
        exact send_taken safe took j.inputs table hy
    · rw [follow_other same] at eq
      refine route_follow l _ x ?_ eq
      unfold State.routeStep
      split
      · exact h
      · exact send_keep _ _ _ _ h

private theorem route_allows {st : State σ} {v : SValuation} {s : RefSelection} {o : String}
    (chooses : v.choosesIn st) (origin : s.origin v.took = some o)
    (ts : List (String × RefTarget)) {c : Cond} (holds : v.holds c = true) :
    State.routeAllows (st.routeTable s ts) o c = true := by
  have reached : ReachedBy v (st.routeTable s ts) o := by
    unfold State.routeTable
    refine route_follow s.joins _ s.root ?_ origin
    unfold ReachedBy
    rw [List.lookup_cons, beq_self_eq_true]
    exact ⟨_, rfl, avoids_exclusions chooses _⟩
  obtain ⟨cs, found, safe⟩ := reached
  unfold State.routeAllows
  rw [found]
  refine List.all_eq_true.2 fun d hd => ?_
  cases e : d.all c.contains with
  | false => rfl
  | true => exact (safe d hd (holds_iff.2 fun w hw =>
      holds_iff.1 holds w (List.contains_iff_mem.1 (List.all_eq_true.1 e w hw)))).elim

/-- A conditional record can restrict a route only under its guard. -/
theorem readTargets_chosen {st : State σ} (well : st.WellFormed = true) {v : SValuation} (chooses : v.choosesIn st)
    {memo : List (String × Option Held)} {ref : String} {t : RefTarget}
    (one : (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v memo) = [t]) :
    ∃ c, v.holds c = true ∧ st.selectedReadTargets ref v memo = [{ t with cond := c }] := by
  have named : st.canon ref ∈ st.nodes.map (·.name) := by
    cases found : st.node? (st.canon ref) with
    | some n =>
      obtain ⟨mem, name⟩ := node?_mem found
      exact List.mem_map.2 ⟨n, mem, name⟩
    | none =>
      have empty : st.targetsOf st.nodes.length ref = [] := by
        unfold State.targetsOf
        cases st.nodes.length with
        | zero => rfl
        | succ k =>
          unfold State.targetsVia
          rw [found]
      rw [empty] at one
      cases one
  have self : st.canon (st.canon ref) = st.canon ref := by
    obtain ⟨n, mem, name⟩ := List.mem_map.1 named
    rw [← name]
    exact wf_canon well n mem
  rw [← targetsOf_canon self] at one
  obtain ⟨s, found, o, c, node, ts, t0, b, follow, entry, holds, node_, kind, only, rfl⟩ :=
    (entries_all (memo := memo) well st.nodes [] rfl).leads _ named t one chooses
  have keyed := ((entries_all (v := v) (memo := memo) well st.nodes [] rfl).named _ s found).2.2
  have chosen0 : RefTarget.selected v memo t0 = true := by
    have inside : t0 ∈ ts.filter (RefTarget.selected v memo) := by
      rw [only]
      exact List.mem_singleton_self t0
    exact (List.mem_filter.1 inside).2
  have holds0 : v.holds (c ++ t0.cond) = true := by
    unfold RefTarget.selected at chosen0
    rw [Bool.and_eq_true] at chosen0
    rw [holds_append, holds, chosen0.1]
    rfl
  refine ⟨c ++ t0.cond, holds0, ?_⟩
  unfold State.selectedReadTargets
  rw [readTargets_eq, found, Option.bind_some]
  dsimp only
  have origin : RefSelection.origin
      { root := s.source,
        joins := ((st.nodes.foldr (originStep st) ([], [])).2.foldl reachStep ([s.source], [])).2.reverse } v.took =
      some o := by
    unfold RefSelection.origin
    dsimp only
    obtain ⟨more, eq, leads⟩ := reach_follow v.took (st.nodes.foldr (originStep st) ([], [])).2 [s.source] []
    rw [eq, List.append_nil, leads _ List.mem_cons_self]
    exact follow
  rw [origin]
  generalize hroutes : st.routeTable
    { root := s.source,
      joins := ((st.nodes.foldr (originStep st) ([], [])).2.foldl reachStep ([s.source], [])).2.reverse }
    (s.conditions.flatMap (storedTargets st)) = table
  obtain ⟨before, after, split⟩ := List.append_of_mem entry
  have apart : ∀ e ∈ before ++ after, e.1 ≠ o := by
    unfold Keyed at keyed
    rw [split, List.map_append, List.map_cons, List.nodup_append] at keyed
    obtain ⟨_, second, cross⟩ := keyed
    intro e inside
    rcases List.mem_append.1 inside with inside | inside
    · exact cross _ (List.mem_map.2 ⟨e, inside, rfl⟩) _ List.mem_cons_self
    · intro same
      exact (List.nodup_cons.1 second).1 (List.mem_map.2 ⟨e, inside, same⟩)
  have stored_name : ∀ e x, x ∈ storedTargets st e → x.1 = e.1 := by
    intro e x inside
    obtain ⟨name, cond⟩ := e
    unfold storedTargets at inside
    dsimp only at inside
    split at inside
    · next m _ =>
      rcases node_kinds st m with ⟨us, k⟩ | ⟨y, _, k⟩ | ⟨j, ins, k⟩ | _
      · rcases k with k | k <;> rw [k] at inside <;>
          (obtain ⟨_, _, rfl⟩ := List.mem_map.1 (show x ∈ us.map _ from inside); rfl)
      · rcases k with k | k | ⟨_, k⟩ <;> rw [k] at inside <;> cases inside
      · rw [k] at inside
        obtain ⟨_, _, inside⟩ := List.mem_flatMap.1 inside
        cases inside
      · unfold State.targetInputs at inside
        split at inside
        · obtain ⟨_, _, rfl⟩ := List.mem_map.1 inside
          rfl
        · obtain ⟨_, _, rfl⟩ := List.mem_map.1 inside
          rfl
        · cases inside
        · cases inside
        · cases inside
        · obtain ⟨_, _, inside⟩ := List.mem_flatMap.1 inside
          cases inside
        · cases inside
    · cases inside
  have rest : ∀ l : List (String × Cond), (∀ e ∈ l, e.1 ≠ o) →
      ((l.flatMap (storedTargets st)).filter (entered st table)).filterMap (fun (name, t) =>
        if some o == some name && t.selected v memo then some t else none) = [] := by
    intro l others
    refine List.filterMap_eq_nil_iff.2 fun x inside => ?_
    obtain ⟨e, listed, inside⟩ := List.mem_flatMap.1 (List.mem_filter.1 inside).1
    have ne : o ≠ x.1 := by
      rw [stored_name e x inside]
      exact (others e listed).symm
    have ne : (some o == some x.1) = false := by simpa using ne
    show (if (some o == some x.1 && RefTarget.selected v memo x.2) = true then some x.2 else none) = none
    rw [ne]
    rfl
  have here : storedTargets st (o, c) = ts.map fun u => (o, { u with cond := c ++ u.cond }) := by
    unfold storedTargets
    dsimp only
    rw [node_]
    dsimp only
    rcases kind with kind | kind <;> rw [kind] <;> rfl
  have select : ∀ u : RefTarget, RefTarget.selected v memo { u with cond := c ++ u.cond } = RefTarget.selected v memo u := by
    intro u
    unfold RefTarget.selected
    dsimp only
    rw [holds_append, holds, Bool.true_and]
  have enters : ∀ u : RefTarget, RefTarget.selected v memo u = true →
      entered st table (o, { u with cond := c ++ u.cond }) = true := by
    intro u chosen
    have all_ : v.holds (c ++ u.cond) = true := by
      unfold RefTarget.selected at chosen
      rw [Bool.and_eq_true] at chosen
      rw [holds_append, holds, chosen.1]
      rfl
    unfold entered
    rw [Bool.and_eq_true]
    constructor
    · rw [← hroutes]
      exact route_allows chooses origin _ all_
    dsimp only
    refine List.all_eq_true.2 fun e listed => ?_
    obtain ⟨when_, j, inputs⟩ := e
    dsimp only
    cases reached : when_.all (c ++ u.cond).contains with
    | false => rfl
    | true =>
      have held : v.holds when_ = true := holds_iff.2 fun w inside =>
        holds_iff.1 all_ w (List.contains_iff_mem.1 (List.all_eq_true.1 reached w inside))
      obtain ⟨i, has, took⟩ := chooses _ listed held
      dsimp only at has took
      refine List.all_eq_true.2 fun w inside => ?_
      by_cases same : w.join = j
      · have took' := holds_iff.1 all_ w inside
        rw [same, took] at took'
        cases took'
        rw [Bool.or_eq_true]
        exact .inr (List.contains_iff_mem.2 has)
      · have ne : (w.join != j) = true := by simpa using same
        rw [ne]
        rfl
  have middle : ∀ us : List RefTarget,
      ((us.map fun u => (o, ({ u with cond := c ++ u.cond } : RefTarget))).filter (entered st table)).filterMap
        (fun (name, t) => if some o == some name && t.selected v memo then some t else none) =
      (us.filter (RefTarget.selected v memo)).map fun u => { u with cond := c ++ u.cond } := by
    intro us
    induction us with
    | nil => rfl
    | cons u us ih =>
      rw [List.map_cons, List.filter_cons, List.filter_cons]
      cases chosen : RefTarget.selected v memo u with
      | true =>
        rw [enters u chosen, ite_eq_left rfl, ite_eq_left rfl, List.filterMap_cons, List.map_cons, ← ih]
        dsimp only
        rw [select u, chosen, beq_self_eq_true]
        rfl
      | false =>
        rw [ite_eq_right Bool.false_ne_true, ← ih]
        split
        · rw [List.filterMap_cons]
          dsimp only
          rw [select u, chosen, Bool.and_false]
          rfl
        · rfl
  rw [split, List.flatMap_append, List.flatMap_cons, List.filter_append, List.filter_append, List.filterMap_append,
    List.filterMap_append, rest before fun e inside => apart e (List.mem_append_left _ inside),
    rest after fun e inside => apart e (List.mem_append_right _ inside), here, middle ts, only]
  rfl

/-- Compatibility for ordinary reads whose execution also supplies TargetKept. -/
theorem readTargets_selected {st : State σ} (well : st.WellFormed = true) {v : SValuation} (chooses : v.choosesIn st)
    {memo : List (String × Option Held)} {ref : String} {t : RefTarget}
    (one : (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v memo) = [t]) (_kept : InputsKept st t.cond) :
    ∃ c, v.holds c = true ∧ st.selectedReadTargets ref v memo = [{ t with cond := c }] :=
  readTargets_chosen well chooses one

/-- What `State.refReadVersion` gives is a read of the target it is given, at its origin. -/
theorem refReadVersion_target {st : State σ} {version : String} {ty : σ.Ty} {ref origin : String} {suffix : SPath} {target : RefTarget}
    {r : RefRead} {m : Option String} (h : st.refReadVersion version ty ref suffix origin target m = some r) :
    r.origin = origin ∧ r.target = target := by
  unfold State.refReadVersion at h
  split at h
  · obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
    cases Option.some.inj h
    exact ⟨rfl, rfl⟩
  · obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
    cases Option.some.inj h
    exact ⟨rfl, rfl⟩

theorem refReadAt_target {st : State σ} {ty : σ.Ty} {ref origin : String} {suffix : SPath} {target : RefTarget}
    {r : RefRead} {m : Option String} (h : st.refReadAt ty ref suffix origin target m = some r) :
    r.origin = origin ∧ r.target = target := by
  obtain ⟨_, _, read⟩ := Option.bind_eq_some_iff.1 h
  exact refReadVersion_target read

/-- The reads of a reference's targets are selected as the targets are. -/
theorem reads_selected {o : Option String} {v : SValuation} {memo : List (String × Option Held)}
    {f : String × RefTarget → Option RefRead} (of_ : ∀ p r, f p = some r → r.origin = p.1 ∧ r.target = p.2) :
    ∀ (l : List (String × RefTarget)) {rs : List RefRead}, l.mapM f = some rs →
      (rs.filter (RefRead.selected o v memo)).map RefRead.target =
        l.filterMap fun (name, t) => if o == some name && t.selected v memo then some t else none
  | [], rs, h => by
    simp at h
    subst h
    rfl
  | p :: l, rs, h => by
    rw [List.mapM_cons] at h
    obtain ⟨r, here, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨rest, there, h⟩ := Option.bind_eq_some_iff.1 h
    cases Option.some.inj h
    obtain ⟨origin, target⟩ := of_ p r here
    have ih := reads_selected (o := o) (v := v) (memo := memo) of_ l there
    obtain ⟨name, t⟩ := p
    dsimp only at origin target
    have same : RefRead.selected o v memo r = (o == some name && t.selected v memo) := by
      unfold RefRead.selected
      rw [origin, target]
    rw [List.filter_cons, List.filterMap_cons]
    dsimp only
    rw [same]
    cases (o == some name && t.selected v memo) with
    | true =>
      simp only [ite_true, List.map_cons, ih, target]
    | false =>
      simp only [Bool.false_eq_true, ite_false, ih]

/-- What a node that reads through a reference holds, by the one read selected. -/
theorem refRead_content {v : SValuation} {memo : List (String × Option Held)} {tyOf : String → Option σ.Ty}
    {n : SNode σ} {reads : List RefRead} {selection : RefSelection} (kind : n.kind = .val (.refRead reads selection))
    {o : Option Held}
    (one : (reads.filter (RefRead.selected (selection.origin v.took) v memo)).map
      (fun r => r.content σ v memo tyOf) = [o]) : nodeContent σ v memo tyOf n = o := by
  unfold nodeContent
  rw [kind]
  dsimp only
  cases l : reads.filter (RefRead.selected (selection.origin v.took) v memo) with
  | nil => rw [l] at one; cases one
  | cons r rest =>
    rw [l] at one
    cases rest with
    | nil => exact (List.cons.inj one).1
    | cons _ _ => cases one

/-- The value that reads through one selection give holds what the one selected read
does. -/
theorem refReadValue_content {v : SValuation} {memo : List (String × Option Held)} {tyOf : String → Option σ.Ty}
    {n : SNode σ} {reads : List RefRead} {selection : RefSelection}
    (kind : n.kind = .val (State.refReadValue selection reads)) {r : RefRead}
    (chosen : reads.filter (RefRead.selected (selection.origin v.took) v memo) = [r]) :
    nodeContent σ v memo tyOf n = r.content σ v memo tyOf := by
  have many : n.kind = .val (.refRead reads selection) → nodeContent σ v memo tyOf n = r.content σ v memo tyOf :=
    fun kind => refRead_content kind (by rw [chosen, List.map_cons, List.map_nil])
  unfold State.refReadValue at kind
  split at kind
  · next one =>
    split at kind
    · next plain =>
      simp only [Bool.and_eq_true] at plain
      have same : one = r := by
        rw [List.filter_cons] at chosen
        split at chosen
        · exact (List.cons.inj chosen).1
        · cases chosen
      subst same
      have source : one.source = none := Option.isNone_iff_eq_none.1 plain.2
      unfold nodeContent RefRead.content
      rw [kind, source]
    · exact many kind
  · exact many kind

/-- The active read uses precisely the version supplied for the contract
moment and the target from the contract's selection, with its merged guard. -/
theorem measureSource_chosen {st : State σ} (well : st.WellFormed = true) {v : SValuation}
    (chooses : v.choosesIn st) {ref m : String} {path : SPath} {versions : String → Option String}
    {t : RefTarget} (one : (st.targetsOf st.nodes.length ref).filter (RefTarget.selected v (evalAll σ v st)) = [t])
    {ty : σ.Ty} {sv : SVal} (source : st.measureSource versions ref path m = some (ty, sv)) :
    ∃ c ver origin r, v.holds c = true ∧ versions t.root = some ver ∧
      st.refReadVersion ver ty ref (path.canonical st.canon) origin { t with cond := c } (some m) = some r ∧
      st.measureLayout r = true ∧
      ∀ n : SNode σ, n.kind = .val sv →
        nodeContent σ v (evalAll σ v st) st.tyOf n = r.content σ v (evalAll σ v st) st.tyOf := by
  obtain ⟨c, active, selected⟩ := readTargets_chosen well chooses one
  unfold State.measureSource at source
  obtain ⟨partTy, _, source⟩ := Option.bind_eq_some_iff.1 source
  obtain ⟨_, _, source⟩ := Option.bind_eq_some_iff.1 source
  obtain ⟨⟨sel, ts⟩, found, source⟩ := Option.bind_eq_some_iff.1 source
  obtain ⟨_, _, source⟩ := Option.bind_eq_some_iff.1 source
  obtain ⟨rs, each, source⟩ := Option.bind_eq_some_iff.1 source
  obtain ⟨_, layouts, source⟩ := Option.bind_eq_some_iff.1 source
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj source)
  unfold State.selectedReadTargets at selected
  rw [found] at selected
  let keep := RefRead.selected (sel.origin v.took) v (evalAll σ v st)
  have targets : (rs.filter keep).map RefRead.target = [{ t with cond := c }] := by
    unfold keep
    rw [reads_selected (f := fun p => (versions p.2.root).bind fun ver =>
      st.refReadVersion ver partTy ref (path.canonical st.canon) p.1 p.2 (some m)) (by
        intro p r read
        obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 read
        exact refReadVersion_target h) ts each]
    exact selected
  cases l : rs.filter keep with
  | nil => rw [l] at targets; cases targets
  | cons r rest =>
    rw [l] at targets
    obtain ⟨here, there⟩ := List.cons.inj targets
    have inside : r ∈ rs.filter keep := by rw [l]; exact List.mem_cons_self
    obtain ⟨⟨origin, target⟩, _, read⟩ := Extend.mapM_mem _ each r (List.mem_filter.1 inside).1
    dsimp only at read
    obtain ⟨ver, version, read⟩ := Option.bind_eq_some_iff.1 read
    have eq := (refReadVersion_target read).2.symm.trans here
    subst target
    refine ⟨c, ver, origin, r, active, version, read,
      List.all_eq_true.1 (of_guard_some layouts) r (List.mem_filter.1 inside).1, fun n kind => refReadValue_content kind ?_⟩
    change rs.filter keep = [r]
    rw [l, List.map_eq_nil_iff.1 there]

end FormsProof

end Kernel
