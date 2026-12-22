import Whitefoot.StateProof.Call

/-!
# The exit's view describes the frame of the return (#903)

Piece 10 of part L8 reads an exit's obligations in the state `exitState`
gives them: the exit's view (`exitView`), whose result binder reads the
returned value and each parameter its version at the function's entry, and
for a routed postcondition that view on its route (`State.onRoute`). This
file shows that a state covering the arrival at the exit gives a view that
describes the frame of the return (`exitView_modelsUnder`) under the
valuation that gives the view's own roots no place (`viewValuation`), and
that the view on a route describes the frame of the return with the route's
field binders bound to the payload's fields (`onRoute_models`).

The view adds a node, roots and names to the covering state and keeps its
facts. Its nodes are named apart from the state's, its roots apart from the
state's roots and from the roots the state's nodes read, and every name it
makes begins `exit `, so it is no entry version and no named const
(`ExitName`). The state's nodes then have the same contents in the view
under that valuation (`view_contents`), its roots agree with the stores as
they did (`roots_view`), and its facts hold in the frame of the view's
values (`oldFacts_view`).
-/

namespace Kernel
namespace ExitProof

open StateProof

variable {σ : StateSetting}

/-! ## Names the views make -/

/-- A fresh name begins with the name it was asked for. -/
theorem go_prefix (U : List String) : ∀ (n : Nat) (x : String),
    ∃ s, (freshName.go U n x).toList = x.toList ++ s
  | 0, x => ⟨[], by rw [List.append_nil]; first | rfl | simp [freshName.go]⟩
  | n + 1, x => by
    rw [RelSubst.go_succ]
    split
    · obtain ⟨s, hs⟩ := go_prefix U n (x ++ "'")
      have hq : "'".toList = ['\''] := by decide
      refine ⟨'\'' :: s, ?_⟩
      rw [hs, String.toList_append, hq, List.append_assoc] <;> rfl
    · exact ⟨[], (List.append_nil _).symm⟩

theorem unused_prefix (st : State σ) (base : String) (extra : List String) :
    ∃ s, (st.unused base extra).toList = base.toList ++ s := by
  unfold State.unused freshName
  exact go_prefix _ _ base

/-- A name `State.unused` gives is none of the names it is chosen apart
from. -/
theorem unused_fresh (st : State σ) (base : String) (extra : List String) :
    st.unused base extra ∉ extra ∧ st.unused base extra ∉ st.nodes.map (·.name) ∧
      st.unused base extra ∉ st.roots.map (·.1) := by
  have h := RelSubst.freshName_not_mem (extra ++ st.nodes.map (·.name) ++ st.aliases.map (·.1) ++
    st.roots.map (·.1) ++ st.facts.map (·.id)) base
  refine ⟨fun hm => h ?_, fun hm => h ?_, fun hm => h ?_⟩
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hm)))
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hm)))
  · exact List.mem_append_left _ (List.mem_append_right _ hm)

/-- A name the views make: it begins `exit `. -/
def ExitName (s : String) : Prop := ∃ t, s.toList = 'e' :: 'x' :: 'i' :: 't' :: ' ' :: t

theorem exitName_append {s : String} (h : ExitName s) (t : String) : ExitName (s ++ t) := by
  obtain ⟨u, hu⟩ := h
  exact ⟨u ++ t.toList, by rw [String.toList_append, hu] <;> rfl⟩

theorem exitName_unused (st : State σ) {base : String} (h : ExitName base) (extra : List String) :
    ExitName (st.unused base extra) := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨s, hs⟩ := unused_prefix st base extra
  exact ⟨u ++ s, by rw [hs, hu] <;> rfl⟩

theorem exitName_parameter : ExitName "exit parameter " :=
  ⟨"parameter ".toList, by first | decide | decide +kernel⟩

theorem exitName_result : ExitName "exit result" :=
  ⟨"result".toList, by first | decide | decide +kernel⟩

theorem exitName_resultVersion : ExitName "exit result version" :=
  ⟨"result version".toList, by first | decide | decide +kernel⟩

theorem exitName_routeLit : ExitName "exit route " :=
  ⟨"route ".toList, by first | decide | decide +kernel⟩

/-- The site of a routed postcondition's obligation at an exit. -/
theorem exitName_route (i : Nat) : ExitName s!"exit route {i}" := by
  repeat' apply exitName_append
  first
    | exact exitName_routeLit
    | exact exitName_append exitName_routeLit _

/-- A name the views make is no entry version. -/
theorem exitName_ne_entry {s : String} (h : ExitName s) (y : String) : s ≠ entryVerName y := by
  intro he
  obtain ⟨t, ht⟩ := h
  have h2 : s.toList = ("entry " ++ y).toList := congrArg String.toList he
  have hen : "entry ".toList = ['e', 'n', 't', 'r', 'y', ' '] := by decide
  rw [ht, String.toList_append, hen] at h2
  have h3 : 'x' = 'n' := (List.cons.inj (List.cons.inj h2).2).1
  exact absurd h3 (by decide)

/-- A name the views make is no named const: it has a space. -/
theorem exitName_not_const (hl : StateLaws σ) {s : String} (h : ExitName s) : (σ.constant s).isNone = true := by
  cases hc : σ.constant s with
  | none => rfl
  | some _ =>
    obtain ⟨t, ht⟩ := h
    have hsp : ' ' ∈ s.toList := by
      rw [ht]
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ List.mem_cons_self)))
    exact absurd List.mem_cons_self (hl.const_names s (by rw [hc]; rfl) ' ' hsp)

/-! ## Lists -/

theorem lookup_none_of_not_mem {β : Type} {l : List (String × β)} {k : String} (h : k ∉ l.map (·.1)) :
    l.lookup k = none := by
  cases hl : l.lookup k with
  | none => rfl
  | some b => exact absurd (List.mem_map.2 ⟨(k, b), mem_of_lookup _ hl, rfl⟩) h

theorem key_of_lookup {β : Type} {l : List (String × β)} {k : String} {b : β} (h : l.lookup k = some b) :
    k ∈ l.map (·.1) :=
  List.mem_map.2 ⟨(k, b), mem_of_lookup _ h, rfl⟩

theorem lookup_isSome_of_mem {β : Type} {l : List (String × β)} {k : String} {b : β}
    (h : (k, b) ∈ l) : (l.lookup k).isSome = true := by
  induction l with
  | nil => cases h
  | cons q l ih =>
    obtain ⟨k', b'⟩ := q
    rw [List.lookup_cons]
    cases hk : k == k'
    · rcases List.mem_cons.1 h with he | h
      · simp only [Prod.mk.injEq] at he
        rw [he.1] at hk
        simp at hk
      · exact ih h
    · rfl

theorem find?_append_none {α : Type} (N l : List α) (p : α → Bool) (h : ∀ x ∈ N, p x = false) :
    (N ++ l).find? p = l.find? p := by
  induction N with
  | nil => rfl
  | cons n N ih =>
    have hb : p n = false := h n List.mem_cons_self
    simp only [List.cons_append, List.find?_cons, hb]
    exact ih (fun m hm => h m (List.mem_cons_of_mem _ hm))

theorem noRepeat_cons_of {x : String} {xs : List String} (hx : x ∉ xs) (h : noRepeat xs = true) :
    noRepeat (x :: xs) = true := by
  have hc : xs.contains x = false := by
    cases hc : xs.contains x
    · rfl
    · exact absurd (List.contains_iff_mem.1 hc) hx
  show (!xs.contains x && noRepeat xs) = true
  rw [hc, h]
  rfl

/-- Two members of a list with distinct names are one where they have one
name. -/
theorem eq_of_name {α : Type} (name : α → String) {l : List α} (hn : (l.map name).Nodup)
    {a b : α} (ha : a ∈ l) (hb : b ∈ l) (he : name a = name b) : a = b := by
  induction l with
  | nil => cases ha
  | cons c l ih =>
    rw [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.1 ha with ha | ha <;> rcases List.mem_cons.1 hb with hb | hb
    · rw [ha, hb]
    · rw [ha] at he
      exact absurd (List.mem_map.2 ⟨b, hb, he.symm⟩) hn.1
    · rw [hb] at he
      exact absurd (List.mem_map.2 ⟨a, ha, he⟩) hn.1
    · exact ih hn.2 ha hb

theorem has_false {st : State σ} {y : String} (h : y ∉ st.nodes.map (·.name)) : st.has y = false := by
  cases hh : st.has y
  · rfl
  · obtain ⟨n, hn, hne⟩ := node_of_has hh
    exact absurd (List.mem_map.2 ⟨n, hn, hne⟩) h

theorem has_of_isVer {st : State σ} {x : String} (h : st.isVer x = true) : st.has x = true := by
  unfold State.isVer at h
  unfold State.has
  cases hn : st.node? x with
  | none => rw [hn] at h; simp at h
  | some n => rfl

theorem has_of_mem {st : State σ} {n : SNode σ} (hn : n ∈ st.nodes) : st.has n.name = true := by
  show (st.nodes.find? (·.name == n.name)).isSome = true
  exact List.find?_isSome.2 ⟨n, hn, by simp⟩

/-- A name no node of a state has has no content. -/
theorem content_none {st : State σ} {v : SValuation} {y : String} (h : st.has y = false) :
    contentIn (evalAll σ v st) y = none := by
  cases hc : contentIn (evalAll σ v st) y with
  | none => rfl
  | some hd =>
    obtain ⟨n, hn, hne⟩ := node_of_content hc
    have h2 := has_of_mem hn
    rw [hne, h] at h2
    cases h2

/-! ## The valuation of a view -/

/-- What a node's definition gives it is one under the valuation of a view,
where the roots its content reads have their places. -/
theorem nodeContent_view (st T : State σ) (v : SValuation) (memo : List (String × Option Held))
    (tyOf : String → Option σ.Ty) (n : SNode σ)
    (hP : ∀ R ∈ n.placeRoots, (viewValuation st T v).place R = v.place R) :
    nodeContent σ (viewValuation st T v) memo tyOf n = nodeContent σ v memo tyOf n := by
  obtain ⟨nm, kind, ty⟩ := n
  cases kind with
  | val sv =>
    cases sv with
    | slot ver src path =>
      have h := hP src.root (by simp [SNode.placeRoots])
      simp only [nodeContent, h] <;> rfl
    | projection ver src =>
      have h := hP src.root (by simp [SNode.placeRoots])
      simp only [nodeContent, h] <;> rfl
    | ref ts =>
      have hf : ts.find? (RefTarget.selected (viewValuation st T v) memo) =
          ts.find? (RefTarget.selected v memo) := rfl
      cases hfind : ts.find? (RefTarget.selected v memo) with
      | none => simp only [nodeContent, hf, hfind]
      | some t =>
        have h := hP t.root (by
          simp only [SNode.placeRoots]
          exact List.mem_map.2 ⟨t, List.mem_of_find?_eq_some hfind, rfl⟩)
        simp only [nodeContent, hf, hfind, h] <;> rfl
    | _ => rfl
  | ver vr =>
    cases vr with
    | slots old src path w =>
      have h := hP src.root (by simp [SNode.placeRoots])
      simp only [nodeContent, h] <;> rfl
    | region old src row =>
      have h := hP src.root (by simp [SNode.placeRoots])
      simp only [nodeContent, h] <;> rfl
    | _ => rfl

theorem evalNode_view (st T : State σ) (v : SValuation) (memo : List (String × Option Held))
    (tyOf : String → Option σ.Ty) (n : SNode σ)
    (hP : ∀ R ∈ n.placeRoots, (viewValuation st T v).place R = v.place R) :
    evalNode σ (viewValuation st T v) memo tyOf n = evalNode σ v memo tyOf n := by
  unfold evalNode
  rw [nodeContent_view st T v memo tyOf n hP]

/-- The valuation of a view places each root the view does not add as the
valuation it is made from does. -/
theorem view_place {st T : State σ} {v : SValuation} {R : String}
    (h : ¬((T.rootVer R).isSome = true ∧ (st.rootVer R).isNone = true)) :
    (viewValuation st T v).place R = v.place R := by
  show (if ((T.rootVer R).isSome && (st.rootVer R).isNone) = true then none else v.place R) = v.place R
  have hn : ¬((T.rootVer R).isSome && (st.rootVer R).isNone) = true := fun hc => h (by
    rw [Bool.and_eq_true] at hc
    exact hc)
  exact ite_eq_right hn

/-- A root the view adds has no place under its valuation. -/
theorem view_place_new {st T : State σ} {v : SValuation} {R : String}
    (h1 : (T.rootVer R).isSome = true) (h2 : st.rootVer R = none) :
    (viewValuation st T v).place R = none := by
  show (if ((T.rootVer R).isSome && (st.rootVer R).isNone) = true then none else v.place R) = none
  rw [h1, h2]
  rfl

/-! ## A state and a view that grows it -/

section Grow

variable {st T : State σ} {N : List (SNode σ)}

theorem grow_sub (hN : T.nodes = N ++ st.nodes) : ∀ n ∈ st.nodes, n ∈ T.nodes := by
  intro n hn
  rw [hN]
  exact List.mem_append_right _ hn

theorem grow_node? (hN : T.nodes = N ++ st.nodes) {y : String} (hy : y ∉ N.map (·.name)) :
    T.node? y = st.node? y := by
  unfold State.node?
  rw [hN]
  exact find?_append_none N st.nodes _ (fun n hn => by
    show (n.name == y) = false
    cases hb : n.name == y
    · rfl
    · exact absurd (List.mem_map.2 ⟨n, hn, beq_iff_eq.1 hb⟩) hy)

/-- A view's nodes that are the state's have the contents they have in the
state, under the valuation of the view, where the roots the view adds are
none the state's nodes read. -/
theorem view_contents (v : SValuation) (hN : T.nodes = N ++ st.nodes)
    (hnr : noRepeat (st.nodes.map (·.name)) = true) (hro : readsOlder st.nodes = true)
    (hnr' : noRepeat (T.nodes.map (·.name)) = true) (hro' : readsOlder T.nodes = true)
    (hR : ∀ R, (T.rootVer R).isSome = true → (st.rootVer R).isNone = true → R ∉ st.nodeRoots) :
    ∀ n ∈ st.nodes, contentIn (evalAll σ (viewValuation st T v) T) n.name = contentIn (evalAll σ v st) n.name := by
  have hsub := grow_sub hN
  have hev : ∀ n ∈ st.nodes, ∀ memo tyOf,
      evalNode σ (viewValuation st T v) memo tyOf n = evalNode σ v memo tyOf n := by
    intro n hn memo tyOf
    refine evalNode_view st T v memo tyOf n (fun R hR' => view_place (fun ⟨h1, h2⟩ => ?_))
    exact hR R h1 h2 (List.mem_flatMap.2 ⟨n, hn, hR'⟩)
  refine contents_agree v (evalAll σ v st) (evalAll σ (viewValuation st T v) T) st.tyOf T.tyOf st.nodes hro
    (fun k hk => fold_content v st.tyOf st.nodes hnr hro k hk) (fun k hk => ?_)
    (fun k hk => by rw [tyOf_of_mem hnr hk, tyOf_of_mem hnr' (hsub k hk)])
  rw [evalAll_eq]
  exact (fold_content (viewValuation st T v) T.tyOf T.nodes hnr' hro' k (hsub k hk)).trans (hev k hk _ _)

/-- A name that is no node the view adds has its content and node in the
view as in the state. -/
theorem view_old (v : SValuation) (hN : T.nodes = N ++ st.nodes)
    (hc : ∀ n ∈ st.nodes, contentIn (evalAll σ (viewValuation st T v) T) n.name = contentIn (evalAll σ v st) n.name)
    {y : String} (hy : y ∉ N.map (·.name)) :
    contentIn (evalAll σ (viewValuation st T v) T) y = contentIn (evalAll σ v st) y ∧ T.node? y = st.node? y := by
  have hnode := grow_node? hN hy
  refine ⟨?_, hnode⟩
  cases hs : st.has y
  · have hT : T.has y = false := by
      unfold State.has
      rw [hnode]
      exact hs
    rw [content_none hT, content_none hs]
  · obtain ⟨n, hn, hne⟩ := node_of_has hs
    rw [← hne]
    exact hc n hn

theorem lookup_agree {M M' : List (String × Option Held)} (hnr : noRepeat (st.nodes.map (·.name)) = true)
    (hnr' : noRepeat (T.nodes.map (·.name)) = true) (hsub : ∀ n ∈ st.nodes, n ∈ T.nodes)
    (hc : ∀ n ∈ st.nodes, contentIn M' n.name = contentIn M n.name) (entry now : Store)
    (history : σ.History) (y : String) (hy : st.has y = true ∨ T.has y = false) :
    (frameOf σ st M entry now history).lookup y = (frameOf σ T M' entry now history).lookup y := by
  rw [frame_lookup _ _ _ _ hnr, frame_lookup _ _ _ _ hnr']
  rcases hy with hy | hy
  · obtain ⟨n, hn, hne⟩ := node_of_has hy
    rw [← hne, node?_of_mem hnr hn, node?_of_mem hnr' (hsub n hn)]
    exact frameEntry_eq n (hc n hn).symm
  · have hy0 : st.has y = false := by
      cases hh : st.has y
      · rfl
      · obtain ⟨n, hn, hne⟩ := node_of_has hh
        have h' : T.has y = true := by
          rw [← hne]
          exact has_of_mem (hsub n hn)
        rw [h'] at hy
        cases hy
    rw [node?_none_of_has hy0, node?_none_of_has hy]
    rfl

theorem fact_names_view (hcn : ∀ n ∈ T.nodes, (σ.constant n.name).isNone = true) {s : Stated}
    (hrv : st.readsValues s = true) : ∀ y ∈ s.names, st.has y = true ∨ T.has y = false := by
  intro y hy
  have h := List.all_eq_true.1 hrv y hy
  simp only [Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with h | ⟨hc, _⟩
  · exact Or.inl (has_of_isVal h)
  · refine Or.inr ?_
    cases hh : T.has y
    · rfl
    · obtain ⟨n, hn, hne⟩ := node_of_has hh
      have hnone := hcn n hn
      rw [hne] at hnone
      rw [Option.isNone_iff_eq_none.1 hnone] at hc
      simp at hc

theorem holds_view {M M' : List (String × Option Held)} (hnr : noRepeat (st.nodes.map (·.name)) = true)
    (hnr' : noRepeat (T.nodes.map (·.name)) = true) (hsub : ∀ n ∈ st.nodes, n ∈ T.nodes)
    (hc : ∀ n ∈ st.nodes, contentIn M' n.name = contentIn M n.name)
    (hcn : ∀ n ∈ T.nodes, (σ.constant n.name).isNone = true) (entry now : Store) (history : σ.History)
    (s : Stated) (hrv : st.readsValues s = true) (hsc : s.scoped = true) :
    Holds σ.toRelSetting (frameOf σ st M entry now history) s ↔
      Holds σ.toRelSetting (frameOf σ T M' entry now history) s := by
  have hn : ∀ y ∈ s.names, (frameOf σ st M entry now history).lookup y =
      ({ frameOf σ st M entry now history with roots := (frameOf σ T M' entry now history).roots } :
        RelFrame σ.toRelSetting).lookup y :=
    fun y hy => lookup_agree hnr hnr' hsub hc entry now history y (fact_names_view hcn hrv y hy)
  exact holds_roots (frameOf σ st M entry now history) (frameOf σ T M' entry now history).roots s
    (statedAgree_of_names _ _ s hsc hn)

theorem route_clause (hw : st.WellFormed = true) : ∀ f ∈ st.facts, st.routeReads f.route = true := by
  simp only [State.WellFormed, Bool.and_eq_true, List.all_eq_true] at hw
  exact fun f hf => (hw.2.1.2 f hf).1

/-- The facts of a state hold in the frame of a view's values where they held
in the frame of the state's. -/
theorem oldFacts_view {v v' : SValuation} (hw : st.WellFormed = true)
    (hnr' : noRepeat (T.nodes.map (·.name)) = true) (hsub : ∀ n ∈ st.nodes, n ∈ T.nodes)
    (hcn : ∀ n ∈ T.nodes, (σ.constant n.name).isNone = true)
    (hc : ∀ n ∈ st.nodes, contentIn (evalAll σ v' T) n.name = contentIn (evalAll σ v st) n.name)
    (hholds : ∀ c, v'.holds c = v.holds c) {entry now : Store} {history : σ.History}
    (h : FactsHold σ st v entry now history) :
    ∀ fact ∈ st.facts, v'.holds fact.cond = true →
      (fact.Selected (frameOf σ T (evalAll σ v' T) entry now history) →
        Holds σ.toRelSetting (frameOf σ T (evalAll σ v' T) entry now history) fact.stated) ∧
      (fact.source = .type → ∀ x ∈ fact.stated.names, T.isVal x = true →
        (contentIn (evalAll σ v' T) x).isSome = true) := by
  intro fact hf hcond
  obtain ⟨h1, h2⟩ := h fact hf (by rw [← hholds]; exact hcond)
  obtain ⟨hnr, _, _, hfacts⟩ := wf_parts hw
  have hfs := hfacts fact hf
  refine ⟨fun hsel => (holds_view hnr hnr' hsub hc hcn entry now history fact.stated hfs.1 hfs.2).1 (h1 ?_), ?_⟩
  · have hr := route_clause hw fact hf
    unfold Fact.Selected at hsel ⊢
    cases he : fact.route with
    | none => trivial
    | some p =>
      obtain ⟨x, tag⟩ := p
      rw [he] at hsel hr
      simp only [State.routeReads, Bool.and_eq_true] at hr
      exact (holds_view hnr hnr' hsub hc hcn entry now history (routeTest x tag) hr.2 rfl).2 hsel
  · intro hty x hxn hval
    have hrv := List.all_eq_true.1 hfs.1 x hxn
    simp only [Bool.or_eq_true, Bool.and_eq_true] at hrv
    rcases hrv with hv | ⟨hcst, _⟩
    · obtain ⟨n, hn, hne, _⟩ := isVal_mem hv
      have h3 := h2 hty x hxn hv
      rw [← hne] at h3 ⊢
      rw [hc n hn]
      exact h3
    · exfalso
      obtain ⟨n, hn, hne, _⟩ := isVal_mem hval
      have h4 := hcn n hn
      rw [hne] at h4
      rw [Option.isNone_iff_eq_none.1 h4] at hcst
      simp at hcst

/-- The parts of `State.WellFormed` a view reads: roots name versions, and
each formal referent's root is no name's root, has an entry version and a
captured value. -/
theorem roots_isVer (hw : st.WellFormed = true) : ∀ rr ∈ st.roots, st.isVer rr.2 = true := by
  simp only [State.WellFormed, Bool.and_eq_true] at hw
  have hk := hw.2.1.1.1
  unfold State.nodeKinds at hk
  rw [Bool.and_eq_true] at hk
  exact List.all_eq_true.1 hk.1

theorem known_clause (hw : st.WellFormed = true) : ∀ R d, (R, d) ∈ st.known →
    (!(st.names.any (·.2 == R)) && st.isVer (entryVerName R) && st.isVal d.capture) = true := by
  simp only [State.WellFormed, Bool.and_eq_true] at hw
  exact fun R d h => List.all_eq_true.1 hw.2.2.2.2 (R, d) h

theorem formal?_view (hw : st.WellFormed = true) (hk : T.known = st.known) {R : String}
    (hn : ∀ p ∈ T.names, p.2 ≠ R) : T.formal? R = st.formal? R := by
  have hT : T.names.any (·.2 == R) = false :=
    List.any_eq_false.2 (fun p hp h => hn p hp (by simpa using h))
  unfold State.formal?
  rw [hT, hk]
  cases hs : st.names.any (·.2 == R)
  · rfl
  · cases hl : st.known.lookup R with
    | none => simp
    | some d =>
      exfalso
      have h := known_clause hw R d (mem_of_lookup _ hl)
      rw [hs] at h
      simp at h

theorem isVer_of_node? {y : String} (h : T.node? y = st.node? y) : T.isVer y = st.isVer y := by
  unfold State.isVer
  rw [h]

theorem has_of_node? {y : String} (h : T.node? y = st.node? y) : T.has y = st.has y := by
  unfold State.has
  rw [h]

theorem tyOf_of_node? {y : String} (h : T.node? y = st.node? y) : T.tyOf y = st.tyOf y := by
  unfold State.tyOf
  rw [h]

/-- A root of the view with a place under its valuation is a root of the
state, and agrees with the stores as it did. -/
theorem roots_view {a : ArrivalAt σ} {v : SValuation} (hw : st.WellFormed = true) (hcv : CoversUnder σ st a v)
    (Old : String → Prop)
    (hold : ∀ y, Old y → contentIn (evalAll σ (viewValuation st T v) T) y = contentIn (evalAll σ v st) y ∧
      T.node? y = st.node? y)
    (hent : ∀ y, Old (entryVerName y)) (hst : ∀ y, st.has y = true → Old y)
    (hk : T.known = st.known)
    (hroots : ∀ rr ∈ T.roots, rr ∈ st.roots ∨ st.rootVer rr.1 = none)
    (hnames : ∀ p ∈ T.names, st.rootVer p.2 = none) :
    ∀ rr ∈ T.roots, ∀ p, (viewValuation st T v).place rr.1 = some p →
      RootAgreement T (evalAll σ (viewValuation st T v) T) a.entry a.store rr.1 rr.2 p := by
  intro rr hrr p hp
  have hTv : (T.rootVer rr.1).isSome = true := lookup_isSome_of_mem hrr
  have hsome : st.rootVer rr.1 ≠ none := by
    intro hnone
    rw [view_place_new hTv hnone] at hp
    cases hp
  have hmem : rr ∈ st.roots := (hroots rr hrr).resolve_right hsome
  have hsv : (st.rootVer rr.1).isSome = true := lookup_isSome_of_mem hmem
  have hp' : v.place rr.1 = some p := by
    have hvp : (viewValuation st T v).place rr.1 = v.place rr.1 :=
      view_place (fun h => hsome (Option.isNone_iff_eq_none.1 h.2))
    rw [hvp] at hp
    exact hp
  obtain ⟨_, hplace, _, hrs, _⟩ := hcv
  obtain ⟨p', hpa, hra⟩ := hrs rr hmem
  rw [← hplace, hp'] at hpa
  cases hpa
  -- the root is no name's of the view
  have hform : T.formal? rr.1 = st.formal? rr.1 := by
    refine formal?_view hw hk (fun q hq he => ?_)
    have h0 := hnames q hq
    rw [he] at h0
    exact hsome h0
  have hverOld : Old rr.2 := hst _ (has_of_isVer (roots_isVer hw rr hmem))
  obtain ⟨hcv2, hnv2⟩ := hold rr.2 hverOld
  unfold RootAgreement at hra ⊢
  rw [hform]
  cases hfo : st.formal? rr.1 with
  | none =>
    rw [hfo] at hra
    obtain ⟨h1, h2, h3⟩ := hra
    refine ⟨by rw [hcv2]; exact h1, fun h ty hh ht => h2 h ty hh (by rw [← tyOf_of_node? hnv2]; exact ht),
      fun hhas => ?_⟩
    obtain ⟨hce, hne⟩ := hold (entryVerName rr.1) (hent _)
    rw [has_of_node? hne] at hhas
    obtain ⟨h4, h5⟩ := h3 hhas
    exact ⟨by rw [hce]; exact h4, fun h ty hh ht => h5 h ty hh (by rw [← tyOf_of_node? hne]; exact ht)⟩
  | some d =>
    rw [hfo] at hra
    have hkn : (rr.1, d) ∈ st.known := by
      unfold State.formal? at hfo
      split at hfo
      · cases hfo
      · exact mem_of_lookup _ hfo
    have hkc := known_clause hw rr.1 d hkn
    simp only [Bool.and_eq_true] at hkc
    have hcapOld : Old d.capture := hst _ (has_of_isVal hkc.2)
    obtain ⟨hcc, _⟩ := hold d.capture hcapOld
    obtain ⟨hce, hne⟩ := hold (entryVerName rr.1) (hent _)
    obtain ⟨hcb, _⟩ := hold (entryVerName d.parameter) (hent _)
    refine formalAgreement_of_lookups (st := st) (st' := T) (fun x _ => ?_) hcc.symm hcb.symm ?_ ?_
      (tyOf_of_node? hne).symm (tyOf_of_node? hnv2).symm ?_ ?_ hra
    · obtain ⟨hc1, hn1⟩ := hold (entryVerName x) (hent _)
      exact ⟨(tyOf_of_node? hn1).symm, hc1.symm⟩
    · unfold contentValue
      rw [hce]
    · unfold contentValue
      rw [hcv2]
    · rw [isVer_of_node? hne]
      exact hkc.1.2
    · rw [isVer_of_node? hnv2]
      exact roots_isVer hw rr hmem

end Grow

/-! ## The exit's view -/

/-- One parameter's step of the exit's view: a root of its own holding the
parameter's entry version, which the parameter's name reads. -/
def paramStep (s : State σ) (p : String × σ.Ty × Bool) : State σ :=
  let root := s.unused ("exit parameter " ++ p.1) s.nodeRoots
  { s.setRoot root (entryVerName p.1) with names := (p.1, root) :: s.names }

/-- The result's step of the exit's view. -/
def resultStep (res r : String) (s : State σ) : State σ :=
  let root := s.unused "exit result" s.nodeRoots
  s.declare res root r (s.unused "exit result version" [root])

theorem exitView_eq (sig : EntrySig σ) (st : State σ) (r : String) :
    exitView sig st r = resultStep sig.contract.result r (sig.params.foldl paramStep { st with names := [] }) :=
  rfl

/-- What the parameters' steps keep and add. -/
structure PInv (st s : State σ) (ps : List (String × σ.Ty × Bool)) : Prop where
  nodes : s.nodes = st.nodes
  aliases : s.aliases = st.aliases
  facts : s.facts = st.facts
  joins : s.joins = st.joins
  known : s.known = st.known
  names : ∀ q ∈ s.names, q.1 ∈ ps.map (·.1) ∧ st.rootVer q.2 = none ∧ q.2 ∉ st.nodeRoots ∧
    s.rootVer q.2 = some (entryVerName q.1)
  roots : ∀ rr ∈ s.roots, rr ∈ st.roots ∨ (st.rootVer rr.1 = none ∧ rr.1 ∉ st.nodeRoots)
  old : ∀ k, (st.rootVer k).isSome = true → s.rootVer k = st.rootVer k

theorem nodeRoots_of_nodes {s t : State σ} (h : s.nodes = t.nodes) : s.nodeRoots = t.nodeRoots := by
  unfold State.nodeRoots
  rw [h]

theorem rootVer_key {s : State σ} {k v : String} (h : s.rootVer k = some v) : k ∈ s.roots.map (·.1) :=
  key_of_lookup h

theorem pinv_step {st s : State σ} {ps : List (String × σ.Ty × Bool)} (hs : PInv st s ps)
    {p : String × σ.Ty × Bool} (hp : p ∈ ps) :
    PInv st (paramStep s p) ps ∧ (∀ q ∈ s.names, q ∈ (paramStep s p).names) ∧
      ∃ R, (p.1, R) ∈ (paramStep s p).names := by
  obtain ⟨hfn, _, hfr⟩ := unused_fresh s ("exit parameter " ++ p.1) s.nodeRoots
  generalize hR : s.unused ("exit parameter " ++ p.1) s.nodeRoots = R at hfn hfr
  have hstep : paramStep s p = { s.setRoot R (entryVerName p.1) with names := (p.1, R) :: s.names } := by
    unfold paramStep
    rw [hR]
  have hsR : s.rootVer R = none := lookup_none_of_not_mem hfr
  have hstR : st.rootVer R = none := by
    cases h : st.rootVer R with
    | none => rfl
    | some w =>
      have := hs.old R (by rw [h]; rfl)
      rw [hsR, h] at this
      cases this
  have hnr : R ∉ st.nodeRoots := by
    rw [← nodeRoots_of_nodes hs.nodes]
    exact hfn
  have hver : ∀ k, k ≠ R → (paramStep s p).rootVer k = s.rootVer k := by
    intro k hk
    rw [hstep]
    exact setRoot_rootVer_ne s (entryVerName p.1) hk
  have hverR : (paramStep s p).rootVer R = some (entryVerName p.1) := by
    rw [hstep]
    exact setRoot_rootVer_self s R (entryVerName p.1)
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ⟨R, ?_⟩⟩
  · rw [hstep]; exact hs.nodes
  · rw [hstep]; exact hs.aliases
  · rw [hstep]; exact hs.facts
  · rw [hstep]; exact hs.joins
  · rw [hstep]; exact hs.known
  · intro q hq
    rw [hstep] at hq
    rcases List.mem_cons.1 hq with rfl | hq
    · exact ⟨List.mem_map.2 ⟨p, hp, rfl⟩, hstR, hnr, hverR⟩
    · obtain ⟨h1, h2, h3, h4⟩ := hs.names q hq
      have hne : q.2 ≠ R := fun he => by rw [he, hsR] at h4; cases h4
      exact ⟨h1, h2, h3, by rw [hver _ hne]; exact h4⟩
  · intro rr hrr
    rw [hstep] at hrr
    change rr ∈ (R, entryVerName p.1) :: s.roots.filter (·.1 != R) at hrr
    rcases List.mem_cons.1 hrr with rfl | hrr
    · exact Or.inr ⟨hstR, hnr⟩
    · exact hs.roots rr (List.mem_filter.1 hrr).1
  · intro k hk
    have hne : k ≠ R := fun he => by rw [he, hstR] at hk; cases hk
    rw [hver k hne]
    exact hs.old k hk
  · intro q hq
    rw [hstep]
    exact List.mem_cons_of_mem _ hq
  · rw [hstep]
    exact List.mem_cons_self

theorem pinv_fold (st : State σ) (ps : List (String × σ.Ty × Bool)) :
    ∀ (l : List (String × σ.Ty × Bool)) (s : State σ), (∀ p ∈ l, p ∈ ps) → PInv st s ps →
      PInv st (l.foldl paramStep s) ps ∧ (∀ q ∈ s.names, q ∈ (l.foldl paramStep s).names) ∧
        ∀ p ∈ l, ∃ R, (p.1, R) ∈ (l.foldl paramStep s).names
  | [], s, _, hs => ⟨hs, fun _ h => h, (fun _ h => by cases h)⟩
  | p :: l, s, hl, hs => by
    obtain ⟨hs', hk', ⟨R, hR⟩⟩ := pinv_step hs (hl p List.mem_cons_self)
    obtain ⟨h1, h2, h3⟩ := pinv_fold st ps l (paramStep s p) (fun q hq => hl q (List.mem_cons_of_mem _ hq)) hs'
    refine ⟨h1, fun q hq => h2 q (hk' q hq), fun q hq => ?_⟩
    rcases List.mem_cons.1 hq with rfl | hq
    · exact ⟨R, h2 _ hR⟩
    · exact h3 q hq

theorem pinv_init (st : State σ) (ps : List (String × σ.Ty × Bool)) : PInv st { st with names := [] } ps :=
  ⟨rfl, rfl, rfl, rfl, rfl, (fun _ h => by cases h), fun rr h => Or.inl h, fun _ _ => rfl⟩

theorem declare_eq (s : State σ) (x root v ver : String) {ty : σ.Ty} (h : s.tyOf (s.canon v) = some ty) :
    s.declare x root v ver =
      { (s.addNode ver (.ver (.value (s.canon v))) ty).setRoot root ver with names := (x, root) :: s.names } := by
  simp only [State.declare, h]

/-- What the exit's view is, as the frame of the return reads it. -/
structure ViewShape (st S : State σ) (sig : EntrySig σ) (x V0 R0 : String) (ty : σ.Ty) : Prop where
  nodes : S.nodes = ⟨V0, .ver (.value x), ty⟩ :: st.nodes
  v0 : V0 ∉ st.nodes.map (·.name)
  exitV0 : ExitName V0
  aliases : S.aliases = st.aliases
  facts : S.facts = st.facts
  joins : S.joins = st.joins
  known : S.known = st.known
  res : S.names.lookup sig.contract.result = some R0
  resVer : S.rootVer R0 = some V0
  params : ∀ p ∈ sig.params, ∃ R, S.names.lookup p.1 = some R ∧ S.rootVer R = some (entryVerName p.1)
  nameKeys : ∀ q ∈ S.names, q.1 = sig.contract.result ∨ q.1 ∈ sig.params.map (·.1)
  nameRoots : ∀ q ∈ S.names, st.rootVer q.2 = none
  roots : ∀ rr ∈ S.roots, rr ∈ st.roots ∨ (st.rootVer rr.1 = none ∧ rr.1 ∉ st.nodeRoots)
  old : ∀ k, (st.rootVer k).isSome = true → S.rootVer k = st.rootVer k

theorem exitView_shape (sig : EntrySig σ) (st : State σ) (r : String) {ty : σ.Ty}
    (hty : st.tyOf (st.canon r) = some ty)
    (hnd : (sig.contract.result :: sig.params.map (·.1)).Nodup) :
    ∃ V0 R0, ViewShape st (exitView sig st r) sig (st.canon r) V0 R0 ty := by
  obtain ⟨hP, hkeep, hall⟩ := pinv_fold st sig.params sig.params { st with names := [] } (fun _ h => h)
    (pinv_init st sig.params)
  generalize hS1 : sig.params.foldl paramStep { st with names := [] } = S1 at hP hkeep hall
  rw [exitView_eq, hS1]
  simp only [resultStep]
  obtain ⟨hfn0, _, hfr0⟩ := unused_fresh S1 "exit result" S1.nodeRoots
  generalize hR0 : S1.unused "exit result" S1.nodeRoots = R0 at hfn0 hfr0 ⊢
  obtain ⟨_, hfn1, _⟩ := unused_fresh S1 "exit result version" [R0]
  have hx1 := exitName_unused S1 exitName_resultVersion [R0]
  generalize hV0 : S1.unused "exit result version" [R0] = V0 at hfn1 hx1 ⊢
  have hcanon : S1.canon r = st.canon r := by
    unfold State.canon
    rw [hP.aliases]
  have htyS1 : S1.tyOf (S1.canon r) = some ty := by
    rw [hcanon, tyOf_of_node? (st := st) (T := S1) (y := st.canon r) (by unfold State.node?; rw [hP.nodes])]
    exact hty
  rw [declare_eq S1 _ R0 r V0 htyS1, hcanon]
  have hhas : S1.has V0 = false := has_false hfn1
  have hv0 : V0 ∉ st.nodes.map (·.name) := by rw [← hP.nodes]; exact hfn1
  have hsR0 : S1.rootVer R0 = none := lookup_none_of_not_mem hfr0
  have hstR0 : st.rootVer R0 = none := by
    cases h : st.rootVer R0 with
    | none => rfl
    | some w =>
      have h' := hP.old R0 (by rw [h]; rfl)
      rw [hsR0, h] at h'
      cases h'
  have hadd : S1.addNode V0 (.ver (.value (st.canon r))) ty =
      { S1 with nodes := ⟨V0, .ver (.value (st.canon r)), ty⟩ :: S1.nodes } := by
    simp [State.addNode, hhas]
  rw [hadd]
  refine ⟨V0, R0, ⟨?_, hv0, hx1, hP.aliases, hP.facts, hP.joins, hP.known, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · show (⟨V0, .ver (.value (st.canon r)), ty⟩ : SNode σ) :: S1.nodes = _
    rw [hP.nodes]
  · show ((sig.contract.result, R0) :: S1.names).lookup sig.contract.result = some R0
    simp
  · exact setRoot_rootVer_self _ R0 V0
  · intro p hp
    obtain ⟨R, hR⟩ := hall p hp
    obtain ⟨R', hR'⟩ := Option.isSome_iff_exists.1 (lookup_isSome_of_mem hR)
    have hne : p.1 ≠ sig.contract.result := by
      intro he
      have h1 := (List.nodup_cons.1 hnd).1
      exact h1 (he ▸ List.mem_map.2 ⟨p, hp, rfl⟩)
    have hmem := mem_of_lookup _ hR'
    obtain ⟨_, _, _, hver⟩ := hP.names _ hmem
    have hR'0 : R' ≠ R0 := fun he => by rw [he, hsR0] at hver; cases hver
    refine ⟨R', ?_, ?_⟩
    · show ((sig.contract.result, R0) :: S1.names).lookup p.1 = some R'
      rw [List.lookup_cons]
      have hb : (p.1 == sig.contract.result) = false := by simpa using hne
      rw [hb]
      exact hR'
    · show (State.setRoot { S1 with nodes := (⟨V0, .ver (.value (st.canon r)), ty⟩ : SNode σ) :: S1.nodes }
        R0 V0).rootVer R' = some (entryVerName p.1)
      rw [setRoot_rootVer_ne _ V0 hR'0]
      exact hver
  · intro q hq
    change q ∈ (sig.contract.result, R0) :: S1.names at hq
    rcases List.mem_cons.1 hq with rfl | hq
    · exact Or.inl rfl
    · exact Or.inr (hP.names q hq).1
  · intro q hq
    change q ∈ (sig.contract.result, R0) :: S1.names at hq
    rcases List.mem_cons.1 hq with rfl | hq
    · exact hstR0
    · exact (hP.names q hq).2.1
  · intro rr hrr
    change rr ∈ (R0, V0) :: (S1.roots.filter (·.1 != R0)) at hrr
    rcases List.mem_cons.1 hrr with rfl | hrr
    · refine Or.inr ⟨hstR0, ?_⟩
      show R0 ∉ st.nodeRoots
      rw [← nodeRoots_of_nodes hP.nodes]
      exact hfn0
    · exact hP.roots rr (List.mem_filter.1 hrr).1
  · intro k hk
    have hk0 : k ≠ R0 := fun he => by
      rw [he, hstR0] at hk
      cases hk
    show (State.setRoot { S1 with nodes := (⟨V0, .ver (.value (st.canon r)), ty⟩ : SNode σ) :: S1.nodes }
      R0 V0).rootVer k = st.rootVer k
    rw [setRoot_rootVer_ne _ V0 hk0]
    exact hP.old k hk

/-! ## The exit's view as a state that grows the exit's -/

theorem shape_base (hl : StateLaws σ) {st S : State σ} {sig : EntrySig σ} {x V0 R0 : String} {ty : σ.Ty}
    (hw : st.WellFormed = true) (hx : st.isVal x = true) (hs : ViewShape st S sig x V0 R0 ty) :
    noRepeat (S.nodes.map (·.name)) = true ∧ readsOlder S.nodes = true ∧
      ∀ n ∈ S.nodes, (σ.constant n.name).isNone = true := by
  obtain ⟨hnr, hro, hcn, _⟩ := wf_parts hw
  obtain ⟨m, hm, hmn, _⟩ := isVal_mem hx
  refine ⟨?_, ?_, ?_⟩
  · rw [hs.nodes, List.map_cons]
    exact noRepeat_cons_of hs.v0 hnr
  · rw [hs.nodes]
    show (([x].all fun y => st.nodes.any (·.name == y)) && readsOlder st.nodes) = true
    have hany : st.nodes.any (·.name == x) = true := List.any_eq_true.2 ⟨m, hm, by simp [hmn]⟩
    simp [hany, hro]
  · intro n hn
    rw [hs.nodes] at hn
    rcases List.mem_cons.1 hn with rfl | hn
    · exact exitName_not_const hl hs.exitV0
    · exact hcn n hn

/-! ## The frame of a route's fields -/

theorem guard_some {p : Prop} [Decidable p] {u : Unit} (h : (guard p : Option Unit) = some u) : p := by
  by_cases hp : p
  · exact hp
  · unfold guard at h
    rw [ite_eq_right hp] at h
    first
      | exact Option.noConfusion h
      | cases h
      | simp at h

theorem mapM_mem {α β : Type} (F : α → Option β) : ∀ (l : List α) (out : List β), l.mapM F = some out →
    (∀ a ∈ l, ∃ b ∈ out, F a = some b) ∧ (∀ b ∈ out, ∃ a ∈ l, F a = some b)
  | [], out, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    exact ⟨(fun a ha => by cases ha), (fun b hb => by cases hb)⟩
  | a :: l, out, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨b, hb, bs, hbs, rfl⟩ := h
    obtain ⟨h1, h2⟩ := mapM_mem F l bs hbs
    refine ⟨fun a' ha' => ?_, fun b' hb' => ?_⟩
    · rcases List.mem_cons.1 ha' with rfl | ha'
      · exact ⟨b, List.mem_cons_self, hb⟩
      · obtain ⟨c, hc, hFc⟩ := h1 a' ha'
        exact ⟨c, List.mem_cons_of_mem _ hc, hFc⟩
    · rcases List.mem_cons.1 hb' with rfl | hb'
      · exact ⟨a, List.mem_cons_self, hb⟩
      · obtain ⟨c, hc, hFc⟩ := h2 b' hb'
        exact ⟨c, List.mem_cons_of_mem _ hc, hFc⟩

/-- What a route's field binder holds in the frame of its fields: its field
of the payload of the value the result holds. -/
def FieldOf (σ : StateSetting) (f : RelFrame σ.toRelSetting) (e : RootEntry σ.toRelSetting) (variant : String)
    (b : FieldBind) (fe : RootEntry σ.toRelSetting) : Prop :=
  fe.name = b.bound ∧ fe.root = e.root ∧ ∃ c w,
    stepPayload σ.toRelSetting variant b.field (.held e.root e.held, e.ty, false) = some (c, fe.ty, false) ∧
    c.value? = some w ∧ fe.held = .owned w ∧ typedHeld σ (.owned w) fe.ty = true ∧
    (f.lookup b.bound).isNone = true ∧ (σ.constant b.bound).isNone = true

theorem stepPayload_flag {τ : RelSetting} {v fl : String} {c0 : Cursor} {t0 : τ.Ty} {e0 : Bool} {c : Cursor}
    {t : τ.Ty} {e : Bool} (h : stepPayload τ v fl (c0, t0, e0) = some (c, t, e)) : e = e0 := by
  rw [RelSubst.stepPayload_eq] at h
  simp only [RelSubst.partStep] at h
  obtain ⟨⟨k, t'⟩, -, h2⟩ := rel_bind_some h
  obtain ⟨c', -, h3⟩ := rel_map_some h2
  simp only [Prod.mk.injEq] at h3
  exact h3.2.2.symm

/-- The frame of a route's fields: the frame of the return with a root for
each field binder, holding its field of the result's payload. -/
theorem payloadFrame_spec {f g : RelFrame σ.toRelSetting} {res : String} {rt : Route}
    (h : payloadFrame σ f res rt = some g) :
    ∃ e fields, f.lookup res = some e ∧ (fields.map (·.name)).Nodup ∧
      g = { f with roots := fields ++ f.roots } ∧
      (∀ b ∈ rt.binds, ∃ fe ∈ fields, FieldOf σ f e rt.variant b fe) ∧
      (∀ fe ∈ fields, ∃ b ∈ rt.binds, FieldOf σ f e rt.variant b fe) := by
  unfold payloadFrame at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨e, he, fields, hm, u, hg, hfin⟩ := h
  have hnd : (fields.map (·.name)).Nodup := of_decide_eq_true (guard_some hg)
  simp only [Option.pure_def, Option.some.injEq] at hfin
  obtain ⟨h1, h2⟩ := mapM_mem _ rt.binds fields hm
  refine ⟨e, fields, he, hnd, hfin.symm, fun b hb => ?_, fun fe hfe => ?_⟩
  · obtain ⟨fe, hfe, hb⟩ := h1 b hb
    refine ⟨fe, hfe, ?_⟩
    simp only [Option.bind_eq_some_iff] at hb
    obtain ⟨⟨c, ty, k⟩, hs, w, hw, u', hgd, hfe'⟩ := hb
    simp only [Option.pure_def, Option.some.injEq] at hfe'
    have hk : k = false := stepPayload_flag hs
    subst hk
    have hgd' := guard_some hgd
    simp only [Bool.and_eq_true] at hgd'
    subst hfe'
    exact ⟨rfl, rfl, c, w, hs, hw, rfl, hgd'.1.1, hgd'.1.2, hgd'.2⟩
  · obtain ⟨b, hb, hfb⟩ := h2 fe hfe
    refine ⟨b, hb, ?_⟩
    simp only [Option.bind_eq_some_iff] at hfb
    obtain ⟨⟨c, ty, k⟩, hs, w, hw, u', hgd, hfe'⟩ := hfb
    simp only [Option.pure_def, Option.some.injEq] at hfe'
    have hk : k = false := stepPayload_flag hs
    subst hk
    have hgd' := guard_some hgd
    simp only [Bool.and_eq_true] at hgd'
    subst hfe'
    exact ⟨rfl, rfl, c, w, hs, hw, rfl, hgd'.1.1, hgd'.1.2, hgd'.2⟩

/-- The part a payload selection takes is chosen by the value's variant. -/
theorem selPayload_spec {τ : RelSetting} {v fl : String} {ty0 ty : τ.Ty} {vo : Option Owned} {k : Nat}
    (h : RelSubst.selPayload τ v fl ty0 vo = some (k, ty)) :
    ∃ vs w n, τ.variants ty0 = some vs ∧ vo = some w ∧ indexIn v vs = some n ∧ w.tag? = some n := by
  cases h1 : τ.variants ty0 with
  | none => simp [RelSubst.selPayload, h1] at h
  | some vs =>
    cases vo with
    | none => simp [RelSubst.selPayload, h1] at h
    | some w =>
      cases h3 : indexIn v vs with
      | none => simp [RelSubst.selPayload, h1, h3] at h
      | some n =>
        cases h4 : w.tag? with
        | none => simp [RelSubst.selPayload, h1, h3, h4] at h
        | some tag =>
          cases h5 : τ.payloadField ty0 v fl with
          | none => simp [RelSubst.selPayload, h1, h3, h4, h5] at h
          | some p =>
            by_cases h7 : tag = n
            · exact ⟨vs, w, n, rfl, rfl, h3, h4.trans (congrArg some h7)⟩
            · simp [RelSubst.selPayload, h1, h3, h4, h5, h7] at h

/-- A payload selection from a root reads the field's part of the value the
root holds, whose variant is the selection's. -/
theorem payload_read {τ : RelSetting} {v fl : String} {r : Root} {hd : Held} {ty t : τ.Ty} {c : Cursor} {w : Owned}
    (h : stepPayload τ v fl (.held r hd, ty, false) = some (c, t, false)) (hc : c.value? = some w) :
    ∃ w0 i vs n, hd = .owned w0 ∧ τ.variants ty = some vs ∧ indexIn v vs = some n ∧ w0.tag? = some n ∧
      τ.payloadField ty v fl = some (i, t) ∧ w0.at? [i] = some w := by
  rw [RelSubst.stepPayload_eq] at h
  simp only [RelSubst.partStep] at h
  obtain ⟨⟨k, t'⟩, hsel, h2⟩ := rel_bind_some h
  obtain ⟨c', hc', h3⟩ := rel_map_some h2
  simp only [Prod.mk.injEq] at h3
  obtain ⟨rfl, rfl, -⟩ := h3
  obtain ⟨vs, w0, n, hvs, hv0, hix, htag⟩ := selPayload_spec hsel
  have hpf := RelSubst.selPayload_ty hsel
  have hhd : hd = .owned w0 := by
    cases hd with
    | owned x => exact congrArg Held.owned (Option.some.inj hv0)
    | ref p => cases hv0
    | range b es => cases hv0
  subst hhd
  have hp : (w0.at? [k]).map Cursor.value = some _ := hc'
  obtain ⟨w', hw', rfl⟩ := rel_map_some hp
  have hww : w' = w := Option.some.inj hc
  exact ⟨w0, k, vs, n, rfl, hvs, hix, htag, hpf, by rw [hw', hww]⟩

theorem walk_payload {idx : String → Option Int} {w w' : Owned} {ty t : σ.Ty} {v fl : String} {vs : List String}
    {n i : Nat} (hv : σ.variants ty = some vs) (hpf : σ.payloadField ty v fl = some (i, t))
    (hix : indexIn v vs = some n) (htag : w.tag? = some n) (hat : w.at? [i] = some w') :
    walkPath σ idx w ty [.payload v fl] = some ([i], t) := by
  simp [walkPath, hv, hpf, hix, htag, hat]

/-! ## What a view adds to the exit's state -/

/-- A clause of a type's facts names the value alone. -/
theorem typeFacts_names {nm : String} {ty : σ.Ty} {s : Stated} (hs : s ∈ typeFacts σ nm ty) :
    ∀ y ∈ s.names, y = nm := by
  have hfold : ∀ (ws : List String) (r : Rel), (∀ t ∈ r.reads, t = .name nm) →
      ∀ t ∈ (ws.foldl (fun r w => Rel.truth2 .bor r (.isV (.name nm) false w)) r).reads, t = .name nm := by
    intro ws
    induction ws with
    | nil => exact fun _ h => h
    | cons w ws ih =>
      intro r h
      refine ih _ (fun t ht => ?_)
      have ht' : t ∈ r.reads ∨ t = .name nm := by
        simpa [Rel.reads, Term.reads, Term.norm, Term.normAt, Term.formedReads] using ht
      exact ht'.elim (h t) id
  have key : ∃ r, s = .rel r ∧ ∀ t ∈ r.reads, t = .name nm := by
    unfold typeFacts at hs
    cases hr : σ.range ty with
    | some p =>
      obtain ⟨lo, hi⟩ := p
      rw [hr] at hs
      simp at hs
      rcases hs with hs | hs <;> subst hs <;>
        exact ⟨_, rfl, fun t ht => by
          simpa [Rel.reads, Term.reads, Term.norm, Term.normAt, Term.formedReads] using ht⟩
    | none =>
      rw [hr] at hs
      cases hv : σ.variants ty with
      | none => rw [hv] at hs; simp at hs
      | some vs =>
        rw [hv] at hs
        cases vs with
        | nil => simp at hs
        | cons v vs =>
          simp at hs
          subst hs
          exact ⟨_, rfl, hfold vs _ (fun t ht => by
            simpa [Rel.reads, Term.reads, Term.norm, Term.normAt, Term.formedReads] using ht)⟩
  obtain ⟨r, rfl, hr⟩ := key
  intro y hy
  have hy' : y ∈ (r.reads.filterMap Term.root?).eraseDups := hy
  obtain ⟨t, ht, hty⟩ := List.mem_filterMap.1 (List.mem_eraseDups.1 hy')
  rw [hr t ht] at hty
  exact (Option.some.inj hty).symm

/-- A type fact of the value of a field binder. -/
def FieldFact (W variant : String) (s : State σ) (fact : Fact) : Prop :=
  fact.cond = [] ∧ fact.route = none ∧
    ∃ nm fl t, (⟨nm, .val (.read W [.payload variant fl]), t⟩ : SNode σ) ∈ s.nodes ∧
      fact.stated ∈ typeFacts σ nm t

/-- What the exit's view (`V`) and its view on a route have added to the
state `st` at the exit, the binders `done` bound so far: value versions of
the returned value `x` (`W` among them), the read of `W`'s payload field each
binder names with its type's facts, and roots and names of their own; and
the fact that `x` holds the variant only where `P`. -/
structure ViewInv (st V : State σ) (x W variant : String) (ty : σ.Ty) (P : Prop) (done : List FieldBind)
    (s : State σ) (N : List (SNode σ)) : Prop where
  nodes : s.nodes = N ++ st.nodes
  exitN : ∀ n ∈ N, ExitName n.name
  nr : noRepeat (s.nodes.map (·.name)) = true
  ro : readsOlder s.nodes = true
  viewNodes : ∀ n ∈ V.nodes, n ∈ s.nodes
  whole : (⟨W, .ver (.value x), ty⟩ : SNode σ) ∈ s.nodes
  reads : ∀ n ∈ s.nodes, ∀ q, n.kind = .val (.read W q) →
    ∃ b ∈ done, q = [.payload variant b.field] ∧ ∃ i, σ.payloadField ty variant b.field = some (i, n.ty)
  aliases : s.aliases = st.aliases
  joins : s.joins = st.joins
  known : s.known = st.known
  facts : ∀ fact ∈ s.facts, fact ∈ st.facts ∨
    (P ∧ fact.cond = [] ∧ fact.source = .call ∧ fact.stated = .rel (.isV (.name x) false variant)) ∨
    FieldFact W variant s fact
  keepNames : ∀ y, y ∉ done.map (·.bound) → s.names.lookup y = V.names.lookup y
  keepRoots : ∀ R, (V.rootVer R).isSome = true → s.rootVer R = V.rootVer R
  nameRoots : ∀ q ∈ s.names, st.rootVer q.2 = none
  roots : ∀ rr ∈ s.roots, rr ∈ st.roots ∨ (st.rootVer rr.1 = none ∧ rr.1 ∉ st.nodeRoots)
  old : ∀ k, (st.rootVer k).isSome = true → s.rootVer k = st.rootVer k
  bound : ∀ b ∈ done, ∃ R ver nm t, s.names.lookup b.bound = some R ∧ s.rootVer R = some ver ∧
    (⟨ver, .ver (.value nm), t⟩ : SNode σ) ∈ s.nodes ∧
    (⟨nm, .val (.read W [.payload variant b.field]), t⟩ : SNode σ) ∈ s.nodes

theorem not_mem_of_noRepeat_append : ∀ {N L : List (SNode σ)}, noRepeat ((N ++ L).map (·.name)) = true →
    ∀ m ∈ L, m.name ∉ N.map (·.name)
  | [], _, _, _, _ => fun h => by cases h
  | n :: N, L, h, m, hm => fun hmem => by
    have h' : noRepeat (n.name :: (N ++ L).map (·.name)) = true := h
    obtain ⟨h1, h2⟩ := noRepeat_cons h'
    rcases List.mem_cons.1 hmem with he | hmem
    · exact h1 (List.mem_map.2 ⟨m, List.mem_append_right _ hm, he⟩)
    · exact not_mem_of_noRepeat_append h2 m hm hmem

/-- The exit's view adds the value version of the returned value, the names
of the frame of the return and their roots, and no fact. -/
theorem view_inv (hl : StateLaws σ) {st V : State σ} {sig : EntrySig σ} {x V0 R0 : String} {ty : σ.Ty}
    (hw : st.WellFormed = true) (hx : st.isVal x = true) (hs : ViewShape st V sig x V0 R0 ty) (variant : String) :
    ViewInv st V x V0 variant ty False [] V [⟨V0, .ver (.value x), ty⟩] := by
  obtain ⟨hnr, hro, _⟩ := shape_base hl hw hx hs
  obtain ⟨_, hro0, _, _⟩ := wf_parts hw
  refine ⟨hs.nodes, ?_, hnr, hro, fun _ h => h, ?_, ?_, hs.aliases, hs.joins, hs.known, ?_, fun _ _ => rfl,
    fun _ _ => rfl, hs.nameRoots, hs.roots, hs.old, (fun b hb => by cases hb)⟩
  · intro n hn
    rw [List.mem_singleton] at hn
    subst hn
    exact hs.exitV0
  · rw [hs.nodes]
    exact List.mem_cons_self
  · intro n hn q hk
    exfalso
    rw [hs.nodes] at hn
    rcases List.mem_cons.1 hn with rfl | hn
    · cases hk
    · have hr : V0 ∈ n.reads := by
        unfold SNode.reads
        rw [hk]
        exact List.mem_cons_self
      obtain ⟨m, hm, hmn⟩ := readsOlder_mem st.nodes hro0 n hn V0 hr
      exact hs.v0 (List.mem_map.2 ⟨m, hm, hmn⟩)
  · intro fact hf
    rw [hs.facts] at hf
    exact Or.inl hf

/-! ## A view describes the frame its binders are read in -/

theorem frame_value {T : State σ} {M : List (String × Option Held)}
    (hnr : noRepeat (T.nodes.map (·.name)) = true) {nm : String} {sv : SVal} {t : σ.Ty}
    (hn : (⟨nm, .val sv, t⟩ : SNode σ) ∈ T.nodes) {hd : Held} (hc : contentIn M nm = some hd) (entry now : Store)
    (history : σ.History) :
    (frameOf σ T M entry now history).lookup nm =
      some { name := nm, root := .binding ([], 0) nm, held := hd, ty := t } := by
  have hnode : T.node? nm = some ⟨nm, .val sv, t⟩ := node?_of_mem hnr hn
  have hfh : frameHeld σ M (⟨nm, .val sv, t⟩ : SNode σ) = some hd := by
    unfold frameHeld
    simp only [hc]
  rw [frame_lookup _ _ _ _ hnr, hnode]
  show frameEntry σ M (⟨nm, .val sv, t⟩ : SNode σ) = _
  unfold frameEntry
  rw [hfh]
  rfl

/-- A view of the exit's state describes the frame of the return with a root
for each field binder bound, under the valuation of the view, where the
state covers the arrival at the exit and keeps the activation's entry, and
the returned value holds the variant wherever the view says so. -/
theorem view_modelsUnder (hl : StateLaws σ) {sig : EntrySig σ} {st : State σ} {r : String}
    {a : ArrivalAt σ} {v : SValuation} {params fields : List (RootEntry σ.toRelSetting)}
    {result : RootEntry σ.toRelSetting} {V T : State σ} {V0 R0 W variant : String} {P : Prop}
    {done : List FieldBind} {N : List (SNode σ)}
    (hw : st.WellFormed = true) (hrv : st.readsVal r = true)
    (hcov : CoversUnder σ st a v) (hkept : EntryKept σ sig st a v)
    (hret : ExitReturnFrame σ sig st r a v params result)
    (hs : ViewShape st V sig (st.canon r) V0 R0 result.ty)
    (hT : ViewInv st V (st.canon r) W variant result.ty P done T N)
    (hP : P → evalRel σ.toRelSetting (returnFrame σ params result a.entry a.store a.history)
      (.isV (.name sig.contract.result) false variant) = some true)
    (hall : ∀ b ∈ done, ∃ fe ∈ fields,
      FieldOf σ (returnFrame σ params result a.entry a.store a.history) result variant b fe)
    (hfields : ∀ fe ∈ fields, ∃ b ∈ done,
      FieldOf σ (returnFrame σ params result a.entry a.store a.history) result variant b fe) :
    ModelsUnder σ T { returnFrame σ params result a.entry a.store a.history with roots := fields ++ result :: params }
      (viewValuation st T v) := by
  obtain ⟨hpm, hpe, hpt, hrn, hrc, hrty, hrtyped⟩ := hret
  obtain ⟨hnr, hro, hcn, _⟩ := wf_parts hw
  have hsub := grow_sub hT.nodes
  have hcnT : ∀ n ∈ T.nodes, (σ.constant n.name).isNone = true := by
    intro n hn
    rw [hT.nodes] at hn
    rcases List.mem_append.1 hn with hn | hn
    · exact exitName_not_const hl (hT.exitN n hn)
    · exact hcn n hn
  have hnew : ∀ R, (T.rootVer R).isSome = true → (st.rootVer R).isNone = true → R ∉ st.nodeRoots := by
    intro R h1 h2
    obtain ⟨ver, hv⟩ := Option.isSome_iff_exists.1 h1
    rcases hT.roots (R, ver) (mem_of_lookup _ hv) with hm | ⟨_, hn⟩
    · have h3 : (st.rootVer R).isSome = true := lookup_isSome_of_mem hm
      rw [Option.isNone_iff_eq_none.1 h2] at h3
      cases h3
    · exact hn
  have hcont := view_contents v hT.nodes hnr hro hT.nr hT.ro hnew
  have hold : ∀ y, y ∉ N.map (·.name) → contentIn (evalAll σ (viewValuation st T v) T) y =
      contentIn (evalAll σ v st) y ∧ T.node? y = st.node? y := fun y hy => view_old v hT.nodes hcont hy
  have hent : ∀ y, entryVerName y ∉ N.map (·.name) := by
    intro y hy
    obtain ⟨n, hn, hne⟩ := List.mem_map.1 hy
    exact exitName_ne_entry (hT.exitN n hn) y hne
  have hstOld : ∀ y, st.has y = true → y ∉ N.map (·.name) := by
    intro y hy
    obtain ⟨n, hn, hne⟩ := node_of_has hy
    rw [← hne]
    exact not_mem_of_noRepeat_append (by rw [← hT.nodes]; exact hT.nr) n hn
  obtain ⟨m, hm, hmn, sv, hmk⟩ := isVal_mem hrv
  have hxhas : st.has (st.canon r) = true := by
    rw [← hmn]
    exact has_of_mem hm
  -- The contents of the view's nodes.
  generalize hM : evalAll σ (viewValuation st T v) T = M at hcont hold
  have hfold : ∀ n ∈ T.nodes, contentIn M n.name = evalNode σ (viewValuation st T v) M T.tyOf n := by
    intro n hn
    rw [← hM]
    exact fold_content (viewValuation st T v) T.tyOf T.nodes hT.nr hT.ro n hn
  have hver : ∀ ver y t, (⟨ver, .ver (.value y), t⟩ : SNode σ) ∈ T.nodes → contentIn M ver = contentIn M y :=
    fun ver y t h => hfold _ h
  have hxc : contentIn M (st.canon r) = some result.held := (hold _ (hstOld _ hxhas)).1.trans hrc
  have hWc : contentIn M W = some result.held := (hver W _ _ hT.whole).trans hxc
  have hread : ∀ nm b t fe, (⟨nm, .val (.read W [.payload variant b.field]), t⟩ : SNode σ) ∈ T.nodes →
      FieldOf σ (returnFrame σ params result a.entry a.store a.history) result variant b fe →
      contentIn M nm = some fe.held ∧ t = fe.ty := by
    intro nm b t fe hn hfe
    obtain ⟨b', _, hq, i', hpf'⟩ := hT.reads _ hn _ rfl
    have hbf : b.field = b'.field :=
      (SStep.payload.inj (List.cons.inj hq).1).2
    rw [← hbf] at hpf'
    obtain ⟨_, _, c, w, hsp, hcv, hfh, htyped, _, _⟩ := hfe
    obtain ⟨w0, i, vs, n, hrh, hvs, hix, htag, hpf, hat⟩ := payload_read hsp hcv
    have hpp := hpf'.symm.trans hpf
    have ht : t = fe.ty := (Prod.mk.inj (Option.some.inj hpp)).2
    refine ⟨?_, ht⟩
    have hWv : contentValue M W = some w0 := by
      unfold contentValue
      rw [hWc, hrh]
    have hWt : T.tyOf W = some result.ty := tyOf_of_mem hT.nr hT.whole
    have hwalk : walkPath σ (contentIndex M) w0 result.ty [.payload variant b.field] = some ([i], fe.ty) :=
      walk_payload hvs hpf hix htag hat
    have hnc : nodeContent σ (viewValuation st T v) M T.tyOf
        (⟨nm, .val (.read W [.payload variant b.field]), t⟩ : SNode σ) = some (.owned w) := by
      show readContent σ M T.tyOf W [.payload variant b.field] = some (.owned w)
      simp [readContent, hWv, hWt, hwalk, hat]
    have h1 : contentIn M nm = _ := hfold _ hn
    have hrange : inTypeRange σ (.owned w) t = true := by
      rw [ht]
      exact inTypeRange_of_typedHeld htyped
    rw [h1, evalNode_val (n := (⟨nm, .val (.read W [.payload variant b.field]), t⟩ : SNode σ))
      (sv := .read W [.payload variant b.field]) rfl, hnc, hfh]
    simp [Option.filter, hrange]
  -- A frame's root the view does not add keeps its name's root and version.
  have hkeep : ∀ y R ver, y ∉ done.map (·.bound) → V.names.lookup y = some R → V.rootVer R = some ver →
      T.names.lookup y = some R ∧ T.rootVer R = some ver := by
    intro y R ver hy h1 h2
    exact ⟨(hT.keepNames y hy).trans h1, (hT.keepRoots R (by rw [h2]; rfl)).trans h2⟩
  have hnotdone : ∀ e ∈ result :: params, e.name ∉ done.map (·.bound) := by
    intro e he hmem
    obtain ⟨b, hb, hbe⟩ := List.mem_map.1 hmem
    obtain ⟨fe, _, hfe⟩ := hall b hb
    obtain ⟨_, _, _, _, _, _, _, _, hnone, _⟩ := hfe
    have h1 : (result :: params).find? (·.name == b.bound) = none := Option.isNone_iff_eq_none.1 hnone
    have h2 := List.find?_eq_none.1 h1 e he
    exact h2 (by simp [hbe])
  unfold ModelsUnder
  rw [hM]
  refine ⟨?_, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro e he hh
    rw [hT.joins] at he
    exact hcov.2.2.1 e he hh
  · intro e he
    rcases List.mem_append.1 he with he | he
    · obtain ⟨b, hb, hfe⟩ := hfields e he
      obtain ⟨R, ver, nm, t, h1, h2, h3, h4⟩ := hT.bound b hb
      obtain ⟨h5, h6⟩ := hread nm b t e h4 hfe
      refine ⟨R, ver, by rw [hfe.1]; exact h1, h2, (hver ver nm t h3).trans h5, ?_⟩
      have h7 : T.tyOf ver = some t := tyOf_of_mem hT.nr h3
      rw [h7, h6]
    · have hnd := hnotdone e he
      rcases List.mem_cons.1 he with her | he
      · rw [her] at hnd ⊢
        obtain ⟨h1, h2⟩ := hkeep result.name R0 V0 hnd (by rw [hrn]; exact hs.res) hs.resVer
        have hV0 : (⟨V0, .ver (.value (st.canon r)), result.ty⟩ : SNode σ) ∈ T.nodes :=
          hT.viewNodes _ (by rw [hs.nodes]; exact List.mem_cons_self)
        exact ⟨R0, V0, h1, h2, (hver _ _ _ hV0).trans hxc, tyOf_of_mem hT.nr hV0⟩
      · have hmem : (e.name, e.ty) ∈ sig.params.map (fun p => (p.1, p.2.1)) := by
          rw [← hpm]
          exact List.mem_map.2 ⟨e, he, rfl⟩
        obtain ⟨⟨x, ty', isRef⟩, hp, hpe'⟩ := List.mem_map.1 hmem
        simp only [Prod.mk.injEq] at hpe'
        obtain ⟨hxn, hty⟩ := hpe'
        obtain ⟨R, hRl, hRv⟩ := hs.params (x, ty', isRef) hp
        obtain ⟨ver, p, _, _, _, hte, hpl, hent'⟩ := hkept x ty' isRef hp
        obtain ⟨p', hpl', hen'⟩ := hpe e he
        rw [← hxn, hpl] at hpl'
        cases hpl'
        obtain ⟨h1, h2⟩ := hkeep x R (entryVerName x) (by rw [hxn]; exact hnd) hRl hRv
        refine ⟨R, entryVerName x, by rw [← hxn]; exact h1, h2, ?_, ?_⟩
        · rw [(hold _ (hent x)).1, ← hent', hen']
        · rw [tyOf_of_node? (hold _ (hent x)).2, hte, hty]
  · intro e he
    rcases List.mem_append.1 he with he | he
    · obtain ⟨b, _, hfe⟩ := hfields e he
      obtain ⟨_, _, _, w, _, _, hfh, htyped, _, _⟩ := hfe
      rw [hfh]
      exact htyped
    · rcases List.mem_cons.1 he with rfl | he
      · exact hrtyped
      · exact hpt e he
  · intro y R ver h hl' _ _
    by_cases hy : y ∈ done.map (·.bound)
    · obtain ⟨b, hb, hby⟩ := List.mem_map.1 hy
      obtain ⟨fe, hfe, hfo⟩ := hall b hb
      exact ⟨fe, List.mem_append_left _ hfe, hfo.1.trans hby⟩
    · rw [hT.keepNames y hy] at hl'
      rcases hs.nameKeys (y, R) (mem_of_lookup _ hl') with hy | hy
      · exact ⟨result, List.mem_append_right _ List.mem_cons_self, by rw [hrn]; exact hy.symm⟩
      · obtain ⟨p, hp, hpy⟩ := List.mem_map.1 hy
        have hpm' : (p.1, p.2.1) ∈ params.map (fun e => (e.name, e.ty)) := by
          rw [hpm]
          exact List.mem_map.2 ⟨p, hp, rfl⟩
        obtain ⟨e, he, hee⟩ := List.mem_map.1 hpm'
        simp only [Prod.mk.injEq] at hee
        exact ⟨e, List.mem_append_right _ (List.mem_cons_of_mem _ he), hee.1.trans hpy⟩
  · have hrts := roots_view (T := T) hw hcov (fun y => y ∉ N.map (·.name)) (by rw [hM]; exact hold) hent hstOld
      hT.known (fun rr hrr => (hT.roots rr hrr).imp id (·.1)) hT.nameRoots
    rw [hM] at hrts
    exact hrts
  · intro fact hf hcond
    rw [hM]
    rcases hT.facts fact hf with hf | ⟨hp, _, hsrc, hst⟩ | ⟨_, _, nm, fl, t, hn, hst⟩
    · have h1 := oldFacts_view (T := T) (v := v) (v' := viewValuation st T v) hw hT.nr hsub hcnT (by rw [hM]; exact hcont)
        (fun _ => rfl) hcov.2.2.2.2 fact hf hcond
      rw [hM] at h1
      exact h1
    · refine ⟨fun _ => ?_, fun h => ?_⟩
      · rw [hst]
        obtain ⟨mn, mk, mt⟩ := m
        have hmk' : mk = .val sv := hmk
        subst hmk'
        have hmn' : mn = st.canon r := hmn
        subst hmn'
        have hmt : mt = result.ty := by
          have h2 : st.tyOf (st.canon r) = some mt := tyOf_of_mem hnr hm
          exact Option.some.inj (h2.symm.trans hrty)
        have hlk := frame_value hT.nr (hsub _ hm) hxc a.entry a.store a.history
        have hres : (returnFrame σ params result a.entry a.store a.history).lookup sig.contract.result =
            some result := by
          rw [← hrn]
          exact returnFrame_lookup_result σ params result a.entry a.store a.history
        exact (isV_name_same (f := returnFrame σ params result a.entry a.store a.history) rfl rfl hres hlk rfl hmt
          false variant).symm.trans (hP hp)
      · rw [hsrc] at h
        cases h
    · obtain ⟨b, hb, hq, _⟩ := hT.reads _ hn _ rfl
      have hbf : fl = b.field :=
        (SStep.payload.inj (List.cons.inj hq).1).2
      subst hbf
      obtain ⟨fe, _, hfe⟩ := hall b hb
      obtain ⟨hc, ht⟩ := hread nm b t fe hn hfe
      obtain ⟨_, _, _, w, _, _, hfh, htyped, _, _⟩ := hfe
      refine ⟨fun _ => ?_, fun _ y hy _ => ?_⟩
      · refine typeFacts_of_inTypeRange hl (f := frameOf σ T M a.entry a.store a.history) (x := nm) rfl
          (frame_value hT.nr hn hc a.entry a.store a.history) ?_ fact.stated hst
        show inTypeRange σ fe.held t = true
        rw [hfh, ht]
        exact inTypeRange_of_typedHeld htyped
      · rw [typeFacts_names hst y hy, hc]
        rfl

/-- The exit's view describes the frame of the return, under the valuation
of the view, where the state covers the arrival at the exit and keeps the
activation's entry. -/
theorem exitView_modelsUnder (hl : StateLaws σ) {sig : EntrySig σ} {st : State σ} {r : String}
    {a : ArrivalAt σ} {v : SValuation} {params : List (RootEntry σ.toRelSetting)}
    {result : RootEntry σ.toRelSetting} {S : State σ} {V0 R0 : String}
    (hw : st.WellFormed = true) (hrv : st.readsVal r = true)
    (hcov : CoversUnder σ st a v) (hkept : EntryKept σ sig st a v)
    (hret : ExitReturnFrame σ sig st r a v params result)
    (hs : ViewShape st S sig (st.canon r) V0 R0 result.ty) :
    ModelsUnder σ S (returnFrame σ params result a.entry a.store a.history) (viewValuation st S v) :=
  view_modelsUnder (fields := []) hl hw hrv hcov hkept hret hs (view_inv hl hw hrv hs "") (fun h => h.elim)
    (fun b hb => by cases hb) (fun b hb => by cases hb)

/-! ## The view on a route describes the frame of its fields -/

theorem addFact_names (st : State σ) (id : String) (c : Cond) (s : Stated) (src : FactSource) :
    (st.addFact id c s src).names = st.names := by
  unfold State.addFact
  split <;> rfl

theorem addFact_known (st : State σ) (id : String) (c : Cond) (s : Stated) (src : FactSource) :
    (st.addFact id c s src).known = st.known := by
  unfold State.addFact
  split <;> rfl

theorem addFact_mem {st : State σ} {id : String} {c : Cond} {s : Stated} {src : FactSource} {fact : Fact}
    (h : fact ∈ (st.addFact id c s src).facts) :
    fact ∈ st.facts ∨ (fact.cond = c ∧ fact.route = none ∧ fact.source = src ∧ fact.stated = s) := by
  unfold State.addFact at h
  split at h
  · exact Or.inl h
  · rcases List.mem_append.1 h with h | h
    · exact Or.inl h
    · rw [List.mem_singleton] at h
      subst h
      exact Or.inr ⟨rfl, rfl, rfl, rfl⟩

/-- A part of a state that adding a fact or a node keeps, entering a value
keeps. -/
theorem addValue_part {β : Type} (Q : State σ → β)
    (hF : ∀ (st : State σ) id c s src, Q (st.addFact id c s src) = Q st)
    (hN : ∀ (st : State σ) name k ty, Q (st.addNode name k ty) = Q st)
    (st : State σ) (name : String) (v : SVal) (ty : σ.Ty) : Q (st.addValue name v ty) = Q st := by
  simp only [State.addValue, State.addTypeFacts]
  split
  · rfl
  · rw [foldl_preserves Q, hN]
    intro st' a
    obtain ⟨s, i⟩ := a
    exact hF _ _ _ _ _

theorem foldl_facts_mem {α : Type} {g : State σ → α → State σ} (Q : Fact → α → Prop)
    (hg : ∀ st a fact, fact ∈ (g st a).facts → fact ∈ st.facts ∨ Q fact a) :
    ∀ (l : List α) (st : State σ) (fact : Fact), fact ∈ (l.foldl g st).facts → fact ∈ st.facts ∨ ∃ a ∈ l, Q fact a
  | [], _, _, h => Or.inl h
  | a :: l, st, fact, h => by
    rw [List.foldl_cons] at h
    rcases foldl_facts_mem Q hg l (g st a) fact h with h | ⟨b, hb, hq⟩
    · exact (hg st a fact h).imp id (fun hq => ⟨a, List.mem_cons_self, hq⟩)
    · exact Or.inr ⟨b, List.mem_cons_of_mem _ hb, hq⟩

/-- Entering a value adds the facts of its type. -/
theorem addValue_mem {st : State σ} {name : String} {v : SVal} {ty : σ.Ty} {fact : Fact}
    (h : fact ∈ (st.addValue name v ty).facts) :
    fact ∈ st.facts ∨ (fact.cond = [] ∧ fact.route = none ∧ fact.stated ∈ typeFacts σ name ty) := by
  simp only [State.addValue, State.addTypeFacts] at h
  split at h
  · exact Or.inl h
  · rcases foldl_facts_mem (fun fact (a : Stated × Nat) => fact.cond = [] ∧ fact.route = none ∧ fact.stated = a.1)
      (fun st' a fact hf => by
        obtain ⟨s, i⟩ := a
        exact (addFact_mem hf).imp id (fun h => ⟨h.1, h.2.1, h.2.2.2⟩)) _ _ _ h with h | ⟨⟨s, i⟩, hm, h1, h2, h3⟩
    · rw [addNode_facts] at h
      exact Or.inl h
    · refine Or.inr ⟨h1, h2, ?_⟩
      rw [h3]
      exact mem_of_mem_zipIdx hm

/-- The read of a payload field of a version, where no node reads that field
of it, is a value of the field's type. -/
theorem readVer_payload {s : State σ} {nm W variant fl : String} {ty t : σ.Ty} {i : Nat}
    (hty : s.tyOf W = some ty) (hpf : σ.payloadField ty variant fl = some (i, t))
    (hno : ∀ n ∈ s.nodes, n.kind ≠ .val (.read W [.payload variant fl])) :
    s.readVer nm W [.payload variant fl] = s.addValue nm (.read W [.payload variant fl]) t := by
  have hc : SPath.canonical [SStep.payload variant fl] s.canon = [SStep.payload variant fl] := rfl
  have hp : (s.tyOf W).bind (fun u => pathTy σ u [SStep.payload variant fl]) = some t := by
    rw [hty]
    show (σ.payloadField ty variant fl).bind (fun p => pathTy σ p.2 []) = some t
    rw [hpf]
    rfl
  unfold State.readVer
  simp only [hc, hp]
  split
  · rename_i y heq
    exfalso
    have heq' : (s.nodes.find? _).map (·.name) = some y := heq
    obtain ⟨m, hm, -⟩ := Option.map_eq_some_iff.1 heq'
    have h1 := List.find?_some hm
    have h2 := List.mem_of_find?_eq_some hm
    obtain ⟨n0, kind, u⟩ := m
    cases kind with
    | ver vr => exact absurd h1 Bool.false_ne_true
    | val sv =>
      cases sv with
      | read u' q =>
        have h3 : (u' == W && q == [SStep.payload variant fl] && σ.sameTy t u) = true := h1
        simp only [Bool.and_eq_true, beq_iff_eq] at h3
        refine hno _ h2 ?_
        show NodeKind.val (.read u' q) = _
        rw [h3.1.1, h3.1.2]
      | _ => exact absurd h1 Bool.false_ne_true
  · rfl

/-- One field binder's step of the view on a route. -/
def routeStep (site W variant : String) (s : State σ) (b : FieldBind) : State σ :=
  let v := s.unused s!"{site} {b.bound}"
  let s := s.readVer v W [.payload variant b.field]
  let root := s.unused s!"{site} root {b.bound}" s.nodeRoots
  s.declare b.bound root v (s.unused s!"{site} version {b.bound}" [root])

theorem exitName_empty {s : String} (h : ExitName s) : ExitName ("" ++ s) := by
  obtain ⟨t, ht⟩ := h
  have he : "".toList = [] := by decide
  exact ⟨t, by rw [String.toList_append, he, ht] <;> rfl⟩

theorem not_alias_of_unused (st : State σ) (base : String) (extra : List String) :
    st.unused base extra ∉ st.aliases.map (·.1) := by
  have h := RelSubst.freshName_not_mem (extra ++ st.nodes.map (·.name) ++ st.aliases.map (·.1) ++
    st.roots.map (·.1) ++ st.facts.map (·.id)) base
  exact fun hm => h (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hm)))

theorem canon_of_not_alias {st : State σ} {y : String} (h : y ∉ st.aliases.map (·.1)) : st.canon y = y := by
  unfold State.canon
  rw [lookup_none_of_not_mem h]
  rfl

theorem nodeRoots_mono {s t : State σ} (h : ∀ n ∈ s.nodes, n ∈ t.nodes) {R : String} (hR : R ∈ s.nodeRoots) :
    R ∈ t.nodeRoots := by
  obtain ⟨n, hn, hr⟩ := List.mem_flatMap.1 hR
  exact List.mem_flatMap.2 ⟨n, h n hn, hr⟩

/-- What one field binder's step adds: the read of the field, a value version
of it, and a root of the binder's own at that version. -/
theorem routeStep_spec {site W variant : String} (hsite : ExitName site) {s : State σ} {b : FieldBind}
    {ty t : σ.Ty} {i : Nat} (hty : s.tyOf W = some ty) (hpf : σ.payloadField ty variant b.field = some (i, t))
    (hno : ∀ n ∈ s.nodes, n.kind ≠ .val (.read W [.payload variant b.field])) :
    ∃ nm ver R, ExitName nm ∧ ExitName ver ∧ nm ∉ s.nodes.map (·.name) ∧
      ver ∉ nm :: s.nodes.map (·.name) ∧ s.rootVer R = none ∧ R ∉ s.nodeRoots ∧
      (routeStep site W variant s b).nodes =
        ⟨ver, .ver (.value nm), t⟩ :: ⟨nm, .val (.read W [.payload variant b.field]), t⟩ :: s.nodes ∧
      (routeStep site W variant s b).names = (b.bound, R) :: s.names ∧
      (∀ k, k ≠ R → (routeStep site W variant s b).rootVer k = s.rootVer k) ∧
      (routeStep site W variant s b).rootVer R = some ver ∧
      (∀ rr ∈ (routeStep site W variant s b).roots, rr = (R, ver) ∨ rr ∈ s.roots) ∧
      (routeStep site W variant s b).aliases = s.aliases ∧
      (routeStep site W variant s b).joins = s.joins ∧
      (routeStep site W variant s b).known = s.known ∧
      ∀ fact ∈ (routeStep site W variant s b).facts,
        fact ∈ s.facts ∨ (fact.cond = [] ∧ fact.route = none ∧ fact.stated ∈ typeFacts σ nm t) := by
  have hx1 : ExitName (s.unused s!"{site} {b.bound}") := by
    refine exitName_unused s ?_ []
    repeat' first | exact hsite | exact exitName_empty hsite | apply exitName_append
  obtain ⟨_, hf1, _⟩ := unused_fresh s s!"{site} {b.bound}" []
  have ha1 := not_alias_of_unused s s!"{site} {b.bound}" []
  generalize hnm : s.unused s!"{site} {b.bound}" = nm at hx1 hf1 ha1
  generalize hs2 : s.addValue nm (.read W [.payload variant b.field]) t = s2
  have hn2 : s2.nodes = ⟨nm, .val (.read W [.payload variant b.field]), t⟩ :: s.nodes := by
    rw [← hs2, addValue_nodes, addNode_nodes _ _ _ _ (has_false hf1)]
  have ha2 : s2.aliases = s.aliases := by rw [← hs2, addValue_aliases]
  have hr2 : s2.roots = s.roots := by rw [← hs2, addValue_roots]
  have hj2 : s2.joins = s.joins := by
    rw [← hs2]
    exact addValue_part State.joins addFact_joins addNode_joins _ _ _ _
  have hk2 : s2.known = s.known := by
    rw [← hs2]
    refine addValue_part State.known addFact_known (fun st name k ty => ?_) _ _ _ _
    unfold State.addNode
    split <;> rfl
  have hm2 : s2.names = s.names := by
    rw [← hs2]
    refine addValue_part State.names addFact_names (fun st name k ty => ?_) _ _ _ _
    unfold State.addNode
    split <;> rfl
  have hc2 : s2.canon nm = nm := canon_of_not_alias (by rw [ha2]; exact ha1)
  have ht2 : s2.tyOf nm = some t := by
    unfold State.tyOf State.node?
    rw [hn2]
    simp
  have hx3 : ExitName (s2.unused s!"{site} version {b.bound}"
      [s2.unused s!"{site} root {b.bound}" s2.nodeRoots]) := by
    refine exitName_unused s2 ?_ _
    repeat' first | exact hsite | exact exitName_empty hsite | apply exitName_append
  obtain ⟨hfR, _, hfr⟩ := unused_fresh s2 s!"{site} root {b.bound}" s2.nodeRoots
  have hstep0 : routeStep site W variant s b = s2.declare b.bound
      (s2.unused s!"{site} root {b.bound}" s2.nodeRoots) nm
      (s2.unused s!"{site} version {b.bound}" [s2.unused s!"{site} root {b.bound}" s2.nodeRoots]) := by
    simp only [routeStep]
    rw [hnm, readVer_payload hty hpf hno, hs2]
  generalize hR : s2.unused s!"{site} root {b.bound}" s2.nodeRoots = R at hx3 hfR hfr hstep0
  obtain ⟨_, hf3, _⟩ := unused_fresh s2 s!"{site} version {b.bound}" [R]
  generalize hV : s2.unused s!"{site} version {b.bound}" [R] = ver at hx3 hf3 hstep0
  have hstep : routeStep site W variant s b =
      { State.setRoot { s2 with nodes := (⟨ver, .ver (.value nm), t⟩ : SNode σ) :: s2.nodes } R ver with
        names := (b.bound, R) :: s2.names } := by
    have hadd : s2.addNode ver (.ver (.value nm)) t =
        { s2 with nodes := (⟨ver, .ver (.value nm), t⟩ : SNode σ) :: s2.nodes } := by
      simp [State.addNode, has_false hf3]
    rw [hstep0, declare_eq s2 b.bound R nm ver (by rw [hc2]; exact ht2), hc2, hadd] <;> rfl
  have hsR : s.rootVer R = none := by
    have h := lookup_none_of_not_mem hfr
    rw [hr2] at h
    exact h
  refine ⟨nm, ver, R, hx1, hx3, hf1, ?_, hsR, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hn2] at hf3
    exact hf3
  · intro h
    exact hfR (nodeRoots_mono (fun n hn => by rw [hn2]; exact List.mem_cons_of_mem _ hn) h)
  · rw [hstep]
    show (⟨ver, .ver (.value nm), t⟩ : SNode σ) :: s2.nodes = _
    rw [hn2]
  · rw [hstep]
    show (b.bound, R) :: s2.names = _
    rw [hm2]
  · intro k hk
    rw [hstep]
    show (State.setRoot { s2 with nodes := (⟨ver, .ver (.value nm), t⟩ : SNode σ) :: s2.nodes } R ver).rootVer k =
      s.rootVer k
    rw [setRoot_rootVer_ne _ ver hk]
    show s2.roots.lookup k = s.roots.lookup k
    rw [hr2]
  · rw [hstep]
    exact setRoot_rootVer_self { s2 with nodes := (⟨ver, .ver (.value nm), t⟩ : SNode σ) :: s2.nodes } R ver
  · intro rr hrr
    rw [hstep] at hrr
    change rr ∈ (R, ver) :: s2.roots.filter (·.1 != R) at hrr
    rcases List.mem_cons.1 hrr with h | h
    · exact Or.inl h
    · refine Or.inr ?_
      rw [← hr2]
      exact (List.mem_filter.1 h).1
  · rw [hstep]
    exact ha2
  · rw [hstep]
    exact hj2
  · rw [hstep]
    exact hk2
  · intro fact hf
    rw [hstep] at hf
    change fact ∈ s2.facts at hf
    rw [← hs2] at hf
    exact addValue_mem hf

theorem readsOlder_cons_of {n : SNode σ} {older : List (SNode σ)}
    (h : ∀ y ∈ n.reads, ∃ m ∈ older, m.name = y) (ho : readsOlder older = true) :
    readsOlder (n :: older) = true := by
  show (n.reads.all (fun y => older.any (·.name == y)) && readsOlder older) = true
  rw [ho, Bool.and_true]
  refine List.all_eq_true.2 (fun y hy => ?_)
  obtain ⟨m, hm, he⟩ := h y hy
  exact List.any_eq_true.2 ⟨m, hm, by simp [he]⟩

/-- The view keeps what `ViewInv` says when it says the returned value holds
the variant. -/
theorem ViewInv.addCall {st V s : State σ} {x W variant : String} {ty : σ.Ty} {P : Prop} {done : List FieldBind}
    {N : List (SNode σ)} (h : ViewInv st V x W variant ty P done s N) (id : String) :
    ViewInv st V x W variant ty True done (s.addFact id [] (.rel (.isV (.name x) false variant)) .call) N := by
  have hn := addFact_nodes s id [] (.rel (.isV (.name x) false variant)) .call
  have hr := addFact_roots s id [] (.rel (.isV (.name x) false variant)) .call
  have hm := addFact_names s id [] (.rel (.isV (.name x) false variant)) .call
  have hrv := addFact_rootVer s id [] (.rel (.isV (.name x) false variant)) .call
  have hmem := fun (fact : Fact) => addFact_mem (st := s) (id := id) (c := [])
    (s := .rel (.isV (.name x) false variant)) (src := .call) (fact := fact)
  have ha := addFact_aliases s id [] (.rel (.isV (.name x) false variant)) .call
  have hj := addFact_joins s id [] (.rel (.isV (.name x) false variant)) .call
  have hk := addFact_known s id [] (.rel (.isV (.name x) false variant)) .call
  generalize s.addFact id [] (.rel (.isV (.name x) false variant)) .call = s' at hn hr hm hrv hmem ha hj hk ⊢
  refine ⟨hn.trans h.nodes, h.exitN, by rw [hn]; exact h.nr, by rw [hn]; exact h.ro,
    fun n hv => by rw [hn]; exact h.viewNodes n hv, by rw [hn]; exact h.whole, by rw [hn]; exact h.reads,
    ha.trans h.aliases, hj.trans h.joins, hk.trans h.known, fun fact hf => ?_, by rw [hm]; exact h.keepNames,
    fun R hR => (hrv R).trans (h.keepRoots R hR), by rw [hm]; exact h.nameRoots, by rw [hr]; exact h.roots,
    fun k hk => (hrv k).trans (h.old k hk), fun b hb => ?_⟩
  · rcases hmem fact hf with hf | ⟨h1, _, h3, h4⟩
    · rcases h.facts fact hf with hf | ⟨_, h2⟩ | ⟨h1, h2, nm, fl, t, h3, h4⟩
      · exact Or.inl hf
      · exact Or.inr (Or.inl ⟨trivial, h2⟩)
      · exact Or.inr (Or.inr ⟨h1, h2, nm, fl, t, by rw [hn]; exact h3, h4⟩)
    · exact Or.inr (Or.inl ⟨trivial, h1, h3, h4⟩)
  · obtain ⟨R, ver, nm, t, h1, h2, h3, h4⟩ := h.bound b hb
    exact ⟨R, ver, nm, t, by rw [hm]; exact h1, (hrv R).trans h2, by rw [hn]; exact h3, by rw [hn]; exact h4⟩

/-- The view keeps what `ViewInv` says when it names the version its field
binders read, before any is bound. -/
theorem ViewInv.addWhole {st V s : State σ} {x W0 W variant : String} {ty : σ.Ty} {P : Prop}
    {N : List (SNode σ)} (h : ViewInv st V x W0 variant ty P [] s N) (hx : st.has x = true)
    (hW : W ∉ s.nodes.map (·.name)) (hWx : ExitName W) :
    ViewInv st V x W variant ty P [] (s.addNode W (.ver (.value x)) ty) (⟨W, .ver (.value x), ty⟩ :: N) := by
  have hadd : s.addNode W (.ver (.value x)) ty = { s with nodes := (⟨W, .ver (.value x), ty⟩ : SNode σ) :: s.nodes } := by
    simp [State.addNode, has_false hW]
  obtain ⟨m, hm, hmx⟩ := node_of_has hx
  have hms : m ∈ s.nodes := by
    rw [h.nodes]
    exact List.mem_append_right _ hm
  rw [hadd]
  refine ⟨?_, ?_, ?_, ?_, fun n hn => List.mem_cons_of_mem _ (h.viewNodes n hn), List.mem_cons_self, ?_, h.aliases,
    h.joins, h.known, ?_, h.keepNames, h.keepRoots, h.nameRoots, h.roots, h.old, (fun b hb => by cases hb)⟩
  · exact congrArg (List.cons (⟨W, .ver (.value x), ty⟩ : SNode σ)) h.nodes
  · intro n hn
    rcases List.mem_cons.1 hn with rfl | hn
    · exact hWx
    · exact h.exitN n hn
  · exact noRepeat_cons_of hW h.nr
  · refine readsOlder_cons_of (fun y hy => ?_) h.ro
    have hy' : y ∈ [x] := hy
    rw [List.mem_singleton] at hy'
    exact ⟨m, hms, hmx.trans hy'.symm⟩
  · intro n hn q hk
    exfalso
    rcases List.mem_cons.1 hn with rfl | hn
    · cases hk
    · have hr : W ∈ n.reads := by
        unfold SNode.reads
        rw [hk]
        exact List.mem_cons_self
      obtain ⟨k, hkm, hkn⟩ := readsOlder_mem s.nodes h.ro n hn W hr
      exact hW (List.mem_map.2 ⟨k, hkm, hkn⟩)
  · intro fact hf
    rcases h.facts fact hf with hf | hf | ⟨_, _, nm, fl, t, h3, _⟩
    · exact Or.inl hf
    · exact Or.inr (Or.inl hf)
    · obtain ⟨b, hb, _⟩ := h.reads _ h3 _ rfl
      cases hb

/-- The view keeps what `ViewInv` says when it binds a field binder of a
name and a field none before it has. -/
theorem ViewInv.step {st V s : State σ} {site x W variant : String} {ty t : σ.Ty} {i : Nat} {P : Prop}
    {done : List FieldBind} {N : List (SNode σ)} {b : FieldBind} (hsite : ExitName site)
    (h : ViewInv st V x W variant ty P done s N) (hb : b.bound ∉ done.map (·.bound))
    (hf : b.field ∉ done.map (·.field)) (hpf : σ.payloadField ty variant b.field = some (i, t)) :
    ∃ N', ViewInv st V x W variant ty P (b :: done) (routeStep site W variant s b) N' := by
  have hty : s.tyOf W = some ty := tyOf_of_mem h.nr h.whole
  have hno : ∀ n ∈ s.nodes, n.kind ≠ .val (.read W [.payload variant b.field]) := by
    intro n hn hk
    obtain ⟨b', hb', hq, _⟩ := h.reads n hn _ hk
    have hbf : b.field = b'.field := (SStep.payload.inj (List.cons.inj hq).1).2
    exact hf (List.mem_map.2 ⟨b', hb', hbf.symm⟩)
  obtain ⟨nm, ver, R, hxn, hxv, hnm, hver, hsR, hRn, hn, hm, hrne, hrs, hrr, ha, hj, hk, hfacts⟩ :=
    routeStep_spec (b := b) hsite hty hpf hno
  generalize routeStep site W variant s b = s' at hn hm hrne hrs hrr ha hj hk hfacts ⊢
  have hsub : ∀ n ∈ s.nodes, n ∈ s'.nodes := by
    intro n hn'
    rw [hn]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hn')
  have hnew1 : (⟨ver, .ver (.value nm), t⟩ : SNode σ) ∈ s'.nodes := by
    rw [hn]
    exact List.mem_cons_self
  have hnew2 : (⟨nm, .val (.read W [.payload variant b.field]), t⟩ : SNode σ) ∈ s'.nodes := by
    rw [hn]
    exact List.mem_cons_of_mem _ List.mem_cons_self
  have hneR : ∀ k, (s.rootVer k).isSome = true → k ≠ R := by
    intro k hks he
    rw [he, hsR] at hks
    cases hks
  have hstR : st.rootVer R = none := by
    cases hq : st.rootVer R with
    | none => rfl
    | some w =>
      have h1 := h.old R (by rw [hq]; rfl)
      rw [hsR, hq] at h1
      cases h1
  have hRst : R ∉ st.nodeRoots := by
    intro hR
    exact hRn (nodeRoots_mono (fun n hn' => by rw [h.nodes]; exact List.mem_append_right _ hn') hR)
  refine ⟨⟨ver, .ver (.value nm), t⟩ :: ⟨nm, .val (.read W [.payload variant b.field]), t⟩ :: N,
    ?_, ?_, ?_, ?_, fun n hv => hsub n (h.viewNodes n hv), hsub _ h.whole, ?_, ha.trans h.aliases, hj.trans h.joins,
    hk.trans h.known, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hn.trans (congrArg (fun l => (⟨ver, .ver (.value nm), t⟩ : SNode σ) ::
      ⟨nm, .val (.read W [.payload variant b.field]), t⟩ :: l) h.nodes)
  · intro n hn'
    rcases List.mem_cons.1 hn' with rfl | hn'
    · exact hxv
    · rcases List.mem_cons.1 hn' with rfl | hn'
      · exact hxn
      · exact h.exitN n hn'
  · rw [hn]
    exact noRepeat_cons_of hver (noRepeat_cons_of hnm h.nr)
  · rw [hn]
    refine readsOlder_cons_of (fun y hy => ?_) (readsOlder_cons_of (fun y hy => ?_) h.ro)
    · have hy' : y ∈ [nm] := hy
      rw [List.mem_singleton] at hy'
      exact ⟨_, List.mem_cons_self, hy'.symm⟩
    · have hy' : y ∈ [W] := hy
      rw [List.mem_singleton] at hy'
      exact ⟨_, h.whole, hy'.symm⟩
  · intro n hn' q hkq
    rw [hn] at hn'
    rcases List.mem_cons.1 hn' with rfl | hn'
    · cases hkq
    · rcases List.mem_cons.1 hn' with rfl | hn'
      · have hkq' : NodeKind.val (.read W [.payload variant b.field]) = .val (.read W q) := hkq
        injection hkq' with h1
        injection h1 with _ h2
        exact ⟨b, List.mem_cons_self, h2.symm, i, hpf⟩
      · obtain ⟨b', hb', h1, h2⟩ := h.reads n hn' q hkq
        exact ⟨b', List.mem_cons_of_mem _ hb', h1, h2⟩
  · intro fact hfm
    rcases hfacts fact hfm with hfm | ⟨h1, h2, h3⟩
    · rcases h.facts fact hfm with hfm | hfm | ⟨h1, h2, nm', fl, t', h3, h4⟩
      · exact Or.inl hfm
      · exact Or.inr (Or.inl hfm)
      · exact Or.inr (Or.inr ⟨h1, h2, nm', fl, t', hsub _ h3, h4⟩)
    · exact Or.inr (Or.inr ⟨h1, h2, nm, b.field, t, hnew2, h3⟩)
  · intro y hy
    have hy1 : y ≠ b.bound := fun he => hy (List.mem_cons.2 (Or.inl he))
    have hy2 : y ∉ done.map (·.bound) := fun hmem => hy (List.mem_cons_of_mem _ hmem)
    rw [hm, RelSubst.lookup_cons_ne hy1]
    exact h.keepNames y hy2
  · intro R' hR'
    have h1 := h.keepRoots R' hR'
    rw [hrne R' (hneR R' (by rw [h1]; exact hR'))]
    exact h1
  · intro q hq
    rw [hm] at hq
    rcases List.mem_cons.1 hq with rfl | hq
    · exact hstR
    · exact h.nameRoots q hq
  · intro rr hrm
    rcases hrr rr hrm with rfl | hrm
    · exact Or.inr ⟨hstR, hRst⟩
    · exact h.roots rr hrm
  · intro k hks
    have h1 := h.old k hks
    rw [hrne k (hneR k (by rw [h1]; exact hks))]
    exact h1
  · intro b' hb'
    rcases List.mem_cons.1 hb' with rfl | hb'
    · exact ⟨R, ver, nm, t, by rw [hm]; exact RelSubst.lookup_cons_eq, hrs, hnew1, hnew2⟩
    · obtain ⟨R', ver', nm', t', h1, h2, h3, h4⟩ := h.bound b' hb'
      have hne : b'.bound ≠ b.bound := fun he => hb (List.mem_map.2 ⟨b', hb', he⟩)
      refine ⟨R', ver', nm', t', ?_, ?_, hsub _ h3, hsub _ h4⟩
      · rw [hm, RelSubst.lookup_cons_ne hne]
        exact h1
      · rw [hrne R' (hneR R' (by rw [h2]; rfl))]
        exact h2

theorem ViewInv.fold {st V : State σ} {site x W variant : String} {ty : σ.Ty} {P : Prop} (hsite : ExitName site) :
    ∀ (l done : List FieldBind) (s : State σ) (N : List (SNode σ)), ViewInv st V x W variant ty P done s N →
      (l.map (·.bound)).Nodup → (l.map (·.field)).Nodup →
      (∀ b ∈ l, b.bound ∉ done.map (·.bound) ∧ b.field ∉ done.map (·.field)) →
      (∀ b ∈ l, ∃ i t, σ.payloadField ty variant b.field = some (i, t)) →
      ∃ done' N', ViewInv st V x W variant ty P done' (l.foldl (routeStep site W variant) s) N' ∧
        ∀ b, b ∈ done' ↔ b ∈ l ∨ b ∈ done
  | [], done, s, N, h, _, _, _, _ => ⟨done, N, h, fun b => by simp⟩
  | b :: l, done, s, N, h, h1, h2, h3, h4 => by
    rw [List.map_cons, List.nodup_cons] at h1 h2
    obtain ⟨i, t, hpf⟩ := h4 b List.mem_cons_self
    obtain ⟨N1, hN1⟩ := h.step hsite (h3 b List.mem_cons_self).1 (h3 b List.mem_cons_self).2 hpf
    obtain ⟨done', N', hN', hmem⟩ := ViewInv.fold hsite l (b :: done) _ N1 hN1 h1.2 h2.2 (fun b' hb' => by
      obtain ⟨h5, h6⟩ := h3 b' (List.mem_cons_of_mem _ hb')
      refine ⟨fun hm => ?_, fun hm => ?_⟩
      · rcases List.mem_cons.1 hm with he | hm
        · exact h1.1 (List.mem_map.2 ⟨b', hb', he⟩)
        · exact h5 hm
      · rcases List.mem_cons.1 hm with he | hm
        · exact h2.1 (List.mem_map.2 ⟨b', hb', he⟩)
        · exact h6 hm) (fun b' hb' => h4 b' (List.mem_cons_of_mem _ hb'))
    refine ⟨done', N', hN', fun b' => ?_⟩
    rw [hmem b', List.mem_cons, List.mem_cons]
    constructor
    · rintro (h | h | h)
      · exact Or.inl (Or.inr h)
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
    · rintro ((h | h) | h)
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)

theorem onRoute_cons {S : State σ} {r variant site : String} {b : FieldBind} {bs : List FieldBind} {ty : σ.Ty}
    (h : (S.addFact (S.unused site) [] (.rel (.isV (.name (S.canon r)) false variant)) .call).tyOf (S.canon r) =
      some ty) :
    S.onRoute r variant (b :: bs) site =
      (b :: bs).foldl (routeStep site ((S.addFact (S.unused site) []
          (.rel (.isV (.name (S.canon r)) false variant)) .call).unused s!"{site} whole {S.canon r}") variant)
        ((S.addFact (S.unused site) [] (.rel (.isV (.name (S.canon r)) false variant)) .call).addNode
          ((S.addFact (S.unused site) [] (.rel (.isV (.name (S.canon r)) false variant)) .call).unused
            s!"{site} whole {S.canon r}") (.ver (.value (S.canon r))) ty) := by
  unfold State.onRoute
  first
    | (simp only [h]; rfl)
    | simp only [h]
    | (dsimp only; rw [h]; rfl)

/-- Removing the repetitions of a list keeps its length only where it has
none. -/
theorem nodup_of_eraseDups {α : Type} [BEq α] [LawfulBEq α] : ∀ (n : Nat) (xs : List α), xs.length ≤ n →
    xs.eraseDups.length ≤ xs.length ∧ (xs.eraseDups.length = xs.length → xs.Nodup) := by
  intro n
  induction n with
  | zero =>
    intro xs h
    rw [List.eq_nil_of_length_eq_zero (Nat.le_zero.mp h)]
    simp
  | succ n ih =>
    intro xs h
    cases xs with
    | nil => simp
    | cons x xs =>
      have len := List.length_filter_le (fun y => !(y == x)) xs
      obtain ⟨bound, nodup⟩ := ih (xs.filter fun y => !(y == x)) (Nat.le_trans len (Nat.le_of_succ_le_succ h))
      rw [List.eraseDups_cons, List.length_cons, List.length_cons]
      refine ⟨Nat.succ_le_succ (Nat.le_trans bound len), fun eq => ?_⟩
      have same : (xs.filter fun y => !(y == x)).eraseDups.length = xs.length := Nat.succ.inj eq
      rw [same] at bound
      have all := List.length_filter_eq_length_iff.mp (Nat.le_antisymm len bound)
      have unchanged := List.filter_eq_self.mpr all
      rw [unchanged] at same nodup
      refine List.nodup_cons.mpr ⟨fun hx => ?_, nodup same⟩
      have := all x hx
      simp at this

/-- A formed route binds distinct fields to distinct names. -/
theorem route_distinct {τ : RelSetting} {ctx : PlaceCtx τ} {rt : Route} (h : routeFailure τ ctx rt = none) :
    (rt.binds.map (·.bound)).Nodup ∧ (rt.binds.map (·.field)).Nodup := by
  have key : (rt.binds.map (·.bound)).eraseDups.length = rt.binds.length ∧
      (rt.binds.map (·.field)).eraseDups.length = (rt.binds.map (·.field)).length := by
    unfold routeFailure at h
    dsimp only at h
    repeat' split at h
    all_goals first
      | (cases h; done)
      | (refine ⟨?_, ?_⟩ <;> simp_all)
  exact ⟨(nodup_of_eraseDups _ _ (Nat.le_refl _)).2 (key.1.trans (List.length_map ..).symm),
    (nodup_of_eraseDups _ _ (Nat.le_refl _)).2 key.2⟩

/-- The view of an exit on a route the returned value holds describes the
frame of the route's fields. -/
theorem onRoute_models (hl : StateLaws σ) {sig : EntrySig σ} {st : State σ} {r : String}
    {a : ArrivalAt σ} {v : SValuation} {params : List (RootEntry σ.toRelSetting)}
    {result : RootEntry σ.toRelSetting} {rt : Route} {g : RelFrame σ.toRelSetting} {site : String}
    (hw : st.WellFormed = true) (hrv : st.readsVal r = true)
    (hnd : (sig.contract.result :: sig.params.map (·.1)).Nodup)
    (hcov : CoversUnder σ st a v) (hkept : EntryKept σ sig st a v)
    (hret : ExitReturnFrame σ sig st r a v params result)
    (hroute : routeFailure σ.toRelSetting sig.ctx rt = none)
    (hisv : evalRel σ.toRelSetting (returnFrame σ params result a.entry a.store a.history)
      (.isV (.name sig.contract.result) false rt.variant) = some true)
    (hg : payloadFrame σ (returnFrame σ params result a.entry a.store a.history) sig.contract.result rt = some g)
    (hsite : ExitName site) :
    Models σ ((exitView sig st r).onRoute r rt.variant rt.binds site) g := by
  obtain ⟨V0, R0, hs⟩ := exitView_shape sig st r hret.2.2.2.2.2.1 hnd
  generalize exitView sig st r = V at hs ⊢
  obtain ⟨e, fields, he, _, rfl, hall, hfields⟩ := payloadFrame_spec hg
  have hres : (returnFrame σ params result a.entry a.store a.history).lookup sig.contract.result = some result := by
    rw [← hret.2.2.2.1]
    exact returnFrame_lookup_result σ params result a.entry a.store a.history
  have hee : e = result := Option.some.inj (he.symm.trans hres)
  rw [hee] at hall hfields
  have hxhas : st.has (st.canon r) = true := has_of_isVal hrv
  have hcanon : V.canon r = st.canon r := by
    unfold State.canon
    rw [hs.aliases]
  have h1 := (view_inv hl hw hrv hs rt.variant).addCall (V.unused site)
  have hfin : ∃ W done N, ViewInv st V (st.canon r) W rt.variant result.ty True done
      (V.onRoute r rt.variant rt.binds site) N ∧ ∀ b, b ∈ done ↔ b ∈ rt.binds := by
    cases hb : rt.binds with
    | nil =>
      refine ⟨V0, [], [⟨V0, .ver (.value (st.canon r)), result.ty⟩], ?_, fun b => Iff.rfl⟩
      have hnil : V.onRoute r rt.variant [] site =
          V.addFact (V.unused site) [] (.rel (.isV (.name (V.canon r)) false rt.variant)) .call := rfl
      rw [hnil, hcanon]
      exact h1
    | cons b bs =>
      obtain ⟨hnb, hnf⟩ := route_distinct hroute
      have hpf : ∀ b' ∈ rt.binds, ∃ i t, σ.payloadField result.ty rt.variant b'.field = some (i, t) := by
        intro b' hb'
        obtain ⟨fe, _, hfe⟩ := hall b' hb'
        obtain ⟨_, _, c, w, hsp, hcv, _⟩ := hfe
        obtain ⟨_, i, _, _, _, _, _, _, hp, _⟩ := payload_read hsp hcv
        exact ⟨i, fe.ty, hp⟩
      have htx : (V.addFact (V.unused site) [] (.rel (.isV (.name (V.canon r)) false rt.variant)) .call).tyOf
          (V.canon r) = some result.ty := by
        rw [addFact_tyOf, hcanon]
        obtain ⟨m, hm, hmn, _⟩ := isVal_mem hrv
        have h2 := h1.nr
        rw [addFact_nodes] at h2
        have h3 : V.tyOf m.name = some m.ty := tyOf_of_mem h2 (by
          rw [hs.nodes]
          exact List.mem_cons_of_mem _ hm)
        have h4 : st.tyOf m.name = some m.ty := tyOf_of_mem (wf_parts hw).1 hm
        rw [hmn] at h3 h4
        rw [h3, ← h4]
        exact hret.2.2.2.2.2.1
      rw [hb] at hnb hnf hpf
      rw [onRoute_cons htx, hcanon]
      obtain ⟨_, hfW, _⟩ := unused_fresh (V.addFact (V.unused site) []
        (.rel (.isV (.name (st.canon r)) false rt.variant)) .call) s!"{site} whole {st.canon r}" []
      have hWx : ExitName ((V.addFact (V.unused site) []
          (.rel (.isV (.name (st.canon r)) false rt.variant)) .call).unused s!"{site} whole {st.canon r}") := by
        refine exitName_unused _ ?_ []
        repeat' first | exact hsite | exact exitName_empty hsite | apply exitName_append
      obtain ⟨done, N, hN, hmem⟩ := ViewInv.fold hsite (b :: bs) [] _ _ (h1.addWhole hxhas hfW hWx) hnb hnf
        (fun b' _ => ⟨(fun h => by cases h), (fun h => by cases h)⟩) hpf
      exact ⟨_, done, N, hN, fun b' => (hmem b').trans ⟨fun h => h.elim id (fun h => by cases h), Or.inl⟩⟩
  obtain ⟨W, done, N, hN, hdone⟩ := hfin
  exact ⟨_, view_modelsUnder hl hw hrv hcov hkept hret hs hN (fun _ => hisv)
    (fun b hb => hall b ((hdone b).1 hb))
    (fun fe hfe => by
      obtain ⟨b, hb, h2⟩ := hfields fe hfe
      exact ⟨b, (hdone b).2 hb, h2⟩)⟩

end ExitProof
end Kernel
