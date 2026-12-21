import Whitefoot.StateProof.Basics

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
  rw [if_neg (fun hc => h ((Bool.and_eq_true _ _).1 hc))]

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
  exact List.all_eq_true.1 ((Bool.and_eq_true _ _).1 hk).1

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
    | none => simp [hl]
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
  rcases hroots rr hrr with hmem | hnone
  swap
  · rw [view_place_new hTv hnone] at hp
    cases hp
  have hsv : (st.rootVer rr.1).isSome = true := lookup_isSome_of_mem hmem
  have hp' : v.place rr.1 = some p := by
    rw [view_place (fun ⟨_, h2⟩ => by
      cases h3 : st.rootVer rr.1 with
      | none => rw [h3] at hsv; cases hsv
      | some _ => rw [h3] at h2; cases h2)] at hp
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
    rw [h0] at hsv
    cases hsv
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
  obtain ⟨_, hfn, hfr⟩ := unused_fresh s ("exit parameter " ++ p.1) s.nodeRoots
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
  | [], s, _, hs => ⟨hs, fun _ h => h, fun _ h => by cases h⟩
  | p :: l, s, hl, hs => by
    obtain ⟨hs', hk', ⟨R, hR⟩⟩ := pinv_step hs (hl p List.mem_cons_self)
    obtain ⟨h1, h2, h3⟩ := pinv_fold st ps l (paramStep s p) (fun q hq => hl q (List.mem_cons_of_mem _ hq)) hs'
    refine ⟨h1, fun q hq => h2 q (hk' q hq), fun q hq => ?_⟩
    rcases List.mem_cons.1 hq with rfl | hq
    · exact ⟨R, h2 _ hR⟩
    · exact h3 q hq

theorem pinv_init (st : State σ) (ps : List (String × σ.Ty × Bool)) : PInv st { st with names := [] } ps :=
  ⟨rfl, rfl, rfl, rfl, rfl, fun _ h => by cases h, fun rr h => Or.inl h, fun _ _ => rfl⟩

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

theorem exitView_shape (sig : EntrySig σ) (st : State σ) (r : String) {ty : σ.Ty}
    (hty : st.tyOf (st.canon r) = some ty)
    (hnd : (sig.contract.result :: sig.params.map (·.1)).Nodup) :
    ∃ V0 R0, ViewShape st (exitView sig st r) sig (st.canon r) V0 R0 ty := by
  obtain ⟨hP, hkeep, hall⟩ := pinv_fold st sig.params sig.params { st with names := [] } (fun _ h => h)
    (pinv_init st sig.params)
  generalize hS1 : sig.params.foldl paramStep { st with names := [] } = S1 at hP hkeep hall
  rw [exitView_eq, hS1]
  simp only [resultStep]
  obtain ⟨_, hfn0, hfr0⟩ := unused_fresh S1 "exit result" S1.nodeRoots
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
  refine ⟨V0, R0, ⟨?_, hv0, hx1, hP.aliases, hP.facts, hP.joins, hP.known, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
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
    · rw [setRoot_rootVer_ne _ V0 hR'0]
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

/-! ## The exit's view describes the frame of the return -/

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

theorem shape_newRoots {st S : State σ} {sig : EntrySig σ} {x V0 R0 : String} {ty : σ.Ty}
    (hs : ViewShape st S sig x V0 R0 ty) :
    ∀ R, (S.rootVer R).isSome = true → (st.rootVer R).isNone = true → R ∉ st.nodeRoots := by
  intro R h1 h2
  obtain ⟨ver, hv⟩ := Option.isSome_iff_exists.1 h1
  rcases hs.roots (R, ver) (mem_of_lookup _ hv) with hm | ⟨_, hn⟩
  · have := lookup_isSome_of_mem hm
    rw [Option.isNone_iff_eq_none.1 h2] at this
    cases this
  · exact hn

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
    ModelsUnder σ S (returnFrame σ params result a.entry a.store a.history) (viewValuation st S v) := by
  obtain ⟨hpm, hpe, hpt, hrn, hrc, _, hrtyped⟩ := hret
  obtain ⟨hnr, hro, _, _⟩ := wf_parts hw
  obtain ⟨hnrS, hroS, hcnS⟩ := shape_base hl hw hrv hs
  have hN : S.nodes = [⟨V0, .ver (.value (st.canon r)), result.ty⟩] ++ st.nodes := hs.nodes
  have hsub := grow_sub hN
  have hcont := view_contents v hN hnr hro hnrS hroS (shape_newRoots hs)
  have hNN : ∀ {y : String}, y ≠ V0 → y ∉ [(⟨V0, .ver (.value (st.canon r)), result.ty⟩ : SNode σ)].map (·.name) := by
    intro y hy hm
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hm
    exact hy hm
  have hold : ∀ y, y ≠ V0 → contentIn (evalAll σ (viewValuation st S v) S) y = contentIn (evalAll σ v st) y ∧
      S.node? y = st.node? y := fun y hy => view_old v hN hcont (hNN hy)
  have hent : ∀ y, entryVerName y ≠ V0 := fun y he => exitName_ne_entry hs.exitV0 y he.symm
  have hstOld : ∀ y, st.has y = true → y ≠ V0 := by
    intro y hy he
    obtain ⟨n, hn, hne⟩ := node_of_has hy
    exact hs.v0 (List.mem_map.2 ⟨n, hn, hne.trans he⟩)
  obtain ⟨m, hm, hmn, _⟩ := isVal_mem hrv
  have hxV0 : st.canon r ≠ V0 := hstOld _ (by rw [← hmn]; exact has_of_mem hm)
  unfold ModelsUnder
  refine ⟨?_, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro e he hh
    rw [hs.joins] at he
    exact hcov.2.2.1 e he hh
  · intro e he
    change e ∈ result :: params at he
    rcases List.mem_cons.1 he with rfl | he
    · refine ⟨R0, V0, by rw [hrn]; exact hs.res, hs.resVer, ?_, ?_⟩
      · have h1 : contentIn (evalAll σ (viewValuation st S v) S) V0 =
            contentIn (evalAll σ (viewValuation st S v) S) (st.canon r) := by
          rw [evalAll_eq, hs.nodes, foldMemo_cons, contentIn_cons_self, contentIn_cons_ne _ _ hxV0] <;> rfl
        rw [h1, (hold _ hxV0).1]
        exact hrc
      · unfold State.tyOf State.node?
        rw [hs.nodes]
        simp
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
      refine ⟨R, entryVerName x, by rw [← hxn]; exact hRl, hRv, ?_, ?_⟩
      · rw [(hold _ (hent x)).1, ← hent', hen']
      · rw [tyOf_of_node? (hold _ (hent x)).2, hte, hty]
  · intro e he
    change e ∈ result :: params at he
    rcases List.mem_cons.1 he with rfl | he
    · exact hrtyped
    · exact hpt e he
  · intro y R ver h hl' _ _
    rcases hs.nameKeys (y, R) (mem_of_lookup _ hl') with hy | hy
    · exact ⟨result, List.mem_cons_self, by rw [hrn]; exact hy.symm⟩
    · obtain ⟨p, hp, hpy⟩ := List.mem_map.1 hy
      have hpm' : (p.1, p.2.1) ∈ params.map (fun e => (e.name, e.ty)) := by
        rw [hpm]
        exact List.mem_map.2 ⟨p, hp, rfl⟩
      obtain ⟨e, he, hee⟩ := List.mem_map.1 hpm'
      simp only [Prod.mk.injEq] at hee
      exact ⟨e, List.mem_cons_of_mem _ he, hee.1.trans hpy⟩
  · exact roots_view hw hcov (fun y => y ≠ V0) hold hent hstOld hs.known
      (fun rr hrr => (hs.roots rr hrr).imp id (·.1)) hs.nameRoots
  · intro fact hf
    rw [hs.facts] at hf
    exact oldFacts_view hw hnrS hsub hcnS hcont (fun _ => rfl) hcov.2.2.2.2 fact hf

/-! ## The frame of a route's fields -/

theorem guard_some {p : Prop} [Decidable p] {u : Unit} (h : (guard p : Option Unit) = some u) : p := by
  by_cases hp : p
  · exact hp
  · unfold guard at h
    rw [if_neg hp] at h
    first
      | exact Option.noConfusion h
      | cases h
      | simp at h

theorem mapM_mem {α β : Type} (F : α → Option β) : ∀ (l : List α) (out : List β), l.mapM F = some out →
    (∀ a ∈ l, ∃ b ∈ out, F a = some b) ∧ (∀ b ∈ out, ∃ a ∈ l, F a = some b)
  | [], out, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
    subst h
    exact ⟨fun a ha => by cases ha, fun b hb => by cases hb⟩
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
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hb
    obtain ⟨⟨c, ty, k⟩, hs, hb⟩ := hb
    simp only [Option.bind_eq_some_iff] at hb
    obtain ⟨w, hw, u', hgd, hfe'⟩ := hb
    simp only [Option.pure_def, Option.some.injEq] at hfe'
    have hk : k = false := stepPayload_flag hs
    subst hk
    have hgd' := guard_some hgd
    simp only [Bool.and_eq_true] at hgd'
    subst hfe'
    exact ⟨rfl, rfl, c, w, hs, hw, rfl, hgd'.1.1, hgd'.1.2, hgd'.2⟩
  · obtain ⟨b, hb, hfb⟩ := h2 fe hfe
    refine ⟨b, hb, ?_⟩
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hfb
    obtain ⟨⟨c, ty, k⟩, hs, hfb⟩ := hfb
    simp only [Option.bind_eq_some_iff] at hfb
    obtain ⟨w, hw, u', hgd, hfe'⟩ := hfb
    simp only [Option.pure_def, Option.some.injEq] at hfe'
    have hk : k = false := stepPayload_flag hs
    subst hk
    have hgd' := guard_some hgd
    simp only [Bool.and_eq_true] at hgd'
    subst hfe'
    exact ⟨rfl, rfl, c, w, hs, hw, rfl, hgd'.1.1, hgd'.1.2, hgd'.2⟩

/-! ## The view on a route describes the frame of its fields -/

/-- The view of an exit on a route a returned value holds describes the
frame of the route's fields. -/
theorem onRoute_models (hl : StateLaws σ) {sig : EntrySig σ} {st : State σ} {r : String}
    {a : ArrivalAt σ} {v : SValuation} {params : List (RootEntry σ.toRelSetting)}
    {result : RootEntry σ.toRelSetting} {rt : Route} {g : RelFrame σ.toRelSetting} {site : String}
    (hw : st.WellFormed = true) (hrv : st.readsVal r = true)
    (hnd : (sig.contract.result :: sig.params.map (·.1)).Nodup)
    (hcov : CoversUnder σ st a v) (hkept : EntryKept σ sig st a v)
    (hret : ExitReturnFrame σ sig st r a v params result)
    (hroute : routeFailure σ.toRelSetting sig.ctx rt = none)
    (hg : payloadFrame σ (returnFrame σ params result a.entry a.store a.history) sig.contract.result rt = some g)
    (hsite : ExitName site) :
    Models σ ((exitView sig st r).onRoute r rt.variant rt.binds site) g := by
  sorry

end ExitProof
end Kernel
