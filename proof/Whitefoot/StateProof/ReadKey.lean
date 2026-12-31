module

public import Whitefoot.StateProof.Selections
public import Whitefoot.StateProof.Extend.Reads

/-!
# The name and the paths of a whole read (piece 4b)

`State.valuesFor` reads a name's version whole under the name `State.readKey`
gives, and follows the value it reads where that is a reference. This file
shows that the text of a read's name gives back its version and its path
(`versionReadName_inj`), so that a node with that name is that read
(`readKey_read`), that the read of a version holds the version's content,
owned or not (`whole_read`), and that it takes the paths the version takes
(`targets_read`).
-/

@[expose] public section


namespace Kernel
namespace StateProof
namespace ReadKey

open Growing

variable {σ : StateSetting}

/-! ## The text of a read's name -/

/-- What `readComponent` writes for one character. -/
def esc (c : Char) : List Char :=
  match c with
  | '~' => ['~', '0']
  | '.' => ['~', '1']
  | '@' => ['~', '2']
  | '[' => ['~', '3']
  | ']' => ['~', '4']
  | c => [c]

theorem esc_cases (c : Char) :
    (c = '~' ∧ esc c = ['~', '0']) ∨ (c = '.' ∧ esc c = ['~', '1']) ∨ (c = '@' ∧ esc c = ['~', '2']) ∨
      (c = '[' ∧ esc c = ['~', '3']) ∨ (c = ']' ∧ esc c = ['~', '4']) ∨
      ((c ≠ '~' ∧ c ≠ '.' ∧ c ≠ '@' ∧ c ≠ '[' ∧ c ≠ ']') ∧ esc c = [c]) := by
  by_cases h1 : c = '~'
  · subst h1; exact Or.inl ⟨rfl, rfl⟩
  by_cases h2 : c = '.'
  · subst h2; exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  by_cases h3 : c = '@'
  · subst h3; exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  by_cases h4 : c = '['
  · subst h4; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  by_cases h5 : c = ']'
  · subst h5; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
  refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨h1, h2, h3, h4, h5⟩, ?_⟩))))
  unfold esc
  split
  · exact absurd rfl h1
  · exact absurd rfl h2
  · exact absurd rfl h3
  · exact absurd rfl h4
  · exact absurd rfl h5
  · rfl

theorem readComponent_toList (x : String) : (readComponent x).toList = x.toList.flatMap esc := by
  unfold readComponent
  rw [String.toList_ofList]
  first
    | rfl
    | (congr 1; funext c; unfold esc; split <;> rfl)

theorem esc_inj {c d : Char} {X Y : List Char} (h : esc c ++ X = esc d ++ Y) : c = d ∧ X = Y := by
  rcases esc_cases c with ⟨h1, e⟩ | ⟨h1, e⟩ | ⟨h1, e⟩ | ⟨h1, e⟩ | ⟨h1, e⟩ | ⟨h1, e⟩ <;>
    rcases esc_cases d with ⟨h2, e'⟩ | ⟨h2, e'⟩ | ⟨h2, e'⟩ | ⟨h2, e'⟩ | ⟨h2, e'⟩ | ⟨h2, e'⟩ <;>
    rw [e, e'] at h <;>
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
  all_goals first
    | exact ⟨h1.trans h2.symm, h.2.2⟩
    | exact ⟨h.1, h.2⟩
    | exact absurd h.2.1 (by decide)
    | exact absurd h.1.symm h2.1
    | exact absurd h.1 h1.1

/-- A character that ends a component. -/
def Delim (c : Char) : Prop := c = '.' ∨ c = '@' ∨ c = '[' ∨ c = ']'

/-- A rest that begins with no character of a component. -/
def Stops (r : List Char) : Prop := ∀ c t, r = c :: t → Delim c

theorem stops_nil : Stops [] := fun _ _ h => nomatch h

theorem stops_cons {c : Char} (h : Delim c) (t : List Char) : Stops (c :: t) := by
  intro d t' he
  cases he
  exact h

theorem esc_not_stops {c : Char} {X : List Char} (h : Stops (esc c ++ X)) : False := by
  have tilde : ∀ Y : List Char, ¬ Stops ('~' :: Y) := by
    intro Y hs
    rcases hs '~' Y rfl with h | h | h | h <;> exact absurd h (by decide)
  rcases esc_cases c with ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ | ⟨h1, e⟩ <;> rw [e] at h
  · exact tilde _ h
  · exact tilde _ h
  · exact tilde _ h
  · exact tilde _ h
  · exact tilde _ h
  · rcases h c X rfl with h2 | h2 | h2 | h2
    · exact h1.2.1 h2
    · exact h1.2.2.1 h2
    · exact h1.2.2.2.1 h2
    · exact h1.2.2.2.2 h2

theorem component_split : ∀ (a b : List Char) {r r' : List Char}, Stops r → Stops r' →
    a.flatMap esc ++ r = b.flatMap esc ++ r' → a = b ∧ r = r'
  | [], [], _, _, _, _, h => ⟨rfl, h⟩
  | [], c :: b, r, r', hr, _, h => by
    rw [List.flatMap_cons, List.append_assoc] at h
    have h' : r = esc c ++ (b.flatMap esc ++ r') := h
    rw [h'] at hr
    exact (esc_not_stops hr).elim
  | c :: a, [], r, r', _, hr, h => by
    rw [List.flatMap_cons, List.append_assoc] at h
    have h' : esc c ++ (a.flatMap esc ++ r) = r' := h
    rw [← h'] at hr
    exact (esc_not_stops hr).elim
  | c :: a, d :: b, r, r', h1, h2, h => by
    rw [List.flatMap_cons, List.flatMap_cons, List.append_assoc, List.append_assoc] at h
    obtain ⟨hcd, h'⟩ := esc_inj h
    obtain ⟨hab, hrr⟩ := component_split a b h1 h2 h'
    exact ⟨by rw [hcd, hab], hrr⟩

/-- The characters of a path's text. -/
def keyChars : SPath → List Char
  | [] => []
  | .field f :: p => '.' :: (f.toList.flatMap esc ++ keyChars p)
  | .payload v f :: p => '@' :: (v.toList.flatMap esc ++ '.' :: (f.toList.flatMap esc ++ keyChars p))
  | .index i :: p => '[' :: (i.toList.flatMap esc ++ ']' :: keyChars p)

theorem keyChars_stops : ∀ p : SPath, Stops (keyChars p)
  | [] => stops_nil
  | .field _ :: _ => stops_cons (Or.inl rfl) _
  | .payload _ _ :: _ => stops_cons (Or.inr (Or.inl rfl)) _
  | .index _ :: _ => stops_cons (Or.inr (Or.inr (Or.inl rfl))) _

theorem key_toList (p : SPath) : (SPath.key p).toList = keyChars p := by
  unfold SPath.key
  rw [String.toList_join, List.flatMap_map]
  induction p with
  | nil => rfl
  | cons s p ih =>
    rw [List.flatMap_cons, ih]
    cases s with
    | field f =>
      show ("." ++ readComponent f).toList ++ keyChars p = _
      rw [String.toList_append, readComponent_toList, show (".".toList) = ['.'] by decide]
      simp only [keyChars, List.cons_append, List.nil_append]
    | payload v f =>
      show ("@" ++ readComponent v ++ "." ++ readComponent f).toList ++ keyChars p = _
      rw [String.toList_append, String.toList_append, String.toList_append, readComponent_toList,
        readComponent_toList, show (".".toList) = ['.'] by decide, show ("@".toList) = ['@'] by decide]
      simp only [keyChars, List.cons_append, List.nil_append, List.append_assoc]
    | index i =>
      show ("[" ++ readComponent i ++ "]").toList ++ keyChars p = _
      rw [String.toList_append, String.toList_append, readComponent_toList,
        show ("[".toList) = ['['] by decide, show ("]".toList) = [']'] by decide]
      simp only [keyChars, List.cons_append, List.nil_append, List.append_assoc]

theorem keyChars_inj : ∀ p q : SPath, keyChars p = keyChars q → p = q
  | [], [], _ => rfl
  | [], .field _ :: _, h => nomatch h
  | [], .payload _ _ :: _, h => nomatch h
  | [], .index _ :: _, h => nomatch h
  | .field _ :: _, [], h => nomatch h
  | .payload _ _ :: _, [], h => nomatch h
  | .index _ :: _, [], h => nomatch h
  | .field f :: p, .field g :: q, h => by
    obtain ⟨h1, h2⟩ := component_split _ _ (keyChars_stops p) (keyChars_stops q) (List.cons.inj h).2
    rw [String.toList_injective h1, keyChars_inj p q h2]
  | .payload v f :: p, .payload u g :: q, h => by
    obtain ⟨h1, h2⟩ := component_split _ _ (stops_cons (Or.inl rfl) _) (stops_cons (Or.inl rfl) _)
      (List.cons.inj h).2
    obtain ⟨h3, h4⟩ := component_split _ _ (keyChars_stops p) (keyChars_stops q) (List.cons.inj h2).2
    rw [String.toList_injective h1, String.toList_injective h3, keyChars_inj p q h4]
  | .index i :: p, .index j :: q, h => by
    obtain ⟨h1, h2⟩ := component_split _ _ (stops_cons (Or.inr (Or.inr (Or.inr rfl))) _)
      (stops_cons (Or.inr (Or.inr (Or.inr rfl))) _) (List.cons.inj h).2
    rw [String.toList_injective h1, keyChars_inj p q (List.cons.inj h2).2]
  | .field _ :: _, .payload _ _ :: _, h => absurd (List.cons.inj h).1 (by decide)
  | .field _ :: _, .index _ :: _, h => absurd (List.cons.inj h).1 (by decide)
  | .payload _ _ :: _, .field _ :: _, h => absurd (List.cons.inj h).1 (by decide)
  | .payload _ _ :: _, .index _ :: _, h => absurd (List.cons.inj h).1 (by decide)
  | .index _ :: _, .field _ :: _, h => absurd (List.cons.inj h).1 (by decide)
  | .index _ :: _, .payload _ _ :: _, h => absurd (List.cons.inj h).1 (by decide)

/-- A read's name gives back its version and its path. -/
theorem versionReadName_inj {ver ver' : String} {p p' : SPath}
    (h : versionReadName ver p = versionReadName ver' p') : ver = ver' ∧ p = p' := by
  have h1 := congrArg String.toList h
  rw [Extend.versionReadName_toList, Extend.versionReadName_toList, readComponent_toList, readComponent_toList,
    key_toList, key_toList] at h1
  obtain ⟨h2, h3⟩ := component_split _ _ (keyChars_stops p) (keyChars_stops p')
    (List.cons.inj (List.cons.inj h1).2).2
  exact ⟨String.toList_injective h2, keyChars_inj p p' h3⟩

theorem versionReadName_ne_entry (ver : String) (p : SPath) (x : String) :
    versionReadName ver p ≠ entryVerName x := by
  intro h
  have h1 := congrArg String.toList h
  rw [Extend.versionReadName_toList] at h1
  simp only [entryVerName, String.toList_append, show ("entry ".toList) = ['e', 'n', 't', 'r', 'y', ' '] by decide,
    List.cons_append] at h1
  exact absurd (List.cons.inj h1).1 (by decide)

/-! ## The name `readKey` gives -/

theorem alternate_free (t : State σ) (key : String) : NameFree t (t.unused (State.alternateReadName key)) :=
  nameFree_prefix t "read " key (by decide)

/-- The name a read is given is free or a node's. -/
theorem readKey_free (t : State σ) (ver : String) (p : SPath) : NameFree t (t.readKey ver p) := by
  unfold State.readKey
  dsimp only
  split
  · exact alternate_free t _
  · next h =>
    intro _
    refine ⟨?_, versionReadName_ne_entry _ _⟩
    cases hk : t.aliases.lookup (versionReadName ver (p.canonical t.canon)) with
    | none => rfl
    | some _ => rw [hk] at h; exact absurd rfl h

/-- The name a read is given is new, or that of the same read. -/
theorem readKey_read {t s : State σ} (hw : s.WellFormed = true) (h0 : Grow t s) {ver : String} {p : SPath}
    (hp : ∀ y ∈ p.subscripts, t.has y = true) : ReadName t (t.readKey ver p) ver p := by
  have hcp : p.canonical t.canon = p := canonical_self p fun y hy => h0.canon_self hw (hp y hy)
  cases hh : t.has (t.readKey ver p) with
  | false => exact Or.inl ⟨hh, readKey_free t ver p hh⟩
  | true =>
    have hcase : t.readKey ver p = versionReadName ver p := by
      unfold State.readKey at hh ⊢
      dsimp only at hh ⊢
      rw [hcp] at hh ⊢
      split at hh
      · rw [(unused_apart t (State.alternateReadName (versionReadName ver p)) []).2.1] at hh
        cases hh
      · next h => rw [ite_eq_right h]
    rw [hcase] at hh ⊢
    obtain ⟨n, hn, he⟩ := node_of_has hh
    refine Or.inr ⟨n, hn, he, ?_⟩
    have hnamed := (Extend.wellFormed_iff.1 hw).named n (h0.mem n hn)
    unfold readNamed at hnamed
    rw [he, Extend.versionReadName_v, Bool.not_true, Bool.false_or] at hnamed
    split at hnamed
    · next ver' p' hk =>
      obtain ⟨h1, h2⟩ := versionReadName_inj (beq_iff_eq.1 hnamed)
      rw [hk, h1, h2]
    · cases hnamed

/-! ## The content of a whole read -/

theorem whole_content {s : State σ} (hw : s.WellFormed = true) {v : SValuation} {ver : String}
    {n : SNode σ} (hn : n ∈ s.nodes) (_hk : ∃ sv, n.kind = .val sv) (h : HoldsRead s ver [] n) {x : Held}
    (hc : contentIn (evalAll σ v s) ver = some x) (hr : inTypeRange σ x n.ty = true) :
    contentIn (evalAll σ v s) n.name = some x := by
  rcases h.whole_cases rfl with h | ⟨m, hm, hname, hmk⟩
  · rw [node_content hw v hn, evalNode_val h]
    have h1 : nodeContent σ v (evalAll σ v s) s.tyOf n = some x := by
      unfold nodeContent
      rw [h]
      exact hc
    rw [h1]
    exact filter_some_of hr
  · rw [← hname, node_content hw v hm] at hc
    unfold evalNode nodeContent at hc
    rw [hmk] at hc
    exact hc

/-- **The read of a version, whole.** The name it is given stands for a value
of the version's type that holds the version's content, a reference or a
range included, and the facts it adds are of the type of a value with a
content. -/
theorem whole_version (hl : StateLaws σ) {t s : State σ} (hw : s.WellFormed = true) {v : SValuation}
    {ver : String} (hver : t.isVer ver = true) (hg : Grow (t.readVer (t.readKey ver []) ver []) s) {ty : σ.Ty}
    (hty : s.tyOf ver = some ty) {x : Held} (hc : contentIn (evalAll σ v s) ver = some x)
    (hin : inTypeRange σ x ty = true) :
    ∃ n ∈ (t.readVer (t.readKey ver []) ver []).nodes,
      n.name = (t.readVer (t.readKey ver []) ver []).canon (t.readKey ver []) ∧ n.ty = ty ∧
      (∃ sv, n.kind = .val sv) ∧ HoldsRead (t.readVer (t.readKey ver []) ver []) ver [] n ∧
      contentIn (evalAll σ v s) n.name = some x ∧
      ∀ f ∈ (t.readVer (t.readKey ver []) ver []).facts, f ∈ t.facts ∨ TypeFactHolds s v f := by
  have h0 : Grow t s := (grow_readVer (readKey_free t ver []) ver []).trans hg
  have hR := h0.readable hw
  have hname := readKey_read (ver := ver) (p := []) hw h0 (fun _ h => nomatch h)
  generalize t.readKey ver [] = name at hg hname ⊢
  have hhasv := has_of_isVer hver
  have hty' : (t.tyOf ver).bind (fun b => pathTy σ b (SPath.canonical [] t.canon)) = some ty := by
    rw [← h0.tyOf hw hhasv, hty]
    rfl
  have fact : ∀ {n : SNode σ}, n ∈ s.nodes → n.ty = ty → (∃ sv, n.kind = .val sv) →
      contentIn (evalAll σ v s) n.name = some x → ∀ f : Fact, f.stated ∈ typeFacts σ n.name ty →
      TypeFactHolds s v f := by
    rintro n hn rfl hk hcx f hf
    exact ⟨n, hn, hk, by rw [hcx]; rfl, hf⟩
  rcases hname with ⟨hhas, hal, hne⟩ | ⟨n, hn, rfl, hk⟩
  · obtain ⟨n, hn, hnn, hnt, hk, hholds⟩ := readVer_found hl hR hhas hal hty'
    have hcn : contentIn (evalAll σ v s) n.name = some x :=
      whole_content hw (hg.mem n hn) hk (holdsRead_sub hg.mem hholds) hc (by rw [hnt]; exact hin)
    refine ⟨n, hn, hnn, hnt, hk, hholds, hcn, fun f hf => ?_⟩
    rcases (readVer_spec hl hR hhas hal hne ver []).facts f hf with h | ⟨n', hn', _, hname', hf'⟩
    · exact Or.inl h
    · have hnn' : n' = n := by
        have h1 := node?_of_mem (wf_parts hw).1 (hg.mem _ hn')
        have h2 := node?_of_mem (wf_parts hw).1 (hg.mem _ hn)
        rw [hname', ← hnn, h2] at h1
        exact (Option.some.inj h1).symm
      subst hnn'
      rw [hnt] at hf'
      exact Or.inr (fact (hg.mem _ hn) hnt hk hcn f hf')
  · have hmem := h0.mem n hn
    have hnt : n.ty = ty := by
      have h1 := (Extend.wellFormed_iff.1 hw).kinds n hmem
      unfold Extend.kindOk at h1
      rw [hk] at h1
      simp only [Bool.and_eq_true] at h1
      have h2 := h1.2
      rw [hty] at h2
      exact (hl.same_ty _ _ h2).symm
    have hh : t.has n.name = true := has_of_mem hn
    have hfree : NameFree t n.name := fun h => by rw [hh] at h; cases h
    have hcan : (t.readVer n.name ver []).canon n.name = n.name :=
      hg.canon_self hw ((grow_readVer hfree ver []).has hh)
    have hcn : contentIn (evalAll σ v s) n.name = some x :=
      whole_content hw hmem ⟨_, hk⟩ (.read hk) hc (by rw [hnt]; exact hin)
    refine ⟨n, (grow_readVer hfree ver []).mem n hn, hcan.symm, hnt, ⟨_, hk⟩, .read hk, hcn, fun f hf => ?_⟩
    rw [readVer_eq, hty'] at hf
    dsimp only at hf
    cases ho : olderRead t ver (SPath.canonical [] t.canon) ty with
    | none =>
      rw [ho] at hf
      dsimp only at hf
      unfold State.addValue at hf
      rw [ite_eq_left hh] at hf
      exact Or.inl hf
    | some y =>
      rw [ho] at hf
      dsimp only at hf
      obtain ⟨n', hn', hname', hty0, hk', hholds'⟩ := olderRead_spec hl hR ho
      rcases addTypeFacts_mem _ _ _ _ hf with h | ⟨_, _, _, h⟩
      · rw [alias_facts] at h
        exact Or.inl h
      · subst hname'
        have hmem' := h0.mem n' hn'
        exact Or.inr (fact hmem' hty0.symm hk' (whole_content hw hmem' hk' (holdsRead_sub h0.mem hholds') hc
          (by rw [← hty0]; exact hin)) f h)

/-- The read of a root's current version, whole, where the root is no range
formal's. -/
theorem whole_read (hl : StateLaws σ) {t s : State σ} (hw : s.WellFormed = true) {v : SValuation}
    {r ver : String} (hr : t.rootVer r = some ver) (hp : t.projectionOf r = none) (hver : t.isVer ver = true)
    (hg : Grow (t.readInto (t.readKey ver []) r []) s) {ty : σ.Ty} (hty : s.tyOf ver = some ty) {x : Held}
    (hc : contentIn (evalAll σ v s) ver = some x) (hin : inTypeRange σ x ty = true) :
    ∃ n ∈ (t.readInto (t.readKey ver []) r []).nodes,
      n.name = (t.readInto (t.readKey ver []) r []).canon (t.readKey ver []) ∧ n.ty = ty ∧
      (∃ sv, n.kind = .val sv) ∧ HoldsRead (t.readInto (t.readKey ver []) r []) ver [] n ∧
      contentIn (evalAll σ v s) n.name = some x ∧
      ∀ f ∈ (t.readInto (t.readKey ver []) r []).facts, f ∈ t.facts ∨ TypeFactHolds s v f := by
  have hread : t.readInto (t.readKey ver []) r [] = t.readVer (t.readKey ver []) ver [] := by
    unfold State.readInto
    rw [hr]
    dsimp only
    rw [hp]
  rw [hread] at hg ⊢
  exact whole_version hl hw hver hg hty hc hin

/-! ## The paths of a whole read -/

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

/-- The whole read of a version takes the version's paths. -/
theorem targets_read {t : State σ} (hw : t.WellFormed = true) {ver : String} {n : SNode σ} (hn : n ∈ t.nodes)
    (h : HoldsRead t ver [] n) :
    t.targetsOf t.nodes.length n.name = t.targetsOf t.nodes.length ver := by
  rcases h.whole_cases rfl with h | ⟨m, hm, hname, hmk⟩
  · rw [targetsOf_node hw hn, h]
    rfl
  · rw [← hname, targetsOf_node hw hm, hmk]
    rfl

end ReadKey
end StateProof
end Kernel
