module

public import Whitefoot.DescribeProof.ClauseReads.Shape
public import Std.Data.String.ToNat

/-!
# Piece 9b of part L8's proofs: the reads of a call's continuation (#1681)

`callReadMapAgrees_of` proves `CallReadMapAgrees` from piece 3's
`TransfersExtend` and from `TableReads`, which `tableReads`
(`StateProof/Extend/Call.lean`) proves, the premises of an implication. It reads the lemmas of
`StateProof/Basics.lean`, `StateProof/Growing.lean` and
`StateProof/Selections.lean` directly.
`research/investigations/spec-redesign/LEAN-L8.md`, "The pieces of the
proofs", says what each piece proves and what it may take.

The continuation reads each referent its clauses name from two versions: the
one the root had before the call and the one the call's writes leave. The
first agrees with the store before the call because the arrival at the call
is covered, and the second with the store after it because the arrival after
the writes is. `StateProof/Selections.lean` says what a value read from a
version that agrees with a store holds; this file gives those lemmas the two
versions of a call and collects what they say over the call's references.
-/

@[expose] public section


namespace Kernel
namespace StateProof
namespace CallReads

open Growing

variable {σ : StateSetting}

/-! ## The names a call gives what it makes

Each begins with the call's site and a space, which no name of the state
before the call does, and the versions its writes make have names apart from
one another. -/

/-- Whether a name begins with a call's site and a space. -/
def Prefixed (site y : String) : Prop := (site ++ " ").toList <+: y.toList

theorem prefixed_append (site r : String) : Prefixed site (site ++ " " ++ r) :=
  ⟨r.toList, by rw [← String.toList_append]⟩

theorem prefixed_more {site y : String} (h : Prefixed site y) (r : String) : Prefixed site (y ++ r) :=
  List.IsPrefix.trans h ⟨r.toList, by rw [← String.toList_append]⟩

theorem not_prefixed {site y : String} (h : (!y.startsWith (site ++ " ")) = true) : ¬ Prefixed site y := by
  intro hp
  have h1 : y.startsWith (site ++ " ") = true := String.startsWith_string_iff.2 hp
  rw [h1] at h
  cases h

theorem spaced_prefix : ∀ (a t : List Char), a ++ ' ' :: t = ['e', 'n', 't', 'r', 'y', ' '] →
    a = ['e', 'n', 't', 'r', 'y']
  | [], _, h => by simp at h
  | [_], _, h => by simp at h
  | [_, _], _, h => by simp at h
  | [_, _, _], _, h => by simp at h
  | [_, _, _, _], _, h => by simp at h
  | [_, _, _, _, _], _, h => by
    simp at h
    simp [h]
  | _ :: _ :: _ :: _ :: _ :: _ :: _, _, h => by simp at h

/-- A name a call gives is no entry version's. -/
theorem prefixed_ne_entry {site y : String} (hm : State.madeByTransfer (site ++ " ") = false)
    (hp : Prefixed site y) (x : String) : y ≠ entryVerName x := by
  intro he
  have h2 : "entry ".toList = ['e', 'n', 't', 'r', 'y', ' '] := by decide
  have h3 : " ".toList = [' '] := by decide
  have hy : (['e', 'n', 't', 'r', 'y', ' '] : List Char) <+: y.toList :=
    ⟨x.toList, by rw [he, entryVerName, String.toList_append, h2]⟩
  unfold Prefixed at hp
  have key : "entry ".toList <+: (site ++ " ").toList := by
    rw [h2]
    rcases List.prefix_or_prefix_of_prefix hy hp with h | h
    · exact h
    · obtain ⟨t, ht⟩ := h
      have hs : (site ++ " ").toList = site.toList ++ [' '] := by rw [String.toList_append, h3]
      rw [hs, List.append_assoc] at ht
      have ha := spaced_prefix site.toList t ht
      rw [hs, ha]
      exact List.prefix_refl _
  have h1 : (site ++ " ").startsWith "entry " = true := String.startsWith_string_iff.2 key
  unfold State.madeByTransfer at hm
  rw [h1] at hm
  simp at hm

theorem unused_prefixed (t : State σ) {site base : String} (h : Prefixed site base) (extra : List String) :
    Prefixed site (t.unused base extra) := by
  obtain ⟨s, h1⟩ := unused_begins t base extra
  unfold Prefixed at h ⊢
  rw [h1]
  exact h.trans (List.prefix_append _ _)

theorem digits_sep : ∀ (a b : List Char) {c d : Char} {r r' : List Char}, (∀ x ∈ a, x.isDigit = true) →
    (∀ x ∈ b, x.isDigit = true) → c.isDigit = false → d.isDigit = false → a ++ c :: r = b ++ d :: r' →
    a = b ∧ c = d ∧ r = r'
  | [], [], _, _, _, _, _, _, _, _, h => ⟨rfl, (List.cons.inj h).1, (List.cons.inj h).2⟩
  | [], y :: b, c, d, r, r', _, hb, hc, _, h => by
    have h' : c :: r = y :: (b ++ d :: r') := h
    rw [(List.cons.inj h').1, hb y List.mem_cons_self] at hc
    cases hc
  | x :: a, [], c, d, r, r', ha, _, _, hd, h => by
    have h' : x :: (a ++ c :: r) = d :: r' := h
    rw [← (List.cons.inj h').1, ha x List.mem_cons_self] at hd
    cases hd
  | x :: a, y :: b, c, d, r, r', ha, hb, hc, hd, h => by
    have h' : x :: (a ++ c :: r) = y :: (b ++ d :: r') := h
    obtain ⟨h1, h2⟩ := List.cons.inj h'
    obtain ⟨h3, h4⟩ := digits_sep a b (fun z hz => ha z (List.mem_cons_of_mem _ hz))
      (fun z hz => hb z (List.mem_cons_of_mem _ hz)) hc hd h2
    exact ⟨by rw [h1, h3], h4⟩

theorem digits_of (i : Nat) : ∀ x ∈ (toString i).toList, x.isDigit = true := by
  intro x hx
  have h : (toString i).toList = Nat.toDigits 10 i := by
    change (Nat.repr i).toList = _
    first
      | exact Nat.toList_repr
      | exact Nat.toList_repr _
      | simp
  rw [h] at hx
  exact Nat.isDigit_of_mem_toDigits (by decide) (by decide) hx

theorem digits_inj {i j : Nat} (h : (toString i).toList = (toString j).toList) : i = j :=
  Nat.repr_inj.mp (String.toList_inj.1 h)

/-- The names of the versions the writes before write `i`, target `j` make. -/
def Named (site : String) (i j : Nat) (y : String) : Prop :=
  ∃ (i' j' : Nat) (c : Char), (c = '#' ∨ c = '?') ∧ (i' < i ∨ i' = i ∧ j' < j) ∧
    y.toList = (site ++ " write ").toList ++ ((toString i').toList ++ c :: (toString j').toList)

theorem mark_digit {c : Char} (h : c = '#' ∨ c = '?') : c.isDigit = false := by
  rcases h with rfl | rfl <;> decide

theorem fresh_chars (site : String) (i j : Nat) :
    (State.writtenVersion (site ++ " write " ++ toString i) j).toList =
      (site ++ " write ").toList ++ ((toString i).toList ++ '#' :: (toString j).toList) := by
  have hm : "#".toList = ['#'] := by decide
  unfold State.writtenVersion
  simp only [String.toList_append, hm, List.append_assoc, List.cons_append, List.nil_append]

theorem chosen_chars (site : String) (i j : Nat) :
    (site ++ " write " ++ toString i ++ "?" ++ toString j).toList =
      (site ++ " write ").toList ++ ((toString i).toList ++ '?' :: (toString j).toList) := by
  have hm : "?".toList = ['?'] := by decide
  simp only [String.toList_append, hm, List.append_assoc, List.cons_append, List.nil_append]

theorem named_apart {site : String} {i j : Nat} {y : String} {c : Char} (h : Named site i j y)
    (hc : c = '#' ∨ c = '?') :
    y.toList ≠ (site ++ " write ").toList ++ ((toString i).toList ++ c :: (toString j).toList) := by
  obtain ⟨i', j', c', hc', hlt, hy⟩ := h
  intro he
  rw [hy] at he
  obtain ⟨h2, _, h3⟩ := digits_sep _ _ (digits_of i') (digits_of i) (mark_digit hc') (mark_digit hc)
    (List.append_cancel_left he)
  have h4 := digits_inj h2
  have h5 := digits_inj h3
  omega

theorem Named.mono {site : String} {i j i2 j2 : Nat} {y : String} (h : Named site i j y)
    (hle : i < i2 ∨ i = i2 ∧ j ≤ j2) : Named site i2 j2 y := by
  obtain ⟨i', j', c, hc, hlt, hy⟩ := h
  exact ⟨i', j', c, hc, by omega, hy⟩

theorem written_prefixed {site y : String} {r : List Char} (h : y.toList = (site ++ " write ").toList ++ r) :
    Prefixed site y := by
  have h1 : " write ".toList = " ".toList ++ "write ".toList := by decide
  refine ⟨"write ".toList ++ r, ?_⟩
  rw [h]
  simp only [String.toList_append, h1, List.append_assoc]

theorem Named.prefixed {site : String} {i j : Nat} {y : String} (h : Named site i j y) : Prefixed site y := by
  obtain ⟨_, _, _, _, _, hy⟩ := h
  exact written_prefixed hy

/-! ## The state after the call's writes -/

theorem addNode_rest (t : State σ) (name : String) (k : NodeKind) (ty : σ.Ty) :
    (t.addNode name k ty).names = t.names ∧ (t.addNode name k ty).known = t.known ∧
      (t.addNode name k ty).carried = t.carried := by
  unfold State.addNode
  split <;> exact ⟨rfl, rfl, rfl⟩

/-- What the writes before write `i`, target `j` leave of the state `st`: they
add versions of their own names, and give roots versions of the types the
roots had. -/
structure Wrote (site : String) (i j : Nat) (st t : State σ) : Prop where
  nodes : ∃ new, t.nodes = new ++ st.nodes ∧ ∀ n ∈ new, Named site i j n.name
  names : t.names = st.names
  aliases : t.aliases = st.aliases
  facts : t.facts = st.facts
  joins : t.joins = st.joins
  known : t.known = st.known
  carried : t.carried = st.carried
  version : ∀ rv ∈ t.roots, t.has rv.2 = true
  types : ∀ r, (t.rootVer r).bind t.tyOf = (st.rootVer r).bind st.tyOf

theorem Wrote.refl {site : String} {st : State σ} (hw : st.WellFormed = true) : Wrote site 0 0 st st :=
  ⟨⟨[], rfl, fun _ h => nomatch h⟩, rfl, rfl, rfl, rfl, rfl, rfl,
    fun rv h => has_of_isVer (wf_rootVer hw rv h), fun _ => rfl⟩

theorem Wrote.mono {site : String} {i j i2 j2 : Nat} {st t : State σ} (h : Wrote site i j st t)
    (hle : i < i2 ∨ i = i2 ∧ j ≤ j2) : Wrote site i2 j2 st t := by
  obtain ⟨new, he, hn⟩ := h.nodes
  exact ⟨⟨new, he, fun n hm => (hn n hm).mono hle⟩, h.names, h.aliases, h.facts, h.joins, h.known, h.carried,
    h.version, h.types⟩

theorem Wrote.step {site : String} {i j : Nat} {st t : State σ} (h : Wrote site i j st t)
    (hst : ∀ n ∈ st.nodes, ¬ Prefixed site n.name) {ver root old : String} {ty : σ.Ty}
    (hv : ver = site ++ " write " ++ toString i) (hr : t.rootVer root = some old)
    (hty : t.tyOf old = some ty) (u c : Ver) :
    Wrote site i (j + 1) st (((t.addNode (State.writtenVersion ver j) (.ver u) ty).addNode
      (ver ++ "?" ++ toString j) (.ver c) ty).setRoot root (ver ++ "?" ++ toString j)) := by
  subst hv
  have n1 := fresh_chars site i j
  have n2 := chosen_chars site i j
  have absent : ∀ (y : String) (m : Char), (m = '#' ∨ m = '?') →
      y.toList = (site ++ " write ").toList ++ ((toString i).toList ++ m :: (toString j).toList) →
      t.has y = false := by
    intro y m hm hy
    cases hh : t.has y with
    | false => rfl
    | true =>
      obtain ⟨n, hn, rfl⟩ := node_of_has hh
      obtain ⟨new, he, hnew⟩ := h.nodes
      rw [he] at hn
      rcases List.mem_append.1 hn with hn | hn
      · exact absurd hy (named_apart (hnew n hn) hm)
      · exact absurd (written_prefixed hy) (hst n hn)
  have a1 := absent _ '#' (Or.inl rfl) n1
  have a2 := absent _ '?' (Or.inr rfl) n2
  generalize State.writtenVersion (site ++ " write " ++ toString i) j = fresh at n1 a1 ⊢
  generalize site ++ " write " ++ toString i ++ "?" ++ toString j = chosen at n2 a2 ⊢
  have hne : chosen ≠ fresh := by
    intro he
    rw [he, n1] at n2
    have hq := (digits_sep _ _ (digits_of i) (digits_of i) (by decide) (by decide)
      (List.append_cancel_left n2)).2.1
    exact absurd hq (by decide)
  have a3 : (t.addNode fresh (.ver u) ty).has chosen = false := by
    unfold State.has at a2 ⊢
    rw [addNode_node?_ne t fresh _ ty hne]
    exact a2
  have e2 := addNode_nodes t fresh (.ver u) ty a1
  have e1 := addNode_nodes _ chosen (.ver c) ty a3
  have hself := addNode_node?_self _ chosen (.ver c) ty a3
  have hnode : ∀ y, t.has y = true →
      ((t.addNode fresh (.ver u) ty).addNode chosen (.ver c) ty).node? y = t.node? y := by
    intro y hy
    have h1 : y ≠ chosen := by
      intro he
      rw [he, a2] at hy
      cases hy
    have h2 : y ≠ fresh := by
      intro he
      rw [he, a1] at hy
      cases hy
    rw [addNode_node?_ne _ _ _ _ h1, addNode_node?_ne _ _ _ _ h2]
  have r1 := addNode_rest t fresh (.ver u) ty
  have r2 := addNode_rest (t.addNode fresh (.ver u) ty) chosen (.ver c) ty
  have ro : ((t.addNode fresh (.ver u) ty).addNode chosen (.ver c) ty).roots = t.roots :=
    (addNode_roots _ _ _ _).trans (addNode_roots _ _ _ _)
  have al : ((t.addNode fresh (.ver u) ty).addNode chosen (.ver c) ty).aliases = t.aliases :=
    (addNode_aliases _ _ _ _).trans (addNode_aliases _ _ _ _)
  have fa : ((t.addNode fresh (.ver u) ty).addNode chosen (.ver c) ty).facts = t.facts :=
    (addNode_facts _ _ _ _).trans (addNode_facts _ _ _ _)
  have jo : ((t.addNode fresh (.ver u) ty).addNode chosen (.ver c) ty).joins = t.joins :=
    (addNode_joins _ _ _ _).trans (addNode_joins _ _ _ _)
  have na := r2.1.trans r1.1
  have kn := r2.2.1.trans r1.2.1
  have ca := r2.2.2.trans r1.2.2
  generalize (t.addNode fresh (.ver u) ty).addNode chosen (.ver c) ty = T at e1 hself hnode ro al fa jo na kn ca ⊢
  have hhas : ∀ y, t.has y = true → T.has y = true := by
    intro y hy
    unfold State.has at hy ⊢
    rw [hnode y hy]
    exact hy
  have htyo : ∀ y, t.has y = true → T.tyOf y = t.tyOf y := by
    intro y hy
    unfold State.tyOf
    rw [hnode y hy]
  obtain ⟨new, he, hnew⟩ := h.nodes
  rw [e2, he] at e1
  refine ⟨⟨⟨chosen, .ver c, ty⟩ :: ⟨fresh, .ver u, ty⟩ :: new, e1, ?_⟩, na.trans h.names, al.trans h.aliases,
    fa.trans h.facts, jo.trans h.joins, kn.trans h.known, ca.trans h.carried, ?_, ?_⟩
  · intro n hn
    rcases List.mem_cons.1 hn with rfl | hn
    · exact ⟨i, j, '?', Or.inr rfl, Or.inr ⟨rfl, Nat.lt_succ_self j⟩, n2⟩
    · rcases List.mem_cons.1 hn with rfl | hn
      · exact ⟨i, j, '#', Or.inl rfl, Or.inr ⟨rfl, Nat.lt_succ_self j⟩, n1⟩
      · exact (hnew n hn).mono (Or.inr ⟨rfl, Nat.le_succ j⟩)
  · intro rv hrv
    have hrv' : rv ∈ (root, chosen) :: T.roots.filter (·.1 != root) := hrv
    rcases List.mem_cons.1 hrv' with rfl | hrv'
    · exact has_of_node? hself
    · have h3 := (List.mem_filter.1 hrv').1
      rw [ro] at h3
      exact hhas _ (h.version rv h3)
  · intro r
    by_cases hrr : r = root
    · rw [hrr, setRoot_rootVer_self, ← h.types root, hr]
      show T.tyOf chosen = t.tyOf old
      rw [hty]
      unfold State.tyOf
      rw [hself]
      rfl
    · have hro : T.rootVer r = t.rootVer r := by
        unfold State.rootVer
        rw [ro]
      rw [setRoot_rootVer_ne _ _ hrr, hro, ← h.types r]
      cases hq : t.rootVer r with
      | none => rfl
      | some y =>
        show T.tyOf y = t.tyOf y
        exact htyo y (h.version _ (mem_of_lookup _ hq))

/-- A fold over a list with its positions keeps what each step takes from one
position to the next. -/
theorem foldl_indexed {α β : Type} (P : Nat → β → Prop) (g : β → α × Nat → β)
    (hg : ∀ (j : Nat) (b : β) (a : α), P j b → P (j + 1) (g b (a, j))) :
    ∀ (l : List α) (j : Nat) (b : β), P j b → P (j + l.length) ((l.zipIdx j).foldl g b)
  | [], _, _, h => h
  | a :: l, j, b, h => by
    have he : j + (a :: l).length = (j + 1) + l.length := by rw [List.length_cons]; omega
    rw [List.zipIdx_cons, List.foldl_cons, he]
    exact foldl_indexed P g hg l (j + 1) _ (hg j b a h)

theorem writeThrough_wrote {site : String} {i : Nat} {st t : State σ} (h : Wrote site i 0 st t)
    (hst : ∀ n ∈ st.nodes, ¬ Prefixed site n.name) (ref : String) (targets : List RefTarget) (place : SPath)
    (w : WriteKind) {ver : String} (hv : ver = site ++ " write " ++ toString i) (region : State.ThroughSource) :
    Wrote site (i + 1) 0 st (t.writeThrough ref targets place w ver region) := by
  unfold State.writeThrough
  refine Wrote.mono (foldl_indexed (fun j t => Wrote site i j st t) _ ?_ targets 0 t h)
    (Or.inl (Nat.lt_succ_self i))
  intro j t tg h
  dsimp only
  split
  · rename_i old hr
    split
    · rename_i ty hty
      exact h.step hst hv hr hty _ _
    · exact h.mono (Or.inr ⟨rfl, Nat.le_succ j⟩)
  · exact h.mono (Or.inr ⟨rfl, Nat.le_succ j⟩)

/-- **The state after a call's writes** keeps the nodes, the names and the
facts of the state before it, and each root's type. -/
theorem callWritten_wrote {st : State σ} (hw : st.WellFormed = true) (info : CallInfo σ)
    (hst : ∀ n ∈ st.nodes, ¬ Prefixed info.site n.name) :
    ∃ N, Wrote info.site N 0 st (callWritten σ st info) := by
  unfold callWritten
  dsimp only
  refine ⟨_, foldl_indexed (fun i t => Wrote info.site i 0 st t) _ ?_ _ 0 st (Wrote.refl hw)⟩
  intro i t x h
  obtain ⟨r, row⟩ := x
  exact writeThrough_wrote h hst r _ _ _ rfl _

/-! ### The values a table row gives -/

/-- What the writes of a call, and the values a table row gives, leave of the
state `st`: they add versions named from the call's site, and give roots
versions of the types the roots had. -/
structure Versions (site : String) (st t : State σ) : Prop where
  nodes : ∃ new, t.nodes = new ++ st.nodes ∧ ∀ n ∈ new, Prefixed site n.name
  names : t.names = st.names
  aliases : t.aliases = st.aliases
  facts : t.facts = st.facts
  joins : t.joins = st.joins
  known : t.known = st.known
  carried : t.carried = st.carried
  version : ∀ rv ∈ t.roots, t.has rv.2 = true
  types : ∀ r, (t.rootVer r).bind t.tyOf = (st.rootVer r).bind st.tyOf

theorem Wrote.versions {site : String} {i j : Nat} {st t : State σ} (h : Wrote site i j st t) : Versions site st t := by
  obtain ⟨new, he, hn⟩ := h.nodes
  exact ⟨⟨new, he, fun n hm => (hn n hm).prefixed⟩, h.names, h.aliases, h.facts, h.joins, h.known, h.carried,
    h.version, h.types⟩

/-- A root given a new version of its old one's type. -/
theorem Versions.step {site : String} {st t : State σ} (h : Versions site st t) {ver root old : String} {ty : σ.Ty}
    (hv : t.has ver = false) (hp : Prefixed site ver) (hr : t.rootVer root = some old) (hty : t.tyOf old = some ty)
    (u : Ver) : Versions site st ((t.addNode ver (.ver u) ty).setRoot root ver) := by
  have e1 := addNode_nodes t ver (.ver u) ty hv
  have hself := addNode_node?_self t ver (.ver u) ty hv
  have hnode : ∀ y, t.has y = true → (t.addNode ver (.ver u) ty).node? y = t.node? y := by
    intro y hy
    refine addNode_node?_ne _ _ _ _ fun he => ?_
    rw [he, hv] at hy
    cases hy
  have r1 := addNode_rest t ver (.ver u) ty
  have ro := addNode_roots t ver (.ver u) ty
  have al := addNode_aliases t ver (.ver u) ty
  have fa := addNode_facts t ver (.ver u) ty
  have jo := addNode_joins t ver (.ver u) ty
  obtain ⟨na, kn, ca⟩ := r1
  generalize t.addNode ver (.ver u) ty = T at e1 hself hnode ro al fa jo na kn ca ⊢
  have hhas : ∀ y, t.has y = true → T.has y = true := by
    intro y hy
    unfold State.has at hy ⊢
    rw [hnode y hy]
    exact hy
  obtain ⟨new, he, hnew⟩ := h.nodes
  rw [he] at e1
  refine ⟨⟨⟨ver, .ver u, ty⟩ :: new, e1, ?_⟩, na.trans h.names, al.trans h.aliases, fa.trans h.facts, jo.trans h.joins,
    kn.trans h.known, ca.trans h.carried, ?_, ?_⟩
  · intro n hn
    rcases List.mem_cons.1 hn with rfl | hn
    · exact hp
    · exact hnew n hn
  · intro rv hrv
    have hrv' : rv ∈ (root, ver) :: T.roots.filter (·.1 != root) := hrv
    rcases List.mem_cons.1 hrv' with rfl | hrv'
    · exact has_of_node? hself
    · have h3 := (List.mem_filter.1 hrv').1
      rw [ro] at h3
      exact hhas _ (h.version rv h3)
  · intro r
    by_cases hrr : r = root
    · rw [hrr, setRoot_rootVer_self, ← h.types root, hr]
      show T.tyOf ver = t.tyOf old
      rw [hty]
      unfold State.tyOf
      rw [hself]
      rfl
    · have hro : T.rootVer r = t.rootVer r := by
        unfold State.rootVer
        rw [ro]
      rw [setRoot_rootVer_ne _ _ hrr, hro, ← h.types r]
      cases hq : t.rootVer r with
      | none => rfl
      | some y =>
        show T.tyOf y = t.tyOf y
        unfold State.tyOf
        rw [hnode y (h.version _ (mem_of_lookup _ hq))]

theorem rowName_prefixed (site : String) (k : Nat) : Prefixed site s!"{site} row {k}" := by
  have h1 : " row ".toList = " ".toList ++ "row ".toList := by decide
  have h2 : Prefixed site (site ++ " row ") :=
    ⟨"row ".toList, by simp only [String.toList_append, h1, List.append_assoc]⟩
  exact prefixed_more h2 (toString k)

theorem storedStep_versions {site site' : String} {c : TableCall} {st t : State σ} (hs : site' = site)
    (h : Versions site st t) (x : Nat × TableTarget) : Versions site st (storedStep site' c t x) := by
  subst hs
  unfold storedStep
  split
  · next old hr =>
    split
    · next ty hty =>
      exact h.step (unused_apart t _ []).2.1 (unused_prefixed t (rowName_prefixed site' x.1) []) hr hty _
    · exact h
  · exact h

/-- **The state after a call's writes and the values a table row gives** keeps
the nodes, the names and the facts of the state before it, and each root's
type. -/
theorem callValued_versions {st : State σ} (hw : st.WellFormed = true) (info : CallInfo σ)
    (hst : ∀ n ∈ st.nodes, ¬ Prefixed info.site n.name) : Versions info.site st (callValued σ st info) := by
  obtain ⟨N, h⟩ := callWritten_wrote hw info hst
  unfold callValued
  split
  · have fold : ∀ (l : List (Nat × TableTarget)) (c : TableCall) (t : State σ), Versions info.site st t →
        Versions info.site st (l.foldl (storedStep info.site c) t) := by
      intro l c
      induction l with
      | nil => exact fun _ ht => ht
      | cons x l ih => exact fun t ht => ih _ (storedStep_versions rfl ht x)
    exact fold _ _ _ h.versions
  · exact h.versions

/-! ## Well-formed states -/

/-- A well-formed state is well formed with fewer facts. -/
theorem wf_fewer {s : State σ} {F : List Fact} (h : ({ s with facts := F } : State σ).WellFormed = true)
    (hs : ∀ f ∈ s.facts, f ∈ F) : s.WellFormed = true := by
  unfold State.WellFormed at h ⊢
  simp only [Bool.and_eq_true, List.all_eq_true] at h ⊢
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, ⟨⟨h5, h6⟩, h7⟩, h8⟩ := h
  exact ⟨⟨⟨⟨h1, h2⟩, h3⟩, fun f hf => h4 f (hs f hf)⟩, ⟨⟨h5, h6⟩, fun f hf => h7 f (hs f hf)⟩, h8⟩

/-- Whether `t` is `s` with more facts. -/
def FactsOnly (s t : State σ) : Prop := ∃ F, t = { s with facts := F } ∧ ∀ f ∈ s.facts, f ∈ F

theorem factsOnly_addMapped {s t : State σ} (h : FactsOnly s t) (id : String) (body : Stated) (m : ReadMap)
    (src : FactSource) (route : Option (String × String)) : FactsOnly s (t.addMapped id body m src route) := by
  obtain ⟨F, rfl, hF⟩ := h
  unfold State.addMapped
  split
  · unfold State.addRead
    split
    · unfold State.addFact
      split
      · exact ⟨F, rfl, hF⟩
      · exact ⟨_, rfl, fun f hf => List.mem_append_left _ (hF f hf)⟩
    · exact ⟨F, rfl, hF⟩
  · exact ⟨F, rfl, hF⟩

theorem foldl_keeps {α β : Type} (Q : β → Prop) (g : β → α → β) (hg : ∀ b a, Q b → Q (g b a)) :
    ∀ (l : List α) (b : β), Q b → Q (l.foldl g b)
  | [], _, h => h
  | a :: l, b, h => foldl_keeps Q g hg l (g b a) (hg b a h)

/-- The state of a continuation's reads is well formed, since the
continuation, which adds facts to it, is. -/
theorem reads_wf (ht : TransfersExtend) (hl : StateLaws σ) {st : State σ} {info : CallInfo σ}
    (hw : st.WellFormed = true) (hf : info.formedIn st = true) :
    (callReadMap σ st info).1.WellFormed = true := by
  have hc := ((ht σ (fun _ _ => false) hl).2.2.2.2.1 st info hw hf).2
  have h : FactsOnly (callReadMap σ st info).1 (callContinuation σ st info) := by
    unfold callContinuation
    cases callReadMap σ st info with
    | mk s m =>
      dsimp only
      refine foldl_keeps (FactsOnly s) _ ?_ _ _
        (foldl_keeps (FactsOnly s) _ ?_ _ _ ⟨s.facts, rfl, fun _ h => h⟩)
      · intro t x h
        obtain ⟨c, k⟩ := x
        exact factsOnly_addMapped h _ _ _ _ _
      · intro t x h
        obtain ⟨e, k⟩ := x
        dsimp only
        cases e.atResult info.contract.result with
        | mk b tag =>
          unfold State.addWritten
          split
          · obtain ⟨F, rfl, hF⟩ := h
            unfold State.publishFact State.addFact
            split
            · exact ⟨F, rfl, hF⟩
            · exact ⟨_, rfl, fun f hf => List.mem_append_left _ (hF f hf)⟩
          · exact factsOnly_addMapped h _ _ _ _ _
  obtain ⟨F, he, hF⟩ := h
  rw [he] at hc
  exact wf_fewer hc hF

/-- The state after the writes is well formed, since it lies between two
well-formed states: its values, facts and names are those of the state
before, and its versions those of a state it grew into. -/
theorem wf_written {st b s : State σ} {site : String} (hw : st.WellFormed = true)
    (hs : s.WellFormed = true) (hg : Grow b s) (hW : Versions site st b) : b.WellFormed = true := by
  have hsub : ∀ n ∈ st.nodes, n ∈ b.nodes := by
    obtain ⟨new, he, _⟩ := hW.nodes
    intro n hn
    rw [he]
    exact List.mem_append_right _ hn
  have hd := hg.distinct (wf_parts hs).1
  have hn : ∀ y, st.has y = true → b.node? y = st.node? y := by
    intro y hy
    obtain ⟨n, hn, rfl⟩ := node_of_has hy
    rw [node?_of_mem hd (hsub n hn), node?_of_mem (wf_parts hw).1 hn]
  have hval : ∀ y, st.isVal y = true → b.isVal y = true := by
    intro y hy
    have h := hn y (has_of_isVal hy)
    unfold State.isVal at hy ⊢
    rw [h]
    exact hy
  have hver : ∀ y, st.isVer y = true → b.isVer y = true := by
    intro y hy
    have h := hn y (has_of_isVer hy)
    unfold State.isVer at hy ⊢
    rw [h]
    exact hy
  have hty : ∀ y, st.has y = true → b.tyOf y = st.tyOf y := by
    intro y hy
    unfold State.tyOf
    rw [hn y hy]
  have hval' : ∀ y, b.has y = true → s.isVal y = b.isVal y := by
    intro y hy
    unfold State.isVal
    rw [hg.node? hs hy]
  have hver' : ∀ y, b.has y = true → s.isVer y = b.isVer y := by
    intro y hy
    unfold State.isVer
    rw [hg.node? hs hy]
  have hty' : ∀ y, b.has y = true → s.tyOf y = b.tyOf y := fun y hy => hg.tyOf hs hy
  have hconst : ∀ n ∈ b.nodes, (σ.constant n.name).isNone = true := fun n hn => (wf_parts hs).2.2.1 n (hg.mem n hn)
  have hreads : ∀ q : Stated, st.readsValues q = true → b.readsValues q = true := by
    intro q hq
    unfold State.readsValues at hq ⊢
    rw [List.all_eq_true] at hq ⊢
    intro x hx
    have h := hq x hx
    rw [Bool.or_eq_true] at h ⊢
    rcases h with h | h
    · exact Or.inl (hval x h)
    · rw [Bool.and_eq_true] at h
      refine Or.inr ?_
      rw [Bool.and_eq_true]
      refine ⟨h.1, ?_⟩
      cases hb : b.has x with
      | false => rfl
      | true =>
        obtain ⟨n, hn, rfl⟩ := node_of_has hb
        have h1 := h.1
        rw [Option.isNone_iff_eq_none.1 (hconst n hn)] at h1
        cases h1
  have hroute : ∀ o, st.routeReads o = true → b.routeReads o = true := by
    intro o h
    cases o with
    | none => rfl
    | some p =>
      obtain ⟨x, v⟩ := p
      have h' : (st.isVal x && st.readsValues (routeTest x v)) = true := h
      rw [Bool.and_eq_true] at h'
      show (b.isVal x && b.readsValues (routeTest x v)) = true
      rw [Bool.and_eq_true]
      exact ⟨hval x h'.1, hreads _ h'.2⟩
  have hold : readsOlder b.nodes = true := by
    obtain ⟨new, he⟩ := hg.nodes
    have h := (wf_parts hs).2.1
    rw [he] at h
    exact readsOlder_suffix new h
  have hp := hw
  have hq := hs
  unfold State.WellFormed at hp hq ⊢
  simp only [Bool.and_eq_true, List.all_eq_true] at hp hq ⊢
  obtain ⟨⟨⟨⟨_, _⟩, _⟩, p4⟩, ⟨⟨_, _⟩, p7⟩, ⟨p8, p9⟩, _, p11⟩ := hp
  obtain ⟨⟨⟨⟨_, _⟩, _⟩, _⟩, ⟨⟨q5, q6⟩, _⟩, ⟨_, _⟩, q10, _⟩ := hq
  refine ⟨⟨⟨⟨hd, hold⟩, hconst⟩, fun f hf => ?_⟩, ⟨⟨?_, fun n hn => q6 n (hg.mem n hn)⟩, fun f hf => ?_⟩,
    ⟨fun c hc => ?_, ?_⟩, fun a ha => ?_, ?_⟩
  · rw [hW.facts] at hf
    exact ⟨hreads _ (p4 f hf).1, (p4 f hf).2⟩
  · unfold State.nodeKinds at q5 ⊢
    rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at q5 ⊢
    obtain ⟨k1, k2⟩ := q5
    refine ⟨fun rv hrv => ?_, fun n hn => ?_⟩
    · rw [← hver' _ (hW.version rv hrv)]
      exact k1 rv (by rw [hg.kept.roots]; exact hrv)
    · have hq := k2 n (hg.mem n hn)
      have hr : ∀ y ∈ n.reads, b.has y = true := by
        intro y hy
        obtain ⟨m, hm, rfl⟩ := readsOlder_mem _ hold n hn y hy
        exact has_of_mem hm
      obtain ⟨nm, k, t⟩ := n
      cases k with
      | val x =>
        cases x with
        | row r args =>
          have hq' : (args.all s.isVal && s.operandTypes r args) = true := hq
          show (args.all b.isVal && b.operandTypes r args) = true
          rw [Bool.and_eq_true] at hq' ⊢
          refine ⟨List.all_eq_true.2 fun y hy => ?_, ?_⟩
          · rw [← hval' y (hr y hy)]
            exact List.all_eq_true.1 hq'.1 y hy
          · refine operandTypes_mono (fun y hy ty ht => ?_) hq'.2
            rw [← hty' y (hr y hy)]
            exact ht
        | construct tag fields =>
          have hq' : (fields.all fun f => s.isVal f.2) = true := hq
          show (fields.all fun f => b.isVal f.2) = true
          rw [List.all_eq_true] at hq' ⊢
          intro f hf
          rw [← hval' f.2 (hr f.2 (List.mem_map.2 ⟨f, hf, rfl⟩))]
          exact hq' f hf
        | read ver path =>
          have hb : b.has ver = true := hr ver List.mem_cons_self
          have hq' : (s.isVer ver && ((s.tyOf ver).bind fun ty => pathTy σ ty path).any
            fun ty => σ.sameTy ty t) = true := hq
          rw [hver' ver hb, hty' ver hb] at hq'
          exact hq'
        | refRead reads sel =>
          have hq' : (reads.all fun r => s.isVer r.version && (r.source.isSome ||
            ((s.tyOf r.version).bind fun ty => pathTy σ ty r.path).any (σ.sameTy t))) = true := hq
          show (reads.all fun r => b.isVer r.version && (r.source.isSome ||
            ((b.tyOf r.version).bind fun ty => pathTy σ ty r.path).any (σ.sameTy t))) = true
          rw [List.all_eq_true] at hq' ⊢
          intro r hrm
          have hb : b.has r.version = true :=
            hr r.version (List.mem_flatMap.2 ⟨r, hrm, List.mem_cons_self⟩)
          have h := hq' r hrm
          rw [hver' _ hb, hty' _ hb] at h
          exact h
        | _ => rfl
      | ver x =>
        cases x with
        | value y =>
          have hb : b.has y = true := hr y List.mem_cons_self
          have hq' : (s.isVal y && (s.tyOf y).any (σ.sameTy t)) = true := hq
          rw [hval' y hb, hty' y hb] at hq'
          exact hq'
        | _ => rfl
  · rw [hW.facts] at hf
    obtain ⟨route, stable, src⟩ := p7 f hf
    refine ⟨hroute _ route, stable, ?_⟩
    unfold State.factSourceOk at src ⊢
    cases e : f.backExit with
    | none => rw [e] at src; exact src
    | some d =>
      rw [e] at src
      simp only [Bool.and_eq_true, List.all_eq_true] at src ⊢
      obtain ⟨⟨⟨origin, before⟩, after⟩, names⟩ := src
      exact ⟨⟨⟨origin, hver _ before⟩, hver _ after⟩, fun x hx => hval x (names x hx)⟩
  · rw [hW.carried] at hc
    exact ⟨(p8 c hc).1, hreads _ (p8 c hc).2⟩
  · rw [hW.known]
    exact p9
  · have h := q10 a (by
      obtain ⟨new, he, _⟩ := hg.aliases
      rw [he]
      exact List.mem_append_right _ ha)
    cases hb : b.has a.1 with
    | false => rfl
    | true =>
      rw [hg.has hb] at h
      cases h
  · intro x hx
    rw [hW.known] at hx
    have h := p11 x hx
    obtain ⟨r, d⟩ := x
    have h' : (!(st.names.any (·.2 == r)) && st.isVer (entryVerName r) && st.isVal d.capture &&
      ((st.tyOf d.capture).bind σ.referent).any fun ty =>
        (st.tyOf (entryVerName r)).any (σ.sameTy ty)) = true := by
      first
        | exact h
        | simpa only [Bool.and_eq_true] using h
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h'
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h'
    have h5 : (!(b.names.any (·.2 == r)) && b.isVer (entryVerName r) && b.isVal d.capture &&
      ((b.tyOf d.capture).bind σ.referent).any fun ty =>
        (b.tyOf (entryVerName r)).any (σ.sameTy ty)) = true := by
      rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, hW.names, hty _ (has_of_isVal h3),
        hty _ (has_of_isVer h2)]
      exact ⟨⟨⟨h1, hver _ h2⟩, hval _ h3⟩, h4⟩
    first
      | exact h5
      | simpa only [Bool.and_eq_true] using h5

/-! ## Agreement of a root -/

theorem rootAgreement_memo {st : State σ} (hw : st.WellFormed = true) {memo memo' : List (String × Option Held)}
    (h : ∀ y, contentIn memo y = contentIn memo' y) {entry now : Store} {root ver : String} {p : Place}
    (hmem : (root, ver) ∈ st.roots) (ha : RootAgreement st memo entry now root ver p) :
    RootAgreement st memo' entry now root ver p := by
  have hv : ∀ y, contentValue memo y = contentValue memo' y := by
    intro y
    unfold contentValue
    rw [h y]
  unfold RootAgreement at ha ⊢
  cases hf : st.formal? root with
  | some d =>
    rw [hf] at ha
    exact formalAgreement_of_lookups (fun x _ => ⟨rfl, h _⟩) (h _) (h _) (hv _) (hv _) rfl rfl
      (wf_known hw _ (known_of_formal hf)).1 (wf_rootVer hw _ hmem) ha
  | none =>
    rw [hf] at ha
    dsimp only at ha ⊢
    rw [← h ver, ← h (entryVerName root)]
    exact ha

/-! ## What a call is given -/

/-- `CallInfo.argumentsFormed`, taken apart. -/
structure Formed (info : CallInfo σ) (st : State σ) : Prop where
  params : info.ctx.params.map (·.1) = info.contract.params
  keys : (info.values.map (·.1) ++ info.refs.map (·.1)).Nodup
  count : (info.values.map (·.1) ++ info.refs.map (·.1)).length = info.contract.params.length
  result : info.contract.result ∉ info.values.map (·.1) ++ info.refs.map (·.1)
  args : ∀ x ty, (x, ty) ∈ info.ctx.params → ∃ v,
    (if (σ.referent ty).isSome then info.refs else info.values).lookup x = some v ∧ st.readsVal v = true
  site : State.madeByTransfer (info.site ++ " ") = false
  fresh : st.fresh info.result = true
  own : ¬ Prefixed info.site info.result
  nodes : ∀ n ∈ st.nodes, ¬ Prefixed info.site n.name

theorem formed_of {info : CallInfo σ} {st : State σ} (h : info.formedIn st = true) : Formed info st := by
  unfold CallInfo.formedIn at h
  rw [Bool.and_eq_true] at h
  have h := h.1
  simp only [CallInfo.argumentsFormed, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, h1⟩, _⟩, h3⟩, h4⟩, h5⟩, h6⟩, _⟩, _⟩, _⟩, _⟩, h11⟩, h12⟩, h13⟩, _⟩, h15⟩ := h
  refine ⟨beq_iff_eq.1 h1, of_decide_eq_true h3, beq_iff_eq.1 h4, ?_, ?_, ?_, h12, not_prefixed h13, ?_⟩
  · intro hm
    rw [List.contains_iff_mem.2 hm] at h5
    cases h5
  · intro x ty hm
    have h := List.all_eq_true.1 h6 _ hm
    have h' : ((if (σ.referent ty).isSome then info.refs else info.values).lookup x).any (fun v =>
      st.readsVal v && (st.tyOf (st.canon v)).any (σ.sameTy ty)) = true := h
    cases hl : (if (σ.referent ty).isSome then info.refs else info.values).lookup x with
    | none => rw [hl] at h'; cases h'
    | some v =>
      rw [hl] at h'
      exact ⟨v, rfl, (Bool.and_eq_true_iff.1 h').1⟩
  · cases hb : State.madeByTransfer (info.site ++ " ") with
    | false => rfl
    | true => rw [hb] at h11; cases h11
  · intro n hn
    exact not_prefixed (List.all_eq_true.1 h15 n hn)

theorem lookup_of_mem {β : Type} : ∀ {l : List (String × β)}, (l.map (·.1)).Nodup → ∀ {x : String} {b : β},
    (x, b) ∈ l → l.lookup x = some b
  | [], _, _, _, h => nomatch h
  | (y, c) :: l, hd, x, b, h => by
    rw [List.map_cons, List.nodup_cons] at hd
    rw [List.lookup_cons]
    rcases List.mem_cons.1 h with h | h
    · cases h
      rw [beq_self_eq_true]
    · have hne : (x == y) = false :=
        beq_eq_false_iff_ne.2 fun he => hd.1 (List.mem_map.2 ⟨(x, b), h, he⟩)
      rw [hne]
      exact lookup_of_mem hd.2 h

theorem nodup_apart : ∀ {a b : List String}, (a ++ b).Nodup → ∀ x ∈ a, x ∉ b
  | [], _, _, _, h => nomatch h
  | y :: a, b, hd, x, h => by
    rw [List.cons_append, List.nodup_cons] at hd
    rcases List.mem_cons.1 h with rfl | h
    · exact fun hb => hd.1 (List.mem_append_right _ hb)
    · exact nodup_apart hd.2 x h

theorem nodup_right : ∀ {a b : List String}, (a ++ b).Nodup → b.Nodup
  | [], _, hd => hd
  | y :: a, b, hd => by
    rw [List.cons_append, List.nodup_cons] at hd
    exact nodup_right hd.2

/-- A list without repeats inside one no longer than it has every element of
that one. -/
theorem nodup_full : ∀ (l l' : List String), l.Nodup → (∀ x ∈ l, x ∈ l') → l'.length ≤ l.length →
    ∀ x ∈ l', x ∈ l
  | [], l', _, _, hlen, x, hx => by
    cases l' with
    | nil => cases hx
    | cons a t => rw [List.length_cons] at hlen; exact absurd hlen (Nat.not_succ_le_zero _)
  | a :: l, l', hd, hs, hlen, x, hx => by
    rw [List.nodup_cons] at hd
    by_cases hxa : x = a
    · rw [hxa]
      exact List.mem_cons_self
    · have ha := hs a List.mem_cons_self
      have he := List.length_erase_of_mem ha
      refine List.mem_cons_of_mem _ (nodup_full l (l'.erase a) hd.2 (fun y hy => ?_) ?_ x ?_)
      · exact (List.mem_erase_of_ne fun h => hd.1 (show a ∈ l from by rw [← h]; exact hy)).2 (hs y (List.mem_cons_of_mem _ hy))
      · rw [List.length_cons] at hlen
        omega
      · exact (List.mem_erase_of_ne hxa).2 hx

theorem lookup_named {τ : RelSetting} : ∀ {l : List (RootEntry τ)}, (l.map (·.name)).Nodup → ∀ {e : RootEntry τ},
    e ∈ l → l.find? (·.name == e.name) = some e
  | [], _, _, h => nomatch h
  | y :: l, hd, e, h => by
    rw [List.map_cons, List.nodup_cons] at hd
    rcases List.mem_cons.1 h with rfl | h
    · rw [List.find?_cons, beq_self_eq_true]
    · have hne : (y.name == e.name) = false :=
        beq_eq_false_iff_ne.2 fun he => hd.1 (List.mem_map.2 ⟨e, h, he.symm⟩)
      rw [List.find?_cons, hne]
      exact lookup_named hd.2 h

/-- What a parameter of the return's frame is: the value or the reference the
call passes for it. -/
structure Passed (st : State σ) (info : CallInfo σ) (v : SValuation) (e : RootEntry σ.toRelSetting) (x : String) :
    Prop where
  arg : (info.values ++ info.refs).lookup e.name = some x
  val : st.readsVal x = true
  held : contentIn (evalAll σ v st) (st.canon x) = some e.held
  type : st.tyOf (st.canon x) = some e.ty
  typed : typedHeld σ e.held e.ty = true

theorem passed_of {st : State σ} {info : CallInfo σ} {v : SValuation} {params : List (RootEntry σ.toRelSetting)}
    (Fm : Formed info st) (ha : ReturnArgs σ st info v params) {e : RootEntry σ.toRelSetting} (he : e ∈ params) :
    ∃ x, Passed st info v e x ∧ (∀ r, (e.name, r) ∈ info.refs → r = x ∧
      ((∃ q ks, e.held = .ref q ks) ∨ ∃ b es ks, e.held = .range b es ks)) := by
  have hp : (e.name, e.ty) ∈ info.ctx.params := by
    rw [← ha.1]
    exact List.mem_map.2 ⟨e, he, rfl⟩
  obtain ⟨z, hz, hzv⟩ := Fm.args _ _ hp
  have hrk := nodup_right Fm.keys
  have hnone : ∀ r, (e.name, r) ∈ info.refs → info.values.lookup e.name = none := by
    intro r hr
    cases hl : info.values.lookup e.name with
    | none => rfl
    | some y =>
      exact absurd (List.mem_map.2 ⟨_, hr, rfl⟩)
        (nodup_apart Fm.keys e.name (List.mem_map.2 ⟨_, mem_of_lookup _ hl, rfl⟩))
  obtain ⟨htyped, h | h⟩ := ha.2.2 e he
  · obtain ⟨x, w, h1, _, h3, h4⟩ := h
    have hno : ∀ r, (e.name, r) ∉ info.refs := by
      intro r hr
      rw [hnone r hr] at h1
      cases h1
    have hzx : z = x := by
      cases hr : (σ.referent e.ty).isSome with
      | true =>
        rw [hr] at hz
        exact absurd (mem_of_lookup _ hz) (hno z)
      | false =>
        rw [hr] at hz
        exact Option.some.inj (hz.symm.trans h1)
    subst hzx
    exact ⟨z, ⟨by rw [List.lookup_append, h1]; rfl, hzv, h3, h4, htyped⟩, fun r hr => absurd hr (hno r)⟩
  · obtain ⟨r, rty, h1, h3, h4, h5, h6⟩ := h
    have hzx : z = r := by
      rw [h5] at hz
      exact Option.some.inj (hz.symm.trans h1)
    subst hzx
    refine ⟨z, ⟨?_, hzv, h3, h4, htyped⟩, fun r hr => ⟨?_, h6⟩⟩
    · rw [List.lookup_append, hnone z (mem_of_lookup _ h1), h1]
      rfl
    · exact Option.some.inj ((lookup_of_mem hrk hr).symm.trans h1)

/-! ## The reads a call's clauses request -/

/-- What the return's frame and the state before the call say of a reference
the clauses read the referent of: the capture it holds, `h`, its referent's
type, and for each store the clauses read it in, the contents there and the
path the state takes to them. -/
structure RefFacts (st : State σ) (v : SValuation) (f : RelFrame σ.toRelSetting) (S : Bool → Store)
    (R : List ReadUse) (p r : String) (h : Held) (target : σ.Ty) : Prop where
  entry : ∃ e, f.lookup p = some e ∧ e.held = h ∧ σ.referent e.ty = some target
  val : st.readsVal r = true
  held : contentIn (evalAll σ v st) (st.canon r) = some h
  type : (st.tyOf (st.canon r)).bind σ.referent = some target
  shape : (∃ q ks, h = .ref q ks) ∨ ∃ b es ks, h = .range b es ks
  range : ∀ b es ks, h = .range b es ks → (σ.element target).isSome = true ∧
    inTypeRange σ (.owned (.int 64 false (Int.ofNat es.length))) (σ.int 64 false) = true
  source : st.readsTarget r = true → ∃ T, SelectedSource σ st v T r h target
  leg : ∀ a, reqs R p a = [] ∨
    ((∃ b es ks, h = .range b es ks) ∧ ∀ u ∈ reqs R p a, ∃ b, u.term = .measure (.deref b) "len") ∨
    ∃ W, captureContents (S a) h = some W ∧
    (∀ n, (⟨n, p, a⟩ : ReadInput).content σ f = some (.owned W)) ∧
    (∀ q ks, h = .ref q ks → typedHeld σ (.owned W) target = true) ∧
    (st.readsTarget r = true → SelectedSource σ st v (S a) r h target)
  some : ∃ a, reqs R p a ≠ []

/-- The paths of a name are those of the value it stands for. -/
theorem targetsOf_canon {st : State σ} {r : String} (h : st.canon (st.canon r) = st.canon r) (n : Nat) :
    st.targetsOf n (st.canon r) = st.targetsOf n r := by
  unfold State.targetsOf
  cases n with
  | zero => rfl
  | succ n =>
    unfold State.targetsVia
    rw [h]

/-- What is said of a passed name is said of the value it stands for. -/
theorem RefFacts.canon {st : State σ} (hw : st.WellFormed = true) {v : SValuation} {f : RelFrame σ.toRelSetting}
    {S : Bool → Store} {R : List ReadUse} {p r : String} {h : Held} {target : σ.Ty}
    (F : RefFacts st v f S R p r h target) : RefFacts st v f S R p (st.canon r) h target := by
  have hv : st.isVal (st.canon r) = true := F.val
  have hc : st.canon (st.canon r) = st.canon r := by
    obtain ⟨n, hn, he⟩ := node_of_has (has_of_isVal hv)
    rw [← he]
    exact wf_canon hw n hn
  have ht := targetsOf_canon hc st.nodes.length
  have hread : st.readsTarget (st.canon r) = st.readsTarget r := by
    unfold State.readsTarget State.singleTarget State.hasAlternatives
    rw [ht]
  refine ⟨F.entry, ?_, ?_, ?_, F.shape, F.range, ?_, fun a => ?_, F.some⟩
  · show st.isVal (st.canon (st.canon r)) = true
    rw [hc]
    exact hv
  · rw [hc]
    exact F.held
  · rw [hc]
    exact F.type
  · rw [hread]
    unfold SelectedSource
    rw [ht]
    exact F.source
  · rcases F.leg a with h0 | count | ⟨W, h1, h2, h3, h4⟩
    · exact Or.inl h0
    · exact Or.inr (Or.inl count)
    · refine Or.inr (Or.inr ⟨W, h1, h2, h3, fun hr => ?_⟩)
      rw [hread] at hr
      have h5 := h4 hr
      unfold SelectedSource at h5 ⊢
      rw [ht]
      exact h5

theorem refFacts_of {st : State σ} {info : CallInfo σ} {v : SValuation}
    {params : List (RootEntry σ.toRelSetting)} {result : RootEntry σ.toRelSetting} {before after : Store}
    {history : σ.History} (Fm : Formed info st) (ha : ReturnArgs σ st info v params)
    (hres : result.name = info.contract.result)
    (hsrc : CallReadSources σ st info v (returnFrame σ params result before after history))
    {p r : String} (hmem : (p, r) ∈ info.refs) :
    (∀ a, reqs (info.returnClauses.flatMap fun p => p.1.readUses) p a = []) ∨ ∃ h target,
      RefFacts st v (returnFrame σ params result before after history) (fun a => if a then before else after)
        (info.returnClauses.flatMap fun p => p.1.readUses) p r h target := by
  have hall : ∀ a, ∀ u ∈ reqs (info.returnClauses.flatMap fun p => p.1.readUses) p a, u.root = p ∧
      u.selection = some a ∧ ReturnReadSource σ st info v (returnFrame σ params result before after history) u := by
    intro a u hu
    obtain ⟨h1, h2, h3⟩ := mem_reqs.1 hu
    obtain ⟨c, hc, huc⟩ := List.mem_flatMap.1 h1
    obtain ⟨s, tag⟩ := c
    exact ⟨h2, h3, hsrc s tag hc u huc⟩
  by_cases hex : ∃ a, reqs (info.returnClauses.flatMap fun p => p.1.readUses) p a ≠ []
  · refine Or.inr ?_
    obtain ⟨a, hne⟩ := hex
    obtain ⟨u, hu⟩ := List.exists_mem_of_ne_nil _ hne
    obtain ⟨hr, hs, src⟩ := hall a u hu
    let f := returnFrame σ params result before after history
    have picked : ∃ e ty, f.lookup p = some e ∧ σ.referent e.ty = some ty ∧
        (∀ b es ks, e.held = .range b es ks → (σ.element ty).isSome = true ∧
          inTypeRange σ (.owned (.int 64 false (Int.ofNat es.length))) (σ.int 64 false) = true) ∧
        (st.readsTarget r = true → ∃ T, SelectedSource σ st v T r e.held ty) := by
      have lookup : info.refs.lookup u.root = some r := by
        rw [hr]
        exact lookup_of_mem (nodup_right Fm.keys) hmem
      rcases src with ⟨hav, source⟩ | ⟨_, _, _, count, source⟩
      · obtain ⟨e, ty, _, he, _, ht, _, shape, _⟩ := available_selection hs hav
        refine ⟨e, ty, hr ▸ he, ht, ?_, ?_⟩
        · intro b es ks eq
          rw [eq] at shape
          exact ⟨shape.2.2.2.1, shape.2.2.2.2⟩
        · intro used
          obtain ⟨e', ty', found, ref, sel⟩ := source a hs r lookup used
          cases Option.some.inj (he.symm.trans found)
          cases Option.some.inj (ht.symm.trans ref)
          exact ⟨_, sel⟩
      · obtain ⟨_, e, ty, b, es, ks, _, _, he, ht, _, el, held, _, fits⟩ := count
        refine ⟨e, ty, hr ▸ he, ht, ?_, ?_⟩
        · intro b' es' ks' eq
          cases held.symm.trans eq
          exact ⟨el, fits⟩
        · intro used
          obtain ⟨e', ty', found, ref, sel⟩ := source r lookup used
          cases Option.some.inj (he.symm.trans found)
          cases Option.some.inj (ht.symm.trans ref)
          exact ⟨_, sel⟩
    obtain ⟨e, ty, he, hty, range, source⟩ := picked
    have hroots : e ∈ result :: params := List.mem_of_find?_eq_some he
    have hname : e.name = p := by simpa using List.find?_some he
    have hpar : e ∈ params := by
      rcases List.mem_cons.1 hroots with h | h
      · rw [h, hres] at hname
        exact absurd (List.mem_append_right _ (List.mem_map.2 ⟨_, hmem, hname.symm⟩)) Fm.result
      · exact h
    obtain ⟨x, P, hx⟩ := passed_of Fm ha hpar
    have hmem' : (e.name, r) ∈ info.refs := by rw [hname]; exact hmem
    obtain ⟨rfl, hshape⟩ := hx r hmem'
    refine ⟨e.held, ty, ⟨e, he, rfl, hty⟩, P.val, P.held, by rw [P.type]; exact hty, hshape, range, source, ?_, ⟨a, hne⟩⟩
    · intro a'
      let asked := reqs (info.returnClauses.flatMap fun p => p.1.readUses) p a'
      by_cases empty : asked = []
      · exact Or.inl empty
      right
      by_cases physical : ∃ u ∈ asked, u.available σ f ∧ ReturnSelectionSource σ st info v f u
      · right
        obtain ⟨u', hu', hav', hsel'⟩ := physical
        obtain ⟨hr', hs', _⟩ := hall a' u' hu'
        obtain ⟨e', ty', w', he', hv', hty', hw', hmatch', _⟩ := available_selection hs' hav'
        rw [hr', he] at he'
        cases he'
        rw [hty] at hty'
        cases hty'
        refine ⟨w', ?_, ?_, ?_, ?_⟩
        · cases a' <;> exact hw'
        · intro n
          unfold ReadInput.content
          dsimp only
          rw [he]
          show (guard (σ.refValid f.history e.root = true) : Option Unit).bind (fun _ =>
            (σ.referent e.ty).bind fun _ =>
              (captureContents (if a' = true then f.entry else f.now) e.held).bind fun w =>
                some (Held.owned w)) = some (Held.owned w')
          rw [hv', hty, hw']
          rfl
        · intro q ks hq
          rw [hq] at hmatch'
          exact hmatch'
        · intro hread
          obtain ⟨e2, ty2, h1, h2, h3⟩ := hsel' a' hs' r (by rw [hr']; exact lookup_of_mem (nodup_right Fm.keys) hmem) hread
          rw [hr', he] at h1
          cases h1
          rw [hty] at h2
          cases h2
          cases a' <;> exact h3
      · left
        have counts : ∀ u ∈ asked, u.CountAvailable σ f := by
          intro u hu
          rcases (hall a' u hu).2.2 with hit | ⟨_, _, _, count, _⟩
          · exact False.elim (physical ⟨u, hu, hit⟩)
          · exact count
        obtain ⟨z, hz⟩ := List.exists_mem_of_ne_nil _ empty
        obtain ⟨_, e', _, b, es, ks, _, _, found, _, _, _, held, _⟩ := counts z hz
        rw [(hall a' z hz).1, he] at found
        cases found
        refine ⟨⟨b, es, ks, held⟩, ?_⟩
        intro z hz
        obtain ⟨_, _, _, _, _, _, _, direct, _⟩ := counts z hz
        exact Term.measure_of_directLength direct
  · refine Or.inl fun a => ?_
    cases hq : reqs (info.returnClauses.flatMap fun p => p.1.readUses) p a with
    | nil => rfl
    | cons x l => exact absurd ⟨a, by rw [hq]; exact List.cons_ne_nil _ _⟩ hex

/-! ## One reference -/

/-- The name a leg of a call's read is made under. -/
theorem callKey {site : String} (hm : State.madeByTransfer (site ++ " ") = false) {name : String}
    (hp : Prefixed site name) (t : State σ) (ver : String) (path : SPath) :
    NameFree t (legKey t false name ver path) :=
  show NameFree t (t.unused name) from
    fun _ => ⟨(unused_apart t name []).2.2, prefixed_ne_entry hm (unused_prefixed t hp [])⟩

/-- What a leg's version holds, and its type. -/
theorem call_version {st b s : State σ} {v w : SValuation} {entry : Store} {S : Bool → Store}
    (C : Around st b s v w entry S) {root ver0 ver : String} {pl : Place} {baseTy : σ.Ty} {a : Bool}
    (hp : v.place root = some pl) (hr0 : st.rootVer root = some ver0) (hb0 : st.tyOf ver0 = some baseTy)
    (hver : (if a then st.rootVer root else b.rootVer root) = some ver) :
    VersionOf s (evalAll σ w s) entry (S a) root ver pl false ∧ s.tyOf ver = some baseTy := by
  cases a with
  | true =>
    have hv : ver0 = ver := Option.some.inj (hr0.symm.trans hver)
    subst hv
    have hV := C.before _ _ hr0 _ hp
    exact ⟨hV, (C.tyOf C.grow (Grow.refl s) (has_of_tyOf hb0)).trans hb0⟩
  | false =>
    have hv : b.rootVer root = some ver := hver
    have hV := C.after _ _ hv _ hp
    have hty := C.types root
    rw [hv, hr0] at hty
    have hty' : b.tyOf ver = some baseTy := (show b.tyOf ver = st.tyOf ver0 from hty).trans hb0
    exact ⟨hV, (C.grow.tyOf C.wf' (has_of_tyOf hty')).trans hty'⟩

theorem call_leg {st b s : State σ} {v w : SValuation} {entry : Store} {S : Bool → Store}
    (C : Around st b s v w entry S) {f : RelFrame σ.toRelSetting} {R : List ReadUse} {p r : String} {h : Held}
    {target : σ.Ty} (F : RefFacts st v f S R p r h target) {site : String}
    (hm : State.madeByTransfer (site ++ " ") = false) {t : State σ} (hbt : Grow b t) {m : ReadMap}
    (hreq : m.requests = some R) {tg : RefTarget} (hs : st.singleTarget r = some tg) {a : Bool}
    {ver name : String} (hver : (if a then st.rootVer tg.root else b.rootVer tg.root) = some ver)
    (hname : Prefixed site name) (kind : tg.capture.isRun = true ↔ ∃ b es ks, h = .range b es ks) :
    LegOk t s w f entry m p r tg target a false ver name h (readW S h a) (fun _ => False) := by
  intro physical
  rcases F.leg a with h0 | ⟨run, lengths⟩ | ⟨W, hW, hin, htyped, hsel⟩
  · exact Or.inl (by rw [requested_eq hreq, h0])
  · exact False.elim (physical ⟨kind.mpr run, _, requested_eq hreq p a, lengths⟩)
  · right
    have hWW : readW S h a = W := by
      unfold readW
      rw [hW]
      rfl
    rw [hWW]
    refine ⟨S a, hin, fun t' new h1 h2 => ?_⟩
    have hts := single_eq hs
    have hread : st.readsTarget r = true := by
      unfold State.readsTarget
      rw [hs]
      rfl
    obtain ⟨tg', hf, hta⟩ := hsel hread
    have hmem' : tg' ∈ st.targetsOf st.nodes.length r := by
      have : tg' ∈ (st.targetsOf st.nodes.length r).filter (RefTarget.selected v (evalAll σ v st)) := by
        rw [hf]
        exact List.mem_singleton.2 rfl
      exact (List.mem_filter.1 this).1
    have htg : tg' = tg := by
      rw [hts] at hmem'
      exact List.mem_singleton.1 hmem'
    subst htg
    obtain ⟨pl, ver0, baseTy, hp, hr0, hb0, hSA⟩ := C.source hmem' hta
    have hbt' := hbt.trans h1
    have hversion := call_version C hp hr0 hb0 hver
    refine ⟨Or.inl ⟨(unused_apart t' name []).2.1, (unused_apart t' name []).2.2,
      fun x => prefixed_ne_entry hm (unused_prefixed t' hname []) x⟩, ⟨?_⟩⟩
    exact
      { p := pl
        whole := false
        baseTy := baseTy
        place := by rw [C.place]; exact hp
        version := hversion.1
        type := hversion.2
        capture := by
          rw [C.canon hbt' (named_of_readsVal F.val), C.content _ (has_of_isVal F.val)]
          exact F.held
        refTy := by
          rw [C.canon hbt' (named_of_readsVal F.val), C.tyOf C.grow (Grow.refl s) (has_of_isVal F.val)]
          exact F.type
        content := hW
        source := hSA
        typed := htyped
        reads := fun y hy => C.has hbt' (C.path_has hmem' y (List.mem_append_left _ hy))
        taken := fun y hy => C.has hbt' (C.path_has hmem' y
          (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ hy))))
        base := fun c hc => by
          rw [C.projectionOf] at hc
          obtain ⟨h3, h4⟩ := C.base _ _ _ _ hr0 hb0 hc
          exact ⟨C.has hbt' h3, by rw [C.tyOf C.grow (Grow.refl s) h3]; exact h4⟩
        entered := fun h => by cases h
        own := fun h => by cases h }

/-- One reference's step of `callReadMap`, given the value the passed name
stands for (`callRefs`). -/
def refStep (st : State σ) (info : CallInfo σ) (acc : State σ × ReadMap) (pr : String × String) :
    State σ × ReadMap :=
  let (p, r) := pr
  let (t, m) := acc
  if m.requests.any (fun us => !(us.any fun u => u.root == p && u.selection.isSome)) then acc
  else
    match st.singleTarget r with
    | some tg =>
      let old := (st.rootVer tg.root).map fun ov => (ov, s!"{info.site} {p}^ at entry")
      t.mapSelections m p r tg old s!"{info.site} {p}^ at the exit" false
    | none => t.mapAlternatives m p r st.rootVer

/-- The names a call's clauses read whole. -/
def callNames (st : State σ) (info : CallInfo σ) : List (String × String) :=
  (info.contract.result, info.result) :: (info.values ++ info.refs).map fun (p, v) => (p, st.canon v)

/-- The passed references, each as the value its name stands for before the
call. -/
def callRefs (st : State σ) (info : CallInfo σ) : List (String × String) :=
  info.refs.map fun pr => (pr.1, st.canon pr.2)

/-- The map the reads of the referents start from. -/
def startMap (st : State σ) (info : CallInfo σ) : ReadMap :=
  { name := fun y => (callNames st info).lookup y,
    requests := some (info.returnClauses.flatMap fun p => p.1.readUses),
    shadowed := fun y => info.contract.params.contains y || info.contract.result == y }

theorem callReadMap_eq {st : State σ} {info : CallInfo σ}
    (h : ((callValued σ st info).addValue info.result (callResult σ st info) info.resultTy).canon = st.canon) :
    callReadMap σ st info = (callRefs st info).foldl (refStep st info)
      ((callValued σ st info).addValue info.result (callResult σ st info) info.resultTy, startMap st info) := by
  have he : startMap ((callValued σ st info).addValue info.result (callResult σ st info) info.resultTy) info = startMap st info := by
    unfold startMap callNames
    rw [h]
  rw [← he]
  unfold callRefs
  rw [List.foldl_map]
  rfl

theorem entryName_prefixed (site p : String) : Prefixed site s!"{site} {p}^ at entry" :=
  prefixed_more (prefixed_append site p) "^ at entry"

theorem exitName_prefixed (site p : String) : Prefixed site s!"{site} {p}^ at the exit" :=
  prefixed_more (prefixed_append site p) "^ at the exit"

/-- A step makes no request anew, and keeps what the map has of every other
parameter. -/
theorem refStep_grow (st : State σ) (info : CallInfo σ) (hm : State.madeByTransfer (info.site ++ " ") = false)
    (t : State σ) (m : ReadMap) (p r : String) :
    Grow t (refStep st info (t, m) (p, r)).1 ∧ MapGrow m (refStep st info (t, m) (p, r)).2 p ∧
      ∀ t0, Grow t0 t → InputsOf t0 t m.inputs →
        InputsOf t0 (refStep st info (t, m) (p, r)).1 (refStep st info (t, m) (p, r)).2.inputs := by
  unfold refStep
  dsimp only
  split
  · exact ⟨Grow.refl t, MapGrow.refl m p, fun _ _ h => h⟩
  · split
    · next tg _ =>
      have hk : ∀ t' ver, Grow t t' → t.rootVer tg.root = some ver →
          NameFree t' (legKey t' false s!"{info.site} {p}^ at the exit" ver tg.path) :=
        fun t' ver _ _ => callKey hm (exitName_prefixed info.site p) t' ver tg.path
      have hke : ∀ t', Grow t t' → ∀ e,
          ((st.rootVer tg.root).map fun ov => (ov, s!"{info.site} {p}^ at entry")) = some e →
          NameFree t' (legKey t' false e.2 e.1 tg.path) := by
        intro t' _ e he
        obtain ⟨ov, _, rfl⟩ := Option.map_eq_some_iff.1 he
        exact callKey hm (entryName_prefixed info.site p) t' ov tg.path
      obtain ⟨g1, g2⟩ := mapSelections_grow (m := m) (x := p) (ref := r) hk hke
      exact ⟨g1, g2, fun t0 h0 h => mapSelections_inputs hk hke h0 h⟩
    · obtain ⟨g1, g2⟩ := mapAlternatives_grow t m p r st.rootVer
      exact ⟨g1, g2, fun t0 h0 h => mapAlternatives_inputs t m p r st.rootVer h0 h⟩

theorem refStep_idle (st : State σ) (info : CallInfo σ) (t : State σ) {m : ReadMap} {p r : String}
    {R : List ReadUse} (hreq : m.requests = some R) (h : ∀ a, reqs R p a = []) :
    refStep st info (t, m) (p, r) = (t, m) := by
  have hc : m.requests.any (fun us => !(us.any fun u => u.root == p && u.selection.isSome)) = true := by
    rw [hreq]
    show (!(R.any fun u => u.root == p && u.selection.isSome)) = true
    cases hq : R.any fun u => u.root == p && u.selection.isSome with
    | false => rfl
    | true =>
      obtain ⟨u, hu, h1⟩ := List.any_eq_true.1 hq
      rw [Bool.and_eq_true, beq_iff_eq] at h1
      obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 h1.2
      have h2 := mem_reqs.2 ⟨hu, h1.1, ha⟩
      rw [h a] at h2
      cases h2
  unfold refStep
  dsimp only
  rw [ite_eq_left hc]

theorem refStep_asked (st : State σ) (info : CallInfo σ) (t : State σ) {m : ReadMap} {p r : String}
    {R : List ReadUse} (hreq : m.requests = some R) (h : ∃ a, reqs R p a ≠ []) :
    refStep st info (t, m) (p, r) = match st.singleTarget r with
      | some tg => t.mapSelections m p r tg
          ((st.rootVer tg.root).map fun ov => (ov, s!"{info.site} {p}^ at entry"))
          s!"{info.site} {p}^ at the exit" false
      | none => t.mapAlternatives m p r st.rootVer := by
  have hc : ¬ m.requests.any (fun us => !(us.any fun u => u.root == p && u.selection.isSome)) = true := by
    rw [hreq]
    show ¬ (!(R.any fun u => u.root == p && u.selection.isSome)) = true
    obtain ⟨a, ha⟩ := h
    obtain ⟨u, hu⟩ := List.exists_mem_of_ne_nil _ ha
    obtain ⟨h1, h2, h3⟩ := mem_reqs.1 hu
    have hq : (R.any fun u => u.root == p && u.selection.isSome) = true :=
      List.any_eq_true.2 ⟨u, h1, by rw [h2, h3, beq_self_eq_true]; rfl⟩
    rw [hq]
    exact fun h => by cases h
  unfold refStep
  dsimp only
  rw [ite_eq_right hc]

/-- **One reference.** Where the clauses read a reference's referent, the step
adds facts of the types of values with contents, and maps each leg to what
the reference selects in that leg's store. -/
theorem refStep_value (hl : StateLaws σ) {st b s : State σ} {v w : SValuation} {entry : Store}
    {S : Bool → Store} (C : Around st b s v w entry S) {f : RelFrame σ.toRelSetting} {R : List ReadUse}
    {p r : String} {h : Held} {target : σ.Ty} (F : RefFacts st v f S R p r h target) {info : CallInfo σ}
    (hm : State.madeByTransfer (info.site ++ " ") = false) {t : State σ} {m : ReadMap} (hbt : Grow b t)
    (hreq : m.requests = some R) (hnone : m.deref p = none ∧ m.entryDeref p = none ∧ m.length p = none)
    (hg : Grow (refStep st info (t, m) (p, r)).1 s)
    (hown : ∀ i ∈ (refStep st info (t, m) (p, r)).2.inputs, w.own i.name = i.content σ f) :
    (∀ fact ∈ (refStep st info (t, m) (p, r)).1.facts, fact ∈ t.facts ∨ TypeFactHolds s w fact) ∧
      Mapped s w S (refStep st info (t, m) (p, r)).2 p h target (fun _ _ => False) := by
  have hmg := (refStep_grow st info hm t m p r).2.1
  have hts : Grow t s := (refStep_grow st info hm t m p r).1.trans hg
  have hnamed := named_of_readsVal F.val
  have hcanon : t.canon r = st.canon r := C.canon hbt hnamed
  have hhas : st.has (st.canon r) = true := has_of_isVal F.val
  have ht : (t.tyOf (t.canon r)).bind σ.referent = some target := by
    rw [hcanon, C.tyOf hbt hts hhas]
    exact F.type
  have hcap : contentIn (evalAll σ w s) (t.canon r) = some h := by
    rw [hcanon, C.content _ hhas]
    exact F.held
  have href : t.has r = true ∨ (t.aliases.lookup r).isSome = true := by
    rcases hnamed with h1 | h1
    · exact Or.inl (C.has hbt h1)
    · right
      obtain ⟨new, he, _⟩ := hbt.aliases
      rw [he, List.lookup_append, C.aliases]
      cases new.lookup r with
      | none => exact h1
      | some _ => rfl
  have hsource : st.readsTarget r = true → ∃ T tg,
      (st.targetsOf st.nodes.length r).filter (RefTarget.selected v (evalAll σ v st)) = [tg] ∧
      tg ∈ st.targetsOf st.nodes.length r ∧ tg.selected v (evalAll σ v st) = true ∧
      targetAt σ st v T tg h target = true := by
    intro hread
    obtain ⟨T, tg, h1, h2⟩ := F.source hread
    have h3 : tg ∈ (st.targetsOf st.nodes.length r).filter (RefTarget.selected v (evalAll σ v st)) := by
      rw [h1]
      exact List.mem_singleton.2 rfl
    exact ⟨T, tg, h1, (List.mem_filter.1 h3).1, (List.mem_filter.1 h3).2, h2⟩
  rw [refStep_asked st info t hreq F.some] at hg hown hmg ⊢
  cases hst : st.singleTarget r with
  | some tg =>
    rw [hst] at hg hown hmg
    dsimp only at hg hown hmg ⊢
    have hone := single_eq hst
    obtain ⟨T, tg', _, hmem, hselv, hta⟩ := hsource (by
      unfold State.readsTarget
      rw [hst]
      rfl)
    have htg : tg' = tg := by
      have hmem' := hmem
      rw [hone] at hmem'
      exact List.mem_singleton.1 hmem'
    subst htg
    obtain ⟨pl, ver0, baseTy, _, hr0, hb0, hSA⟩ := C.source hmem hta
    have hver : ∃ ver, b.rootVer tg'.root = some ver := by
      have hty := C.types tg'.root
      rw [hr0] at hty
      cases hq : b.rootVer tg'.root with
      | none =>
        rw [hq] at hty
        have hty' : none = st.tyOf ver0 := hty
        rw [hb0] at hty'
        cases hty'
      | some ver => exact ⟨ver, rfl⟩
    obtain ⟨ver, hver⟩ := hver
    have hr : t.rootVer tg'.root = some ver := by
      unfold State.rootVer at hver ⊢
      rw [hbt.kept.roots]
      exact hver
    have hkind := kind_of_source hSA
    obtain ⟨h1, h2, h3, h4⟩ := mapSelections_value hl C.wf' (W := readW S h) (P := fun _ _ => False) (store := entry)
      hr ht (fun t' _ => callKey hm (exitName_prefixed info.site p) t' ver tg'.path)
      (fun t' _ e he => by
        obtain ⟨ov, _, rfl⟩ := Option.map_eq_some_iff.1 he
        exact callKey hm (entryName_prefixed info.site p) t' ov tg'.path)
      hg hown (call_leg C F hm hbt hreq hst (a := false) hver (exitName_prefixed info.site p) hkind)
      (fun e he => by
        obtain ⟨ov, hov, rfl⟩ := Option.map_eq_some_iff.1 he
        exact call_leg C F hm hbt hreq hst (a := true) hov (entryName_prefixed info.site p) hkind)
      ((C.selected hmem).trans hselv) hcap href hkind (fun b es ks he => (F.range b es ks he).2)
    exact ⟨h1, tg'.capture.isRun, hkind, legHolds_requests hmg.requests h2,
      legHolds_requests hmg.requests h3, h4⟩
  | none =>
    rw [hst] at hg hown hmg
    dsimp only at hg hown hmg ⊢
    have htargets := C.targets hbt hts F.val
    have hsame : t.hasAlternatives r = st.hasAlternatives r := by
      unfold State.hasAlternatives
      rw [htargets]
    have hread : t.hasAlternatives r = true → st.readsTarget r = true := by
      intro hal
      rw [hsame] at hal
      unfold State.readsTarget
      rw [hal, Bool.or_true]
    obtain ⟨h1, range, h2, h3, h4, h5⟩ := mapAlternatives_value hl C.wf' (W := readW S h) (P := fun _ _ => False)
      ht hg hown
      (fun a physical => by
        rcases F.leg a with h0 | ⟨run, lengths⟩ | ⟨W, hW, hin, htyped, hsel⟩
        · exact Or.inl (by rw [requested_eq hreq, h0])
        · exact False.elim (physical ⟨run, _, requested_eq hreq p a, lengths⟩)
        · have hWW : readW S h a = W := by
            unfold readW
            rw [hW]
            rfl
          rw [hWW]
          refine Or.inr ⟨hin, fun hnr => ?_, fun hal u hu hs lv hlv hplain hproj hvr => ?_⟩
          · rcases F.shape with ⟨q, ks, hq⟩ | ⟨b', es, ks, hq⟩
            · exact inTypeRange_of_typedHeld (htyped q ks hq)
            · exact absurd hq (hnr b' es ks)
          · obtain ⟨tg, hf, hta⟩ := hsel (hread hal)
            rw [htargets] at hu
            have hu' : u ∈ (st.targetsOf st.nodes.length r).filter (RefTarget.selected v (evalAll σ v st)) :=
              List.mem_filter.2 ⟨hu, (C.selected hu).symm.trans hs⟩
            rw [hf] at hu'
            cases List.mem_singleton.1 hu'
            obtain ⟨pl, ver0, baseTy, hp, hr0, hb0, hSA⟩ := C.source hu hta
            have hversion := call_version C hp hr0 hb0 (a := a) (ver := lv) (by
              cases a with
              | true => exact hlv
              | false =>
                have h1 : t.rootVer u.root = some lv := hlv
                unfold State.rootVer at h1 ⊢
                rw [hbt.kept.roots] at h1
                exact h1)
            exact C.target_read hbt hts hu hversion.1 hversion.2 hSA hW hplain hproj hvr)
      (fun hal => by
        obtain ⟨T, tg, hf, hmem, _, _⟩ := hsource (hread hal)
        rw [htargets, activeChoice_congr (v' := v) (memo' := evalAll σ v st) _ fun x hx => C.selected hx]
        unfold activeChoice
        rw [hf]
        rfl)
      hcap href
      (fun hal => by
        obtain ⟨T, tg, _, hmem, _, hta⟩ := hsource (hread hal)
        obtain ⟨_, _, _, _, _, _, hSA⟩ := C.source hmem hta
        rw [hsame] at hal
        rw [htargets, List.all_eq_true]
        refine Iff.trans ⟨fun hall => hall tg hmem, fun hc x hx => ?_⟩ (kind_of_source hSA)
        rw [alternatives_same hal x hx tg hmem]
        exact hc)
      F.range hnone
    exact ⟨h1, range, h2, legHolds_requests hmg.requests h3, legHolds_requests hmg.requests h4, h5⟩

/-! ## All the references -/

theorem refs_grow (st : State σ) (info : CallInfo σ) (hm : State.madeByTransfer (info.site ++ " ") = false) :
    ∀ (l : List (String × String)) (t : State σ) (m : ReadMap),
      Grow t (l.foldl (refStep st info) (t, m)).1 ∧
      (l.foldl (refStep st info) (t, m)).2.name = m.name ∧
      (l.foldl (refStep st info) (t, m)).2.requests = m.requests ∧
      (l.foldl (refStep st info) (t, m)).2.shadowed = m.shadowed ∧
      (∃ new, (l.foldl (refStep st info) (t, m)).2.inputs = new ++ m.inputs) ∧
      (∀ y, y ∉ l.map (·.1) → (l.foldl (refStep st info) (t, m)).2.deref y = m.deref y ∧
        (l.foldl (refStep st info) (t, m)).2.entryDeref y = m.entryDeref y ∧
        (l.foldl (refStep st info) (t, m)).2.length y = m.length y) ∧
      ∀ t0, Grow t0 t → InputsOf t0 t m.inputs →
        InputsOf t0 (l.foldl (refStep st info) (t, m)).1 (l.foldl (refStep st info) (t, m)).2.inputs
  | [], t, m => ⟨Grow.refl t, rfl, rfl, rfl, ⟨[], rfl⟩, fun _ _ => ⟨rfl, rfl, rfl⟩, fun _ _ h => h⟩
  | (p, r) :: l, t, m => by
    obtain ⟨g1, g2, g3⟩ := refStep_grow st info hm t m p r
    rw [List.foldl_cons]
    generalize refStep st info (t, m) (p, r) = a at g1 g2 g3 ⊢
    obtain ⟨t', m'⟩ := a
    obtain ⟨k1, k2, k3, k4, ⟨n2, k5⟩, k6, k7⟩ := refs_grow st info hm l t' m'
    obtain ⟨n1, e1⟩ := g2.inputs
    refine ⟨g1.trans k1, k2.trans g2.name, k3.trans g2.requests, k4.trans g2.shadowed,
      ⟨n2 ++ n1, by rw [k5, List.append_assoc]; exact congrArg (n2 ++ ·) e1⟩, fun y hy => ?_,
      fun t0 h0 h => k7 t0 (h0.trans g1) (g3 t0 h0 h)⟩
    rw [List.map_cons, List.mem_cons, not_or] at hy
    obtain ⟨j1, j2, j3⟩ := k6 y hy.2
    exact ⟨j1.trans (g2.deref y hy.1), j2.trans (g2.entryDeref y hy.1), j3.trans (g2.length y hy.1)⟩

/-- **The references of a call.** The map the steps give maps each reference
the clauses read the referent of as `refStep_value` says. -/
theorem refs_value (hl : StateLaws σ) {st b s : State σ} {v w : SValuation} {entry : Store}
    {S : Bool → Store} (C : Around st b s v w entry S) {f : RelFrame σ.toRelSetting} {R : List ReadUse}
    {info : CallInfo σ} (hm : State.madeByTransfer (info.site ++ " ") = false) :
    ∀ (l : List (String × String)) (t : State σ) (m : ReadMap), (l.map (·.1)).Nodup →
      (∀ p r, (p, r) ∈ l → (∀ a, reqs R p a = []) ∨ ∃ h target, RefFacts st v f S R p r h target) →
      Grow b t → m.requests = some R →
      (∀ p r, (p, r) ∈ l → m.deref p = none ∧ m.entryDeref p = none ∧ m.length p = none) →
      Grow (l.foldl (refStep st info) (t, m)).1 s →
      (∀ i ∈ (l.foldl (refStep st info) (t, m)).2.inputs, w.own i.name = i.content σ f) →
      (∀ fact ∈ (l.foldl (refStep st info) (t, m)).1.facts, fact ∈ t.facts ∨ TypeFactHolds s w fact) ∧
        ∀ p r, (p, r) ∈ l → (∀ a, reqs R p a = []) ∨ ∃ h target, RefFacts st v f S R p r h target ∧
          Mapped s w S (l.foldl (refStep st info) (t, m)).2 p h target (fun _ _ => False)
  | [], _, _, _, _, _, _, _, _, _ => ⟨fun _ h => Or.inl h, fun _ _ h => nomatch h⟩
  | (p, r) :: l, t, m, hd, hfacts, hbt, hreq, hnone, hg, hown => by
    rw [List.map_cons, List.nodup_cons] at hd
    obtain ⟨g1, g2, _⟩ := refStep_grow st info hm t m p r
    have hval := fun (h : Held) (target : σ.Ty) (F : RefFacts st v f S R p r h target) =>
      refStep_value hl C F hm hbt hreq (hnone p r List.mem_cons_self)
    have hidle := fun (h : ∀ a, reqs R p a = []) => refStep_idle st info t (r := r) hreq h
    rw [List.foldl_cons] at hg hown ⊢
    generalize refStep st info (t, m) (p, r) = a at g1 g2 hval hidle hg hown ⊢
    obtain ⟨t', m'⟩ := a
    dsimp only at g1 g2 hval
    obtain ⟨k1, _, k3, _, ⟨n2, k5⟩, k6, _⟩ := refs_grow st info hm l t' m'
    have hg' : Grow t' s := k1.trans hg
    have hown' : ∀ i ∈ m'.inputs, w.own i.name = i.content σ f := fun i hi => hown i (by
      rw [k5]
      exact List.mem_append_right _ hi)
    obtain ⟨j1, j2⟩ := refs_value hl C hm l t' m' hd.2
      (fun p' r' h => hfacts p' r' (List.mem_cons_of_mem _ h)) (hbt.trans g1) (g2.requests.trans hreq)
      (fun p' r' h => by
        have hne : p' ≠ p := fun he => hd.1 (List.mem_map.2 ⟨(p', r'), h, he⟩)
        obtain ⟨q1, q2, q3⟩ := hnone p' r' (List.mem_cons_of_mem _ h)
        exact ⟨(g2.deref p' hne).trans q1, (g2.entryDeref p' hne).trans q2, (g2.length p' hne).trans q3⟩)
      hg hown
    have hhead : (∀ fact ∈ t'.facts, fact ∈ t.facts ∨ TypeFactHolds s w fact) ∧
        ((∀ a, reqs R p a = []) ∨ ∃ h target, RefFacts st v f S R p r h target ∧
          Mapped s w S (l.foldl (refStep st info) (t', m')).2 p h target (fun _ _ => False)) := by
      rcases hfacts p r List.mem_cons_self with h | ⟨h, target, F⟩
      · have he : t' = t := congrArg Prod.fst (hidle h)
        exact ⟨fun fact hf => Or.inl (by rw [← he]; exact hf), Or.inl h⟩
      · obtain ⟨q1, q2⟩ := hval h target F hg' hown'
        obtain ⟨q3, q4, q5⟩ := k6 p hd.1
        exact ⟨q1, Or.inr ⟨h, target, F, q2.later k3 q3 q4 q5⟩⟩
    refine ⟨fun fact hf => ?_, fun p' r' h => ?_⟩
    · rcases j1 fact hf with h | h
      · exact hhead.1 fact h
      · exact Or.inr h
    · rcases List.mem_cons.1 h with h | h
      · cases h
        exact hhead.2
      · exact j2 p' r' h

/-! ## The reads agree -/

theorem lookup_map_snd (g : String → String) (y : String) : ∀ (l : List (String × String)),
    (l.map fun (p, v) => (p, g v)).lookup y = (l.lookup y).map g
  | [] => rfl
  | (p, v) :: l => by
    rw [List.map_cons, List.lookup_cons, List.lookup_cons, lookup_map_snd g y l]
    cases y == p <;> rfl

/-- **A name read whole agrees**: it is the result, an argument's value before
the call, or a declared constant. -/
theorem name_agrees {st b s : State σ} {v w : SValuation} {ent : Store} {S : Bool → Store}
    (C : Around st b s v w ent S) {info : CallInfo σ} (Fm : Formed info st)
    {params : List (RootEntry σ.toRelSetting)} {result : RootEntry σ.toRelSetting}
    (ha : ReturnArgs σ st info v params) (hres : ResultEntry σ info result) {W : Owned}
    (hheld : result.held = .owned W) (hr : Holds1 s w info.result W info.resultTy)
    {m : ReadMap} (hname : m.name = (startMap st info).name) (hshadow : m.shadowed = (startMap st info).shadowed)
    {u : ReadUse} (hsel : u.selection = none)
    (hok : (u.mapped m).isSome = true ∨ m.shadowed u.root = false ∧ (σ.constant u.root).isSome = true)
    {entry before after : Store} (hkept : ConstantsKept σ.toRelSetting entry before)
    (history : σ.History) :
    u.Agrees σ m (returnFrame σ params result before after history)
      (frameOf σ s (evalAll σ w s) entry after history) := by
  have hpn : params.map (·.name) = info.contract.params := by
    have h := congrArg (List.map Prod.fst) ha.1
    rw [List.map_map, Fm.params] at h
    exact h
  have hnd : ((result :: params).map (·.name)).Nodup := by
    rw [List.map_cons, hres.1]
    exact ha.2.1
  have hmapped : u.mapped m = (callNames st info).lookup u.root := by
    unfold ReadUse.mapped
    rw [hsel]
    show m.name u.root = _
    rw [hname]
    rfl
  unfold ReadUse.Agrees
  rw [hsel, hmapped]
  cases hl : (callNames st info).lookup u.root with
  | none =>
    rw [hmapped, hl] at hok
    rcases hok with h | ⟨h1, h2⟩
    · cases h
    · obtain ⟨⟨cty, k⟩, hk⟩ := Option.isSome_iff_exists.1 h2
      refine ⟨h2, ?_, ?_, rfl, ?_⟩
      · cases hf : (returnFrame σ params result before after history).lookup u.root with
        | none => rfl
        | some e =>
          have hm : e ∈ result :: params := List.mem_of_find?_eq_some hf
          have hn : e.name = u.root := by simpa using List.find?_some hf
          rw [hshadow] at h1
          have h1' : (info.contract.params.contains u.root || info.contract.result == u.root) = false := h1
          rw [Bool.or_eq_false_iff] at h1'
          rcases List.mem_cons.1 hm with h | h
          · rw [h, hres.1] at hn
            rw [hn, beq_self_eq_true] at h1'
            cases h1'.2
          · have hc : info.contract.params.contains u.root = true := by
              rw [← hpn, ← hn]
              exact List.contains_iff_mem.2 (List.mem_map.2 ⟨e, h, rfl⟩)
            rw [hc] at h1'
            cases h1'.1
      · rw [frame_lookup _ _ _ _ (wf_parts C.wf').1]
        cases hq : s.has u.root with
        | true =>
          obtain ⟨n, hn, he⟩ := node_of_has hq
          have hc := (wf_parts C.wf').2.2.1 n hn
          rw [he, hk] at hc
          cases hc
        | false => rw [node?_none_of_has hq]; rfl
      · exact (hkept u.root cty k hk).symm
  | some y =>
    dsimp only
    unfold callNames at hl
    rw [List.lookup_cons] at hl
    cases hq : u.root == info.contract.result with
    | true =>
      rw [hq] at hl
      have hy : info.result = y := Option.some.inj hl
      subst hy
      have hroot : u.root = info.contract.result := beq_iff_eq.1 hq
      obtain ⟨e, h1, h2, h3⟩ := holds1_lookup C.wf' hr entry after history
      refine ⟨result, e, ?_, h1, h2.trans hheld.symm, h3.trans hres.2.1.symm, ?_⟩
      · rw [hroot, ← hres.1]
        exact lookup_named (l := result :: params) hnd List.mem_cons_self
      · obtain ⟨_, hty, W', hW', ht⟩ := hres
        unfold typedHeld
        rw [hheld] at hW'
        cases hW'
        rw [hheld, hty, Bool.and_eq_true]
        refine ⟨?_, ht⟩
        obtain ⟨⟨n, hn, _, hnt, sv, hk⟩, hc⟩ := hr
        rw [← hnt]
        exact Holds1.range C.wf' (y := info.result) ⟨⟨n, hn, by assumption, rfl, sv, hk⟩, hc⟩
    | false =>
      rw [hq] at hl
      have hl' : ((info.values ++ info.refs).map fun (p, v) => (p, st.canon v)).lookup u.root = some y := hl
      rw [lookup_map_snd] at hl'
      obtain ⟨x, hx, hxy⟩ := Option.map_eq_some_iff.1 hl'
      have hkey : u.root ∈ info.values.map (·.1) ++ info.refs.map (·.1) := by
        rw [← List.map_append]
        exact List.mem_map.2 ⟨_, mem_of_lookup _ hx, rfl⟩
      have hpar : u.root ∈ params.map (·.name) := by
        refine nodup_full (params.map (·.name)) _ (List.nodup_cons.1 ha.2.1).2 ?_ ?_ _ hkey
        · intro z hz
          obtain ⟨e, he, rfl⟩ := List.mem_map.1 hz
          obtain ⟨x', P, _⟩ := passed_of Fm ha he
          rw [← List.map_append]
          exact List.mem_map.2 ⟨_, mem_of_lookup _ P.arg, rfl⟩
        · rw [hpn, Fm.count]
          exact Nat.le_refl _
      obtain ⟨e, he, hen⟩ := List.mem_map.1 hpar
      obtain ⟨x', P, _⟩ := passed_of Fm ha he
      have hxx : x' = x := by
        have h1 := P.arg
        rw [show e.name = u.root from hen, hx] at h1
        exact (Option.some.inj h1).symm
      subst hxx
      obtain ⟨n, hn, hnn, sv, hk⟩ := isVal_mem (show st.isVal (st.canon x') = true from P.val)
      have hns : n ∈ s.nodes := C.grow.mem n (C.sub n hn)
      have hnt : n.ty = e.ty := by
        have h1 := tyOf_of_mem (wf_parts C.wf).1 hn
        rw [hnn, P.type] at h1
        exact (Option.some.inj h1).symm
      have hc : contentIn (evalAll σ w s) n.name = some e.held := by
        rw [C.content _ (has_of_mem hn), hnn]
        exact P.held
      obtain ⟨e', h1, h2, h3⟩ := value_lookup C.wf' hns hk hc entry after history
      rw [hnn, hxy] at h1
      refine ⟨e, e', ?_, h1, h2, h3.trans hnt, P.typed⟩
      rw [← show e.name = u.root from hen]
      exact lookup_named (l := result :: params) hnd (List.mem_cons_of_mem _ he)

/-! ## The statement -/

/-- What a table row's call reads names nodes of the state before the call. -/
def TableReads : Prop :=
  ∀ (σ : StateSetting) (st : State σ) (info : CallInfo σ), st.WellFormed = true → info.formedIn st = true →
    ∀ op, ∀ y ∈ (tableCall st info op).reads, st.has y = true

/-- What the state gives a call's result, where the versions' operands and
the store's are what `CallReturned` says of them: the value the call
returned. -/
theorem result_content {st : State σ} {info : CallInfo σ} {a a' : ArrivalAt σ} {v w : SValuation}
    {params : List (RootEntry σ.toRelSetting)} {result : RootEntry σ.toRelSetting} {W : Owned}
    (hheld : result.held = .owned W) {memo : List (String × Option Held)} {tyOf : String → Option σ.Ty}
    (hg : ∀ op, σ.rowOp info.callee = some op → (tableCall st info op).gives σ w memo tyOf =
      (tableCall st info op).gives σ v (evalAll σ v st) st.tyOf)
    (hran : rowExecuted σ info.callee params result a.store a'.store = true)
    (hrow : rowAgrees σ st info v a a' params = true) (hown : w.own info.result = some result.held) :
    nodeContent σ w memo tyOf ⟨info.result, .val (callResult σ st info), info.resultTy⟩ = some (.owned W) := by
  unfold callResult
  cases ho : σ.rowOp info.callee with
  | none =>
    show w.own info.result = _
    rw [hown, hheld]
  | some op =>
    show (match (tableCall st info op).gives σ w memo tyOf with
      | some (_, r) => some (Held.owned r)
      | none => w.own info.result) = _
    rw [hg op ho]
    cases hgv : (tableCall st info op).gives σ v (evalAll σ v st) st.tyOf with
    | none =>
      show w.own info.result = _
      rw [hown, hheld]
    | some g =>
      obtain ⟨ws', r'⟩ := g
      show some (Held.owned r') = _
      unfold rowAgrees at hrow
      rw [ho, Option.all_some] at hrow
      dsimp only at hrow
      replace hrow := (Bool.and_eq_true_iff.1 hrow).2
      rw [hgv, Option.all_some] at hrow
      dsimp only at hrow
      unfold rowExecuted at hran
      rw [ho, Option.all_some] at hran
      cases hs : storeGives σ op a.store params with
      | none =>
        rw [hs] at hrow
        cases hrow
      | some g' =>
        obtain ⟨ws, r⟩ := g'
        rw [hs] at hrow hran
        have h1 := (Bool.and_eq_true_iff.1 (show (decide (r' = r) && _) = true from hrow)).1
        have h2 := (Bool.and_eq_true_iff.1 (show (decide (ownedOf (some result.held) = some r) && _) = true from hran)).1
        have h1 := of_decide_eq_true h1
        have h2 := of_decide_eq_true h2
        rw [hheld] at h2
        have h3 : W = r := Option.some.inj h2
        rw [h1, h3]

/-- The nodes added by writes and window updates have the site's prefix,
which the name of the call result cannot have. -/
theorem result_fresh {st : State σ} {info : CallInfo σ} (Fm : Formed info st)
    (hW : Versions info.site st (callValued σ st info)) :
    (callValued σ st info).has info.result = false := by
  have hr1 := (fresh_parts Fm.fresh).1
  cases hq : (callValued σ st info).has info.result with
  | false => rfl
  | true =>
    obtain ⟨n, hn, he⟩ := node_of_has hq
    obtain ⟨new, hnew, hnamed⟩ := hW.nodes
    rw [hnew] at hn
    rcases List.mem_append.1 hn with hn | hn
    · exact absurd (he ▸ (hnamed n hn)) Fm.own
    · have h1 := has_of_mem hn
      rw [he, hr1] at h1
      cases h1

/-- A selection the map gives a name has a leg in the map. -/
theorem leg_used {m : ReadMap} {u : ReadUse} {a : Bool} {y : String} (sel : u.selection = some a)
    (mapped : u.mapped m = some y) : (m.deref u.root).isSome = true ∨ (m.entryDeref u.root).isSome = true := by
  obtain ⟨leg, resolved, _⟩ := mapped_selection sel mapped
  cases a with
  | false =>
    change m.deref u.root = some leg at resolved
    exact Or.inl (by rw [resolved]; rfl)
  | true =>
    change m.entryDeref u.root = some leg at resolved
    exact Or.inr (by rw [resolved]; rfl)

/-- The map of a range has its length. -/
theorem mapped_length {s : State σ} {w : SValuation} {S : Bool → Store} {m : ReadMap} {u : ReadUse} {h : Held}
    {ty : σ.Ty} {P : Bool → Owned → Prop} {a : Bool} {y : String} {b : RunBase} {es ks : List Place}
    (legs : Mapped s w S m u.root h ty P) (sel : u.selection = some a) (mapped : u.mapped m = some y)
    (held : h = .range b es ks) : ∃ z, m.length u.root = some z := by
  obtain ⟨_, _, _, _, len⟩ := legs
  rw [held] at len
  obtain ⟨z, length, _⟩ := len (leg_used sel mapped)
  exact ⟨z, length⟩

/-- The actual checked map must resolve the requested leg. For a
direct count its mapped name must be the length node, independently
of the contents of either projection. The history only has to have the
argument's binding valid: the count is asked of no store. -/
theorem count_agrees {s : State σ} {w : SValuation} {m : ReadMap} {u : ReadUse}
    {f : RelFrame σ.toRelSetting} {S : Bool → Store} {y : String}
    {P : RootEntry σ.toRelSetting → σ.Ty → Bool → Owned → Prop}
    (wf : s.WellFormed = true) (count : u.CountAvailable σ f) (mapped : u.mapped m = some y)
    (selected : ∀ a, u.selection = some a → ∀ e ty, f.lookup u.root = some e → σ.referent e.ty = some ty →
      (∀ x, e.held ≠ .owned x) → Mapped s w S m u.root e.held ty (P e ty))
    {h : σ.History} (valid : ∀ e, f.lookup u.root = some e → σ.refValid h e.root = true)
    (entry now : Store) (history : σ.History) :
    u.Agrees σ m { f with history := h } (frameOf σ s (evalAll σ w s) entry now history) := by
  obtain ⟨a, e, ty, b, es, ks, sel, direct, he, ref, _, element, held, _⟩ := count
  obtain ⟨_, _, _, _, len⟩ := selected a sel e ty he ref (by simp [held])
  rw [held] at len
  obtain ⟨leg, resolved, name⟩ := mapped_selection sel mapped
  have used := leg_used sel mapped
  obtain ⟨z, hz, node⟩ := len used
  obtain ⟨t, shape⟩ := Term.measure_of_directLength direct
  have same : y = z := by
    rcases name with ⟨none_, _⟩ | ⟨z', found, h⟩
    · rw [hz] at none_
      cases none_
    cases Option.some.inj (hz.symm.trans found)
    rcases h with ⟨eq, _⟩ | ⟨_, _, notLen⟩
    · exact eq
    · exact absurd shape (notLen t)
  obtain ⟨out, found, val, tp⟩ := holds1_lookup wf node entry now history
  unfold ReadUse.Agrees
  rw [sel, mapped]
  refine ⟨e, ty, out, he, valid e he, ref, same ▸ found, ?_⟩
  unfold ReadUse.selectionAgrees
  rw [held]
  refine ⟨element, by rw [hz]; rfl, ?_⟩
  rw [shape]
  exact ⟨tp, val⟩

/-- Keep the result and the physical return inputs with the selections
of the very valuation that witnesses agreement. Both legs refer to
the call boundary, before or after the actual writes. -/
theorem returned_reads (htr : TransfersExtend) (hrow : TableReads) :
  ∀ (σ : StateSetting) (st : State σ) (info : CallInfo σ) (a a' : ArrivalAt σ) (v w : SValuation)
    (params : List (RootEntry σ.toRelSetting)) (result : RootEntry σ.toRelSetting),
    StateLaws σ → st.WellFormed = true → info.formedIn st = true →
    CoversUnder σ st a v → CallReturned σ st info v a a' params result → ReturnArgs σ st info v params →
    ResultEntry σ info result →
    CoversUnder σ (callValued σ st info) a' w → KeepsInputs st v w →
    (∀ n ∈ (callValued σ st info).nodes, n ∈ st.nodes ∨ n.name.startsWith (info.site ++ " ") = true) →
    let s := (callReadMap σ st info).1
    let m := (callReadMap σ st info).2
    let f := returnFrame σ params result a.store a'.store a'.history
    ∃ w', w' = w.supply ((info.result, some result.held) :: m.batch σ f) ∧
      KeepsInputs (callValued σ st info) w w' ∧
      (∀ u ∈ info.returnClauses.flatMap (fun c => c.1.readUses), ∀ b, u.selection = some b →
        ∀ e ty, f.lookup u.root = some e → σ.referent e.ty = some ty →
        (∀ x, e.held ≠ .owned x) →
        Mapped s w' (fun b => if b then a.store else a'.store) m u.root e.held ty (fun _ _ => False)) ∧
      (∀ n ∈ st.nodes, n ∈ s.nodes) ∧
      (∀ f ∈ s.facts, f ∈ st.facts ∨ TypeFactHolds s w' f) ∧
      CoversUnder σ s a' w' ∧ KeepsInputs st w w' ∧
      contentIn (evalAll σ w' s) info.result = some result.held ∧
      (∀ n ∈ (callValued σ st info).nodes, w'.own n.name = w.own n.name) ∧
      let g := frameOf σ s (evalAll σ w' s) a'.entry a'.store a'.history
      (∃ e, g.lookup info.result = some e ∧ e.held = result.held ∧ e.ty = result.ty) ∧
      ∀ c ∈ info.returnClauses, ReturnClauseAgrees σ m f g info.contract c := by
  intro σ st info a a' v w params result hl hw hf hc hret hargs hres hcb hkeep _
  have Fm := formed_of hf
  obtain ⟨hsame, _, _, _, _, _, hsrc, _, hconst, hran, hrow'⟩ := hret
  obtain ⟨hentry, hplace, htook, _⟩ := hsame
  have hs := reads_wf htr hl hw hf
  have hW := callValued_versions hw info Fm.nodes
  have hsub : ∀ n ∈ st.nodes, n ∈ (callValued σ st info).nodes := by
    obtain ⟨new, he, _⟩ := hW.nodes
    intro n hn
    rw [he]
    exact List.mem_append_right _ hn
  have hlength : st.nodes.length ≤ (callValued σ st info).nodes.length := by
    obtain ⟨new, he, _⟩ := hW.nodes
    rw [he, List.length_append]
    exact Nat.le_add_left _ _
  obtain ⟨_, hr2, hr3, _⟩ := fresh_parts Fm.fresh
  have hrb := result_fresh Fm hW
  have hfree : NameFree (callValued σ st info) info.result := by
    intro _
    refine ⟨?_, ne_entry_of_made hr3⟩
    rw [hW.aliases]
    exact lookup_none_of_isNone hr2
  have hg0 : Grow (callValued σ st info) ((callValued σ st info).addValue info.result (callResult σ st info) info.resultTy) :=
    grow_addValue hfree _ _
  have hentryB : ∀ x, (callValued σ st info).has (entryVerName x) = true → st.has (entryVerName x) = true := by
    intro x hx
    obtain ⟨n, hn, he⟩ := node_of_has hx
    obtain ⟨new, hnew, hnamed⟩ := hW.nodes
    rw [hnew] at hn
    rcases List.mem_append.1 hn with hn | hn
    · exact absurd he (prefixed_ne_entry Fm.site (hnamed n hn) x)
    · rw [← he]
      exact has_of_mem hn
  have hfacts : ∀ p r, (p, r) ∈ callRefs st info →
      (∀ a, reqs (info.returnClauses.flatMap fun p => p.1.readUses) p a = []) ∨ ∃ h target,
        RefFacts st v (returnFrame σ params result a.store a'.store a'.history)
          (fun b => if b then a.store else a'.store)
          (info.returnClauses.flatMap fun p => p.1.readUses) p r h target := by
    intro p r hm
    obtain ⟨⟨q, x⟩, hx, he⟩ := List.mem_map.1 hm
    cases he
    rcases refFacts_of Fm hargs hres.1 hsrc hx with h | ⟨h, target, F⟩
    · exact Or.inl h
    · exact Or.inr ⟨h, target, F.canon hw⟩
  have hnodup : ((callRefs st info).map (·.1)).Nodup := by
    unfold callRefs
    rw [List.map_map]
    exact nodup_right Fm.keys
  dsimp only
  have hcanon0 : ((callValued σ st info).addValue info.result (callResult σ st info) info.resultTy).canon = st.canon :=
    funext fun y => (addValue_canon _ _ _ _ y).trans (canon_of_aliases hW.aliases y)
  rw [callReadMap_eq hcanon0] at hs ⊢
  obtain ⟨k1, k2, k3, k4, _, _, k7⟩ := refs_grow st info Fm.site (callRefs st info)
    ((callValued σ st info).addValue info.result (callResult σ st info) info.resultTy) (startMap st info)
  have hvalue := fun (w' : SValuation) (S : Bool → Store)
      (C : Around st (callValued σ st info)
        ((callRefs st info).foldl (refStep st info)
          ((callValued σ st info).addValue info.result (callResult σ st info) info.resultTy, startMap st info)).1 v w' a'.entry S)
      (f : RelFrame σ.toRelSetting) (R : List ReadUse) hR hF hO =>
    refs_value (f := f) (R := R) hl C Fm.site (callRefs st info)
      ((callValued σ st info).addValue info.result (callResult σ st info) info.resultTy) (startMap st info) hnodup hF hg0 hR
      (fun _ _ _ => ⟨rfl, rfl, rfl⟩) (Grow.refl _) hO
  have hin := k7 _ (Grow.refl _) (InputsOf.nil _ _)
  have hr0 : ((callValued σ st info).addValue info.result (callResult σ st info) info.resultTy).has info.result = true := by
    refine has_of_mem (n := ⟨info.result, .val (callResult σ st info), info.resultTy⟩) ?_
    rw [addValue_new_nodes _ _ _ _ hrb]
    exact List.mem_cons_self
  have hrn : (⟨info.result, .val (callResult σ st info), info.resultTy⟩ : SNode σ) ∈
      ((callValued σ st info).addValue info.result (callResult σ st info) info.resultTy).nodes := by
    rw [addValue_new_nodes _ _ _ _ hrb]
    exact List.mem_cons_self
  generalize (callRefs st info).foldl (refStep st info)
    ((callValued σ st info).addValue info.result (callResult σ st info) info.resultTy, startMap st info) = sm
    at hs k1 k2 k3 k4 hvalue hin ⊢
  obtain ⟨s, m⟩ := sm
  dsimp only at hs k1 k2 k3 k4 hvalue hin ⊢
  have hg : Grow (callValued σ st info) s := hg0.trans k1
  have hwb : (callValued σ st info).WellFormed = true := wf_written hw hs hg hW
  -- The valuation: the result, and each input the reads add.
  obtain ⟨hrname, hrty, W, hheld, hWt⟩ := hres
  let f := returnFrame σ params result a.store a'.store a'.history
  let batch : List (String × Option Held) := (info.result, some result.held) :: m.batch σ f
  have hbatch : ∀ y, y ≠ info.result → batch.lookup y = (m.batch σ f).lookup y := by
    intro y hy
    show List.lookup y ((info.result, some result.held) :: m.batch σ f) = _
    rw [List.lookup_cons, beq_eq_false_iff_ne.2 hy]
  have hfresh : ∀ n ∈ (callValued σ st info).nodes, batch.lookup n.name = none := by
    intro n hn
    have hh := has_of_mem hn
    rw [hbatch _ (fun he => by rw [he, hrb] at hh; cases hh)]
    exact batch_lookup_none hin f (hg0.has hh)
  have hown : ∀ i ∈ m.inputs, (w.supply batch).own i.name = i.content σ f := by
    intro i hi
    refine supply_own w ?_
    rw [hbatch _ (fun he => by
      have h1 := (hin.new i hi).2
      rw [he, hr0] at h1
      cases h1)]
    exact batch_lookup hin f hi
  have hrown : (w.supply batch).own info.result = some result.held := by
    refine supply_own w ?_
    show List.lookup info.result ((info.result, some result.held) :: m.batch σ f) = _
    rw [List.lookup_cons, beq_self_eq_true]
  have hcb' := coversUnder_supply batch hfresh hcb
  have hevalSt : evalAll σ (w.supply batch) st = evalAll σ w st :=
    evalAll_supply w st batch fun n hn => hfresh n (hsub n hn)
  -- The contents of the state before the call.
  have hst : ∀ y, contentIn (evalAll σ v st) y = contentIn (evalAll σ (w.supply batch) st) y := by
    intro y
    rw [hevalSt]
    cases hy : st.has y with
    | true =>
      obtain ⟨n, hn, rfl⟩ := node_of_has hy
      exact hkeep n hn
    | false => rw [contentIn_of_not_has hy, contentIn_of_not_has hy]
  have hsubS : ∀ n ∈ st.nodes, n ∈ s.nodes := fun n hn => hg.mem n (hsub n hn)
  have hcon : ∀ y, st.has y = true →
      contentIn (evalAll σ (w.supply batch) s) y = contentIn (evalAll σ v st) y := by
    intro y hy
    rw [content_cases (w.supply batch) hw hs hsubS (Or.inl hy), hst y]
  have hpl : (w.supply batch).place = v.place := by
    rw [supply_place, hcb.2.1, hplace, hc.2.1]
  have htk : (w.supply batch).took = v.took := by
    rw [supply_took, hcb.1, htook, hc.1]
  have hroots := roots_grow hwb hs hg.mem hg.kept.roots hg.kept.known hg.kept.names hg.kept.entry hcb'
  have hbefore : ∀ r ver, st.rootVer r = some ver → ∃ p, a.place r = some p ∧
      RootAgreement st (evalAll σ v st) a.entry a.store r ver p := by
    intro r ver hr
    exact hc.2.2.2.1 (r, ver) (mem_of_lookup _ hr)
  have C : Around st (callValued σ st info) s v (w.supply batch) a'.entry
      (fun b => if b then a.store else a'.store) := by
    refine ⟨hw, hs, hg, hsub, hlength, hW.aliases, hg.kept.names.trans hW.names, hg.kept.known.trans hW.known,
      hcon, htk, hpl, hW.types, ?_, ?_, ?_⟩
    · intro r ver hr p' hp'
      obtain ⟨p, hp, hagree⟩ := hbefore r ver hr
      rw [hc.2.1, hp] at hp'
      cases hp'
      refine versionOf_of_agreement hl ?_
      rw [hentry]
      exact rootAgreement_grow (w.supply batch) hw hs hsubS (fun x hx => hentryB x (hg.kept.entry x hx))
        (formal?_of_eq (hg.kept.known.trans hW.known) (hg.kept.names.trans hW.names) r) (mem_of_lookup _ hr)
        (rootAgreement_memo hw hst (mem_of_lookup _ hr) hagree)
    · intro r ver hr p' hp'
      have hr' : s.rootVer r = some ver := by
        unfold State.rootVer at hr ⊢
        rw [hg.kept.roots]
        exact hr
      obtain ⟨p, hp, hagree⟩ := hroots (r, ver) (mem_of_lookup _ hr')
      rw [hc.2.1, ← hplace] at hp'
      have hpp : p = p' := Option.some.inj (hp.symm.trans hp')
      subst hpp
      exact versionOf_of_agreement hl hagree
    · intro r ver baseTy c hr hty hproj
      obtain ⟨p, _, hagree⟩ := hbefore r ver hr
      exact formal_base hl hw hagree hproj hty
  -- The result's value.
  have hresult : Holds1 s (w.supply batch) info.result W info.resultTy := by
    refine holds1_of_node hs (k1.mem _ hrn) rfl ?_ (inTypeRange_of_typed hl hWt)
    refine result_content hheld (fun op _ => ?_) hran hrow' hrown
    have hr := hrow σ st info hw hf op
    exact tableGives_congr _ (fun y hy => hcon y (hr y hy)) (fun y hy => tyOf_cases hw hs hsubS (Or.inl (hr y hy)))
      (fun t _ => by unfold SValuation.holds; rw [htk]) (fun t _ => by rw [hpl])
  obtain ⟨hnew, hmapped⟩ := hvalue (w.supply batch) _ C f
    (info.returnClauses.flatMap fun p => p.1.readUses) rfl hfacts hown
  have facts : ∀ f ∈ s.facts, f ∈ (callValued σ st info).facts ∨ TypeFactHolds s (w.supply batch) f := by
    intro f hf
    exact (hnew f hf).elim (addValue_facts_typed hresult f) Or.inr
  -- The state of the reads covers the arrival.
  have hcover : CoversUnder σ s a' (w.supply batch) := by
    refine kept_covers hwb hs hg.mem hg.kept (fun fact hfact => ?_) hcb'
    have htrue : TypeFactHolds s (w.supply batch) fact → FactTrue s a' (w.supply batch) fact := by
      rintro ⟨n, hn, ⟨sv, hk⟩, hcn, hsn⟩
      exact typeFact_true hl hs a' hn hk hcn hsn
    exact (facts fact hfact).imp_right htrue
  have selected : ∀ u ∈ info.returnClauses.flatMap (fun c => c.1.readUses), ∀ b, u.selection = some b →
      ∀ e ty, f.lookup u.root = some e → σ.referent e.ty = some ty →
      (∀ x, e.held ≠ .owned x) →
      Mapped s (w.supply batch) (fun b => if b then a.store else a'.store) m u.root e.held ty
        (fun _ _ => False) := by
      intro u huR at0 hsel e ty he hty hnowned
      -- The referent's parameter is a reference the call passes.
      have hkey : ∃ r, (u.root, r) ∈ info.refs := by
        have hroots : e ∈ result :: params := List.mem_of_find?_eq_some he
        have hname : e.name = u.root := by simpa using List.find?_some he
        rcases List.mem_cons.1 hroots with h | h
        · rw [h, hheld] at hnowned
          exact absurd rfl (hnowned W)
        · obtain ⟨_, h1 | h1⟩ := hargs.2.2 e h
          · obtain ⟨x, w0, _, h2, _⟩ := h1
            exact absurd h2 (hnowned w0)
          · obtain ⟨r, _, h2, _⟩ := h1
            rw [hname] at h2
            exact ⟨r, mem_of_lookup _ h2⟩
      obtain ⟨r, hrm⟩ := hkey
      rcases hmapped u.root (st.canon r) (List.mem_map.2 ⟨(u.root, r), hrm, rfl⟩) with h | ⟨h, target, F, M⟩
      · have h1 := mem_reqs.2 ⟨huR, rfl, hsel⟩
        rw [h at0] at h1
        cases h1
      · obtain ⟨e0, h1, h2, h3⟩ := F.entry
        have he0 : e = e0 := Option.some.inj (he.symm.trans h1)
        subst he0
        have hty0 : ty = target := Option.some.inj (hty.symm.trans h3)
        subst hty0
        subst h2
        exact M
  rw [hW.facts] at facts
  refine ⟨w.supply batch, rfl, ?_, selected, hsubS, facts, hcover, fun n hn => ?_, ?_, fun n hn => ?_, ?_, ?_⟩
  · intro n _
    rw [evalAll_supply w _ _ hfresh]
  · rw [hevalSt]
  · rw [hheld]
    exact hresult.content
  · show (batch.lookup n.name).getD (w.own n.name) = w.own n.name
    rw [hfresh n hn]
    rfl
  · obtain ⟨e, h1, h2, h3⟩ := holds1_lookup hs hresult a'.entry a'.store a'.history
    exact ⟨e, h1, h2.trans hheld.symm, h3.trans hrty.symm⟩
  · intro c hcm _ avoid body hbody h revalidated
    refine ⟨rfl, rfl, fun u hu => ?_⟩
    have hok := checked_reads hbody u hu
    have huR : u ∈ info.returnClauses.flatMap fun p => p.1.readUses := List.mem_flatMap.2 ⟨c, hcm, hu⟩
    cases hsel : u.selection with
    | none =>
      refine name_agrees C Fm hargs ⟨hrname, hrty, W, hheld, hWt⟩ hheld hresult k2 k4 hsel ?_ ?_ h
      · rcases hok with h | ⟨_, h⟩
        · exact Or.inl h
        · exact Or.inr h
      · rw [hentry]
        exact hconst
    | some at0 =>
      have hsome : (u.mapped m).isSome = true := by
        rcases hok with h | ⟨h, _⟩
        · exact h
        · rw [hsel] at h
          cases h
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 hsome
      obtain ⟨s0, tag⟩ := c
      rcases hsrc s0 tag hcm u hu with ⟨hav, _⟩ | ⟨param, free, _, count, _⟩
      case inr =>
        refine count_agrees hs count hy (selected u huR) (fun e found => ?_) a'.entry a'.store a'.history
        obtain ⟨n, value⟩ := count.contract param free
        exact revalidated.2 _ _ n found value
      have av := available_revalidated hl hav (h := h) fun e _ live => revalidated.1 _ live
      obtain ⟨e, ty, W0, he, hvalid, hty, hW0, hmatch, hbind⟩ := available_selection hsel av
      have M := selected u huR at0 hsel e ty he hty (by
        intro x hx
        rw [hx] at hmatch
        exact hmatch)
      have hW1 : captureContents ((fun b : Bool => if b then a.store else a'.store) at0) e.held = some W0 := by
        cases at0 <;> exact hW0
      obtain ⟨e', h4, h5⟩ := selection_agrees (S := fun b : Bool => if b then a.store else a'.store)
        (target := ty) hs k3 huR hsel hy hW1 (by cases at0 <;> exact hmatch) hbind M
        (fun _ h => nomatch h) a'.entry a'.store a'.history
      unfold ReadUse.Agrees
      rw [hsel, hy]
      refine ⟨e, ty, e', he, hvalid, hty, h4, ?_⟩
      cases at0 <;> exact h5

/-- **The reads of a call's continuation agree with the frame of its return**
(`CallReadMapAgrees`), where the transfers keep states well formed. -/
theorem callReadMapAgrees_of (htr : TransfersExtend) (hrow : TableReads) : CallReadMapAgrees := by
  intro σ st info a a' v w params result hl hw hf hc hret hargs hres hcb hkeep names
  obtain ⟨w', _, _, _, _, _, agrees⟩ :=
    returned_reads htr hrow σ st info a a' v w params result hl hw hf hc hret hargs hres hcb hkeep names
  exact ⟨w', agrees⟩

end CallReads

/-- **Piece 9b**: `CallReadMapAgrees` from piece 3's `TransfersExtend` and
what a table row's call reads. -/
theorem callReadMapAgrees_of (htr : TransfersExtend) (hrow : CallReads.TableReads) : CallReadMapAgrees :=
  CallReads.callReadMapAgrees_of htr hrow

end StateProof
end Kernel
