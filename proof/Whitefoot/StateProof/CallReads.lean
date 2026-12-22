import Whitefoot.StateProof.Selections
import Std.Data.String.ToNat

/-!
# Piece 9b of part L8's proofs: the reads of a call's continuation (#1681)

`callReadMapAgrees_of` proves `CallReadMapAgrees` from piece 3's
`TransfersExtend`, the premise of an implication. It reads the lemmas of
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
  obtain ⟨s, hs⟩ := go_prefix (extra ++ t.nodes.map (·.name) ++ t.aliases.map (·.1) ++
    t.roots.map (·.1) ++ t.facts.map (·.id)) ((extra ++ t.nodes.map (·.name) ++ t.aliases.map (·.1) ++
    t.roots.map (·.1) ++ t.facts.map (·.id)).length + 1) base
  have h1 : (t.unused base extra).toList = base.toList ++ s := hs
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
    (w : WriteKind) {ver : String} (hv : ver = site ++ " write " ++ toString i) (region : Option RowRegion) :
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
  refine ⟨_, foldl_indexed (fun i t => Wrote info.site i 0 st t) _ ?_ _ 0 st (Wrote.refl hw)⟩
  intro i t x h
  obtain ⟨r, row⟩ := x
  exact writeThrough_wrote h hst r _ _ _ rfl _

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
        | mk b tag => exact factsOnly_addMapped h _ _ _ _ _
  obtain ⟨F, he, hF⟩ := h
  rw [he] at hc
  exact wf_fewer hc hF

theorem readsOlder_suffix : ∀ (new : List (SNode σ)) {ns : List (SNode σ)}, readsOlder (new ++ ns) = true →
    readsOlder ns = true
  | [], _, h => h
  | _ :: new, _, h => readsOlder_suffix new (readsOlder_cons h).2

theorem has_of_tyOf {t : State σ} {y : String} {ty : σ.Ty} (h : t.tyOf y = some ty) : t.has y = true := by
  unfold State.tyOf at h
  unfold State.has
  cases hn : t.node? y with
  | none => rw [hn] at h; cases h
  | some _ => rfl

/-- The state after the writes is well formed, since it lies between two
well-formed states: its values, facts and names are those of the state
before, and its versions those of a state it grew into. -/
theorem wf_written {st b s : State σ} {site : String} {N : Nat} (hw : st.WellFormed = true)
    (hs : s.WellFormed = true) (hg : Grow b s) (hW : Wrote site N 0 st b) : b.WellFormed = true := by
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
          have hq' : (args.all s.isVal && s.truthOperands r args) = true := hq
          show (args.all b.isVal && b.truthOperands r args) = true
          rw [Bool.and_eq_true] at hq' ⊢
          refine ⟨List.all_eq_true.2 fun y hy => ?_, ?_⟩
          · rw [← hval' y (hr y hy)]
            exact List.all_eq_true.1 hq'.1 y hy
          · have ht := hq'.2
            unfold State.truthOperands at ht ⊢
            rw [Bool.or_eq_true] at ht ⊢
            refine ht.imp_right fun ha => List.all_eq_true.2 fun y hy => ?_
            rw [← hty' y (hr y hy)]
            exact List.all_eq_true.1 ha y hy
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
          have hq' : (reads.all fun r => s.isVer r.version &&
            ((s.tyOf r.version).bind fun ty => pathTy σ ty r.path).any (σ.sameTy t)) = true := hq
          show (reads.all fun r => b.isVer r.version &&
            ((b.tyOf r.version).bind fun ty => pathTy σ ty r.path).any (σ.sameTy t)) = true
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
    exact ⟨hroute _ (p7 f hf).1, (p7 f hf).2⟩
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

/-- The capture a range formal's root is read through has a reference type to
the root's own type. -/
theorem formal_base (hl : StateLaws σ) {st : State σ} (hw : st.WellFormed = true)
    {memo : List (String × Option Held)} {entry now : Store} {root ver c : String} {p : Place} {baseTy : σ.Ty}
    (ha : RootAgreement st memo entry now root ver p) (hc : st.projectionOf root = some c)
    (hty : st.tyOf ver = some baseTy) :
    st.has c = true ∧ (st.tyOf c).bind σ.referent = some baseTy := by
  obtain ⟨d, hd, _, rfl⟩ := projection_formal hc
  have hk := known_of_formal hd
  refine ⟨has_of_isVal (wf_known hw _ hk).2, ?_⟩
  have h1 : (((st.tyOf d.capture).bind σ.referent).any fun ty =>
      (st.tyOf (entryVerName root)).any (σ.sameTy ty)) = true := by
    have hb := hw
    unfold State.WellFormed at hb
    simp only [Bool.and_eq_true, List.all_eq_true] at hb
    have h := hb.2.2.2.2 _ hk
    first
      | exact h.2
      | exact (Bool.and_eq_true_iff.1 h).2
  unfold RootAgreement at ha
  rw [hd] at ha
  dsimp only at ha
  unfold formalAgreement at ha
  dsimp only at ha
  split at ha
  · next hh ty cur _ he hcur =>
    simp only [Bool.and_eq_true] at ha
    have hsame := ha.1.1.1.1.1.1.2
    have hct : ty = cur := hl.same_ty _ _ hsame
    rw [hty] at hcur
    cases hcur
    subst hct
    cases hr : (st.tyOf d.capture).bind σ.referent with
    | none => rw [hr] at h1; cases h1
    | some ty2 =>
      rw [hr, he] at h1
      have h2 : σ.sameTy ty2 ty = true := h1
      rw [hl.same_ty _ _ h2]
  · cases ha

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
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, _⟩, h3⟩, h4⟩, h5⟩, h6⟩, _⟩, _⟩, _⟩, _⟩, h11⟩, h12⟩, h13⟩, _⟩, h15⟩ := h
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

theorem named_of_readsVal {st : State σ} {y : String} (h : st.readsVal y = true) :
    st.has y = true ∨ (st.aliases.lookup y).isSome = true := by
  have h1 := has_of_isVal (show st.isVal (st.canon y) = true from h)
  unfold State.canon at h1
  cases hl : st.aliases.lookup y with
  | none =>
    rw [hl] at h1
    exact Or.inl h1
  | some z => exact Or.inr rfl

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
      ((∃ q, e.held = .ref q) ∨ ∃ b es, e.held = .range b es)) := by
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

/-- The requested reads of one referent in one store. -/
def reqs (R : List ReadUse) (p : String) (a : Bool) : List ReadUse :=
  R.filter fun u => u.root == p && u.selection == some a

theorem requested_eq {m : ReadMap} {R : List ReadUse} (h : m.requests = some R) (p : String) (a : Bool) :
    m.requested p a = some (reqs R p a) := by
  unfold ReadMap.requested
  rw [h]
  rfl

theorem mem_reqs {R : List ReadUse} {p : String} {a : Bool} {u : ReadUse} :
    u ∈ reqs R p a ↔ u ∈ R ∧ u.root = p ∧ u.selection = some a := by
  unfold reqs
  rw [List.mem_filter, Bool.and_eq_true, beq_iff_eq, beq_iff_eq]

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
  shape : (∃ q, h = .ref q) ∨ ∃ b es, h = .range b es
  range : ∀ b es, h = .range b es → (σ.element target).isSome = true ∧
    inTypeRange σ (.owned (.int 64 false (Int.ofNat es.length))) (σ.int 64 false) = true
  leg : ∀ a, reqs R p a = [] ∨ ∃ W, captureContents (S a) h = some W ∧
    (∀ n, (⟨n, p, a⟩ : ReadInput).content σ f = some (.owned W)) ∧
    (∀ q, h = .ref q → typedHeld σ (.owned W) target = true) ∧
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
  refine ⟨F.entry, ?_, ?_, ?_, F.shape, F.range, fun a => ?_, F.some⟩
  · show st.isVal (st.canon (st.canon r)) = true
    rw [hc]
    exact hv
  · rw [hc]
    exact F.held
  · rw [hc]
    exact F.type
  · rcases F.leg a with h0 | ⟨W, h1, h2, h3, h4⟩
    · exact Or.inl h0
    · refine Or.inr ⟨W, h1, h2, h3, fun hr => ?_⟩
      rw [hread] at hr
      have h5 := h4 hr
      unfold SelectedSource at h5 ⊢
      rw [ht]
      exact h5

/-- What `ReadUse.available` says of the read of a referent. -/
theorem available_selection {f : RelFrame σ.toRelSetting} {u : ReadUse} {a : Bool} (hs : u.selection = some a)
    (h : u.available σ f) :
    ∃ e ty w, f.lookup u.root = some e ∧ σ.refValid f.history e.root = true ∧
      σ.referent e.ty = some ty ∧ captureContents (if a then f.entry else f.now) e.held = some w ∧
      (match e.held with
       | .ref _ => typedHeld σ (.owned w) ty = true
       | .range b es => es.Nodup ∧ (∀ p ∈ es, b.covers p = true) ∧
          (∀ p ∈ es, ((if a then f.entry else f.now).get? p).isSome =
            (ownedAt (if a then f.entry else f.now) p).isSome) ∧ (σ.element ty).isSome = true ∧
          inTypeRange σ (.owned (.int 64 false (Int.ofNat es.length))) (σ.int 64 false) = true
       | _ => False) ∧
      underBinders σ.toRelSetting (fun env =>
        (observePath σ (fun _ => none) (u.term.observation fun t =>
          ((evalInt σ.toRelSetting env t).map ObservationStep.index).getD .missing) [] ty (some w)
          (match e.held with | .range .. => true | _ => false)).all
            (fun p => p.support || p.typed) = true) f u.scope := by
  unfold ReadUse.available at h
  rw [hs] at h
  exact h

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
      u.selection = some a ∧ u.available σ (returnFrame σ params result before after history) ∧
      ReturnSelectionSource σ st info v (returnFrame σ params result before after history) u := by
    intro a u hu
    obtain ⟨h1, h2, h3⟩ := mem_reqs.1 hu
    obtain ⟨c, hc, huc⟩ := List.mem_flatMap.1 h1
    obtain ⟨s, tag⟩ := c
    exact ⟨h2, h3, hsrc s tag hc u huc⟩
  by_cases hex : ∃ a, reqs (info.returnClauses.flatMap fun p => p.1.readUses) p a ≠ []
  · refine Or.inr ?_
    obtain ⟨a, hne⟩ := hex
    obtain ⟨u, hu⟩ := List.exists_mem_of_ne_nil _ hne
    obtain ⟨hr, hs, hav, _⟩ := hall a u hu
    obtain ⟨e, ty, w, he, _, hty, _, hmatch, _⟩ := available_selection hs hav
    rw [hr] at he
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
    refine ⟨e.held, ty, ⟨e, he, rfl, hty⟩, P.val, P.held, by rw [P.type]; exact hty, hshape, ?_, ?_, ⟨a, hne⟩⟩
    · intro b es hb
      rw [hb] at hmatch
      exact ⟨hmatch.2.2.2.1, hmatch.2.2.2.2⟩
    · intro a'
      by_cases hne' : reqs (info.returnClauses.flatMap fun p => p.1.readUses) p a' = []
      · exact Or.inl hne'
      · refine Or.inr ?_
        obtain ⟨u', hu'⟩ := List.exists_mem_of_ne_nil _ hne'
        obtain ⟨hr', hs', hav', hsel'⟩ := hall a' u' hu'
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
          simp only [Option.bind_eq_bind, Option.bind_some, hv', hty, hw', guard]
          rfl
        · intro q hq
          rw [hq] at hmatch'
          exact hmatch'
        · intro hread
          obtain ⟨e2, ty2, h1, h2, h3⟩ := hsel' a' hs' r (by rw [hr']; exact lookup_of_mem (nodup_right Fm.keys) hmem) hread
          rw [hr', he] at h1
          cases h1
          rw [hty] at h2
          cases h2
          cases a' <;> exact h3
  · refine Or.inl fun a => ?_
    cases hq : reqs (info.returnClauses.flatMap fun p => p.1.readUses) p a with
    | nil => rfl
    | cons x l => exact absurd ⟨a, by rw [hq]; exact List.cons_ne_nil _ _⟩ hex

/-! ## The states around the reads -/

/-- How the state before the call `st`, the state after its writes `b` and the
state of the continuation's reads `s` stand under the valuation `w` of the
last: the nodes of `st` hold what they held under `v`, and each root's
version in `st` and in `b` agrees with the store before the call, `S true`,
and after it, `S false`. -/
structure Around (st b s : State σ) (v w : SValuation) (entry : Store) (S : Bool → Store) : Prop where
  wf : st.WellFormed = true
  wf' : s.WellFormed = true
  grow : Grow b s
  sub : ∀ n ∈ st.nodes, n ∈ b.nodes
  length : st.nodes.length ≤ b.nodes.length
  aliases : b.aliases = st.aliases
  names : s.names = st.names
  known : s.known = st.known
  content : ∀ y, st.has y = true → contentIn (evalAll σ w s) y = contentIn (evalAll σ v st) y
  took : w.took = v.took
  place : w.place = v.place
  types : ∀ r, (b.rootVer r).bind b.tyOf = (st.rootVer r).bind st.tyOf
  before : ∀ r ver, st.rootVer r = some ver → ∃ p, v.place r = some p ∧
    VersionOf s (evalAll σ w s) entry (S true) r ver p false
  after : ∀ r ver, b.rootVer r = some ver → ∃ p, v.place r = some p ∧
    VersionOf s (evalAll σ w s) entry (S false) r ver p false
  base : ∀ r ver baseTy c, st.rootVer r = some ver → st.tyOf ver = some baseTy → st.projectionOf r = some c →
    st.has c = true ∧ (st.tyOf c).bind σ.referent = some baseTy

section Around

variable {st b s : State σ} {v w : SValuation} {entry : Store} {S : Bool → Store}

theorem Around.has (C : Around st b s v w entry S) {t : State σ} (hg : Grow b t) {y : String}
    (hy : st.has y = true) : t.has y = true := hg.has (has_of_sub C.sub hy)

theorem Around.node (C : Around st b s v w entry S) {t : State σ} (hg : Grow b t) (hs : Grow t s) {y : String}
    (hy : st.has y = true) : t.node? y = st.node? y := by
  rw [← hs.node? C.wf' (C.has hg hy)]
  exact node?_cases C.wf C.wf' (fun n hn => C.grow.mem n (C.sub n hn)) (Or.inl hy)

theorem Around.tyOf (C : Around st b s v w entry S) {t : State σ} (hg : Grow b t) (hs : Grow t s) {y : String}
    (hy : st.has y = true) : t.tyOf y = st.tyOf y := by
  unfold State.tyOf
  rw [C.node hg hs hy]

theorem Around.canon (C : Around st b s v w entry S) {t : State σ} (hg : Grow b t) {y : String}
    (hy : st.has y = true ∨ (st.aliases.lookup y).isSome = true) : t.canon y = st.canon y := by
  rw [hg.canon, canon_of_aliases C.aliases]
  rcases hy with hy | hy
  · exact Or.inl (has_of_sub C.sub hy)
  · rw [C.aliases]
    exact Or.inr hy

theorem Around.projectionOf (C : Around st b s v w entry S) (r : String) :
    s.projectionOf r = st.projectionOf r := by
  unfold State.projectionOf State.formal?
  rw [C.known, C.names]

theorem Around.targets (C : Around st b s v w entry S) {t : State σ} (hg : Grow b t) (hs : Grow t s) {r : String}
    (hr : st.readsVal r = true) : t.targetsOf t.nodes.length r = st.targetsOf st.nodes.length r := by
  refine targets_grow C.wf (fun y hy => C.node hg hs hy) (fun y hy => ?_) ?_ (has_of_isVal hr)
    (C.canon hg (named_of_readsVal hr))
  · obtain ⟨n, hn, rfl⟩ := node_of_has hy
    rw [C.canon hg (Or.inl hy)]
    exact wf_canon C.wf n hn
  · obtain ⟨new, he⟩ := hg.nodes
    rw [he, List.length_append]
    exact Nat.le_trans C.length (Nat.le_add_left _ _)

theorem Around.path_has (C : Around st b s v w entry S) {r : String} {tg : RefTarget}
    (hm : tg ∈ st.targetsOf st.nodes.length r) :
    ∀ y ∈ tg.path.subscripts ++ choiceReads tg.choice, st.has y = true := by
  obtain ⟨k, hk, hy⟩ := targets_node (t := st) (holds := fun _ => true) st.nodes.length r tg hm
  intro y h
  obtain ⟨m, hm, rfl⟩ := readsOlder_mem _ (wf_parts C.wf).2.1 k hk y (hy y h)
  exact has_of_mem hm

theorem Around.selected (C : Around st b s v w entry S) {r : String} {tg : RefTarget}
    (hm : tg ∈ st.targetsOf st.nodes.length r) :
    tg.selected w (evalAll σ w s) = tg.selected v (evalAll σ v st) := by
  unfold RefTarget.selected SValuation.holds
  rw [C.took, choiceHolds_congr tg.choice fun x hx =>
    C.content x (C.path_has hm x (List.mem_append_right _ hx))]

/-- The path a reference takes in the state before the call names, in the
state of the reads, the places its capture holds. -/
theorem Around.source (C : Around st b s v w entry S) {r : String} {tg : RefTarget} {T : Store} {h : Held}
    {target : σ.Ty} (hm : tg ∈ st.targetsOf st.nodes.length r) (ha : targetAt σ st v T tg h target = true) :
    ∃ p ver baseTy, v.place tg.root = some p ∧ st.rootVer tg.root = some ver ∧ st.tyOf ver = some baseTy ∧
      SourceAt (evalAll σ w s) T (s.projectionOf tg.root) p baseTy target tg h := by
  obtain ⟨p, ver, baseTy, h1, h2, _, h3, h4⟩ := sourceAt_of_targetAt (v' := w) (memo := evalAll σ w s) ha
    (fun y hy => by
      unfold contentIndex contentValue
      rw [C.content y (C.path_has hm y (List.mem_append_left _ hy))])
    (fun c hc => by
      obtain ⟨d, hd, _, rfl⟩ := projection_formal hc
      exact (C.content _ (has_of_isVal (wf_known C.wf _ (known_of_formal hd)).2)).symm)
    C.place
  rw [C.place] at h1
  exact ⟨p, ver, baseTy, h1, h2, h3, by rw [C.projectionOf]; exact h4⟩

end Around

theorem kind_of_source {memo : List (String × Option Held)} {T : Store} {proj : Option String} {p : Place}
    {baseTy target : σ.Ty} {tg : RefTarget} {h : Held} (hs : SourceAt memo T proj p baseTy target tg h) :
    tg.capture ≠ .plain ↔ ∃ b es, h = .range b es := by
  cases h with
  | owned _ => cases hs
  | ref q =>
    obtain ⟨h1, _⟩ := hs
    refine ⟨fun hc => absurd h1 hc, ?_⟩
    rintro ⟨_, _, he⟩
    cases he
  | range b es =>
    obtain ⟨h1, _⟩ := hs
    exact ⟨fun _ => ⟨b, es, rfl⟩, fun _ => h1⟩

/-! ## One reference -/

/-- The contents a leg of a capture reads. -/
def readW (S : Bool → Store) (h : Held) (a : Bool) : Owned :=
  (captureContents (S a) h).getD (.int 8 false 0)

/-- The name a leg of a call's read is made under. -/
theorem callKey {site : String} (hm : State.madeByTransfer (site ++ " ") = false) {name : String}
    (hp : Prefixed site name) (t : State σ) (ver : String) (path : SPath) :
    NameFree t (legKey t false name ver path) :=
  show NameFree t (t.unused name) from
    fun _ => ⟨(unused_apart t name []).2.2, prefixed_ne_entry hm (unused_prefixed t hp [])⟩

theorem single_eq {st : State σ} {r : String} {tg : RefTarget} (h : st.singleTarget r = some tg) :
    st.targetsOf st.nodes.length r = [tg] := by
  unfold State.singleTarget at h
  split at h
  · next t he =>
    cases h
    exact he
  · cases h

theorem call_leg {st b s : State σ} {v w : SValuation} {entry : Store} {S : Bool → Store}
    (C : Around st b s v w entry S) {f : RelFrame σ.toRelSetting} {R : List ReadUse} {p r : String} {h : Held}
    {target : σ.Ty} (F : RefFacts st v f S R p r h target) {site : String}
    (hm : State.madeByTransfer (site ++ " ") = false) {t : State σ} (hbt : Grow b t) {m : ReadMap}
    (hreq : m.requests = some R) {tg : RefTarget} (hs : st.singleTarget r = some tg) {a : Bool}
    {ver name : String} (hver : (if a then st.rootVer tg.root else b.rootVer tg.root) = some ver)
    (hname : Prefixed site name) :
    LegOk t s w f entry m p r tg target a false ver name h (readW S h a) (fun _ => False) := by
  rcases F.leg a with h0 | ⟨W, hW, hin, htyped, hsel⟩
  · exact Or.inl (by rw [requested_eq hreq, h0])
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
    have hversion : VersionOf s (evalAll σ w s) entry (S a) tg'.root ver pl false ∧ s.tyOf ver = some baseTy := by
      cases a with
      | true =>
        have hv : ver0 = ver := Option.some.inj (hr0.symm.trans hver)
        subst hv
        obtain ⟨p', hp', hV⟩ := C.before _ _ hr0
        rw [hp] at hp'
        cases hp'
        exact ⟨hV, (C.tyOf C.grow (Grow.refl s) (has_of_tyOf hb0)).trans hb0⟩
      | false =>
        have hv : b.rootVer tg'.root = some ver := hver
        obtain ⟨p', hp', hV⟩ := C.after _ _ hv
        rw [hp] at hp'
        cases hp'
        have hty := C.types tg'.root
        rw [hv, hr0] at hty
        have hty' : b.tyOf ver = some baseTy := (show b.tyOf ver = st.tyOf ver0 from hty).trans hb0
        exact ⟨hV, (C.grow.tyOf C.wf' (has_of_tyOf hty')).trans hty'⟩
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
        content := hW
        source := hSA
        typed := htyped
        reads := fun y hy => C.has hbt' (C.path_has hmem' y (List.mem_append_left _ hy))
        base := fun c hc => by
          rw [C.projectionOf] at hc
          obtain ⟨h3, h4⟩ := C.base _ _ _ _ hr0 hb0 hc
          exact ⟨C.has hbt' h3, by rw [C.tyOf C.grow (Grow.refl s) h3]; exact h4⟩
        entered := fun h => by cases h
        own := fun h => by cases h }

/-- What the map gives a reference whose capture is `h`: each leg's value
holds what the capture selects in that leg's store, and the length is the
capture's. -/
def Mapped (s : State σ) (w : SValuation) (S : Bool → Store) (m : ReadMap) (p : String) (h : Held)
    (target : σ.Ty) : Prop :=
  ∃ range : Bool, (range = true ↔ ∃ b es, h = .range b es) ∧
    LegHolds s w m p target range false (readW S h false) (fun _ => False) (m.deref p) ∧
    LegHolds s w m p target range true (readW S h true) (fun _ => False) (m.entryDeref p) ∧
    LengthHolds s w m p h

theorem legHolds_requests {s : State σ} {w : SValuation} {m m' : ReadMap} (h : m'.requests = m.requests)
    {p : String} {target : σ.Ty} {range a : Bool} {W : Owned} {P : Owned → Prop} {o : Option String}
    (hh : LegHolds s w m p target range a W P o) : LegHolds s w m' p target range a W P o := by
  unfold LegHolds LengthOnly ReadMap.requested at hh ⊢
  rw [h]
  exact hh

theorem Mapped.later {s : State σ} {w : SValuation} {S : Bool → Store} {m m' : ReadMap} {p : String} {h : Held}
    {target : σ.Ty} (hh : Mapped s w S m p h target) (h1 : m'.requests = m.requests)
    (h2 : m'.deref p = m.deref p) (h3 : m'.entryDeref p = m.entryDeref p) (h4 : m'.length p = m.length p) :
    Mapped s w S m' p h target := by
  obtain ⟨range, hr, hc, hi, hl⟩ := hh
  refine ⟨range, hr, ?_, ?_, ?_⟩
  · rw [h2]
    exact legHolds_requests h1 hc
  · rw [h3]
    exact legHolds_requests h1 hi
  · unfold LengthHolds at hl ⊢
    rw [h2, h3, h4]
    exact hl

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
    (h : ((callWritten σ st info).addValue info.result .own info.resultTy).canon = st.canon) :
    callReadMap σ st info = (callRefs st info).foldl (refStep st info)
      ((callWritten σ st info).addValue info.result .own info.resultTy, startMap st info) := by
  have he : startMap ((callWritten σ st info).addValue info.result .own info.resultTy) info = startMap st info := by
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

/-- The paths of a reference the reads treat as alternatives are all of one
kind. -/
theorem alternatives_same {st : State σ} {r : String} (h : st.hasAlternatives r = true) :
    ∀ x ∈ st.targetsOf st.nodes.length r, ∀ y ∈ st.targetsOf st.nodes.length r,
      (x.capture == .plain) = (y.capture == .plain) := by
  unfold State.hasAlternatives at h
  split at h
  · next t u ts he =>
    rw [he]
    have hall : ∀ x ∈ t :: u :: ts, (x.capture == .plain) = (t.capture == .plain) := by
      intro x hx
      have h1 := List.all_eq_true.1 h x hx
      rw [Bool.and_eq_true] at h1
      exact beq_iff_eq.1 h1.2
    intro x hx y hy
    rw [hall x hx, hall y hy]
  · cases h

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
      Mapped s w S (refStep st info (t, m) (p, r)).2 p h target := by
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
    obtain ⟨a, ha⟩ := F.some
    rcases F.leg a with h0 | ⟨_, _, _, _, hsel⟩
    · exact absurd h0 ha
    · obtain ⟨tg, h1, h2⟩ := hsel hread
      have h3 : tg ∈ (st.targetsOf st.nodes.length r).filter (RefTarget.selected v (evalAll σ v st)) := by
        rw [h1]
        exact List.mem_singleton.2 rfl
      exact ⟨S a, tg, h1, (List.mem_filter.1 h3).1, (List.mem_filter.1 h3).2, h2⟩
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
    obtain ⟨h1, h2, h3, h4⟩ := mapSelections_value hl C.wf' (W := readW S h) (P := fun _ => False) (store := entry)
      hr ht (fun t' _ => callKey hm (exitName_prefixed info.site p) t' ver tg'.path)
      (fun t' _ e he => by
        obtain ⟨ov, _, rfl⟩ := Option.map_eq_some_iff.1 he
        exact callKey hm (entryName_prefixed info.site p) t' ov tg'.path)
      hg hown (call_leg C F hm hbt hreq hst (a := false) hver (exitName_prefixed info.site p))
      (fun e he => by
        obtain ⟨ov, hov, rfl⟩ := Option.map_eq_some_iff.1 he
        exact call_leg C F hm hbt hreq hst (a := true) hov (entryName_prefixed info.site p))
      ((C.selected hmem).trans hselv) hcap href hkind (fun b es he => (F.range b es he).2)
    exact ⟨h1, tg'.capture != .plain, bne_iff_ne.trans hkind, legHolds_requests hmg.requests h2,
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
    obtain ⟨h1, range, h2, h3, h4, h5⟩ := mapAlternatives_value hl C.wf' (W := readW S h) (P := fun _ => False)
      ht hg hown
      (fun a => by
        rcases F.leg a with h0 | ⟨W, hW, hin, htyped, _⟩
        · exact Or.inl (by rw [requested_eq hreq, h0])
        · have hWW : readW S h a = W := by
            unfold readW
            rw [hW]
            rfl
          rw [hWW]
          refine Or.inr ⟨hin, fun hnr => ?_⟩
          rcases F.shape with ⟨q, hq⟩ | ⟨b', es, hq⟩
          · exact inTypeRange_of_typedHeld (htyped q hq)
          · exact absurd hq (hnr b' es))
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
        refine Iff.trans ⟨fun hall => bne_iff_ne.1 (hall tg hmem), fun hc x hx => ?_⟩ (kind_of_source hSA)
        rw [bne_iff_ne, ← beq_eq_false_iff_ne, alternatives_same hal x hx tg hmem, beq_eq_false_iff_ne]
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
          Mapped s w S (l.foldl (refStep st info) (t, m)).2 p h target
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
          Mapped s w S (l.foldl (refStep st info) (t', m')).2 p h target) := by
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

theorem underBinders_mono {τ : RelSetting} {P Q : RelFrame τ → Prop} (h : ∀ f, P f → Q f) :
    ∀ (bs : List Binder) (f : RelFrame τ), underBinders τ P f bs → underBinders τ Q f bs
  | [], f, hp => h f hp
  | _ :: bs, _, hp => fun lo hi h1 h2 z h3 h4 => underBinders_mono h bs _ (hp lo hi h1 h2 z h3 h4)

/-- The frame of a state's values binds a value with a content to it. -/
theorem value_lookup {s : State σ} (hs : s.WellFormed = true) {w : SValuation} {n : SNode σ} (hn : n ∈ s.nodes)
    {sv : SVal} (hk : n.kind = .val sv) {h : Held} (hc : contentIn (evalAll σ w s) n.name = some h)
    (entry now : Store) (history : σ.History) :
    ∃ e, (frameOf σ s (evalAll σ w s) entry now history).lookup n.name = some e ∧ e.held = h ∧ e.ty = n.ty := by
  refine ⟨{ name := n.name, root := .binding ([], 0) n.name, held := h, ty := n.ty }, ?_, rfl, rfl⟩
  rw [frame_lookup _ _ _ _ (wf_parts hs).1, node?_of_mem (wf_parts hs).1 hn]
  show frameEntry σ (evalAll σ w s) n = _
  unfold frameEntry frameHeld
  rw [hk, hc]
  rfl

theorem holds1_lookup {s : State σ} (hs : s.WellFormed = true) {w : SValuation} {y : String} {W : Owned}
    {ty : σ.Ty} (h : Holds1 s w y W ty) (entry now : Store) (history : σ.History) :
    ∃ e, (frameOf σ s (evalAll σ w s) entry now history).lookup y = some e ∧ e.held = .owned W ∧ e.ty = ty := by
  obtain ⟨⟨n, hn, rfl, rfl, sv, hk⟩, hc⟩ := h
  exact value_lookup hs hn hk hc entry now history

theorem ownedAt_get {T : Store} {q : Place} {W : Owned} (h : ownedAt T q = some W) :
    T.get? q = some (.owned W) := by
  unfold ownedAt at h
  split at h
  · next w hw =>
    cases h
    exact hw
  · cases h

theorem measureLen (t : Term) :
    (∃ b, t = .measure (.deref b) "len") ∨ ∀ b, t ≠ .measure (.deref b) "len" := by
  by_cases h : ∃ b, t = .measure (.deref b) "len"
  · exact Or.inl h
  · exact Or.inr fun b hb => h ⟨b, hb⟩

/-- What a mapped selection reads: the leg's value, or the length. -/
theorem mapped_selection {u : ReadUse} {m : ReadMap} {a : Bool} {y : String} (hs : u.selection = some a)
    (h : u.mapped m = some y) :
    ∃ y0, (if a then m.entryDeref u.root else m.deref u.root) = some y0 ∧
      ((m.length u.root = none ∧ y = y0) ∨ ∃ z, m.length u.root = some z ∧
        ((y = z ∧ ∃ b, u.term = .measure (.deref b) "len") ∨
          (y = y0 ∧ u.term.belowSlot = true ∧ ∀ b, u.term ≠ .measure (.deref b) "len"))) := by
  unfold ReadUse.mapped at h
  rw [hs] at h
  have h' : (guard (m.requests.all fun us => us.any (ReadUse.same u)) : Option Unit).bind (fun _ =>
      (if a then m.entryDeref u.root else m.deref u.root).bind fun y =>
        match m.length u.root, u.term with
        | none, _ => some y
        | some n, .measure (.deref _) "len" => some n
        | some _, t => if t.belowSlot then some y else none) = some y := by
    cases a <;> exact h
  obtain ⟨_, _, h'⟩ := Option.bind_eq_some_iff.1 h'
  obtain ⟨y0, h0, h1⟩ := Option.bind_eq_some_iff.1 h'
  refine ⟨y0, h0, ?_⟩
  cases hz : m.length u.root with
  | none =>
    rw [hz] at h1
    left
    exact ⟨rfl, by simpa using h1.symm⟩
  | some z =>
    rw [hz] at h1
    right
    refine ⟨z, rfl, ?_⟩
    rcases measureLen u.term with ⟨b, hb⟩ | hb
    · rw [hb] at h1
      exact Or.inl ⟨by simpa using h1.symm, b, hb⟩
    · right
      have h2 : (if u.term.belowSlot = true then some y0 else none) = some y := by
        generalize u.term = t at h1 hb ⊢
        split at h1
        · next he => cases he
        · next b _ => exact absurd rfl (hb b)
        · exact h1
      cases hq : u.term.belowSlot with
      | false =>
        rw [hq] at h2
        cases h2
      | true =>
        rw [hq] at h2
        exact ⟨(Option.some.inj h2).symm, rfl, hb⟩

/-- **A referent read agrees**: its value in the state of the reads holds what
the return's frame reads through the reference. -/
theorem selection_agrees {s : State σ} (hs : s.WellFormed = true) {w : SValuation} {S : Bool → Store}
    {f : RelFrame σ.toRelSetting} {m : ReadMap} {R : List ReadUse} (hreq : m.requests = some R)
    {u : ReadUse} (hu : u ∈ R) {a : Bool} (hsel : u.selection = some a) {y : String} (hy : u.mapped m = some y)
    {h : Held} {W : Owned} {target : σ.Ty} (hW : captureContents (S a) h = some W)
    (hmatch : match (generalizing := false) h with
       | .ref _ => typedHeld σ (.owned W) target = true
       | .range b es => es.Nodup ∧ (∀ p ∈ es, b.covers p = true) ∧
          (∀ p ∈ es, ((S a).get? p).isSome = (ownedAt (S a) p).isSome) ∧ (σ.element target).isSome = true ∧
          inTypeRange σ (.owned (.int 64 false (Int.ofNat es.length))) (σ.int 64 false) = true
       | _ => False)
    (hbind : underBinders σ.toRelSetting (fun env =>
        (observePath σ (fun _ => none) (u.term.observation fun t =>
          ((evalInt σ.toRelSetting env t).map ObservationStep.index).getD .missing) [] target (some W)
          (match (generalizing := false) h with | .range .. => true | _ => false)).all
            (fun p => p.support || p.typed) = true) f u.scope)
    (M : Mapped s w S m u.root h target) (entry now : Store) (history : σ.History) :
    ∃ e, (frameOf σ s (evalAll σ w s) entry now history).lookup y = some e ∧
      u.selectionAgrees σ m f (S a) target h e := by
  obtain ⟨range, hr, hc, hi, hlen⟩ := M
  obtain ⟨y0, h0, hcase⟩ := mapped_selection hsel hy
  have hWW : readW S h a = W := by
    unfold readW
    rw [hW]
    rfl
  have hleg : (range = true ∧ LengthOnly m u.root a) ∨
      Holds1 s w y0 W (if range then σ.projectionTy target else target) := by
    have hq : (range = true ∧ LengthOnly m u.root a) ∨ ∃ W', (W' = readW S h a ∨ False) ∧
        Holds1 s w y0 W' (if range then σ.projectionTy target else target) := by
      cases a with
      | true => exact hi y0 h0
      | false => exact hc y0 h0
    rcases hq with hq | ⟨W', h1 | h1, h2⟩
    · exact Or.inl hq
    · rw [h1, hWW] at h2
      exact Or.inr h2
    · cases h1
  cases h with
  | owned _ => cases hmatch
  | ref q =>
    have hno : range = false := by
      cases range with
      | false => rfl
      | true =>
        obtain ⟨_, _, he⟩ := hr.1 rfl
        cases he
    have hlen' : m.length u.root = none := hlen
    have hyy : y = y0 := by
      rcases hcase with ⟨_, h1⟩ | ⟨z, h1, _⟩
      · exact h1
      · rw [hlen'] at h1
        cases h1
    subst hyy
    rw [hno] at hleg
    rcases hleg with ⟨h1, _⟩ | H
    · cases h1
    · obtain ⟨e, h1, h2, h3⟩ := holds1_lookup hs H entry now history
      refine ⟨e, h1, hlen', h3, W, W, ownedAt_get hW, h2, ?_⟩
      exact underBinders_mono (fun env h => ⟨h, rfl⟩) _ _ hbind
  | range b es =>
    have hyes : range = true := hr.2 ⟨b, es, rfl⟩
    obtain ⟨hnd, _, hplaces, hel, _⟩ := hmatch
    have hsome : (m.deref u.root).isSome = true ∨ (m.entryDeref u.root).isSome = true := by
      cases a with
      | true =>
        right
        have h1 : m.entryDeref u.root = some y0 := h0
        rw [h1]
        rfl
      | false =>
        left
        have h1 : m.deref u.root = some y0 := h0
        rw [h1]
        rfl
    obtain ⟨z, hz, Hz⟩ := (show ((m.deref u.root).isSome = true ∨ (m.entryDeref u.root).isSome = true) →
      ∃ z, m.length u.root = some z ∧
        Holds1 s w z (.int 64 false (Int.ofNat es.length)) (σ.int 64 false) from hlen) hsome
    have hzs : (m.length u.root).isSome = true := by
      rw [hz]
      rfl
    rcases hcase with ⟨h1, _⟩ | ⟨z', h1, hcase⟩
    · rw [hz] at h1
      cases h1
    · rw [hz] at h1
      cases h1
      rcases hcase with ⟨rfl, bb, hb⟩ | ⟨rfl, hbelow, hb⟩
      · obtain ⟨e, h1, h2, h3⟩ := holds1_lookup hs Hz entry now history
        refine ⟨e, h1, hnd, hplaces, hel, hzs, ?_⟩
        rw [hb]
        exact ⟨h3, h2⟩
      · rw [hyes] at hleg
        rcases hleg with ⟨_, us, hus, hall⟩ | H
        · rw [requested_eq hreq] at hus
          cases hus
          obtain ⟨bb, h1⟩ := hall u (mem_reqs.2 ⟨hu, rfl, hsel⟩)
          exact absurd h1 (hb bb)
        · cases hW
          obtain ⟨e, h1, h2, h3⟩ := holds1_lookup hs H entry now history
          refine ⟨e, h1, hnd, hplaces, hel, hzs, ?_⟩
          have hB : u.term.belowSlot = true ∧ e.ty = σ.projectionTy target ∧
              ∃ ps : Parts, e.held = .owned (.agg false 0 ps) ∧ ps.length = es.length ∧
                u.sameObservation σ target f (projectRange (S a) es) (.agg false 0 ps) true :=
            ⟨hbelow, h3, projectSlots (S a) es, h2, projectRange_count (S a) es,
              underBinders_mono (fun env h => ⟨h, rfl⟩) _ _ hbind⟩
          split
          · next bb ht => exact absurd ht (hb bb)
          · exact hB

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

/-- What `Stated.checkedValues` asks of each read of a clause it rewrites. -/
theorem checked_reads {m : ReadMap} {c body : Stated} {avoid : List String}
    (h : c.checkedValues σ m avoid = some body) : ∀ u ∈ c.readUses, (u.mapped m).isSome = true ∨
      u.selection = none ∧ m.shadowed u.root = false ∧ (σ.constant u.root).isSome = true := by
  unfold Stated.checkedValues at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, _, _, h2, _⟩ := h
  have hg : (c.readUses.all fun u => (u.mapped m).isSome ||
      (u.selection.isNone && !m.shadowed u.root && (σ.constant u.root).isSome)) = true := by
    cases hq : (c.readUses.all fun u => (u.mapped m).isSome ||
      (u.selection.isNone && !m.shadowed u.root && (σ.constant u.root).isSome)) with
    | true => rfl
    | false =>
      rw [hq] at h2
      simp [guard] at h2
  intro u hu
  have h3 := List.all_eq_true.1 hg u hu
  rw [Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h3
  rcases h3 with h3 | ⟨⟨h3, h4⟩, h5⟩
  · exact Or.inl h3
  · refine Or.inr ⟨Option.isNone_iff_eq_none.1 h3, ?_, h5⟩
    cases hq : m.shadowed u.root with
    | false => rfl
    | true => rw [hq] at h4; cases h4

/-! ## The statement -/

theorem supply_took (v : SValuation) (batch : List (String × Option Held)) : (v.supply batch).took = v.took := rfl

theorem supply_place (v : SValuation) (batch : List (String × Option Held)) : (v.supply batch).place = v.place :=
  rfl

/-- **The reads of a call's continuation agree with the frame of its return**
(`CallReadMapAgrees`), where the transfers keep states well formed. -/
theorem callReadMapAgrees_of (htr : TransfersExtend) : CallReadMapAgrees := by
  intro σ st info a a' v w params result hl hw hf hc hret hargs hres hcb hkeep _
  have Fm := formed_of hf
  obtain ⟨hsame, _, _, _, hsrc, _, hconst⟩ := hret
  obtain ⟨hentry, hplace, htook, _⟩ := hsame
  have hs := reads_wf htr hl hw hf
  obtain ⟨N, hW⟩ := callWritten_wrote hw info Fm.nodes
  have hsub : ∀ n ∈ st.nodes, n ∈ (callWritten σ st info).nodes := by
    obtain ⟨new, he, _⟩ := hW.nodes
    intro n hn
    rw [he]
    exact List.mem_append_right _ hn
  have hlength : st.nodes.length ≤ (callWritten σ st info).nodes.length := by
    obtain ⟨new, he, _⟩ := hW.nodes
    rw [he, List.length_append]
    exact Nat.le_add_left _ _
  obtain ⟨hr1, hr2, hr3, _⟩ := fresh_parts Fm.fresh
  have hrb : (callWritten σ st info).has info.result = false := by
    cases hq : (callWritten σ st info).has info.result with
    | false => rfl
    | true =>
      obtain ⟨n, hn, he⟩ := node_of_has hq
      obtain ⟨new, hnew, hnamed⟩ := hW.nodes
      rw [hnew] at hn
      rcases List.mem_append.1 hn with hn | hn
      · exact absurd (he ▸ (hnamed n hn).prefixed) Fm.own
      · have h1 := has_of_mem hn
        rw [he, hr1] at h1
        cases h1
  have hfree : NameFree (callWritten σ st info) info.result := by
    intro _
    refine ⟨?_, ne_entry_of_made hr3⟩
    rw [hW.aliases]
    exact lookup_none_of_isNone hr2
  have hg0 : Grow (callWritten σ st info) ((callWritten σ st info).addValue info.result .own info.resultTy) :=
    grow_addValue hfree _ _
  have hentryB : ∀ x, (callWritten σ st info).has (entryVerName x) = true → st.has (entryVerName x) = true := by
    intro x hx
    obtain ⟨n, hn, he⟩ := node_of_has hx
    obtain ⟨new, hnew, hnamed⟩ := hW.nodes
    rw [hnew] at hn
    rcases List.mem_append.1 hn with hn | hn
    · exact absurd he (prefixed_ne_entry Fm.site (hnamed n hn).prefixed x)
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
  have hcanon0 : ((callWritten σ st info).addValue info.result .own info.resultTy).canon = st.canon :=
    funext fun y => (addValue_canon _ _ _ _ y).trans (canon_of_aliases hW.aliases y)
  rw [callReadMap_eq hcanon0] at hs ⊢
  obtain ⟨k1, k2, k3, k4, _, _, k7⟩ := refs_grow st info Fm.site (callRefs st info)
    ((callWritten σ st info).addValue info.result .own info.resultTy) (startMap st info)
  have hvalue := fun (w' : SValuation) (S : Bool → Store)
      (C : Around st (callWritten σ st info)
        ((callRefs st info).foldl (refStep st info)
          ((callWritten σ st info).addValue info.result .own info.resultTy, startMap st info)).1 v w' a'.entry S)
      (f : RelFrame σ.toRelSetting) (R : List ReadUse) hR hF hO =>
    refs_value (f := f) (R := R) hl C Fm.site (callRefs st info)
      ((callWritten σ st info).addValue info.result .own info.resultTy) (startMap st info) hnodup hF hg0 hR
      (fun _ _ _ => ⟨rfl, rfl, rfl⟩) (Grow.refl _) hO
  have hin := k7 _ (Grow.refl _) (InputsOf.nil _ _)
  have hr0 : ((callWritten σ st info).addValue info.result .own info.resultTy).has info.result = true := by
    refine has_of_mem (n := ⟨info.result, .val .own, info.resultTy⟩) ?_
    rw [addValue_new_nodes _ _ _ _ hrb]
    exact List.mem_cons_self
  have hrn : (⟨info.result, .val .own, info.resultTy⟩ : SNode σ) ∈
      ((callWritten σ st info).addValue info.result .own info.resultTy).nodes := by
    rw [addValue_new_nodes _ _ _ _ hrb]
    exact List.mem_cons_self
  generalize (callRefs st info).foldl (refStep st info)
    ((callWritten σ st info).addValue info.result .own info.resultTy, startMap st info) = sm
    at hs k1 k2 k3 k4 hvalue hin ⊢
  obtain ⟨s, m⟩ := sm
  dsimp only at hs k1 k2 k3 k4 hvalue hin ⊢
  have hg : Grow (callWritten σ st info) s := hg0.trans k1
  have hwb : (callWritten σ st info).WellFormed = true := wf_written hw hs hg hW
  -- The valuation: the result, and each input the reads add.
  obtain ⟨hrname, hrty, W, hheld, hWt⟩ := hres
  let f := returnFrame σ params result a.store a'.store a'.history
  let batch : List (String × Option Held) := (info.result, some result.held) :: m.batch σ f
  have hbatch : ∀ y, y ≠ info.result → batch.lookup y = (m.batch σ f).lookup y := by
    intro y hy
    show List.lookup y ((info.result, some result.held) :: m.batch σ f) = _
    rw [List.lookup_cons, beq_eq_false_iff_ne.2 hy]
  have hfresh : ∀ n ∈ (callWritten σ st info).nodes, batch.lookup n.name = none := by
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
  have C : Around st (callWritten σ st info) s v (w.supply batch) a'.entry
      (fun b => if b then a.store else a'.store) := by
    refine ⟨hw, hs, hg, hsub, hlength, hW.aliases, hg.kept.names.trans hW.names, hg.kept.known.trans hW.known,
      hcon, htk, hpl, hW.types, ?_, ?_, ?_⟩
    · intro r ver hr
      obtain ⟨p, hp, hagree⟩ := hbefore r ver hr
      refine ⟨p, by rw [hc.2.1]; exact hp, versionOf_of_agreement hl ?_⟩
      rw [hentry]
      exact rootAgreement_grow (w.supply batch) hw hs hsubS (fun x hx => hentryB x (hg.kept.entry x hx))
        (formal?_of_eq (hg.kept.known.trans hW.known) (hg.kept.names.trans hW.names) r) (mem_of_lookup _ hr)
        (rootAgreement_memo hw hst (mem_of_lookup _ hr) hagree)
    · intro r ver hr
      have hr' : s.rootVer r = some ver := by
        unfold State.rootVer at hr ⊢
        rw [hg.kept.roots]
        exact hr
      obtain ⟨p, hp, hagree⟩ := hroots (r, ver) (mem_of_lookup _ hr')
      refine ⟨p, ?_, versionOf_of_agreement hl hagree⟩
      rw [hc.2.1, ← hplace]
      exact hp
    · intro r ver baseTy c hr hty hproj
      obtain ⟨p, _, hagree⟩ := hbefore r ver hr
      exact formal_base hl hw hagree hproj hty
  -- The result's value.
  have hresult : Holds1 s (w.supply batch) info.result W info.resultTy := by
    refine holds1_of_node hs (k1.mem _ hrn) rfl ?_ (inTypeRange_of_typed hl hWt)
    show (w.supply batch).own info.result = _
    rw [hrown, hheld]
  obtain ⟨hnew, hmapped⟩ := hvalue (w.supply batch) _ C f
    (info.returnClauses.flatMap fun p => p.1.readUses) rfl hfacts hown
  -- The state of the reads covers the arrival.
  have hcover : CoversUnder σ s a' (w.supply batch) := by
    refine kept_covers hwb hs hg.mem hg.kept (fun fact hfact => ?_) hcb'
    have htrue : TypeFactHolds s (w.supply batch) fact → FactTrue s a' (w.supply batch) fact := by
      rintro ⟨n, hn, ⟨sv, hk⟩, hcn, hsn⟩
      exact typeFact_true hl hs a' hn hk hcn hsn
    rcases hnew fact hfact with h | h
    · rcases addValue_facts_typed hresult fact h with h | h
      · exact Or.inl h
      · exact Or.inr (htrue h)
    · exact Or.inr (htrue h)
  refine ⟨w.supply batch, hcover, fun n hn => ?_, ?_, ?_, ?_⟩
  · rw [hevalSt]
  · rw [hheld]
    exact hresult.content
  · obtain ⟨e, h1, h2, h3⟩ := holds1_lookup hs hresult a'.entry a'.store a'.history
    exact ⟨e, h1, h2.trans hheld.symm, h3.trans hrty.symm⟩
  · intro c hcm _ avoid body hbody
    refine ⟨rfl, rfl, fun u hu => ?_⟩
    have hok := checked_reads hbody u hu
    have huR : u ∈ info.returnClauses.flatMap fun p => p.1.readUses := List.mem_flatMap.2 ⟨c, hcm, hu⟩
    cases hsel : u.selection with
    | none =>
      refine name_agrees C Fm hargs ⟨hrname, hrty, W, hheld, hWt⟩ hheld hresult k2 k4 hsel ?_ ?_ a'.history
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
      obtain ⟨hav, _⟩ := hsrc s0 tag hcm u hu
      obtain ⟨e, ty, W0, he, hvalid, hty, hW0, hmatch, hbind⟩ := available_selection hsel hav
      -- The referent's parameter is a reference the call passes.
      have hkey : ∃ r, (u.root, r) ∈ info.refs := by
        have hroots : e ∈ result :: params := List.mem_of_find?_eq_some he
        have hname : e.name = u.root := by simpa using List.find?_some he
        have hnowned : ∀ x, e.held ≠ .owned x := by
          intro x hx
          rw [hx] at hmatch
          exact hmatch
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
        have hW1 : captureContents ((fun b : Bool => if b then a.store else a'.store) at0) e.held = some W0 := by
          cases at0 <;> exact hW0
        obtain ⟨e', h4, h5⟩ := selection_agrees (S := fun b : Bool => if b then a.store else a'.store) (target := ty) hs k3 huR
          hsel hy hW1 hmatch hbind M a'.entry a'.store a'.history
        unfold ReadUse.Agrees
        rw [hsel, hy]
        refine ⟨e, ty, e', he, hvalid, hty, h4, ?_⟩
        cases at0 <;> exact h5

end CallReads

/-- **Piece 9b**: `CallReadMapAgrees` from piece 3's `TransfersExtend`. -/
theorem callReadMapAgrees_of (htr : TransfersExtend) : CallReadMapAgrees :=
  CallReads.callReadMapAgrees_of htr

end StateProof
end Kernel
