module

import all Init.Data.String.Defs
public import Whitefoot.SyntaxProof.Shared
public import Whitefoot.SyntaxProof.LoweringNames
public import Std.Data.String.ToNat

/-!
# The proof that the lowering keeps the derivations

Proves `LoweringExact`: a production's derivation trees are the flattenings of
the lowered grammar's trees of it. It takes no other statement as a premise.
`research/investigations/spec-redesign/LEAN-L2.md`, "The pieces of the
proofs", names every piece's statements and premises.
-/

@[expose] public section


namespace Kernel

namespace LoweringProof

/-! ## Names and production lookup -/

theorem clean {p : Production} (hp : p ∈ grammar) :
    isProductionName p.name = true ∧ cleanRefs p.rhs = true := by
  simpa only [Bool.and_eq_true] using List.all_eq_true.mp cleanNames p hp

theorem lookup_mem {m : String} {p : Production} (h : production? m = some p) :
    p ∈ grammar ∧ p.name = m := by
  unfold production? at h
  exact ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

theorem find_prod {p : Production} : ∀ {ps : List Production},
    (ps.map Production.name).Nodup → p ∈ ps → ps.find? (·.name == p.name) = some p
  | [], _, hp => absurd hp List.not_mem_nil
  | q :: qs, nd, hp => by
    rw [List.map_cons, List.nodup_cons] at nd
    rcases List.mem_cons.mp hp with rfl | hp
    · exact List.find?_cons_of_pos (by simp)
    · have h : ¬(q.name == p.name) = true :=
        fun he => nd.1 (List.mem_map.mpr ⟨p, hp, (beq_iff_eq.mp he).symm⟩)
      rw [List.find?_cons_of_neg (p := fun t : Production => t.name == p.name) (a := q) h]
      exact find_prod nd.2 hp

theorem lookup_prod {p : Production} (hp : p ∈ grammar) : production? p.name = some p :=
  find_prod distinctNames hp

theorem decision_not_prod (m : String) (path : List Nat) :
    isProductionName (decisionName m path) = false := by
  have h : '#' ∈ (decisionName m path).toList := by
    simp [decisionName, String.toList_append, show "#".toList = ['#'] by decide]
  rw [isProductionName, List.contains_iff_mem.mpr h] <;> rfl

/-! ## The index of a symbol or rule

An index outside the list cannot equal a member's index. In particular an
unknown reference cannot be read as a rule's left side.
-/

theorem at_index {α : Type} [BEq α] [LawfulBEq α] {x : α} :
    ∀ {l : List α}, x ∈ l → l[listIndex x l]? = some x
  | [], h => absurd h List.not_mem_nil
  | y :: ys, h => by
    rw [listIndex]
    by_cases he : (x == y) = true
    · rw [ite_eq_left he, beq_iff_eq.mp he] <;> rfl
    · rw [ite_eq_right he, List.getElem?_cons_succ]
      exact at_index ((List.mem_cons.mp h).resolve_left (fun hxy => he (beq_iff_eq.mpr hxy)))

theorem missing_index {α : Type} [BEq α] [LawfulBEq α] {x : α} :
    ∀ {l : List α}, x ∉ l → listIndex x l = l.length
  | [], _ => rfl
  | y :: ys, h => by
    have ne : ¬(x == y) = true := fun e => h (List.mem_cons.mpr (.inl (beq_iff_eq.mp e)))
    rw [listIndex, ite_eq_right ne, missing_index (fun hx => h (List.mem_cons_of_mem y hx)),
      List.length_cons]

theorem read_index {α : Type} [BEq α] [LawfulBEq α] {x : α} {l : List α}
    (h : listIndex x l < l.length) : l[listIndex x l]? = some x := by
  apply at_index
  by_cases hm : x ∈ l
  · exact hm
  · rw [missing_index hm] at h
    exact absurd h (Nat.lt_irrefl _)

theorem name_of_index {m n : String} (hm : m ∈ ntNames) (e : ntIndex m = ntIndex n) : m = n := by
  unfold ntIndex at e
  have h := at_index hm
  rw [e] at h
  exact Option.some.inj (h.symm.trans (read_index (List.getElem?_eq_some_iff.mp h).1))

theorem at_terminal {x : Terminal} (h : termIndex x < eofIndex) :
    termsArray.getD (termIndex x) default = x := by
  have hx : grammarTerms[termIndex x]? = some x := read_index (x := x) (l := grammarTerms) h
  unfold termsArray
  rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, hx, Option.getD_some]

theorem lhs_name {r : Rule} (hr : r ∈ bnf) : r.lhs ∈ ntNames := by
  unfold ntNames
  exact List.mem_eraseDups.mpr (List.mem_map.mpr ⟨r, hr, rfl⟩)

def idx : GramSym → ISym
  | .n m => .n (ntIndex m)
  | .t x => .t (termIndex x)

theorem indexed (r : Rule) : indexRule r = (ntIndex r.lhs, r.rhs.map idx) := by
  unfold indexRule
  apply congrArg (Prod.mk (ntIndex r.lhs))
  apply List.map_congr_left
  intro s _
  cases s <;> rfl

theorem rule_index (i : Nat) : ruleAt i = (bnf.map indexRule)[i]?.getD (0, []) := by
  unfold ruleAt iRules
  rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray]

theorem in_range (i : Nat) : i < iRules.size ↔ i < (bnf.map indexRule).length := by
  rw [iRules, List.size_toArray]

theorem rule_at {i : Nat} (hi : i < iRules.size) : ∃ r ∈ bnf,
    ruleAt i = (ntIndex r.lhs, r.rhs.map idx) := by
  have h := (in_range i).mp hi
  obtain ⟨r, hr, e⟩ := List.mem_map.mp (List.getElem_mem h)
  exact ⟨r, hr, by rw [rule_index, List.getElem?_eq_getElem h, Option.getD_some, ← e, indexed]⟩

theorem rule_has_index {r : Rule} (hr : r ∈ bnf) : ∃ i, i < iRules.size ∧
    ruleAt i = (ntIndex r.lhs, r.rhs.map idx) := by
  have hm : indexRule r ∈ bnf.map indexRule := List.mem_map.mpr ⟨r, hr, rfl⟩
  obtain ⟨i, h, e⟩ := List.mem_iff_getElem.mp hm
  exact ⟨i, (in_range i).mpr h, by rw [rule_index, List.getElem?_eq_getElem h, Option.getD_some, e, indexed]⟩

/-- What a rule contributes to the flattened tree at its parent. -/
def wrap (m : String) (ts : List Tree) : List Tree :=
  if isProductionName m then [.node m ts] else ts

theorem flatten_rule {i : Nat} {m : String} (hm : m ∈ ntNames)
    (hi : (ruleAt i).1 = ntIndex m) (ks : List LTree) :
    (LTree.node i ks).flatten = wrap m (LTree.flattenList ks) := by
  have h : ntNames[ntIndex m]? = some m := at_index hm
  have hname : ntArray.getD (ntIndex m) "" = m := by
    unfold ntArray
    rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, h, Option.getD_some]
  have hprod : ntIsProduction.getD (ntIndex m) false = isProductionName m := by
    unfold ntIsProduction ntArray
    rw [List.map_toArray, Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map,
      h, Option.map_some, Option.getD_some]
  rw [LTree.flatten, hi, hname, hprod, wrap]

/-! ## From a derivation to a forest of lowered trees -/

def Built (ss : List GramSym) (ts : List Tree) : Prop :=
  ∃ ks, LTree.wfList ks = true ∧ ks.map LTree.sym = ss.map idx ∧ LTree.flattenList ks = ts

theorem built_nil : Built [] [] :=
  ⟨[], by simp [LTree.wfList], rfl, by simp [LTree.flattenList]⟩

theorem built_one {s : GramSym} {t : LTree} {ts : List Tree}
    (hw : t.wf = true) (hs : t.sym = idx s) (hf : t.flatten = ts) : Built [s] ts := by
  exact ⟨[t], by simp [LTree.wfList, hw], by simp [hs], by simp [LTree.flattenList, hf]⟩

theorem one_tree {s : GramSym} {ts : List Tree} (h : Built [s] ts) :
    ∃ t : LTree, t.wf = true ∧ t.sym = idx s ∧ t.flatten = ts := by
  obtain ⟨ks, hw, hs, hf⟩ := h
  cases ks with
  | nil => simp at hs
  | cons k ks =>
    simp only [List.map_cons, List.map_nil, List.cons.injEq, List.map_eq_nil_iff] at hs
    obtain ⟨hs, rfl⟩ := hs
    exact ⟨k, by simpa [LTree.wfList] using hw, hs, by simpa [LTree.flattenList] using hf⟩

theorem wf_append {a b : List LTree} (ha : LTree.wfList a = true) (hb : LTree.wfList b = true) :
    LTree.wfList (a ++ b) = true := by
  induction a with
  | nil => exact hb
  | cons k ks ih =>
    simp only [LTree.wfList, Bool.and_eq_true] at ha
    simp only [List.cons_append, LTree.wfList, Bool.and_eq_true]
    exact ⟨ha.1, ih ha.2⟩

theorem flatten_append (a b : List LTree) :
    LTree.flattenList (a ++ b) = LTree.flattenList a ++ LTree.flattenList b := by
  induction a with
  | nil => simp [LTree.flattenList]
  | cons k ks ih => simp only [List.cons_append, LTree.flattenList, ih, List.append_assoc]

theorem built_append {xs ys : List GramSym} {a b : List Tree}
    (ha : Built xs a) (hb : Built ys b) : Built (xs ++ ys) (a ++ b) := by
  obtain ⟨ks, hw, hs, hf⟩ := ha
  obtain ⟨ls, hw', hs', hf'⟩ := hb
  exact ⟨ks ++ ls, wf_append hw hw', by rw [List.map_append, hs, hs', List.map_append],
    by rw [flatten_append, hf, hf']⟩

theorem built_node {m : String} {ss : List GramSym} {ts : List Tree}
    (hr : Rule.mk m ss ∈ bnf) (hb : Built ss ts) : Built [.n m] (wrap m ts) := by
  obtain ⟨ks, hw, hs, rfl⟩ := hb
  obtain ⟨i, hi, he⟩ := rule_has_index hr
  have hl : (ruleAt i).1 = ntIndex m := by rw [he]
  refine built_one (t := .node i ks) ?_ ?_ (flatten_rule (lhs_name hr) hl ks)
  · simp only [LTree.wf, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    rw [he]
    exact ⟨⟨hi, hs⟩, hw⟩
  · simp only [LTree.sym, hl, idx]

theorem built_decision {m : String} {q : List Nat} {ss : List GramSym} {ts : List Tree}
    (hr : Rule.mk (decisionName m q) ss ∈ bnf) (hb : Built ss ts) :
    Built [.n (decisionName m q)] ts := by
  have h := built_node hr hb
  rw [wrap, decision_not_prod] at h
  exact h

/-- A fragment has all the rules it emits. Its terminals occur in the
enclosing right-hand side, even when the fragment emits no rule of its own. -/
def Known (ss : List GramSym) : Prop := ∀ x, GramSym.t x ∈ ss → x ∈ grammarTerms

def Available (a : List GramSym × List Rule) : Prop := Known a.1 ∧ a.2 ⊆ bnf

theorem known_rhs {m : String} {ss : List GramSym} (h : Rule.mk m ss ∈ bnf) : Known ss := by
  intro x hx
  unfold grammarTerms
  exact List.mem_eraseDups.mpr (List.mem_flatMap.mpr
    ⟨_, h, List.mem_filterMap.mpr ⟨.t x, hx, rfl⟩⟩)

theorem main_rule {p : Production} (hp : p ∈ grammar) :
    Rule.mk p.name (lowerE p.name [] p.rhs).1 ∈ bnf ∧ Available (lowerE p.name [] p.rhs) := by
  have h : lowerProduction p ⊆ bnf :=
    fun {_} hr => List.mem_flatMap.mpr ⟨p, hp, hr⟩
  have hr : Rule.mk p.name (lowerE p.name [] p.rhs).1 ∈ bnf :=
    h (by rw [lowerProduction]; exact List.mem_cons_self)
  exact ⟨hr, known_rhs hr, fun {_} hx => h (by rw [lowerProduction]; exact List.mem_cons_of_mem _ hx)⟩

/-- The symbols and the emitted rules of one arm both come from the same
child position, even if two children have identical EBNF. -/
theorem alt_child (m : String) (q : List Nat) {x : Ebnf} :
    ∀ (i : Nat) {xs : List Ebnf}, x ∈ xs → ∃ j,
      (lowerE m (q ++ [j]) x).1 ∈ (lowerAlts m q i xs).1 ∧
      (lowerE m (q ++ [j]) x).2 ⊆ (lowerAlts m q i xs).2
  | _, [], h => absurd h List.not_mem_nil
  | i, y :: ys, h => by
    rw [lowerAlts]
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨i, List.mem_cons_self, fun {_} hr => List.mem_append_left _ hr⟩
    · obtain ⟨j, hj, hs⟩ := alt_child m q (i + 1) h
      exact ⟨j, List.mem_cons_of_mem _ hj, fun {_} hr => List.mem_append_right _ (hs hr)⟩

/-- The tail of a sequence starts at its next child index. -/
def fragment (m : String) (q : List Nat) (i : Nat) : Ebnf → List GramSym × List Rule
  | .seq xs => lowerSeq m q i xs
  | e => lowerE m q e

def Builds (e : Ebnf) (ts : List Tree) : Prop :=
  ∀ m q i, Available (fragment m q i e) → Built (fragment m q i e).1 ts

theorem builds_here {e : Ebnf} {ts : List Tree} (h : Builds e ts) (m : String) (q : List Nat) :
    Available (lowerE m q e) → Built (lowerE m q e).1 ts := by
  have eq : fragment m q 0 e = lowerE m q e := by cases e <;> simp only [fragment, lowerE]
  simpa only [eq] using h m q 0

theorem known_nt (m : String) : Known [.n m] := by
  intro x hx
  simp at hx

theorem build_ref {m : String} {p : Production} {ts : List Tree}
    (hp : production? m = some p) (h : Builds p.rhs ts) : Built [.n m] [.node m ts] := by
  obtain ⟨hm, rfl⟩ := lookup_mem hp
  obtain ⟨hr, ha⟩ := main_rule hm
  have hb := built_node hr (builds_here h p.name [] ha)
  rwa [wrap, ite_eq_left (clean hm).1] at hb

/-- Both a star and the tail of a plus emit the same pair of rules. The
first occurrence in a plus goes straight into the enclosing sequence. -/
theorem build_more {x : Ebnf} {a b : List Tree} (hx : Builds x a) (ht : Builds (.star x) b)
    (m : String) (q : List Nat) (ha : Available (lowerE m q (.star x))) :
    Built ((lowerE m (q ++ [0]) x).1 ++ [.n (decisionName m q)]) (a ++ b) := by
  have hr := ha.2
  rw [lowerE] at hr
  have hc : Rule.mk (decisionName m q) ((lowerE m (q ++ [0]) x).1 ++ [.n (decisionName m q)]) ∈ bnf :=
    hr (List.mem_append_right _ List.mem_cons_self)
  refine built_append (builds_here hx m (q ++ [0]) ⟨?_, ?_⟩) ?_
  · exact fun t h => known_rhs hc t (List.mem_append_left _ h)
  · exact fun {_} h => hr (List.mem_append_left _ h)
  · have tail := builds_here ht m q ha
    rw [lowerE] at tail
    exact tail

theorem build_shapes {e : Ebnf} {ts : List Tree} (h : Shapes e ts) : Builds e ts := by
  induction h with
  | @term x tok hs =>
    intro m q i ha
    simp only [fragment, lowerE] at ha ⊢
    have hx := ha.1 x List.mem_cons_self
    have hi : termIndex x < eofIndex := (List.getElem?_eq_some_iff.mp (at_index hx)).1
    refine built_one (t := .leaf (termIndex x) tok) ?_ ?_ ?_
    · simp only [LTree.wf, Bool.and_eq_true, decide_eq_true_eq, at_terminal hi]
      exact ⟨hi, hs⟩
    · simp only [LTree.sym, idx]
    · simp only [LTree.flatten]
  | ref hp _ ih =>
    intro m q i _
    simp only [fragment, lowerE]
    exact build_ref hp ih
  | seqNil =>
    intro m q i _
    simp only [fragment, lowerSeq]
    exact built_nil
  | seqCons _ _ ih ihs =>
    intro m q i ha
    simp only [fragment, lowerSeq] at ha ⊢
    have next := ihs m q (i + 1)
    simp only [fragment] at next
    exact built_append (builds_here ih m (q ++ [i]) ⟨fun t h => ha.1 t (List.mem_append_left _ h),
      fun {_} h => ha.2 (List.mem_append_left _ h)⟩)
      (next ⟨fun t h => ha.1 t (List.mem_append_right _ h), fun {_} h => ha.2 (List.mem_append_right _ h)⟩)
  | @alt x xs a hm _ ih =>
    intro m q i ha
    simp only [fragment, lowerE] at ha ⊢
    obtain ⟨j, hj, hs⟩ := alt_child m q 0 hm
    have hr : Rule.mk (decisionName m q) (lowerE m (q ++ [j]) x).1 ∈ bnf :=
      ha.2 (List.mem_append_right _ (List.mem_map.mpr ⟨_, hj, rfl⟩))
    exact built_decision hr (builds_here ih m (q ++ [j])
      ⟨known_rhs hr, fun {_} h => ha.2 (List.mem_append_left _ (hs h))⟩)
  | optNone | starNil =>
    intro m q i ha
    simp only [fragment, lowerE] at ha ⊢
    exact built_decision (ha.2 (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))) built_nil
  | @optSome x a _ ih =>
    intro m q i ha
    simp only [fragment, lowerE] at ha ⊢
    have hr : Rule.mk (decisionName m q) (lowerE m (q ++ [0]) x).1 ∈ bnf :=
      ha.2 (List.mem_append_right _ List.mem_cons_self)
    exact built_decision hr (builds_here ih m (q ++ [0])
      ⟨known_rhs hr, fun {_} h => ha.2 (List.mem_append_left _ h)⟩)
  | starCons _ _ ih iht =>
    intro m q i ha
    simp only [fragment] at ha ⊢
    have hb := build_more ih iht m q ha
    rw [lowerE] at ha ⊢
    exact built_decision (ha.2 (List.mem_append_right _ List.mem_cons_self)) hb
  | @plus x a b _ _ ih iht =>
    intro m q i ha
    have hs : Available (lowerE m q (.star x)) := by
      simp only [fragment, lowerE] at ha ⊢
      exact ⟨known_nt _, ha.2⟩
    simp only [fragment, lowerE]
    exact build_more ih iht m q hs

theorem to_lowered {m : String} {t : Tree} (h : Shapes (.ref m) [t]) :
    ∃ lt : LTree, lt.wf = true ∧ lt.sym = .n (ntIndex m) ∧ lt.flatten = [t] := by
  have hb := builds_here (build_shapes h) m []
  rw [lowerE] at hb
  exact one_tree (s := .n m) (hb ⟨known_nt m, by simp⟩)

/-! ## A decision's place in the source grammar

Split first at the production separator, then at the dots between child
indices. Appending one dot to a nonempty path gives the same form at
every step, including the last index.
-/

theorem split_field {c : Char} {u v : List Char} :
    ∀ {a b : List Char}, c ∉ a → c ∉ b → a ++ c :: u = b ++ c :: v → a = b ∧ u = v
  | [], [], _, _, h => ⟨rfl, (List.cons.inj h).2⟩
  | [], _ :: _, _, hb, h =>
    absurd (List.mem_cons.mpr (.inl (List.cons.inj h).1)) hb
  | _ :: _, [], ha, _, h =>
    absurd (List.mem_cons.mpr (.inl (List.cons.inj h).1.symm)) ha
  | x :: xs, y :: ys, ha, hb, h => by
    simp only [List.mem_cons, not_or] at ha hb
    obtain ⟨e, he⟩ := List.cons.inj h
    obtain ⟨rfl, rfl⟩ := split_field ha.2 hb.2 he
    exact ⟨by rw [e], rfl⟩

theorem no_dot (n : Nat) : '.' ∉ n.repr.toList := by
  rw [Nat.toList_repr]
  intro h
  have hd : '.'.isDigit = true := Nat.isDigit_of_mem_toDigits (by decide) (by decide) h
  exact absurd hd (by decide)

def dotted : List Nat → List Char
  | [] => []
  | i :: q => i.repr.toList ++ '.' :: dotted q

theorem dotted_cons (i : Nat) (q : List Nat) :
    dotted (i :: q) = (".".intercalate ((i :: q).map toString)).toList ++ ['.'] := by
  induction q generalizing i with
  | nil => simp only [dotted, List.map_cons, List.map_nil, String.intercalate_singleton] <;> rfl
  | cons j q ih =>
    rw [dotted, ih j]
    simp only [List.map_cons, String.intercalate_cons_cons, String.toList_append,
      show ".".toList = ['.'] by decide, List.append_assoc, List.cons_append, List.nil_append] <;> rfl

theorem dotted_inj : ∀ {q r : List Nat}, dotted q = dotted r → q = r
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [dotted] at h
  | _ :: _, [], h => by simp [dotted] at h
  | i :: q, j :: r, h => by
    rw [dotted, dotted] at h
    obtain ⟨hn, ht⟩ := split_field (no_dot i) (no_dot j) h
    have hij : i = j := Nat.repr_inj.mp (String.toList_injective hn)
    rw [hij, dotted_inj ht]

theorem dotted_ne_dot (i : Nat) (q : List Nat) : dotted (i :: q) ≠ ['.'] := by
  intro h
  rw [dotted] at h
  have he := split_field (b := []) (v := []) (no_dot i) List.not_mem_nil h
  have hempty : i.repr = "" := String.toList_injective he.1
  exact Nat.repr_ne_empty hempty

theorem path_inj {q r : List Nat}
    (h : (".".intercalate (q.map toString)).toList = (".".intercalate (r.map toString)).toList) :
    q = r := by
  cases q with
  | nil =>
    cases r with
    | nil => rfl
    | cons j r => exact absurd (by rw [dotted_cons, ← h] <;> rfl) (dotted_ne_dot j r)
  | cons i q =>
    cases r with
    | nil => exact absurd (by rw [dotted_cons, h] <;> rfl) (dotted_ne_dot i q)
    | cons j r => exact dotted_inj (by rw [dotted_cons, dotted_cons, h])

theorem no_hash {p : Production} (hp : p ∈ grammar) : '#' ∉ p.name.toList := by
  intro h
  have hc := (clean hp).1
  rw [isProductionName, List.contains_iff_mem.mpr h] at hc
  cases hc

theorem decision_inj {p p' : Production} {q q' : List Nat}
    (hp : p ∈ grammar) (hp' : p' ∈ grammar)
    (h : decisionName p.name q = decisionName p'.name q') : p = p' ∧ q = q' := by
  have he := congrArg String.toList h
  simp only [decisionName, String.toList_append, show "#".toList = ['#'] by decide,
    List.append_assoc, List.cons_append, List.nil_append] at he
  obtain ⟨hn, hq⟩ := split_field (no_hash hp) (no_hash hp') he
  have hn' : p.name = p'.name := String.toList_injective hn
  have hl := lookup_prod hp
  rw [hn', lookup_prod hp'] at hl
  exact ⟨(Option.some.inj hl).symm, path_inj hq⟩

def children : Ebnf → List Ebnf
  | .term _ | .ref _ => []
  | .seq xs | .alt xs => xs
  | .opt x | .star x | .plus x => [x]

def descend : List Nat → Ebnf → Option Ebnf
  | [], x => some x
  | i :: q, x => (children x)[i]?.bind (descend q)

def At (p : Production) (q : List Nat) (x : Ebnf) : Prop :=
  p ∈ grammar ∧ descend q p.rhs = some x

theorem descend_snoc (i : Nat) : ∀ (q : List Nat) (e : Ebnf),
    descend (q ++ [i]) e = (descend q e).bind (fun x => (children x)[i]?)
  | [], e => by
    simp only [List.nil_append, descend, Option.bind_some]
    cases (children e)[i]? <;> rfl
  | j :: q, e => by
    simp only [List.cons_append, descend]
    cases (children e)[j]? with
    | none => rfl
    | some y => exact descend_snoc i q y

theorem at_child {p : Production} {q : List Nat} {x y : Ebnf} {i : Nat}
    (h : At p q x) (hc : (children x)[i]? = some y) : At p (q ++ [i]) y := by
  refine ⟨h.1, ?_⟩
  rw [descend_snoc, h.2]
  exact hc

/-- Child positions of the remaining suffix of a sequence or choice. -/
def Slots (p : Production) (q : List Nat) (i : Nat) (xs : List Ebnf) : Prop :=
  ∀ j x, xs[j]? = some x → At p (q ++ [i + j]) x

theorem slots {p : Production} {q : List Nat} {x : Ebnf} (h : At p q x) :
    Slots p q 0 (children x) := by
  intro j y hy
  rw [Nat.zero_add]
  exact at_child h hy

theorem slots_cons {p : Production} {q : List Nat} {i : Nat} {x : Ebnf} {xs : List Ebnf}
    (h : Slots p q i (x :: xs)) : At p (q ++ [i]) x ∧ Slots p q (i + 1) xs := by
  refine ⟨h 0 x rfl, ?_⟩
  intro j y hy
  rw [Nat.add_assoc, Nat.add_comm 1 j]
  exact h (j + 1) y hy

/-- A plus already emitted its first copy. Its decision derives the tail. -/
def body : Ebnf → Ebnf
  | .plus x => .star x
  | x => x

/-! ## Reading a lowered tree

Each symbol contributes a list of source trees. For a nonterminal the
reading must hold at every use of its name. The rule proofs below show
that a decision can only be used at its own place.
-/

def Reads : GramSym → List Tree → Prop
  | .t x, ts => Shapes (.term x) ts
  | .n m, ts =>
    (isProductionName m = true → Shapes (.ref m) ts) ∧
    ∀ p q x, At p q x → decisionName p.name q = m → Shapes (body x) ts

inductive Forest : List GramSym → List Tree → Prop
  | nil : Forest [] []
  | cons {s : GramSym} {ss : List GramSym} {a b : List Tree} :
      Reads s a → Forest ss b → Forest (s :: ss) (a ++ b)

theorem single_read {s : GramSym} {ts : List Tree} (h : Forest [s] ts) : Reads s ts := by
  cases h with
  | cons ha hb =>
    cases hb
    rw [List.append_nil]
    exact ha

theorem split_forest {xs ys : List GramSym} {ts : List Tree} (h : Forest (xs ++ ys) ts) :
    ∃ a b, ts = a ++ b ∧ Forest xs a ∧ Forest ys b := by
  induction xs generalizing ts with
  | nil => exact ⟨[], ts, rfl, .nil, h⟩
  | cons x xs ih =>
    rw [List.cons_append] at h
    cases h with
    | @cons _ _ a b ha hb =>
      obtain ⟨c, d, rfl, hc, hd⟩ := ih hb
      exact ⟨a ++ c, d, (List.append_assoc a c d).symm, .cons ha hc, hd⟩

def SoundRule (r : Rule) : Prop :=
  ∀ ts, Forest r.rhs ts → Reads (.n r.lhs) (wrap r.lhs ts)

def SoundRules (rs : List Rule) : Prop := ∀ r ∈ rs, SoundRule r

mutual
theorem read_tree (rules : SoundRules bnf) : ∀ (lt : LTree) (s : GramSym),
    lt.wf = true → lt.sym = idx s → Reads s lt.flatten
  | .leaf i tok, .n _, _, hs => by simp [LTree.sym, idx] at hs
  | .leaf i tok, .t x, hw, hs => by
    simp only [LTree.sym, idx, ISym.t.injEq] at hs
    subst i
    simp only [LTree.wf, Bool.and_eq_true, decide_eq_true_eq] at hw
    rw [LTree.flatten, Reads]
    exact .term (by rw [← at_terminal hw.1]; exact hw.2)
  | .node i ks, .t _, _, hs => by simp [LTree.sym, idx] at hs
  | .node i ks, .n m, hw, hs => by
    simp only [LTree.wf, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hw
    obtain ⟨r, hr, hi⟩ := rule_at hw.1.1
    have hl : (ruleAt i).1 = ntIndex r.lhs := by rw [hi]
    simp only [LTree.sym, hl, idx, ISym.n.injEq] at hs
    rw [← name_of_index (lhs_name hr) hs, flatten_rule (lhs_name hr) hl]
    apply rules r hr
    apply read_forest rules ks r.rhs hw.2
    rw [hw.1.2, hi]

theorem read_forest (rules : SoundRules bnf) : ∀ (ks : List LTree) (ss : List GramSym),
    LTree.wfList ks = true → ks.map LTree.sym = ss.map idx → Forest ss (LTree.flattenList ks)
  | [], [], _, _ => by rw [LTree.flattenList]; exact .nil
  | [], _ :: _, _, hs => by simp at hs
  | _ :: _, [], _, hs => by simp at hs
  | k :: ks, s :: ss, hw, hs => by
    simp only [LTree.wfList, Bool.and_eq_true] at hw
    simp only [List.map_cons, List.cons.injEq] at hs
    rw [LTree.flattenList]
    exact .cons (read_tree rules k s hw.1 hs.1) (read_forest rules ks ss hw.2 hs.2)
end

/-! ## Every emitted rule preserves the source reading

Prove two facts together for each EBNF expression. Its contribution to
the enclosing sequence reads as the expression, and each rule it emits
preserves the reading of its own left side. For a choice the contribution
of each arm is kept separate until the decision rules are formed.
-/

def Yields (x : Ebnf) (ss : List GramSym) : Prop := ∀ ts, Forest ss ts → Shapes x ts

def Valid (x : Ebnf) (a : List GramSym × List Rule) : Prop :=
  Yields x a.1 ∧ SoundRules a.2

def Arms (xs : List Ebnf) (a : List (List GramSym) × List Rule) : Prop :=
  (∀ ss ∈ a.1, ∃ x ∈ xs, Yields x ss) ∧ SoundRules a.2

theorem no_rules : SoundRules [] := fun _ h => absurd h List.not_mem_nil

theorem join_rules {rs us : List Rule} (h : SoundRules rs) (k : SoundRules us) :
    SoundRules (rs ++ us) := by
  intro r hr
  exact (List.mem_append.mp hr).elim (h r) (k r)

theorem read_decision {p : Production} {q : List Nat} {x : Ebnf} (loc : At p q x) :
    Yields (body x) [.n (decisionName p.name q)] := by
  intro ts hf
  have h := single_read hf
  rw [Reads] at h
  exact h.2 p q x loc rfl

theorem sound_arm {p : Production} {q : List Nat} {x : Ebnf} {ss : List GramSym}
    (loc : At p q x) (hy : Yields (body x) ss) :
    SoundRule ⟨decisionName p.name q, ss⟩ := by
  intro ts hf
  have hw : wrap (decisionName p.name q) ts = ts := by rw [wrap, decision_not_prod] <;> rfl
  change Reads (.n (decisionName p.name q)) (wrap (decisionName p.name q) ts)
  rw [hw, Reads]
  constructor
  · intro hc
    rw [decision_not_prod] at hc
    cases hc
  · intro p' q' y loc' he
    obtain ⟨hp, hq⟩ := decision_inj loc'.1 loc.1 he
    subst p' q'
    have ey := Option.some.inj (loc'.2.symm.trans loc.2)
    rw [ey]
    exact hy ts hf

theorem two_arms {p : Production} {q : List Nat} {x : Ebnf} {ss : List GramSym}
    (loc : At p q x) (hy : Yields (body x) ss) (exit : Shapes (body x) []) :
    SoundRules [⟨decisionName p.name q, ss⟩, ⟨decisionName p.name q, []⟩] := by
  intro r hr
  rcases List.mem_cons.mp hr with rfl | hr
  · exact sound_arm loc hy
  · rw [List.mem_singleton.mp hr]
    apply sound_arm loc
    intro ts hf
    cases hf
    exact exit

theorem seq_valid {x : Ebnf} {xs : List Ebnf} {a b : List GramSym × List Rule}
    (hx : Valid x a) (ht : Valid (.seq xs) b) :
    Valid (.seq (x :: xs)) (a.1 ++ b.1, a.2 ++ b.2) := by
  refine ⟨?_, join_rules hx.2 ht.2⟩
  intro ts hf
  obtain ⟨u, v, rfl, hu, hv⟩ := split_forest (xs := a.1) (ys := b.1) hf
  exact .seqCons (hx.1 u hu) (ht.1 v hv)

theorem arms_cons {x : Ebnf} {xs : List Ebnf} {a : List GramSym × List Rule}
    {b : List (List GramSym) × List Rule} (hx : Valid x a) (ht : Arms xs b) :
    Arms (x :: xs) (a.1 :: b.1, a.2 ++ b.2) := by
  refine ⟨?_, join_rules hx.2 ht.2⟩
  intro ss hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact ⟨x, List.mem_cons_self, hx.1⟩
  · obtain ⟨y, hy, h⟩ := ht.1 ss hs
    exact ⟨y, List.mem_cons_of_mem _ hy, h⟩

theorem alt_valid {p : Production} {q : List Nat} {xs : List Ebnf}
    {a : List (List GramSym) × List Rule} (loc : At p q (.alt xs)) (h : Arms xs a) :
    Valid (.alt xs) ([.n (decisionName p.name q)],
      a.2 ++ a.1.map (fun ss => ⟨decisionName p.name q, ss⟩)) := by
  refine ⟨read_decision loc, join_rules h.2 ?_⟩
  intro r hr
  obtain ⟨ss, hs, rfl⟩ := List.mem_map.mp hr
  obtain ⟨y, hy, hbody⟩ := h.1 ss hs
  exact sound_arm loc (fun ts hf => Shapes.alt hy (hbody ts hf))

theorem opt_valid {p : Production} {q : List Nat} {x : Ebnf} {a : List GramSym × List Rule}
    (loc : At p q (.opt x)) (h : Valid x a) :
    Valid (.opt x) ([.n (decisionName p.name q)],
      a.2 ++ [⟨decisionName p.name q, a.1⟩, ⟨decisionName p.name q, []⟩]) :=
  ⟨read_decision loc, join_rules h.2 (two_arms loc (fun ts hf => Shapes.optSome (h.1 ts hf)) .optNone)⟩

/-- The consuming arm of either repetition has exactly the reading of
one or more occurrences. This also gives the parent sequence of a plus. -/
theorem repeat_valid {p : Production} {q : List Nat} {e x : Ebnf} {a : List GramSym × List Rule}
    (loc : At p q e) (he : body e = .star x) (h : Valid x a) :
    Valid (.plus x) (a.1 ++ [.n (decisionName p.name q)],
      a.2 ++ [⟨decisionName p.name q, a.1 ++ [.n (decisionName p.name q)]⟩,
              ⟨decisionName p.name q, []⟩]) := by
  have tail := read_decision loc
  rw [he] at tail
  have more : Yields (.plus x) (a.1 ++ [.n (decisionName p.name q)]) := by
    intro ts hf
    obtain ⟨u, v, rfl, hu, hv⟩ := split_forest hf
    exact .plus (h.1 u hu) (tail v hv)
  refine ⟨more, join_rules h.2 (two_arms loc ?_ ?_)⟩
  · rw [he]
    intro ts hf
    cases more ts hf with
    | plus hu hv => exact .starCons hu hv
  · rw [he]
    exact .starNil

mutual
theorem valid_expr (p : Production) : ∀ (q : List Nat) (x : Ebnf),
    At p q x → cleanRefs x = true → Valid x (lowerE p.name q x)
  | _, .term t, _, _ => by
    rw [lowerE]
    exact ⟨fun _ hf => single_read (s := .t t) hf, no_rules⟩
  | _, .ref m, _, hc => by
    rw [lowerE]
    refine ⟨?_, no_rules⟩
    intro ts hf
    have h := single_read (s := .n m) hf
    rw [Reads] at h
    exact h.1 hc
  | q, .seq xs, loc, hc => by
    rw [lowerE]
    exact valid_seq p q 0 xs (slots loc) hc
  | q, .alt xs, loc, hc => by
    rw [lowerE]
    exact alt_valid loc (valid_alts p q 0 xs (slots loc) hc)
  | q, .opt x, loc, hc => by
    rw [lowerE]
    exact opt_valid loc (valid_expr p (q ++ [0]) x (at_child loc rfl) hc)
  | q, .star x, loc, hc => by
    rw [lowerE]
    have h := valid_expr p (q ++ [0]) x (at_child loc rfl) hc
    exact ⟨read_decision loc, (repeat_valid loc rfl h).2⟩
  | q, .plus x, loc, hc => by
    rw [lowerE]
    exact repeat_valid loc rfl (valid_expr p (q ++ [0]) x (at_child loc rfl) hc)

theorem valid_seq (p : Production) : ∀ (q : List Nat) (i : Nat) (xs : List Ebnf),
    Slots p q i xs → cleanList xs = true → Valid (.seq xs) (lowerSeq p.name q i xs)
  | _, _, [], _, _ => by
    rw [lowerSeq]
    refine ⟨?_, no_rules⟩
    intro ts hf
    cases hf
    exact .seqNil
  | q, i, x :: xs, loc, hc => by
    simp only [cleanList, Bool.and_eq_true] at hc
    rw [lowerSeq]
    obtain ⟨hx, ht⟩ := slots_cons loc
    exact seq_valid (valid_expr p (q ++ [i]) x hx hc.1) (valid_seq p q (i + 1) xs ht hc.2)

theorem valid_alts (p : Production) : ∀ (q : List Nat) (i : Nat) (xs : List Ebnf),
    Slots p q i xs → cleanList xs = true → Arms xs (lowerAlts p.name q i xs)
  | _, _, [], _, _ => by
    rw [lowerAlts]
    exact ⟨fun _ h => absurd h List.not_mem_nil, no_rules⟩
  | q, i, x :: xs, loc, hc => by
    simp only [cleanList, Bool.and_eq_true] at hc
    rw [lowerAlts]
    obtain ⟨hx, ht⟩ := slots_cons loc
    exact arms_cons (valid_expr p (q ++ [i]) x hx hc.1) (valid_alts p q (i + 1) xs ht hc.2)
end

theorem sound_bnf : SoundRules bnf := by
  intro r hr
  unfold bnf at hr
  obtain ⟨p, hp, hr⟩ := List.mem_flatMap.mp hr
  obtain ⟨hn, hc⟩ := clean hp
  have hv := valid_expr p [] p.rhs ⟨hp, rfl⟩ hc
  rw [lowerProduction] at hr
  rcases List.mem_cons.mp hr with rfl | hr
  · intro ts hf
    change Reads (.n p.name) (wrap p.name ts)
    rw [wrap, ite_eq_left hn, Reads]
    refine ⟨fun _ => .ref (lookup_prod hp) (hv.1 ts hf), ?_⟩
    intro p' q x _ he
    rw [← he, decision_not_prod] at hn
    cases hn
  · exact hv.2 r hr

end LoweringProof

open LoweringProof in
theorem loweringExact : LoweringExact := by
  intro m p t hp
  refine ⟨to_lowered, ?_⟩
  rintro ⟨lt, hw, hs, hf⟩
  have h := read_tree sound_bnf lt (.n m) hw hs
  rw [hf, Reads] at h
  obtain ⟨hm, rfl⟩ := lookup_mem hp
  exact h.1 (clean hm).1

end Kernel
