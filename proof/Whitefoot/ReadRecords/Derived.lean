module

public import Whitefoot.ReadRecords.Core
public import Whitefoot.SyntaxProof.DeliveryBasics
public import Whitefoot.SyntaxProof.DeliveryTrees
public import Whitefoot.TypeProof.BoundaryNames
public import Whitefoot.TypeProof.SourceFormat

/-!
# What a derivation gives a reader

A reader finds a child by its production and a token by the terminal it
satisfies. These lemmas say what it finds in a node of a derivation: which
children and tokens every node of a production has (`needs`), and which it can
have at most (`refsE`, `termsE`). Each is evaluated on the grammar's data for
a named production, so a reader's lemma does not repeat a right-hand side it
only looks into.
-/

@[expose] public section


namespace Kernel.ReadRecords

open DeliveryProof
open L3.SourceRecord (token ItemSyntax)

/-! ## Tokens -/

/-- A formed token that satisfies a terminal. -/
structure Word (t : Tok) (x : Terminal) : Prop where
  shaped : t.shaped = true
  sat : satisfies t x = true

theorem token_of {t : Tok} {x : Terminal} {roles : List Terminal} (h : Word t x) (m : x ∈ roles) :
    token roles t.text = true := by
  have s := h.shaped
  unfold Tok.shaped at s
  unfold token
  split at s
  · rename_i u hu
    rw [hu]
    simp only [Bool.and_eq_true, beq_iff_eq] at s
    simp only [s.2, beq_self_eq_true, Bool.true_and]
    exact List.any_eq_true.mpr ⟨x, m, by rw [satisfies_of_shape_text s.1 s.2]; exact h.sat⟩
  · contradiction

/-- A spelling no formed token of a terminal has. -/
theorem Word.ne {t : Tok} {x : Terminal} (h : Word t x) {s : String} (no : token [x] s = false) : t.text ≠ s := by
  intro e
  have := token_of h (roles := [x]) (by simp)
  rw [e, no] at this
  contradiction

theorem unsat {t : Tok} {x : Terminal} (h : t.shaped = true) {s : String} (e : t.text = s)
    (no : token [x] s = false) : satisfies t x = false := by
  cases hs : satisfies t x with
  | false => rfl
  | true => exact absurd e (Word.ne ⟨h, hs⟩ no)

theorem Word.typeId {t : Tok} (h : Word t .typeid) : Modules.isTypeId t.text = true :=
  L3.typeid_kind (token_of h (by simp))

theorem Word.notTypeId {t : Tok} (h : Word t .ident) : Modules.isTypeId t.text = false :=
  L3.ForwardedTokens.ident_kind (token_of h (by simp))

theorem ident_typeid {t : Tok} (h : satisfies t .ident = true) : satisfies t .typeid = false := by
  simp only [satisfies, Bool.and_eq_true, beq_iff_eq] at h
  simp [satisfies, h.1]

theorem typeid_ident {t : Tok} (h : satisfies t .typeid = true) : satisfies t .ident = false := by
  simp only [satisfies, beq_iff_eq] at h
  simp [satisfies, h]

theorem ident_digits {t : Tok} (h : satisfies t .ident = true) : satisfies t .digits = false := by
  simp only [satisfies, Bool.and_eq_true, beq_iff_eq] at h
  simp [satisfies, h.1]

/-! ## The children of a node -/

mutual
/-- The terminals of a right-hand side. -/
def termsE : Ebnf → List Terminal
  | .term t => [t]
  | .ref _ => []
  | .seq xs => termsL xs
  | .alt xs => termsL xs
  | .opt x => termsE x
  | .star x => termsE x
  | .plus x => termsE x

def termsL : List Ebnf → List Terminal
  | [] => []
  | x :: xs => termsE x ++ termsL xs
end

theorem termsL_mem {t : Terminal} {x : Ebnf} : ∀ {xs : List Ebnf}, x ∈ xs → t ∈ termsE x → t ∈ termsL xs
  | [], hx, _ => by cases hx
  | y :: ys, hx, ht => by
    rw [termsL, List.mem_append]
    rcases List.mem_cons.mp hx with rfl | hx
    · exact .inl ht
    · exact .inr (termsL_mem hx ht)

/-- A child is a token of one of some terminals or a node of one of some
productions, itself derived. -/
def Kid (ts : List Terminal) (qs : List String) (k : Tree) : Prop :=
  (∃ t y, k = .leaf t ∧ y ∈ ts ∧ satisfies t y = true) ∨
    ∃ q ks, k = .node q ks ∧ q ∈ qs ∧ Shapes (.ref q) [k]

theorem Kid.mono {ts us : List Terminal} {qs rs : List String} {k : Tree} (h : Kid ts qs k)
    (a : ∀ t ∈ ts, t ∈ us) (b : ∀ q ∈ qs, q ∈ rs) : Kid us rs k := by
  rcases h with ⟨t, y, e, m, s⟩ | ⟨q, ks, e, m, s⟩
  · exact .inl ⟨t, y, e, a y m, s⟩
  · exact .inr ⟨q, ks, e, b q m, s⟩

theorem kid_of {x : Ebnf} {ns : List Tree} (h : Shapes x ns) : ∀ k ∈ ns, Kid (termsE x) (refsE x) k := by
  induction h with
  | @term y tok hs =>
    intro k hk
    exact .inl ⟨tok, y, List.mem_singleton.mp hk, by simp [termsE], hs⟩
  | @ref q p kids hp hs _ =>
    intro k hk
    rw [List.mem_singleton.mp hk]
    exact .inr ⟨q, kids, rfl, by simp [refsE], .ref hp hs⟩
  | seqNil => intro k hk; cases hk
  | @seqCons y ys a b _ _ iha ihb =>
    intro k hk
    rcases List.mem_append.mp hk with hk | hk
    · exact (iha k hk).mono (fun t ht => by simp [termsE, termsL, ht]) (fun q hq => by simp [refsE, refsL, hq])
    · refine (ihb k hk).mono (fun t ht => ?_) (fun q hq => ?_)
      · rw [termsE] at ht; simp [termsE, termsL, ht]
      · rw [refsE] at hq; simp [refsE, refsL, hq]
  | alt hx _ ih => intro k hk; exact (ih k hk).mono (fun t ht => termsL_mem hx ht) (fun q hq => refsL_mem hx hq)
  | optNone => intro k hk; cases hk
  | optSome _ ih => intro k hk; exact ih k hk
  | starNil => intro k hk; cases hk
  | starCons _ _ iha ihb =>
    intro k hk
    rcases List.mem_append.mp hk with hk | hk
    · exact iha k hk
    · exact ihb k hk
  | plus _ _ iha ihb =>
    intro k hk
    rcases List.mem_append.mp hk with hk | hk
    · exact iha k hk
    · exact ihb k hk

mutual
/-- Whether every derivation of a right-hand side has a token of a terminal
`t` admits or a node of a production `q` admits. -/
def needs (t : Terminal → Bool) (q : String → Bool) : Ebnf → Bool
  | .term y => t y
  | .ref p => q p
  | .seq xs => needsSome t q xs
  | .alt xs => needsAll t q xs
  | .opt _ => false
  | .star _ => false
  | .plus x => needs t q x

def needsSome (t : Terminal → Bool) (q : String → Bool) : List Ebnf → Bool
  | [] => false
  | x :: xs => needs t q x || needsSome t q xs

def needsAll (t : Terminal → Bool) (q : String → Bool) : List Ebnf → Bool
  | [] => true
  | x :: xs => needs t q x && needsAll t q xs
end

theorem needsAll_mem {t : Terminal → Bool} {q : String → Bool} {x : Ebnf} :
    ∀ {xs : List Ebnf}, x ∈ xs → needsAll t q xs = true → needs t q x = true
  | [], hx, _ => by cases hx
  | y :: ys, hx, h => by
    rw [needsAll, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.1
    · exact needsAll_mem hx h.2

theorem needs_kid {t : Terminal → Bool} {q : String → Bool} {x : Ebnf} {ns : List Tree} (h : Shapes x ns) :
    needs t q x = true →
      (∃ tok y, Tree.leaf tok ∈ ns ∧ t y = true ∧ satisfies tok y = true) ∨
      ∃ p ks, Tree.node p ks ∈ ns ∧ q p = true := by
  have wide : ∀ {a c : List Tree}, (∀ k ∈ a, k ∈ c) →
      ((∃ tok y, Tree.leaf tok ∈ a ∧ t y = true ∧ satisfies tok y = true) ∨ ∃ p ks, Tree.node p ks ∈ a ∧ q p = true) →
      ((∃ tok y, Tree.leaf tok ∈ c ∧ t y = true ∧ satisfies tok y = true) ∨ ∃ p ks, Tree.node p ks ∈ c ∧ q p = true) := by
    intro a c sub h
    rcases h with ⟨tok, y, m, r⟩ | ⟨p, ks, m, r⟩
    · exact .inl ⟨tok, y, sub _ m, r⟩
    · exact .inr ⟨p, ks, sub _ m, r⟩
  induction h with
  | @term y tok hs => intro hn; exact .inl ⟨tok, y, by simp, hn, hs⟩
  | @ref p _ kids _ _ _ => intro hn; exact .inr ⟨p, kids, by simp, hn⟩
  | seqNil => intro hn; simp [needs, needsSome] at hn
  | @seqCons y ys a b _ _ iha ihb =>
    intro hn
    rw [needs, needsSome, Bool.or_eq_true] at hn
    rcases hn with hn | hn
    · exact wide (fun k hk => List.mem_append_left _ hk) (iha hn)
    · exact wide (fun k hk => List.mem_append_right _ hk) (ihb (by rw [needs]; exact hn))
  | alt hx _ ih => intro hn; rw [needs] at hn; exact ih (needsAll_mem hx hn)
  | optNone => intro hn; simp [needs] at hn
  | optSome _ _ => intro hn; simp [needs] at hn
  | starNil => intro hn; simp [needs] at hn
  | starCons _ _ _ _ => intro hn; simp [needs] at hn
  | @plus y a b _ _ iha _ =>
    intro hn
    rw [needs] at hn
    exact wide (fun k hk => List.mem_append_left _ hk) (iha hn)

/-- A repetition is its parts one after another. -/
theorem star_parts {x : Ebnf} {ns : List Tree} (h : Shapes (.star x) ns) :
    ∃ ps : List (List Tree), ns = ps.flatten ∧ ∀ p ∈ ps, Shapes x p := by
  generalize he : Ebnf.star x = e at h
  induction h with
  | starNil => exact ⟨[], rfl, fun _ h => by cases h⟩
  | @starCons y a b ha _ _ ihb =>
    cases he
    obtain ⟨ps, rfl, all⟩ := ihb rfl
    refine ⟨a :: ps, by simp, fun p hp => ?_⟩
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ha
    · exact all p hp
  | term => cases he
  | ref => cases he
  | seqNil => cases he
  | seqCons => cases he
  | alt => cases he
  | optNone => cases he
  | optSome => cases he
  | plus => cases he

/-! ## A sequence, part by part -/

theorem seq_term {t : Terminal} {xs : List Ebnf} {ns : List Tree} (h : Shapes (.seq (.term t :: xs)) ns) :
    ∃ tok b, ns = .leaf tok :: b ∧ satisfies tok t = true ∧ Shapes (.seq xs) b := by
  obtain ⟨a, b, rfl, ha, hb⟩ := inv_seqCons h
  obtain ⟨tok, rfl, s⟩ := inv_term ha
  exact ⟨tok, b, rfl, s, hb⟩

theorem seq_ref {q : String} {xs : List Ebnf} {ns : List Tree} (h : Shapes (.seq (.ref q :: xs)) ns) :
    ∃ ks b, ns = .node q ks :: b ∧ Shapes (.seq xs) b := by
  obtain ⟨a, b, rfl, ha, hb⟩ := inv_seqCons h
  obtain ⟨_, ks, rfl, _, _⟩ := inv_ref ha
  exact ⟨ks, b, rfl, hb⟩

theorem seq_opt {x : Ebnf} {xs : List Ebnf} {ns : List Tree} (h : Shapes (.seq (.opt x :: xs)) ns) :
    Shapes (.seq xs) ns ∨ ∃ a b, ns = a ++ b ∧ Shapes x a ∧ Shapes (.seq xs) b := by
  obtain ⟨a, b, rfl, ha, hb⟩ := inv_seqCons h
  rcases inv_opt ha with rfl | ha
  · exact .inl hb
  · exact .inr ⟨a, b, rfl, ha, hb⟩

/-- The tokens among some trees, those of their nodes left out. -/
def toksOf (ks : List Tree) : List Tok :=
  ks.filterMap fun
    | .leaf t => some t
    | .node .. => none

theorem leaves_node (p : String) (ks : List Tree) : leaves (.node p ks) = toksOf ks := rfl

@[simp] theorem toksOf_nil : toksOf [] = [] := rfl
@[simp] theorem toksOf_leaf (t : Tok) (ks : List Tree) : toksOf (.leaf t :: ks) = t :: toksOf ks := rfl
@[simp] theorem toksOf_tree (p : String) (ls ks : List Tree) : toksOf (.node p ls :: ks) = toksOf ks := rfl
@[simp] theorem toksOf_append (a b : List Tree) : toksOf (a ++ b) = toksOf a ++ toksOf b := by
  simp [toksOf]

theorem mem_toksOf {ks : List Tree} {t : Tok} : t ∈ toksOf ks ↔ Tree.leaf t ∈ ks := by
  unfold toksOf
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨k, hk, e⟩
    cases k with
    | leaf u => cases e; exact hk
    | node => cases e
  · intro h
    exact ⟨_, h, rfl⟩

/-! ## Nodes of a derivation -/

/-- A node a derivation gives, over formed tokens. -/
structure Good (n : Tree) : Prop where
  shapes : Shapes (.ref n.prod) [n]
  tokens : ∀ x ∈ n.tokens, x.shaped = true

theorem good_item {n : Tree} (h : ItemSyntax n) : Good n ∧ n.prod = "item" := by
  obtain ⟨s, t⟩ := h
  obtain ⟨p, kids, e, hp, hk⟩ := inv_ref s
  cases e
  exact ⟨⟨.ref hp hk, fun x hx => (t x hx).1⟩, rfl⟩

theorem Good.derived {n : Tree} (h : Good n) :
    ∃ p, production? n.prod = some p ∧ Shapes p.rhs n.kids := by
  obtain ⟨p, kids, e, hp, hs⟩ := inv_ref h.shapes
  have e' : n = .node n.prod kids := by simpa using e
  have hk : n.kids = kids := by rw [e']; rfl
  exact ⟨p, hp, by rw [hk]; exact hs⟩

/-- The children of a node, by the right-hand side of its production. -/
theorem Good.rhs {n : Tree} (h : Good n) {q : String} (hq : n.prod = q) {e : Ebnf} (is : rhsIs q e = true) :
    Shapes e n.kids := by
  obtain ⟨p, hp, hs⟩ := h.derived
  rw [hq] at hp
  rw [← rhs_of is hp]
  exact hs

theorem Good.kid {n k : Tree} (h : Good n) (hk : k ∈ n.kids) (hp : k.prod ≠ "") : Good k := by
  obtain ⟨p, _, hs⟩ := h.derived
  rcases kid_of hs k hk with ⟨t, _, rfl, _⟩ | ⟨q, ks, rfl, _, s⟩
  · exact absurd rfl hp
  · refine ⟨s, fun x hx => h.tokens x ?_⟩
    cases n with
    | leaf => cases hk
    | node _ kids => exact mem_tokensList.mpr ⟨_, hk, hx⟩

theorem Good.leaf {n : Tree} (h : Good n) {t : Tok} (hk : Tree.leaf t ∈ n.kids) : t.shaped = true := by
  apply h.tokens
  cases n with
  | leaf => cases hk
  | node _ kids => exact mem_tokensList.mpr ⟨_, hk, by simp [Tree.tokens]⟩

theorem kid_size {n k : Tree} (hk : k ∈ n.kids) : k.size + 1 ≤ n.size := by
  cases n with
  | leaf => cases hk
  | node p kids =>
    have h : Tree.size k ≤ Tree.sizeList kids := size_le_sizeL hk
    show k.size + 1 ≤ Tree.sizeList kids + 1
    omega

theorem mem_leaves {n : Tree} {t : Tok} : t ∈ leaves n ↔ Tree.leaf t ∈ n.kids := mem_toksOf

/-- A child found by its production. -/
structure Found (n : Tree) (p : String) (k : Tree) : Prop where
  good : Good k
  prod : k.prod = p
  mem : k ∈ n.kids

theorem Found.size {n k : Tree} {p : String} (h : Found n p k) : k.size + 1 ≤ n.size := kid_size h.mem

theorem Good.child {n k : Tree} {p : String} (h : Good n) (hk : child? n p = some k) (hp : p ≠ "" := by decide) :
    Found n p k := by
  have mem := List.mem_of_find?_eq_some hk
  have prod : k.prod = p := by simpa using List.find?_some hk
  exact ⟨h.kid mem (by rw [prod]; exact hp), prod, mem⟩

theorem Good.childIn {n k : Tree} {p : String} (h : Good n) (hk : k ∈ children n p) (hp : p ≠ "" := by decide) :
    Found n p k := by
  obtain ⟨mem, e⟩ := List.mem_filter.mp hk
  have prod : k.prod = p := by simpa using e
  exact ⟨h.kid mem (by rw [prod]; exact hp), prod, mem⟩

theorem Good.word {n : Tree} {t : Tok} {x : Terminal} (h : Good n) (ht : leaf? n x = some t) : Word t x :=
  ⟨h.leaf (mem_leaves.mp (List.mem_of_find?_eq_some ht)), by simpa using List.find?_some ht⟩

theorem Good.wordIn {n : Tree} {t : Tok} {x : Terminal} (h : Good n)
    (ht : t ∈ (leaves n).filter (satisfies · x)) : Word t x := by
  obtain ⟨m, s⟩ := List.mem_filter.mp ht
  exact ⟨h.leaf (mem_leaves.mp m), s⟩

/-! ## What each node of a production has -/

/-- A test of the right-hand side of a named production. -/
def onRhs (q : String) (test : Ebnf → Bool) : Bool := (production? q).any fun p => test p.rhs

theorem onRhs_of {q : String} {test : Ebnf → Bool} (h : onRhs q test = true) {p : Production}
    (hp : production? q = some p) : test p.rhs = true := by
  unfold onRhs at h
  rw [hp] at h
  exact h

theorem Good.has {n : Tree} (h : Good n) {q : String} (hq : n.prod = q) (p : String)
    (t : onRhs q (needs (fun _ => false) (· == p)) = true) : ∃ k, child? n p = some k := by
  obtain ⟨r, hr, hs⟩ := h.derived
  rw [hq] at hr
  rcases needs_kid hs (onRhs_of t hr) with ⟨_, _, _, no, _⟩ | ⟨p', ks, m, e⟩
  · cases no
  · have : (child? n p).isSome = true := List.find?_isSome.mpr ⟨_, m, e⟩
    exact Option.isSome_iff_exists.mp this

theorem Good.hasLeaf {n : Tree} (h : Good n) {q : String} (hq : n.prod = q) (x : Terminal)
    (t : onRhs q (needs (fun y => decide (y = x)) (fun _ => false)) = true) : ∃ k, leaf? n x = some k := by
  obtain ⟨r, hr, hs⟩ := h.derived
  rw [hq] at hr
  rcases needs_kid hs (onRhs_of t hr) with ⟨tok, y, m, e, s⟩ | ⟨_, _, _, no⟩
  · have e := of_decide_eq_true e
    subst e
    have : (leaf? n y).isSome = true := List.find?_isSome.mpr ⟨_, mem_leaves.mpr m, s⟩
    exact Option.isSome_iff_exists.mp this
  · cases no

/-- The productions a node's children can have. -/
theorem Good.among {n k : Tree} (h : Good n) {q : String} (hq : n.prod = q) (hk : k ∈ n.kids) (hp : k.prod ≠ "")
    (l : List String) (t : onRhs q (fun e => (refsE e).all l.contains) = true) : k.prod ∈ l := by
  obtain ⟨r, hr, hs⟩ := h.derived
  rw [hq] at hr
  rcases kid_of hs k hk with ⟨_, _, rfl, _⟩ | ⟨p, ks, rfl, m, _⟩
  · exact absurd rfl hp
  · have mem := List.all_eq_true.mp (onRhs_of t hr) p m
    show p ∈ l
    simpa using mem

theorem Good.lacks {n : Tree} (h : Good n) {q : String} (hq : n.prod = q) (p : String)
    (t : onRhs q (fun e => !(refsE e).contains p) = true) (hp : p ≠ "" := by decide) : child? n p = none := by
  cases hc : child? n p with
  | none => rfl
  | some k =>
    have f := h.child hc hp
    obtain ⟨r, hr, hs⟩ := h.derived
    rw [hq] at hr
    rcases kid_of hs k f.mem with ⟨_, _, rfl, _⟩ | ⟨p', ks, rfl, m, _⟩
    · exact absurd f.prod.symm hp
    · have no := onRhs_of t hr
      rw [show p' = p from f.prod] at m
      simp [m] at no

/-- A spelling that no terminal of a production has. -/
theorem Good.silent {n : Tree} (h : Good n) {q : String} (hq : n.prod = q) (s : String)
    (t : onRhs q (fun e => (termsE e).all fun y => !token [y] s) = true) : writes n s = false := by
  cases hw : writes n s with
  | false => rfl
  | true =>
    obtain ⟨tok, m, e⟩ := List.any_eq_true.mp hw
    obtain ⟨r, hr, hs⟩ := h.derived
    rw [hq] at hr
    rcases kid_of hs _ (mem_leaves.mp m) with ⟨tok', y, eq, my, s'⟩ | ⟨_, _, no, _⟩
    · cases eq
      have no := List.all_eq_true.mp (onRhs_of t hr) y my
      exact absurd (by simpa using e) (Word.ne ⟨h.leaf (mem_leaves.mp m), s'⟩ (by simpa using no))
    · cases no

/-- A node with its children in view. -/
theorem Good.open {n : Tree} (h : Good n) {q : String} (hq : n.prod = q) {e : Ebnf} (is : rhsIs q e = true) :
    ∃ ks, n = .node q ks ∧ Shapes e ks := by
  have s := h.rhs hq is
  cases n with
  | leaf t =>
    obtain ⟨_, _, no, _, _⟩ := inv_ref h.shapes
    cases no
  | node p ks =>
    cases hq
    exact ⟨ks, rfl, s⟩

theorem size_pos' (n : Tree) : 1 ≤ n.size := by
  cases n <;> simp [Tree.size]

end Kernel.ReadRecords
