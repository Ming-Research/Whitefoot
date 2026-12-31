module

public import Whitefoot.SyntaxProof.Shared

/-!
# What the proof that rendering and judgment are inverse reads of trees

The lemmas `RenderInverse.lean` reads of derivation trees, their renderings
and their judgments: a token's range changes no judgment and no rendering
(so two canonical records of one erased tree are one byte sequence,
`canonical_unique`), every top-level item and graph row leads with a leaf,
the shapes of `program`, `graph_file` and `graph_segment`, and what a
derived record's judgment says of its segments; and the byte views of a
rendering that `RenderInverseLayout.lean` and `RenderInverseChunks.lean`
prove facts of.
-/

@[expose] public section


namespace Kernel

namespace RenderInv

/-! ## A token's range changes no judgment -/

theorem eraseList_eq : ∀ ns : List Tree, Tree.eraseList ns = ns.map Tree.erase
  | [] => by simp [Tree.eraseList]
  | n :: ns => by
    rw [Tree.eraseList, eraseList_eq ns]
    rfl

theorem eraseList_append (a b : List Tree) :
    Tree.eraseList (a ++ b) = Tree.eraseList a ++ Tree.eraseList b := by
  rw [eraseList_eq, eraseList_eq, eraseList_eq, List.map_append]

theorem eraseList_single (n : Tree) : Tree.eraseList [n] = [Tree.erase n] := by
  rw [eraseList_eq]
  rfl

mutual
theorem tokens_erase : ∀ n : Tree, (Tree.erase n).tokens = n.tokens.map eraseTok
  | .leaf t => by simp [Tree.erase, Tree.tokens, eraseTok]
  | .node p kids => by
    simp only [Tree.erase, Tree.tokens]
    exact tokensList_erase kids

theorem tokensList_erase : ∀ ns : List Tree,
    Tree.tokensList (Tree.eraseList ns) = (Tree.tokensList ns).map eraseTok
  | [] => by simp [Tree.eraseList, Tree.tokensList]
  | n :: ns => by
    simp only [Tree.eraseList, Tree.tokensList, List.map_append, tokens_erase n, tokensList_erase ns]
end

theorem eraseTok_shiftTok (d : Nat) (t : Tok) : eraseTok (shiftTok d t) = eraseTok t := rfl

theorem map_eraseTok_shift (d : Nat) (ts : List Tok) :
    (ts.map (shiftTok d)).map eraseTok = ts.map eraseTok := by
  rw [List.map_map]
  exact congrArg (fun f => List.map f ts) (funext (eraseTok_shiftTok d))

theorem shaped_eraseTok (t : Tok) : (eraseTok t).shaped = t.shaped :=
  shaped_of_shape_text rfl rfl

theorem tokSats_of_shape_text {t u : Tok} (hs : t.shape = u.shape) (ht : t.text = u.text) :
    tokSats t = tokSats u := by
  obtain ⟨s, w, a, b⟩ := t
  obtain ⟨s', w', a', b'⟩ := u
  dsimp only at hs ht
  subst hs
  subst ht
  unfold tokSats
  simp only [satisfies_of_shape_text (t := ⟨s, w, a, b⟩) (u := ⟨s, w, a', b'⟩) rfl rfl]

theorem valueLegal_of_shape_text {t u : Tok} (hs : t.shape = u.shape) (ht : t.text = u.text) :
    valueLegal t = valueLegal u := by
  obtain ⟨s, w, a, b⟩ := t
  obtain ⟨s', w', a', b'⟩ := u
  dsimp only at hs ht
  subst hs
  subst ht
  rfl

/-- Two token lists equal once their ranges are taken away. -/
def Same (us ts : List Tok) : Prop := us.map eraseTok = ts.map eraseTok

theorem same_refl (ts : List Tok) : Same ts ts := rfl

theorem same_symm {us ts : List Tok} (h : Same us ts) : Same ts us := h.symm

theorem same_trans {as bs cs : List Tok} (h1 : Same as bs) (h2 : Same bs cs) : Same as cs :=
  Eq.trans h1 h2

theorem same_append {a b c d : List Tok} (h1 : Same a c) (h2 : Same b d) : Same (a ++ b) (c ++ d) := by
  unfold Same at *
  rw [List.map_append, List.map_append, h1, h2]

theorem same_shift (d : Nat) (ts : List Tok) : Same (ts.map (shiftTok d)) ts :=
  map_eraseTok_shift d ts

theorem cancel_left {α : Type} : ∀ (a : List α) {b c : List α}, a ++ b = a ++ c → b = c
  | [], _, _, h => h
  | _ :: a, _, _, h => cancel_left a (List.cons.inj h).2

theorem cancel_right {α : Type} {a b c : List α} (h : a ++ c = b ++ c) : a = b := by
  have hl : a.length = b.length := by
    have := congrArg List.length h
    simp only [List.length_append] at this
    omega
  have h1 := congrArg (List.take a.length) h
  rw [List.take_left] at h1
  rw [hl, List.take_left] at h1
  exact h1

theorem same_cancel_left {a b c d : List Tok} (h : Same (a ++ b) (c ++ d)) (hac : Same a c) :
    Same b d := by
  unfold Same at *
  rw [List.map_append, List.map_append, hac] at h
  exact cancel_left _ h

theorem same_cancel_right {a b c d : List Tok} (h : Same (a ++ b) (c ++ d)) (hbd : Same b d) :
    Same a c := by
  unfold Same at *
  rw [List.map_append, List.map_append, hbd] at h
  exact cancel_right h

theorem same_mem {us ts : List Tok} (h : Same us ts) {u : Tok} (hu : u ∈ us) :
    ∃ t ∈ ts, eraseTok u = eraseTok t := by
  have : eraseTok u ∈ ts.map eraseTok := by
    rw [← h]
    exact List.mem_map_of_mem hu
  obtain ⟨t, ht, e⟩ := List.mem_map.mp this
  exact ⟨t, ht, e.symm⟩

/-- A derivation reads only its tokens' shapes and texts. -/
theorem derives_of_same {x : Ebnf} {ts : List Tok} (h : Derives x ts) :
    ∀ {us : List Tok}, Same us ts → Derives x us := by
  induction h with
  | @term y tok hs =>
    intro us hus
    unfold Same at hus
    obtain ⟨u, rfl, hu⟩ := List.map_eq_singleton_iff.mp hus
    apply Derives.term
    have e1 : u.shape = tok.shape := (congrArg Tok.shape hu :)
    have e2 : u.text = tok.text := (congrArg Tok.text hu :)
    rw [satisfies_of_shape_text e1 e2]
    exact hs
  | ref hp _ ih => intro us hus; exact .ref hp (ih hus)
  | seqNil =>
    intro us hus
    unfold Same at hus
    have : us = [] := List.map_eq_nil_iff.mp hus
    subst this
    exact .seqNil
  | seqCons _ _ ih1 ih2 =>
    intro us hus
    unfold Same at hus
    rw [List.map_append] at hus
    obtain ⟨a, b, rfl, ha, hb⟩ := List.map_eq_append_iff.mp hus
    exact .seqCons (ih1 ha) (ih2 hb)
  | alt hm _ ih => intro us hus; exact .alt hm (ih hus)
  | optNone =>
    intro us hus
    unfold Same at hus
    have : us = [] := List.map_eq_nil_iff.mp hus
    subst this
    exact .optNone
  | optSome _ ih => intro us hus; exact .optSome (ih hus)
  | starNil =>
    intro us hus
    unfold Same at hus
    have : us = [] := List.map_eq_nil_iff.mp hus
    subst this
    exact .starNil
  | starCons _ _ ih1 ih2 =>
    intro us hus
    unfold Same at hus
    rw [List.map_append] at hus
    obtain ⟨a, b, rfl, ha, hb⟩ := List.map_eq_append_iff.mp hus
    exact .starCons (ih1 ha) (ih2 hb)
  | plus _ _ ih1 ih2 =>
    intro us hus
    unfold Same at hus
    rw [List.map_append] at hus
    obtain ⟨a, b, rfl, ha, hb⟩ := List.map_eq_append_iff.mp hus
    exact .plus (ih1 ha) (ih2 hb)

/-- A derivation tree with its ranges taken away is a derivation tree. -/
theorem shapes_erase {x : Ebnf} {ns : List Tree} (h : Shapes x ns) : Shapes x (Tree.eraseList ns) := by
  induction h with
  | @term y tok hs =>
    rw [eraseList_single]
    exact .term ((satisfies_of_shape_text (t := eraseTok tok) (u := tok) rfl rfl y).trans hs)
  | ref hp _ ih =>
    rw [eraseList_single]
    exact .ref hp ih
  | seqNil => exact .seqNil
  | seqCons _ _ ih1 ih2 => rw [eraseList_append]; exact .seqCons ih1 ih2
  | alt hm _ ih => exact .alt hm ih
  | optNone => exact .optNone
  | optSome _ ih => exact .optSome ih
  | starNil => exact .starNil
  | starCons _ _ ih1 ih2 => rw [eraseList_append]; exact .starCons ih1 ih2
  | plus _ _ ih1 ih2 => rw [eraseList_append]; exact .plus ih1 ih2

/-- A token that is a member of a terminal predicate and whose value, if it
has one, is legal [FORM-3, FORM-7]. -/
def Passes (x : Tok) : Prop := (tokSats x).isEmpty = false ∧ valueLegal x = true

theorem passes_of_erase {x y : Tok} (h : eraseTok x = eraseTok y) (hy : y.shaped = true ∧ Passes y) :
    x.shaped = true ∧ Passes x := by
  have e1 : x.shape = y.shape := (congrArg Tok.shape h :)
  have e2 : x.text = y.text := (congrArg Tok.text h :)
  refine ⟨(shaped_of_shape_text e1 e2).trans hy.1, ?_, ?_⟩
  · rw [tokSats_of_shape_text e1 e2]
    exact hy.2.1
  · rw [valueLegal_of_shape_text e1 e2]
    exact hy.2.2

/-! ## The rendering reads no token range -/

/-- A piece with its token's range taken away. -/
def pieceErase (x : Piece) : Piece := { x with tok := eraseTok x.tok }

theorem prod_erase (n : Tree) : (Tree.erase n).prod = n.prod := by
  cases n <;> simp [Tree.erase, Tree.prod]

theorem isLeafOf_erase (n : Tree) (s : String) : (Tree.erase n).isLeafOf s = n.isLeafOf s := by
  cases n <;> simp [Tree.erase, Tree.isLeafOf]

theorem splitHeader_erase (p : String) (kids : List Tree) :
    splitHeader p (Tree.eraseList kids) = splitHeader p kids := by
  rw [eraseList_eq]
  unfold splitHeader
  split
  · rw [List.any_map]
    apply congrArg (List.any kids)
    funext k
    simp only [Function.comp_apply, prod_erase]
  · rw [List.any_map]
    apply congrArg (List.any kids)
    funext k
    simp only [Function.comp_apply, isLeafOf_erase]
  · rfl

/-- What `renderKids` gives a leaf's piece as its line boundary, and the
state it passes on. -/
def leafStep (p : String) (d : Nat) (split : Bool) (pending : Option (Nat × Bool))
    (inside : Nat) (afterOpen inHeader : Bool) (s : String) :
    Option (Nat × Bool) × Nat × Bool × Bool :=
  if s == "{" && blockRows.contains p then (pending, inside + 1, true, inHeader)
  else if s == "}" && blockRows.contains p && inside > 0 then
    (some (d + inside - 1, false), inside - 1, false, inHeader)
  else if s == "(" && split && inside == 0 && !inHeader then (pending, inside, false, true)
  else if s == ")" && split && inHeader then (some (d, false), inside, false, false)
  else ((if afterOpen then some (d + inside, false) else pending), inside, false, inHeader)

theorem renderKids_leaf (p : String) (d : Nat) (split : Bool) (pending : Option (Nat × Bool))
    (inside : Nat) (afterOpen inHeader : Bool) (t : Tok) (rest : List Tree) :
    renderKids p d split pending inside afterOpen inHeader (.leaf t :: rest) =
      { tok := t, parent := p, brk := (leafStep p d split pending inside afterOpen inHeader t.text).1 } ::
        renderKids p d split none (leafStep p d split pending inside afterOpen inHeader t.text).2.1
          (leafStep p d split pending inside afterOpen inHeader t.text).2.2.1
          (leafStep p d split pending inside afterOpen inHeader t.text).2.2.2 rest := by
  simp only [renderKids, leafStep]
  by_cases h1 : (t.text == "{" && blockRows.contains p) = true
  · simp only [ite_eq_left h1]
  · simp only [ite_eq_right h1]
    by_cases h2 : (t.text == "}" && blockRows.contains p && decide (inside > 0)) = true
    · simp only [ite_eq_left h2]
    · simp only [ite_eq_right h2]
      by_cases h3 : (t.text == "(" && split && inside == 0 && !inHeader) = true
      · simp only [ite_eq_left h3]
      · simp only [ite_eq_right h3]
        by_cases h4 : (t.text == ")" && split && inHeader) = true
        · simp only [ite_eq_left h4]
        · simp only [ite_eq_right h4]

theorem renderKids_node (p : String) (d : Nat) (split : Bool) (pending : Option (Nat × Bool))
    (inside : Nat) (afterOpen inHeader : Bool) (q : String) (kids rest : List Tree) :
    renderKids p d split pending inside afterOpen inHeader (.node q kids :: rest) =
      (if inside > 0 then renderNode (d + inside) (some (d + inside, false)) (.node q kids)
        else if inHeader then renderNode (d + 1) (some (d + 1, false)) (.node q kids)
        else renderNode d pending (.node q kids)) ++
        renderKids p d split none inside false inHeader rest := by
  simp only [renderKids]

mutual
theorem renderNode_erase : ∀ (d : Nat) (pend : Option (Nat × Bool)) (n : Tree),
    renderNode d pend (Tree.erase n) = (renderNode d pend n).map pieceErase
  | _, _, .leaf _ => by simp [Tree.erase, renderNode, pieceErase, eraseTok]
  | d, pend, .node p kids => by
    simp only [Tree.erase, renderNode]
    rw [splitHeader_erase]
    exact renderKids_erase p d (splitHeader p kids) pend 0 false false kids

theorem renderKids_erase : ∀ (p : String) (d : Nat) (split : Bool) (pend : Option (Nat × Bool))
    (inside : Nat) (afterOpen inHeader : Bool) (ks : List Tree),
    renderKids p d split pend inside afterOpen inHeader (Tree.eraseList ks) =
      (renderKids p d split pend inside afterOpen inHeader ks).map pieceErase
  | _, _, _, _, _, _, _, [] => by simp [Tree.eraseList, renderKids]
  | p, d, split, pend, inside, afterOpen, inHeader, .leaf t :: rest => by
    simp only [Tree.eraseList, Tree.erase]
    rw [renderKids_leaf, renderKids_leaf, List.map_cons]
    have ht : ({ t with start := 0, stop := 0 } : Tok).text = t.text := rfl
    rw [ht, renderKids_erase p d split none (leafStep p d split pend inside afterOpen inHeader t.text).2.1
        (leafStep p d split pend inside afterOpen inHeader t.text).2.2.1
        (leafStep p d split pend inside afterOpen inHeader t.text).2.2.2 rest]
    rfl
  | p, d, split, pend, inside, afterOpen, inHeader, .node q kids :: rest => by
    have hk : Tree.eraseList (.node q kids :: rest) = .node q (Tree.eraseList kids) :: Tree.eraseList rest := by
      simp only [Tree.eraseList, Tree.erase]
    rw [hk, renderKids_node, renderKids_node, List.map_append,
      renderKids_erase p d split none inside false inHeader rest]
    have hq : Tree.node q (Tree.eraseList kids) = Tree.erase (.node q kids) := by
      simp only [Tree.erase]
    have e1 := renderNode_erase (d + inside) (some (d + inside, false)) (.node q kids)
    have e2 := renderNode_erase (d + 1) (some (d + 1, false)) (.node q kids)
    have e3 := renderNode_erase d pend (.node q kids)
    rw [hq]
    by_cases hi : inside > 0
    · rw [ite_eq_left hi, ite_eq_left hi, e1]
    · rw [ite_eq_right hi, ite_eq_right hi]
      by_cases hh : inHeader = true
      · rw [ite_eq_left hh, ite_eq_left hh, e2]
      · rw [ite_eq_right hh, ite_eq_right hh, e3]
end

theorem filterProd_erase : ∀ ks : List Tree,
    ((Tree.eraseList ks).filter fun k => k.prod != "").head?.map (·.prod) =
      (ks.filter fun k => k.prod != "").head?.map (·.prod)
  | [] => by simp [Tree.eraseList]
  | k :: ks => by
    simp only [Tree.eraseList, List.filter_cons, prod_erase]
    by_cases h : (k.prod != "") = true
    · simp only [ite_eq_left h, List.head?_cons, Option.map_some, prod_erase]
    · simp only [ite_eq_right h]
      exact filterProd_erase ks

theorem itemKind_erase (n : Tree) : itemKind (Tree.erase n) = itemKind n := by
  cases n with
  | leaf _ => simp [Tree.erase, itemKind]
  | node p kids =>
    simp only [Tree.erase]
    by_cases hp : p = "item"
    · subst hp
      simp only [itemKind]
      rw [filterProd_erase]
    · simp only [itemKind]

theorem renderItems_erase : ∀ (prev : Option String) (ns : List Tree),
    renderItems prev (Tree.eraseList ns) = (renderItems prev ns).map pieceErase
  | _, [] => by simp [Tree.eraseList, renderItems]
  | prev, n :: rest => by
    simp only [Tree.eraseList, renderItems, List.map_append, itemKind_erase, renderNode_erase,
      renderItems_erase _ rest]

/-- The gap `layoutText` puts before a piece. -/
def layoutGap (prev : Option Piece) (x : Piece) : String :=
  match prev, x.brk with
  | none, _ => ""
  | some _, some (depth, blank) => (if blank then "\n\n" else "\n") ++ spaces (2 * depth)
  | some p, none => sameLineGap p x

theorem layoutText_cons (acc : String) (prev : Option Piece) (x : Piece) (rest : List Piece) :
    layoutText acc prev (x :: rest) = layoutText (acc ++ layoutGap prev x ++ x.tok.text) (some x) rest := by
  rcases x with ⟨tok, parent, brk⟩
  cases prev <;> rcases brk with _ | ⟨depth, blank⟩ <;> rfl

theorem layoutGap_erase (prev : Option Piece) (x : Piece) :
    layoutGap (prev.map pieceErase) (pieceErase x) = layoutGap prev x := by
  rcases x with ⟨tok, parent, brk⟩
  cases prev <;> rcases brk with _ | ⟨depth, blank⟩ <;> rfl

theorem layoutText_erase : ∀ (acc : String) (prev : Option Piece) (ps : List Piece),
    layoutText acc (prev.map pieceErase) (ps.map pieceErase) = layoutText acc prev ps
  | _, _, [] => by simp [layoutText]
  | acc, prev, x :: rest => by
    rw [List.map_cons, layoutText_cons, layoutText_cons, layoutGap_erase]
    exact layoutText_erase (acc ++ layoutGap prev x ++ x.tok.text) (some x) rest

/-- The rendering of a tree reads no token range. -/
theorem rendering_erase (t : Tree) : rendering (Tree.erase t) = rendering t := by
  cases t with
  | leaf _ => simp [Tree.erase, rendering, forest, Tree.kids]
  | node p kids =>
    simp only [Tree.erase, rendering, forest, Tree.kids]
    rw [renderItems_erase]
    exact layoutText_erase "" none (renderItems none kids)

/-- The second half: two canonical records of one forest are one byte
sequence. -/
theorem canonical_unique (t t' : Tree) (bs bs' : Bytes) (he : Tree.erase t' = Tree.erase t)
    (hc : canonical t bs = true) (hc' : canonical t' bs' = true) : bs = bs' := by
  unfold canonical at hc hc'
  have h1 : bytesOf (rendering t) = bs := beq_iff_eq.mp hc
  have h2 : bytesOf (rendering t') = bs' := beq_iff_eq.mp hc'
  rw [← h1, ← h2, ← rendering_erase t, ← rendering_erase t', he]

/-! ## Facts of the grammar the proof reads -/

mutual
/-- Whether a right-hand side has an empty list of derivation trees: a
production reference is one node, never empty. -/
def canBeEmpty : Ebnf → Bool
  | .term _ => false
  | .ref _ => false
  | .seq xs => allEmpty xs
  | .alt xs => anyEmpty xs
  | .opt _ => true
  | .star _ => true
  | .plus x => canBeEmpty x

/-- `canBeEmpty` of each element. -/
def allEmpty : List Ebnf → Bool
  | [] => true
  | x :: xs => canBeEmpty x && allEmpty xs

/-- `canBeEmpty` of some element. -/
def anyEmpty : List Ebnf → Bool
  | [] => false
  | x :: xs => canBeEmpty x || anyEmpty xs
end

theorem anyEmpty_of_mem : ∀ {xs : List Ebnf} {x : Ebnf}, x ∈ xs → canBeEmpty x = true → anyEmpty xs = true
  | [], _, h, _ => by cases h
  | y :: ys, x, h, hx => by
    rcases List.mem_cons.mp h with rfl | h'
    · simp [anyEmpty, hx]
    · simp [anyEmpty, anyEmpty_of_mem h' hx]

theorem canBeEmpty_of_shapes {x : Ebnf} {ns : List Tree} (h : Shapes x ns) :
    ns = [] → canBeEmpty x = true := by
  induction h with
  | term _ => intro h; cases h
  | ref _ _ _ => intro h; cases h
  | seqNil => intro _; simp [canBeEmpty, allEmpty]
  | seqCons _ _ ih1 ih2 =>
    intro h
    obtain ⟨ha, hb⟩ := List.append_eq_nil_iff.mp h
    have h1 := ih1 ha
    have h2 := ih2 hb
    simp only [canBeEmpty, allEmpty] at h2 ⊢
    simp [h1, h2]
  | alt hm _ ih =>
    intro h
    simp only [canBeEmpty]
    exact anyEmpty_of_mem hm (ih h)
  | optNone => intro _; rfl
  | optSome _ _ => intro _; rfl
  | starNil => intro _; rfl
  | starCons _ _ _ _ => intro _; rfl
  | plus _ _ ih1 _ =>
    intro h
    obtain ⟨ha, _⟩ := List.append_eq_nil_iff.mp h
    simp only [canBeEmpty]
    exact ih1 ha

/-- A list of trees whose first leaf, reached through first children, comes
first: no production node at its front has no children. -/
inductive Leads : List Tree → Prop
  | leaf {t : Tok} {rest : List Tree} : Leads (.leaf t :: rest)
  | node {p : String} {kids rest : List Tree} : Leads kids → Leads (.node p kids :: rest)

theorem Leads.append {a : List Tree} (h : Leads a) (b : List Tree) : Leads (a ++ b) := by
  cases h with
  | leaf => exact .leaf
  | node hk => exact .node hk

/-- The check that `seqLeads` makes of a sequence: its first element leads,
and so does the rest when the first can be empty. -/
def seqLeads (g : Ebnf → Bool) : List Ebnf → Bool
  | [] => true
  | x :: xs => g x && (!canBeEmpty x || seqLeads g xs)

/-- Whether every nonempty list of derivation trees of a right-hand side
leads to a leaf, following references `fuel` deep. -/
def leadsIn : Nat → Ebnf → Bool
  | 0, _ => false
  | _ + 1, .term _ => true
  | f + 1, .ref name =>
    match production? name with
    | some p => leadsIn f p.rhs && !canBeEmpty p.rhs
    | none => false
  | f + 1, .seq xs => seqLeads (leadsIn f) xs
  | f + 1, .alt xs => xs.all (leadsIn f)
  | f + 1, .opt x => leadsIn f x
  | f + 1, .star x => leadsIn f x
  | f + 1, .plus x => leadsIn f x

theorem leads_of_shapes {x : Ebnf} {ns : List Tree} (h : Shapes x ns) :
    ∀ f, leadsIn f x = true → ns = [] ∨ Leads ns := by
  induction h with
  | term _ => intro _ _; exact .inr .leaf
  | @ref name p kids hp hk ih =>
    intro f hf
    rcases f with _ | f
    · simp [leadsIn] at hf
    · have hf' : leadsIn f p.rhs = true ∧ canBeEmpty p.rhs = false := by
        simp only [leadsIn, hp] at hf
        revert hf
        cases leadsIn f p.rhs <;> cases canBeEmpty p.rhs <;> simp
      rcases ih f hf'.1 with rfl | hl
      · have := canBeEmpty_of_shapes hk rfl
        rw [hf'.2] at this
        cases this
      · exact .inr (.node hl)
  | seqNil => intro _ _; exact .inl rfl
  | @seqCons x xs a b ha hb ih1 ih2 =>
    intro f hf
    rcases f with _ | f
    · simp [leadsIn] at hf
    · have hf' : leadsIn f x = true ∧ (canBeEmpty x = false ∨ seqLeads (leadsIn f) xs = true) := by
        simp only [leadsIn, seqLeads] at hf
        revert hf
        cases leadsIn f x <;> cases canBeEmpty x <;> cases seqLeads (leadsIn f) xs <;> simp
      rcases ih1 f hf'.1 with rfl | hl
      · have hc := canBeEmpty_of_shapes ha rfl
        rcases hf'.2 with h1 | h1
        · rw [hc] at h1
          cases h1
        · have h2 : leadsIn (f + 1) (.seq xs) = true := by
            simp only [leadsIn]
            exact h1
          simpa using ih2 (f + 1) h2
      · exact .inr (hl.append b)
  | @alt x xs a hm _ ih =>
    intro f hf
    rcases f with _ | f
    · simp [leadsIn] at hf
    · simp only [leadsIn, List.all_eq_true] at hf
      exact ih f (hf x hm)
  | optNone => intro _ _; exact .inl rfl
  | optSome _ ih =>
    intro f hf
    rcases f with _ | f
    · simp [leadsIn] at hf
    · exact ih f (by simpa only [leadsIn] using hf)
  | starNil => intro _ _; exact .inl rfl
  | @starCons x a b _ _ ih1 ih2 =>
    intro f hf
    rcases f with _ | f
    · simp [leadsIn] at hf
    · have hx : leadsIn f x = true := by simpa only [leadsIn] using hf
      rcases ih1 f hx with rfl | hl
      · simpa using ih2 (f + 1) hf
      · exact .inr (hl.append b)
  | @plus x a b _ _ ih1 ih2 =>
    intro f hf
    rcases f with _ | f
    · simp [leadsIn] at hf
    · have hx : leadsIn f x = true := by simpa only [leadsIn] using hf
      rcases ih1 f hx with rfl | hl
      · have hs : leadsIn (f + 1) (.star x) = true := by simpa only [leadsIn] using hx
        simpa using ih2 (f + 1) hs
      · exact .inr (hl.append b)

theorem leads_item_data : leadsIn 30 (.ref "item") = true := by decide +kernel
theorem leads_package_data : leadsIn 30 (.ref "package_decl") = true := by decide +kernel
theorem leads_module_data : leadsIn 30 (.ref "module_row") = true := by decide +kernel
theorem leads_entry_data : leadsIn 30 (.ref "entry_decl") = true := by decide +kernel

theorem leads_of_ref {name : String} {n : Tree} (h : Shapes (.ref name) [n]) (hl : leadsIn 30 (.ref name) = true) :
    Leads [n] := by
  rcases leads_of_shapes h 30 hl with h' | h'
  · cases h'
  · exact h'

/-- Whether a right-hand side is `name*`. -/
def rhsIsStarRef (a : String) : Ebnf → Bool
  | .star (.ref b) => b == a
  | _ => false

theorem rhsIsStarRef_eq {a : String} {r : Ebnf} (h : rhsIsStarRef a r = true) : r = .star (.ref a) := by
  unfold rhsIsStarRef at h
  split at h
  · rename_i b
    simp only [beq_iff_eq] at h
    subst h
    rfl
  · cases h

/-- Whether a right-hand side is `graph_file`'s. -/
def rhsIsGraphFile : Ebnf → Bool
  | .seq [.star (.ref a), .plus (.ref b), .star (.ref c)] =>
    a == "package_decl" && b == "module_row" && c == "entry_decl"
  | _ => false

theorem rhsIsGraphFile_eq {r : Ebnf} (h : rhsIsGraphFile r = true) :
    r = .seq [.star (.ref "package_decl"), .plus (.ref "module_row"), .star (.ref "entry_decl")] := by
  unfold rhsIsGraphFile at h
  split at h
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    rfl
  · cases h

/-- Whether a right-hand side is `graph_segment`'s. -/
def rhsIsGraphSegment : Ebnf → Bool
  | .star (.alt [.ref a, .ref b, .ref c]) =>
    a == "package_decl" && b == "module_row" && c == "entry_decl"
  | _ => false

theorem rhsIsGraphSegment_eq {r : Ebnf} (h : rhsIsGraphSegment r = true) :
    r = .star (.alt [.ref "package_decl", .ref "module_row", .ref "entry_decl"]) := by
  unfold rhsIsGraphSegment at h
  split at h
  · simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    rfl
  · cases h

theorem prod_program : ∃ p, production? "program" = some p ∧ p.rhs = .star (.ref "item") := by
  have h : (production? "program").any (fun p => rhsIsStarRef "item" p.rhs) = true := by decide +kernel
  cases hp : production? "program" with
  | none => rw [hp] at h; cases h
  | some p => rw [hp] at h; exact ⟨p, rfl, rhsIsStarRef_eq h⟩

theorem prod_graph_file : ∃ p, production? "graph_file" = some p ∧
    p.rhs = .seq [.star (.ref "package_decl"), .plus (.ref "module_row"), .star (.ref "entry_decl")] := by
  have h : (production? "graph_file").any (fun p => rhsIsGraphFile p.rhs) = true := by decide +kernel
  cases hp : production? "graph_file" with
  | none => rw [hp] at h; cases h
  | some p => rw [hp] at h; exact ⟨p, rfl, rhsIsGraphFile_eq h⟩

theorem prod_graph_segment : ∃ p, production? "graph_segment" = some p ∧
    p.rhs = .star (.alt [.ref "package_decl", .ref "module_row", .ref "entry_decl"]) := by
  have h : (production? "graph_segment").any (fun p => rhsIsGraphSegment p.rhs) = true := by decide +kernel
  cases hp : production? "graph_segment" with
  | none => rw [hp] at h; cases h
  | some p => rw [hp] at h; exact ⟨p, rfl, rhsIsGraphSegment_eq h⟩

theorem start_mem (kind : RecordKind) : kind.start ∈ startNames := by
  cases kind <;> first | decide | simp [RecordKind.start, startNames]

theorem segmentStart_mem (kind : RecordKind) : kind.segmentStart ∈ startNames := by
  cases kind <;> first | decide | simp [RecordKind.segmentStart, startNames]

theorem start_isSome (kind : RecordKind) : (production? kind.start).isSome = true := by
  cases kind
  · obtain ⟨p, hp, _⟩ := prod_program
    simp [RecordKind.start, hp]
  · obtain ⟨p, hp, _⟩ := prod_graph_file
    simp [RecordKind.start, hp]

/-! ## Inverting derivation trees -/

theorem shapes_ref_inv {name : String} {ns : List Tree} (h : Shapes (.ref name) ns) :
    ∃ p kids, production? name = some p ∧ ns = [.node name kids] ∧ Shapes p.rhs kids := by
  cases h with
  | ref hp hk => exact ⟨_, _, hp, rfl, hk⟩

theorem shapes_seq_cons_inv {x : Ebnf} {xs : List Ebnf} {ns : List Tree} (h : Shapes (.seq (x :: xs)) ns) :
    ∃ a b, ns = a ++ b ∧ Shapes x a ∧ Shapes (.seq xs) b := by
  cases h with
  | seqCons ha hb => exact ⟨_, _, rfl, ha, hb⟩

theorem shapes_seq_nil_inv {ns : List Tree} (h : Shapes (.seq []) ns) : ns = [] := by
  cases h
  rfl

theorem shapes_star_inv {x : Ebnf} {ns : List Tree} (h : Shapes (.star x) ns) :
    ns = [] ∨ ∃ a b, ns = a ++ b ∧ Shapes x a ∧ Shapes (.star x) b := by
  cases h with
  | starNil => exact .inl rfl
  | starCons ha hb => exact .inr ⟨_, _, rfl, ha, hb⟩

theorem shapes_plus_inv {x : Ebnf} {ns : List Tree} (h : Shapes (.plus x) ns) :
    ∃ a b, ns = a ++ b ∧ Shapes x a ∧ Shapes (.star x) b := by
  cases h with
  | plus ha hb => exact ⟨_, _, rfl, ha, hb⟩

theorem star_ref_each {name : String} : ∀ (k : Nat) (ns : List Tree), ns.length ≤ k →
    Shapes (.star (.ref name)) ns → ∀ n ∈ ns, Shapes (.ref name) [n] := by
  intro k
  induction k with
  | zero =>
    intro ns hl _ n hn
    have h0 : ns = [] := List.length_eq_zero_iff.mp (by omega)
    subst h0
    cases hn
  | succ k ih =>
    intro ns hl h n hn
    rcases shapes_star_inv h with rfl | ⟨a, b, rfl, ha, hb⟩
    · cases hn
    · obtain ⟨p, kids, hp, rfl, hk⟩ := shapes_ref_inv ha
      simp only [List.singleton_append, List.mem_cons] at hn
      rcases hn with rfl | hn'
      · exact .ref hp hk
      · exact ih b (by simp at hl; omega) hb n hn'

theorem star_ref_each' {name : String} {ns : List Tree} (h : Shapes (.star (.ref name)) ns) :
    ∀ n ∈ ns, Shapes (.ref name) [n] :=
  star_ref_each ns.length ns (Nat.le_refl _) h

theorem each_star_ref {name : String} : ∀ (ns : List Tree), (∀ n ∈ ns, Shapes (.ref name) [n]) →
    Shapes (.star (.ref name)) ns
  | [], _ => .starNil
  | n :: ns, h => (Shapes.starCons (h n (by simp)) (each_star_ref ns (fun m hm => h m (by simp [hm]))) :
      Shapes (.star (.ref name)) ([n] ++ ns))

theorem derives_star_append {X : Ebnf} {a b : List Tok} (ha : Derives (.star X) a)
    (hb : Derives (.star X) b) : Derives (.star X) (a ++ b) := by
  generalize hx : Ebnf.star X = e at ha
  induction ha with
  | term _ => cases hx
  | ref _ _ _ => cases hx
  | seqNil => cases hx
  | seqCons _ _ _ _ => cases hx
  | alt _ _ _ => cases hx
  | optNone => cases hx
  | optSome _ _ => cases hx
  | starNil =>
    cases hx
    simpa using hb
  | starCons h1 _ _ ih2 =>
    cases hx
    rw [List.append_assoc]
    exact .starCons h1 (ih2 rfl)
  | plus _ _ _ _ => cases hx

theorem derives_star_single {X : Ebnf} {ts : List Tok} (h : Derives X ts) : Derives (.star X) ts := by
  have := Derives.starCons h (Derives.starNil (x := X))
  simpa using this

/-! ## What a derived record's judgment says -/

/-- The judgment of a segment whose formation gives `toks`. -/
def memFails (toks : List Tok) : List SyntaxFailure :=
  toks.filterMap fun t =>
    if (tokSats t).isEmpty then
      some ({ cls := .membership, rule := membershipOwner t, start := t.start, stop := t.stop, what := t.text } :
        SyntaxFailure)
    else none

/-- The value failures of a segment's tokens. -/
def valFails (toks : List Tok) : List SyntaxFailure :=
  toks.filterMap fun t =>
    if !(tokSats t).isEmpty && !valueLegal t then
      some ({ cls := .value, rule := "FORM-7", start := t.start, stop := t.stop, what := t.text } : SyntaxFailure)
    else none

theorem memFails_nil {toks : List Tok} (h : ∀ x ∈ toks, Passes x) : (memFails toks).isEmpty = true := by
  unfold memFails
  rw [List.isEmpty_iff, List.filterMap_eq_nil_iff]
  intro x hx
  simp [(h x hx).1]

theorem valFails_nil {toks : List Tok} (h : ∀ x ∈ toks, Passes x) : (valFails toks).isEmpty = true := by
  unfold valFails
  rw [List.isEmpty_iff, List.filterMap_eq_nil_iff]
  intro x hx
  simp [(h x hx).1, (h x hx).2]

theorem passes_of_nil {toks : List Tok} (h1 : (memFails toks).isEmpty = true)
    (h2 : (valFails toks).isEmpty = true) : ∀ x ∈ toks, Passes x := by
  unfold memFails at h1
  unfold valFails at h2
  rw [List.isEmpty_iff, List.filterMap_eq_nil_iff] at h1 h2
  intro x hx
  have e1 := h1 x hx
  have e2 := h2 x hx
  have hs : (tokSats x).isEmpty = false := by
    cases hs : (tokSats x).isEmpty
    · rfl
    · simp [hs] at e1
  refine ⟨hs, ?_⟩
  cases hv : valueLegal x
  · simp [hs, hv] at e2
  · rfl

/-- The tokens a segment's judgment gives are its formation's. -/
theorem judgeSegment_snd {kind : RecordKind} {pos : Nat} {bs : Bytes} {toks : List Tok}
    (hf : formSegment pos bs = .ok toks) : (judgeSegment kind pos bs).2 = toks := by
  unfold judgeSegment
  rw [hf]
  dsimp only
  split
  · rfl
  · split <;> rfl

/-- A segment that passes: it forms, and its tokens are members of terminal
predicates with legal values. -/
theorem judgeSegment_pass {kind : RecordKind} {pos : Nat} {bs : Bytes}
    (h : (judgeSegment kind pos bs).1 = []) :
    formSegment pos bs = .ok (judgeSegment kind pos bs).2 ∧ ∀ x ∈ (judgeSegment kind pos bs).2, Passes x := by
  cases hf : formSegment pos bs with
  | error e =>
    exfalso
    unfold judgeSegment at h
    rw [hf] at h
    cases h
  | ok toks =>
    rw [judgeSegment_snd hf]
    refine ⟨rfl, ?_⟩
    unfold judgeSegment at h
    rw [hf] at h
    dsimp only at h
    split at h
    · rename_i hc
      obtain ⟨hm, hv⟩ := List.append_eq_nil_iff.mp h
      have hc' : (!((memFails toks).isEmpty && (valFails toks).isEmpty)) = true := hc
      rw [show memFails toks = [] from hm, show valFails toks = [] from hv] at hc'
      cases hc'
    · rename_i hc
      have hc' : ¬ (!((memFails toks).isEmpty && (valFails toks).isEmpty)) = true := hc
      have key : ∀ a b : Bool, ¬ ((!(a && b)) = true) → a = true ∧ b = true := by
        intro a b
        cases a <;> cases b <;> simp
      obtain ⟨h1, h2⟩ := key _ _ hc'
      exact passes_of_nil h1 h2

/-- A segment whose formation gives tokens that pass and that its start
production derives passes. -/
theorem judgeSegment_good {kind : RecordKind} {pos : Nat} {bs : Bytes} {toks : List Tok} {n : Tree}
    (hf : formSegment pos bs = .ok toks) (hp : ∀ x ∈ toks, Passes x)
    (hd : derive kind.segmentStart toks = .ok n) : judgeSegment kind pos bs = ([], toks) := by
  unfold judgeSegment
  rw [hf]
  dsimp only
  split
  · rename_i hc
    have hc' : (!((memFails toks).isEmpty && (valFails toks).isEmpty)) = true := hc
    rw [memFails_nil hp, valFails_nil hp] at hc'
    cases hc'
  · rw [hd]

/-- The list of segment judgments `segmentFailures` reads. -/
def segJudged (kind : RecordKind) (bs : Bytes) : List (List SyntaxFailure × List Tok) :=
  (segments kind bs).map fun (s, e) => judgeSegment kind s ((bs.drop s).take (e - s))

theorem segmentFailures_eq (kind : RecordKind) (bs : Bytes) :
    segmentFailures kind bs =
      (((segJudged kind bs).map (·.1)).filter fun fs => !fs.isEmpty, (segJudged kind bs).flatMap (·.2)) := by
  rfl

/-- What a derived verdict says of its record. -/
theorem judgeRecord_derived {kind : RecordKind} {bs : Bytes} {t : Tree} {toks : List Tok}
    (h : judgeRecord kind bs = .derived t toks) :
    (∀ r ∈ segJudged kind bs, r.1 = []) ∧ (segJudged kind bs).flatMap (·.2) = toks ∧
      derive kind.start toks = .ok t := by
  unfold judgeRecord at h
  rw [segmentFailures_eq] at h
  dsimp only at h
  split at h
  · cases h
  · rename_i hc
    split at h
    · rename_i n hd
      cases h
      refine ⟨?_, rfl, hd⟩
      have hc' : ((segJudged kind bs).map (·.1)).filter (fun fs => !fs.isEmpty) = [] := by
        revert hc
        cases hx : (((segJudged kind bs).map (·.1)).filter fun fs => !fs.isEmpty) with
        | nil => intro _; rfl
        | cons y ys => intro hc; simp at hc
      rw [List.filter_eq_nil_iff] at hc'
      intro r hr
      have := hc' r.1 (List.mem_map_of_mem hr)
      simpa using this
    · cases h

/-- The tokens of a record whose segments all pass are shaped, members of
terminal predicates and legal. -/
theorem judged_tokens (hShaped : LexShaped) {kind : RecordKind} {bs : Bytes}
    (h : ∀ r ∈ segJudged kind bs, r.1 = []) :
    ∀ x ∈ (segJudged kind bs).flatMap (·.2), x.shaped = true ∧ Passes x := by
  intro x hx
  obtain ⟨r, hr, hxr⟩ := List.mem_flatMap.mp hx
  have h1 := h r hr
  unfold segJudged at hr
  obtain ⟨⟨s, e⟩, _, rfl⟩ := List.mem_map.mp hr
  obtain ⟨hf, hp⟩ := judgeSegment_pass (kind := kind) (pos := s) (bs := (bs.drop s).take (e - s)) h1
  exact ⟨hShaped _ _ _ hf x hxr, hp x hxr⟩

/-! ## The bytes of a rendering -/

/-- The bytes of the gap `layoutText` puts before a piece. -/
def gapB (prev : Option Piece) (x : Piece) : Bytes := bytesOf (layoutGap prev x)

/-- The bytes `layoutText` gives pieces after a previous one: each gap and
token text, without the final LF. -/
def layB : Option Piece → List Piece → Bytes
  | _, [] => []
  | prev, x :: rest => gapB prev x ++ bytesOf x.tok.text ++ layB (some x) rest

/-- The piece before the pieces that follow a list of them. -/
def lastOr : Option Piece → List Piece → Option Piece
  | prev, [] => prev
  | _, x :: rest => lastOr (some x) rest

/-- The bytes of a top-level item or graph row, from its first token's text
to its last one's. -/
def itemBytes (n : Tree) : Bytes :=
  match renderNode 0 none n with
  | [] => []
  | x :: xs => bytesOf x.tok.text ++ layB (some x) xs

/-- The line ends between an item of kind `k` and the next item: one LF in a
run, else an empty line too. -/
def sepB (k : String) (m : Tree) : Bytes := if joinsRun k (itemKind m) then [10] else [10, 10]

/-- The line ends after an item of kind `k` when items follow. -/
def sepTo (k : String) : List Tree → Bytes
  | [] => []
  | m :: _ => sepB k m

/-- The bytes of a list of items with the line ends between them, without
the final LF. -/
def bodyB : List Tree → Bytes
  | [] => []
  | [n] => itemBytes n
  | n :: m :: rest => itemBytes n ++ sepB (itemKind n) m ++ bodyB (m :: rest)

/-- No line that begins inside the bytes begins with a lower byte; `ls` says
whether a line begins at their first byte. -/
def quietAfter : Bool → Bytes → Prop
  | _, [] => True
  | ls, b :: rest => (ls = true → isLowerByte b = false) ∧ quietAfter (b == 10) rest

/-- Whether a line begins right after the bytes. -/
def lastLF : Bool → Bytes → Bool
  | ls, [] => ls
  | _, b :: rest => lastLF (b == 10) rest

/-- The text of a token raw formation gives: nonempty, with no LF. -/
def TextOK (s : String) : Prop := bytesOf s ≠ [] ∧ 10 ∉ bytesOf s

/-- An item's bytes: its first byte is no LF, and no line that begins after
it begins with a lower byte. -/
def ItemQuiet (bs : Bytes) : Prop := ∃ c w, bs = c :: w ∧ c ≠ 10 ∧ quietAfter false w

/-- A line boundary inside a node rendered at depth `d`: none, a line deeper
than `d`, or a line at depth `d` that a closing `}` or `)` begins. -/
def InnerBrk (d : Nat) (x : Piece) : Prop :=
  x.brk = none ∨ (∃ e, x.brk = some (e, false) ∧ d + 1 ≤ e) ∨
    (x.brk = some (d, false) ∧ (x.tok.text = "}" ∨ x.tok.text = ")"))

end RenderInv

end Kernel
