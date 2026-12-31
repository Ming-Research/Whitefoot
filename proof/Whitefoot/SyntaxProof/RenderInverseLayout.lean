module

public import Whitefoot.SyntaxProof.RenderInverseTree

/-!
# A rendering's items and lines

The facts of the canonical rendering [FORM-2] that `RenderInverse.lean`
reads: a record's rendering is its top-level items, each from its first
token's text to its last one's, with one LF or an empty line between two of
them and one LF at the end (`rendering_bytes`); and every line that begins
inside an item begins with a space, `}` or `)`, never with a lower byte
(`itemBytes_quiet`), so no segment start of GRAM-2 falls inside an item.
-/

@[expose] public section


namespace Kernel

namespace RenderInv

/-! ## Bytes of strings -/

theorem bytesOf_append (a b : String) : bytesOf (a ++ b) = bytesOf a ++ bytesOf b := by
  simp only [bytesOf, String.toList_append, List.map_append]

theorem bytesOf_ofList (s : String) (cs : List Char) (h : s = String.ofList cs) :
    bytesOf s = cs.map Char.toNat := by
  rw [h]
  simp only [bytesOf, String.toList_ofList]

theorem bytesOf_empty : bytesOf "" = [] := by
  rw [bytesOf_ofList "" [] (by decide +kernel)]
  rfl

theorem bytesOf_lf : bytesOf "\n" = [10] := by
  rw [bytesOf_ofList "\n" ['\n'] (by decide +kernel)]
  first | rfl | decide

theorem bytesOf_lflf : bytesOf "\n\n" = [10, 10] := by
  rw [bytesOf_ofList "\n\n" ['\n', '\n'] (by decide +kernel)]
  first | rfl | decide

theorem bytesOf_space : bytesOf " " = [32] := by
  rw [bytesOf_ofList " " [' '] (by decide +kernel)]
  first | rfl | decide

theorem bytesOf_close : bytesOf "}" = [125] := by
  rw [bytesOf_ofList "}" ['}'] (by decide +kernel)]
  first | rfl | decide

theorem bytesOf_paren : bytesOf ")" = [41] := by
  rw [bytesOf_ofList ")" [')'] (by decide +kernel)]
  first | rfl | decide

theorem charsText_toList (cs : List Char) : (charsText cs).toList = cs := by
  suffices h : ∀ acc : String, (cs.foldl String.push acc).toList = acc.toList ++ cs by
    simpa [charsText] using h ""
  induction cs with
  | nil => intro acc; simp
  | cons c cs ih => intro acc; simp [List.foldl_cons, ih, String.toList_push]

theorem bytesOf_spaces (n : Nat) : bytesOf (spaces n) = List.replicate n 32 := by
  simp only [bytesOf, spaces, charsText_toList, List.map_replicate]
  rfl

/-! ## Gaps -/

theorem gapB_none (x : Piece) : gapB none x = [] := by
  rcases x with ⟨tok, parent, brk⟩
  rcases brk with _ | ⟨e, bl⟩ <;> exact bytesOf_empty

theorem gapB_brk (p : Piece) (b : Option (Nat × Bool)) (y : Piece) :
    gapB (some { p with brk := b }) y = gapB (some p) y := by
  rcases y with ⟨tok, parent, brk⟩
  rcases brk with _ | ⟨e, bl⟩ <;> rfl

theorem gap_two (c1 c2 : Bool) :
    ((if c1 = true then " " else if c2 = true then "" else " ") : String) = " " ∨
      ((if c1 = true then " " else if c2 = true then "" else " ") : String) = "" := by
  cases c1 <;> cases c2 <;> simp

theorem sameLineGap_two (p y : Piece) : sameLineGap p y = " " ∨ sameLineGap p y = "" := by
  first
    | exact gap_two _ _
    | (unfold sameLineGap
       dsimp only
       split
       · exact .inl rfl
       · split
         · exact .inr rfl
         · exact .inl rfl)

/-- The gap before a piece that continues a line: nothing or one space. -/
theorem gapB_same (p y : Piece) (h : y.brk = none) : gapB (some p) y = [] ∨ gapB (some p) y = [32] := by
  rcases y with ⟨tok, parent, brk⟩
  cases brk with
  | some v => first | cases h | simp at h
  | none =>
    have e : gapB (some p) ⟨tok, parent, none⟩ = bytesOf (sameLineGap p ⟨tok, parent, none⟩) := rfl
    rw [e]
    rcases sameLineGap_two p ⟨tok, parent, none⟩ with h2 | h2
    · rw [h2, bytesOf_space]
      exact .inr rfl
    · rw [h2, bytesOf_empty]
      exact .inl rfl

/-- The gap before a piece that begins a line with no empty line before it. -/
theorem gapB_lineFalse (p y : Piece) (e : Nat) (h : y.brk = some (e, false)) :
    gapB (some p) y = 10 :: List.replicate (2 * e) 32 := by
  rcases y with ⟨tok, parent, brk⟩
  cases brk with
  | none => first | cases h | simp at h
  | some v =>
    have hv : v = (e, false) := by
      first | exact Option.some.inj h | simpa using h
    subst hv
    have e1 : gapB (some p) ⟨tok, parent, some (e, false)⟩ = bytesOf ("\n" ++ spaces (2 * e)) := rfl
    rw [e1, bytesOf_append, bytesOf_lf, bytesOf_spaces, List.singleton_append]

/-- The gap before a top-level item that follows another. -/
theorem gapB_sep (q : Piece) (x : Piece) (k : String) (n : Tree) :
    gapB (some q) { x with brk := some (0, !joinsRun k (itemKind n)) } = sepB k n := by
  have e : gapB (some q) { x with brk := some (0, !joinsRun k (itemKind n)) } =
      bytesOf ((if (!joinsRun k (itemKind n)) = true then "\n\n" else "\n") ++ spaces (2 * 0)) := rfl
  rw [e, bytesOf_append, bytesOf_spaces]
  unfold sepB
  cases joinsRun k (itemKind n)
  · show bytesOf "\n\n" ++ List.replicate (2 * 0) 32 = [10, 10]
    rw [bytesOf_lflf]
    rfl
  · show bytesOf "\n" ++ List.replicate (2 * 0) 32 = [10]
    rw [bytesOf_lf]
    rfl

/-! ## Equations of rendering and tokens -/

theorem renderNode_leaf (d : Nat) (pend : Option (Nat × Bool)) (t : Tok) :
    renderNode d pend (.leaf t) = [{ tok := t, parent := "", brk := pend }] := by
  simp only [renderNode]

theorem renderNode_node (d : Nat) (pend : Option (Nat × Bool)) (p : String) (kids : List Tree) :
    renderNode d pend (.node p kids) = renderKids p d (splitHeader p kids) pend 0 false false kids := by
  simp only [renderNode]

theorem renderKids_nil (p : String) (d : Nat) (sp : Bool) (pend : Option (Nat × Bool)) (inside : Nat)
    (afterOpen inHeader : Bool) : renderKids p d sp pend inside afterOpen inHeader [] = [] := by
  simp only [renderKids]

theorem tokens_leaf (t : Tok) : (Tree.leaf t).tokens = [t] := by
  simp only [Tree.tokens]

theorem tokens_node (p : String) (ks : List Tree) : (Tree.node p ks).tokens = Tree.tokensList ks := by
  simp only [Tree.tokens]

theorem tokensList_nil : Tree.tokensList [] = [] := by
  simp only [Tree.tokensList]

theorem tokensList_cons (n : Tree) (ns : List Tree) :
    Tree.tokensList (n :: ns) = n.tokens ++ Tree.tokensList ns := by
  simp only [Tree.tokensList]

/-- The children of a node rendered from its start: a node child at depth
zero renders its own children with the line boundary given. -/
theorem renderKids_node0 (p : String) (d : Nat) (sp : Bool) (pend : Option (Nat × Bool)) (q : String)
    (kids rest : List Tree) :
    renderKids p d sp pend 0 false false (.node q kids :: rest) =
      renderKids q d (splitHeader q kids) pend 0 false false kids ++ renderKids p d sp none 0 false false rest := by
  rw [renderKids_node]
  simp [renderNode_node]

/-! ## The first piece of a node -/

theorem leafStep_init (p : String) (d : Nat) (sp : Bool) (pend : Option (Nat × Bool)) (s : String) :
    (leafStep p d sp pend 0 false false s).1 = pend ∧
      ∀ pend', (leafStep p d sp pend' 0 false false s).2 = (leafStep p d sp pend 0 false false s).2 := by
  unfold leafStep
  cases h1 : (s == "{" && blockRows.contains p) <;>
  cases h2 : (s == "}" && blockRows.contains p) <;>
  cases h3 : (s == "(" && sp) <;>
  cases h4 : (s == ")" && sp) <;>
  exact ⟨rfl, fun _ => rfl⟩

/-- The pieces with the first one's line boundary set. -/
def withBrk (pend : Option (Nat × Bool)) : List Piece → List Piece
  | [] => []
  | x :: xs => { x with brk := pend } :: xs

theorem withBrk_append (pend : Option (Nat × Bool)) (a b : List Piece) (h : a ≠ []) :
    withBrk pend (a ++ b) = withBrk pend a ++ b := by
  cases a with
  | nil => exact absurd rfl h
  | cons x xs => rfl

/-- Children that lead with a leaf give their first piece the line boundary
given, and nothing else depends on it. -/
theorem kids_first {ks : List Tree} (h : Leads ks) :
    ∀ (p : String) (d : Nat) (sp : Bool) (pend : Option (Nat × Bool)),
      renderKids p d sp pend 0 false false ks = withBrk pend (renderKids p d sp none 0 false false ks) ∧
        renderKids p d sp none 0 false false ks ≠ [] := by
  induction h with
  | @leaf t rest =>
    intro p d sp pend
    obtain ⟨h1, h2⟩ := leafStep_init p d sp pend t.text
    rw [renderKids_leaf, renderKids_leaf, h2 none, h1]
    exact ⟨rfl, List.cons_ne_nil _ _⟩
  | @node q kids rest hk ih =>
    intro p d sp pend
    have e : ∀ pd : Option (Nat × Bool), renderKids p d sp pd 0 false false (.node q kids :: rest) =
        renderKids q d (splitHeader q kids) pd 0 false false kids ++
          renderKids p d sp none 0 false false rest :=
      fun pd => renderKids_node0 p d sp pd q kids rest
    obtain ⟨e1, e2⟩ := ih q d (splitHeader q kids) pend
    rw [e pend, e none, e1, withBrk_append _ _ _ e2]
    exact ⟨rfl, fun h0 => e2 (List.append_eq_nil_iff.mp h0).1⟩

theorem node_first {n : Tree} (h : Leads [n]) (d : Nat) (pend : Option (Nat × Bool)) :
    renderNode d pend n = withBrk pend (renderNode d none n) ∧ renderNode d none n ≠ [] := by
  cases h with
  | leaf =>
    simp only [renderNode_leaf]
    exact ⟨rfl, List.cons_ne_nil _ _⟩
  | @node p kids _ hk =>
    simp only [renderNode_node]
    exact kids_first hk p d (splitHeader p kids) pend

/-! ## The lines inside a node -/

theorem innerBrk_deep {d e : Nat} {y : Piece} (he : d + 1 ≤ e) (h : y.brk = some (e, false)) : InnerBrk d y :=
  .inr (.inl ⟨e, h, he⟩)

theorem innerBrk_mono {d d' : Nat} {y : Piece} (hd : d ≤ d') (h : InnerBrk d' y) : InnerBrk d y := by
  rcases h with h | ⟨e, h, he⟩ | ⟨h, ht⟩
  · exact .inl h
  · exact innerBrk_deep (by omega) h
  · by_cases hdd : d' = d
    · subst hdd
      exact .inr (.inr ⟨h, ht⟩)
    · exact innerBrk_deep (by omega) h

/-- Every piece takes the line boundary given, or one inside the node. -/
def Inner (d : Nat) (pend : Option (Nat × Bool)) (L : List Piece) : Prop :=
  ∀ y ∈ L, y.brk = pend ∨ InnerBrk d y

theorem leafStep_props (p : String) (d : Nat) (sp : Bool) (pend : Option (Nat × Bool)) (inside : Nat)
    (afterOpen inHeader : Bool) (t : Tok) (hao : afterOpen = true → 1 ≤ inside) :
    ((leafStep p d sp pend inside afterOpen inHeader t.text).1 = pend ∨
      InnerBrk d { tok := t, parent := p, brk := (leafStep p d sp pend inside afterOpen inHeader t.text).1 }) ∧
    ((leafStep p d sp pend inside afterOpen inHeader t.text).2.2.1 = true →
      1 ≤ (leafStep p d sp pend inside afterOpen inHeader t.text).2.1) := by
  unfold leafStep
  by_cases h1 : (t.text == "{" && blockRows.contains p) = true
  · rw [ite_eq_left h1]
    exact ⟨.inl rfl, fun _ => Nat.le_add_left 1 inside⟩
  rw [ite_eq_right h1]
  by_cases h2 : (t.text == "}" && blockRows.contains p && decide (inside > 0)) = true
  · rw [ite_eq_left h2]
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h2
    have hpos : inside > 0 := h2.2
    have htext : t.text = "}" := h2.1.1
    refine ⟨.inr ?_, fun h => absurd h Bool.false_ne_true⟩
    by_cases hi : inside = 1
    · subst hi
      exact .inr (.inr ⟨by simp, .inl htext⟩)
    · exact innerBrk_deep (e := d + inside - 1) (by omega) rfl
  rw [ite_eq_right h2]
  by_cases h3 : (t.text == "(" && sp && inside == 0 && !inHeader) = true
  · rw [ite_eq_left h3]
    exact ⟨.inl rfl, fun h => absurd h Bool.false_ne_true⟩
  rw [ite_eq_right h3]
  by_cases h4 : (t.text == ")" && sp && inHeader) = true
  · rw [ite_eq_left h4]
    simp only [Bool.and_eq_true, beq_iff_eq] at h4
    have htext : t.text = ")" := h4.1.1
    exact ⟨.inr (.inr (.inr ⟨rfl, .inr htext⟩)), fun h => absurd h Bool.false_ne_true⟩
  rw [ite_eq_right h4]
  by_cases ha : afterOpen = true
  · rw [ite_eq_left ha]
    have hin := hao ha
    exact ⟨.inr (innerBrk_deep (e := d + inside) (by omega) rfl), fun h => absurd h Bool.false_ne_true⟩
  · rw [ite_eq_right ha]
    exact ⟨.inl rfl, fun h => absurd h Bool.false_ne_true⟩

mutual
theorem renderNode_inner : ∀ (d : Nat) (pend : Option (Nat × Bool)) (n : Tree),
    Inner d pend (renderNode d pend n)
  | d, pend, .leaf t => by
    intro y hy
    rw [renderNode_leaf] at hy
    have hy' : y = { tok := t, parent := "", brk := pend } := List.mem_singleton.mp hy
    subst hy'
    exact .inl rfl
  | d, pend, .node p kids => by
    rw [renderNode_node]
    exact renderKids_inner p d (splitHeader p kids) pend 0 false false kids (fun h => absurd h Bool.false_ne_true)

theorem renderKids_inner : ∀ (p : String) (d : Nat) (sp : Bool) (pend : Option (Nat × Bool)) (inside : Nat)
    (afterOpen inHeader : Bool) (ks : List Tree), (afterOpen = true → 1 ≤ inside) →
    Inner d pend (renderKids p d sp pend inside afterOpen inHeader ks)
  | _, _, _, _, _, _, _, [], _ => by
    intro y hy
    rw [renderKids_nil] at hy
    cases hy
  | p, d, sp, pend, inside, afterOpen, inHeader, .leaf t :: rest, hao => by
    rw [renderKids_leaf]
    obtain ⟨h1, h2⟩ := leafStep_props p d sp pend inside afterOpen inHeader t hao
    have ih := renderKids_inner p d sp none (leafStep p d sp pend inside afterOpen inHeader t.text).2.1
      (leafStep p d sp pend inside afterOpen inHeader t.text).2.2.1
      (leafStep p d sp pend inside afterOpen inHeader t.text).2.2.2 rest h2
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact h1
    · rcases ih y hy with h | h
      · exact .inr (.inl h)
      · exact .inr h
  | p, d, sp, pend, inside, afterOpen, inHeader, .node q kids :: rest, hao => by
    rw [renderKids_node]
    have ihr := renderKids_inner p d sp none inside false inHeader rest (fun h => absurd h Bool.false_ne_true)
    intro y hy
    rcases List.mem_append.mp hy with hy | hy
    · by_cases hi : inside > 0
      · rw [ite_eq_left hi] at hy
        rcases renderNode_inner (d + inside) (some (d + inside, false)) (.node q kids) y hy with h | h
        · exact .inr (innerBrk_deep (by omega) h)
        · exact .inr (innerBrk_mono (by omega) h)
      · rw [ite_eq_right hi] at hy
        by_cases hh : inHeader = true
        · rw [ite_eq_left hh] at hy
          rcases renderNode_inner (d + 1) (some (d + 1, false)) (.node q kids) y hy with h | h
          · exact .inr (innerBrk_deep (Nat.le_refl _) h)
          · exact .inr (innerBrk_mono (by omega) h)
        · rw [ite_eq_right hh] at hy
          exact renderNode_inner d pend (.node q kids) y hy
    · rcases ihr y hy with h | h
      · exact .inr (.inl h)
      · exact .inr h
end

/-! ## The tokens of the pieces -/

mutual
theorem renderNode_toks : ∀ (d : Nat) (pend : Option (Nat × Bool)) (n : Tree),
    (renderNode d pend n).map (·.tok) = n.tokens
  | _, _, .leaf _ => by
    simp only [renderNode_leaf, tokens_leaf, List.map_cons, List.map_nil]
  | d, pend, .node p kids => by
    rw [renderNode_node, tokens_node]
    exact renderKids_toks p d (splitHeader p kids) pend 0 false false kids

theorem renderKids_toks : ∀ (p : String) (d : Nat) (sp : Bool) (pend : Option (Nat × Bool)) (inside : Nat)
    (afterOpen inHeader : Bool) (ks : List Tree),
    (renderKids p d sp pend inside afterOpen inHeader ks).map (·.tok) = Tree.tokensList ks
  | _, _, _, _, _, _, _, [] => by
    simp only [renderKids_nil, tokensList_nil, List.map_nil]
  | p, d, sp, pend, inside, afterOpen, inHeader, .leaf t :: rest => by
    have ih := renderKids_toks p d sp none (leafStep p d sp pend inside afterOpen inHeader t.text).2.1
      (leafStep p d sp pend inside afterOpen inHeader t.text).2.2.1
      (leafStep p d sp pend inside afterOpen inHeader t.text).2.2.2 rest
    have e : Tree.tokensList (.leaf t :: rest) = t :: Tree.tokensList rest := by
      simp only [tokensList_cons, tokens_leaf, List.singleton_append]
    rw [renderKids_leaf, List.map_cons, ih, e]
  | p, d, sp, pend, inside, afterOpen, inHeader, .node q kids :: rest => by
    have e : Tree.tokensList (.node q kids :: rest) = (Tree.node q kids).tokens ++ Tree.tokensList rest :=
      tokensList_cons _ _
    have ih := renderKids_toks p d sp none inside false inHeader rest
    rw [renderKids_node, List.map_append, ih, e]
    by_cases hi : inside > 0
    · rw [ite_eq_left hi, renderNode_toks]
    · rw [ite_eq_right hi]
      by_cases hh : inHeader = true
      · rw [ite_eq_left hh, renderNode_toks]
      · rw [ite_eq_right hh, renderNode_toks]
end

/-- The pieces of an item that leads with a leaf: a first piece that takes
the line boundary given, and pieces whose line boundaries lie inside it. -/
theorem item_pieces {n : Tree} (h : Leads [n]) : ∃ (x : Piece) (xs : List Piece),
    (∀ pend, renderNode 0 pend n = { x with brk := pend } :: xs) ∧
      (∀ y ∈ xs, InnerBrk 0 y) ∧ x.tok :: xs.map (·.tok) = n.tokens := by
  obtain ⟨_, hne⟩ := node_first h 0 none
  cases hr : renderNode 0 none n with
  | nil => exact absurd hr hne
  | cons x xs =>
    refine ⟨x, xs, fun pend => ?_, fun y hy => ?_, ?_⟩
    · simp only [(node_first h 0 pend).1, hr, withBrk]
    · have hi := renderNode_inner 0 none n y (by rw [hr]; exact List.mem_cons_of_mem _ hy)
      rcases hi with hi | hi
      · exact .inl hi
      · exact hi
    · have := renderNode_toks 0 none n
      rw [hr] at this
      exact this

/-! ## The bytes of pieces -/

theorem layB_brk (p : Piece) (b : Option (Nat × Bool)) (xs : List Piece) :
    layB (some { p with brk := b }) xs = layB (some p) xs := by
  cases xs with
  | nil => rfl
  | cons y ys =>
    show gapB (some { p with brk := b }) y ++ bytesOf y.tok.text ++ layB (some y) ys =
      gapB (some p) y ++ bytesOf y.tok.text ++ layB (some y) ys
    rw [gapB_brk]

theorem layoutText_bytes : ∀ (ps : List Piece) (acc : String) (prev : Option Piece),
    bytesOf (layoutText acc prev ps) = bytesOf acc ++ layB prev ps ++ [10]
  | [], acc, prev => by
    show bytesOf (acc ++ "\n") = bytesOf acc ++ [] ++ [10]
    rw [bytesOf_append, bytesOf_lf, List.append_nil]
  | x :: rest, acc, prev => by
    rw [layoutText_cons, layoutText_bytes rest]
    show bytesOf (acc ++ layoutGap prev x ++ x.tok.text) ++ layB (some x) rest ++ [10] =
      bytesOf acc ++ (gapB prev x ++ bytesOf x.tok.text ++ layB (some x) rest) ++ [10]
    rw [bytesOf_append, bytesOf_append]
    simp only [gapB, List.append_assoc]

theorem layB_append : ∀ (prev : Option Piece) (a b : List Piece),
    layB prev (a ++ b) = layB prev a ++ layB (lastOr prev a) b
  | prev, [], b => by simp [layB, lastOr]
  | prev, x :: a, b => by
    show gapB prev x ++ bytesOf x.tok.text ++ layB (some x) (a ++ b) =
      gapB prev x ++ bytesOf x.tok.text ++ layB (some x) a ++ layB (lastOr (some x) a) b
    rw [layB_append (some x) a b]
    simp only [List.append_assoc]

theorem lastOr_some : ∀ (q : Piece) (xs : List Piece), ∃ r, lastOr (some q) xs = some r
  | q, [] => ⟨q, rfl⟩
  | _, x :: xs => lastOr_some x xs

theorem itemBytes_eq {n : Tree} {x : Piece} {xs : List Piece}
    (h : ∀ pend, renderNode 0 pend n = { x with brk := pend } :: xs) :
    itemBytes n = bytesOf x.tok.text ++ layB (some x) xs := by
  unfold itemBytes
  rw [h none]
  show bytesOf x.tok.text ++ layB (some { x with brk := none }) xs = _
  rw [layB_brk]

/-! ## A rendering is its items -/

theorem renderItems_some (k : String) (n : Tree) (rest : List Tree) :
    renderItems (some k) (n :: rest) =
      renderNode 0 (some (0, !joinsRun k (itemKind n))) n ++ renderItems (some (itemKind n)) rest := rfl

theorem renderItems_none (n : Tree) (rest : List Tree) :
    renderItems none (n :: rest) = renderNode 0 (some (0, false)) n ++ renderItems (some (itemKind n)) rest := rfl

theorem bodyB_cons (n : Tree) : ∀ rest : List Tree,
    bodyB (n :: rest) = itemBytes n ++ sepTo (itemKind n) rest ++ bodyB rest
  | [] => by simp [bodyB, sepTo]
  | _ :: _ => rfl

theorem layB_items : ∀ (ns : List Tree), (∀ n ∈ ns, Leads [n]) → ∀ (q : Piece) (k : String),
    layB (some q) (renderItems (some k) ns) = sepTo k ns ++ bodyB ns
  | [], _, _, _ => rfl
  | n :: rest, h, q, k => by
    obtain ⟨x, xs, hr, -, -⟩ := item_pieces (h n (by simp))
    obtain ⟨r, hrr⟩ := lastOr_some { x with brk := some (0, !joinsRun k (itemKind n)) } xs
    have ih := layB_items rest (fun m hm => h m (by simp [hm])) r (itemKind n)
    rw [renderItems_some, hr, List.cons_append]
    show gapB (some q) { x with brk := some (0, !joinsRun k (itemKind n)) } ++ bytesOf x.tok.text ++
        layB (some { x with brk := some (0, !joinsRun k (itemKind n)) })
          (xs ++ renderItems (some (itemKind n)) rest) =
      sepB k n ++ bodyB (n :: rest)
    rw [layB_append, hrr, ih, layB_brk, gapB_sep, bodyB_cons, itemBytes_eq hr]
    simp only [List.append_assoc]

theorem layB_render (ns : List Tree) (h : ∀ n ∈ ns, Leads [n]) :
    layB none (renderItems none ns) = bodyB ns := by
  cases ns with
  | nil => rfl
  | cons n rest =>
    obtain ⟨x, xs, hr, -, -⟩ := item_pieces (h n (by simp))
    obtain ⟨r, hrr⟩ := lastOr_some { x with brk := some (0, false) } xs
    have ih := layB_items rest (fun m hm => h m (by simp [hm])) r (itemKind n)
    rw [renderItems_none, hr, List.cons_append]
    show gapB none { x with brk := some (0, false) } ++ bytesOf x.tok.text ++
        layB (some { x with brk := some (0, false) }) (xs ++ renderItems (some (itemKind n)) rest) =
      bodyB (n :: rest)
    rw [layB_append, hrr, ih, layB_brk, gapB_none, bodyB_cons, itemBytes_eq hr]
    simp only [List.nil_append, List.append_assoc]

/-- The rendering of a record whose items lead with a leaf: its items with
the line ends between them, then one LF [FORM-2]. -/
theorem rendering_bytes (p : String) (ns : List Tree) (h : ∀ n ∈ ns, Leads [n]) :
    bytesOf (rendering (.node p ns)) = bodyB ns ++ [10] := by
  show bytesOf (layoutText "" none (renderItems none ns)) = bodyB ns ++ [10]
  rw [layoutText_bytes, layB_render ns h, bytesOf_empty, List.nil_append]

/-! ## No line inside an item begins with a lower byte -/

theorem quietAfter_append : ∀ (ls : Bool) (a b : Bytes),
    quietAfter ls (a ++ b) ↔ quietAfter ls a ∧ quietAfter (lastLF ls a) b
  | ls, [], b => by simp [quietAfter, lastLF]
  | ls, x :: a, b => by
    show ((ls = true → isLowerByte x = false) ∧ quietAfter (x == 10) (a ++ b)) ↔
      ((ls = true → isLowerByte x = false) ∧ quietAfter (x == 10) a) ∧ quietAfter (lastLF (x == 10) a) b
    rw [quietAfter_append (x == 10) a b, and_assoc]

theorem lastLF_append : ∀ (ls : Bool) (a b : Bytes), lastLF ls (a ++ b) = lastLF (lastLF ls a) b
  | _, [], _ => rfl
  | _, x :: a, b => lastLF_append (x == 10) a b

theorem beq_ten_false {x : Nat} (h : x ≠ 10) : (x == 10) = false := by
  simp [h]

theorem quiet_noLF : ∀ (w : Bytes), 10 ∉ w → quietAfter false w
  | [], _ => trivial
  | x :: w, h => by
    have hx : x ≠ 10 := by intro e; apply h; simp [e]
    have hw : 10 ∉ w := fun e => h (by simp [e])
    show (false = true → isLowerByte x = false) ∧ quietAfter (x == 10) w
    rw [beq_ten_false hx]
    exact ⟨fun e => absurd e Bool.false_ne_true, quiet_noLF w hw⟩

theorem lastLF_false_noLF : ∀ w : Bytes, 10 ∉ w → lastLF false w = false
  | [], _ => rfl
  | x :: w, h => by
    have hx : x ≠ 10 := by intro e; apply h; simp [e]
    show lastLF (x == 10) w = false
    rw [beq_ten_false hx]
    exact lastLF_false_noLF w (fun e => h (by simp [e]))

theorem lastLF_noLF : ∀ (ls : Bool) (w : Bytes), w ≠ [] → 10 ∉ w → lastLF ls w = false
  | _, [], h, _ => absurd rfl h
  | _, x :: w, _, h => by
    have hx : x ≠ 10 := by intro e; apply h; simp [e]
    show lastLF (x == 10) w = false
    rw [beq_ten_false hx]
    exact lastLF_false_noLF w (fun e => h (by simp [e]))

theorem quiet_spaces : ∀ (ls : Bool) (m : Nat), quietAfter ls (List.replicate m 32)
  | _, 0 => trivial
  | ls, m + 1 => by
    show (ls = true → isLowerByte 32 = false) ∧ quietAfter (32 == 10) (List.replicate m 32)
    exact ⟨fun _ => rfl, quiet_spaces _ m⟩

theorem lastLF_spaces : ∀ (ls : Bool) (m : Nat), lastLF ls (List.replicate (m + 1) 32) = false
  | _, 0 => rfl
  | _, m + 1 => lastLF_spaces (32 == 10) m

/-- The bytes after an item's first piece: no line that begins in them begins
with a lower byte, and they end inside a line. -/
theorem layB_quiet : ∀ (p : Piece) (xs : List Piece), (∀ y ∈ xs, InnerBrk 0 y ∧ TextOK y.tok.text) →
    quietAfter false (layB (some p) xs) ∧ (xs ≠ [] → lastLF false (layB (some p) xs) = false)
  | _, [], _ => ⟨trivial, fun h => absurd rfl h⟩
  | p, y :: ys, h => by
    obtain ⟨hy, hT1, hT2⟩ := h y (by simp)
    have ih := layB_quiet y ys (fun z hz => h z (by simp [hz]))
    -- the gap: no line in it begins with a lower byte, and a line it ends
    -- with begins with the piece's `}` or `)`
    have hG : quietAfter false (gapB (some p) y) ∧ (lastLF false (gapB (some p) y) = true →
        ∀ c w, bytesOf y.tok.text = c :: w → isLowerByte c = false) := by
      rcases hy with hb | ⟨e, hb, he⟩ | ⟨hb, ht⟩
      · rcases gapB_same p y hb with hg | hg <;> rw [hg]
        · exact ⟨trivial, fun h => absurd h Bool.false_ne_true⟩
        · exact ⟨And.intro (fun h => absurd h Bool.false_ne_true) trivial, fun h => absurd h Bool.false_ne_true⟩
      · rw [gapB_lineFalse p y e hb]
        have hm : 2 * e = (2 * e - 1) + 1 := by omega
        rw [hm]
        have hl : lastLF false (10 :: List.replicate (2 * e - 1 + 1) 32) = false :=
          lastLF_spaces (10 == 10) (2 * e - 1)
        exact ⟨And.intro (fun h => absurd h Bool.false_ne_true) (quiet_spaces _ _),
          fun h => absurd (hl.symm.trans h) Bool.false_ne_true⟩
      · rw [gapB_lineFalse p y 0 hb]
        refine ⟨And.intro (fun h => absurd h Bool.false_ne_true) trivial, fun _ c w hcw => ?_⟩
        rcases ht with ht | ht <;> rw [ht] at hcw
        · rw [bytesOf_close] at hcw
          cases hcw
          rfl
        · rw [bytesOf_paren] at hcw
          cases hcw
          rfl
    have hT : quietAfter false (gapB (some p) y ++ bytesOf y.tok.text) ∧
        lastLF false (gapB (some p) y ++ bytesOf y.tok.text) = false := by
      rw [quietAfter_append false (gapB (some p) y) (bytesOf y.tok.text),
        lastLF_append false (gapB (some p) y) (bytesOf y.tok.text)]
      refine ⟨⟨hG.1, ?_⟩, lastLF_noLF _ _ hT1 hT2⟩
      cases hb : bytesOf y.tok.text with
      | nil => exact absurd hb hT1
      | cons c w =>
        have hc : c ≠ 10 := by intro e; apply hT2; rw [hb, e]; simp
        have hw : 10 ∉ w := by intro e; apply hT2; rw [hb]; simp [e]
        show (lastLF false (gapB (some p) y) = true → isLowerByte c = false) ∧ quietAfter (c == 10) w
        rw [beq_ten_false hc]
        exact ⟨fun hl => hG.2 hl c w hb, quiet_noLF w hw⟩
    show quietAfter false (gapB (some p) y ++ bytesOf y.tok.text ++ layB (some y) ys) ∧
      (y :: ys ≠ [] → lastLF false (gapB (some p) y ++ bytesOf y.tok.text ++ layB (some y) ys) = false)
    rw [quietAfter_append false (gapB (some p) y ++ bytesOf y.tok.text) (layB (some y) ys),
      lastLF_append false (gapB (some p) y ++ bytesOf y.tok.text) (layB (some y) ys), hT.2]
    refine ⟨⟨hT.1, ih.1⟩, fun _ => ?_⟩
    cases ys with
    | nil => rfl
    | cons z zs => exact ih.2 (List.cons_ne_nil _ _)

/-- An item's bytes begin with no LF, and no line that begins inside them
begins with a lower byte. -/
theorem itemBytes_quiet {n : Tree} (h : Leads [n]) (hT : ∀ u ∈ n.tokens, TextOK u.text) :
    ItemQuiet (itemBytes n) := by
  obtain ⟨x, xs, hr, hin, htok⟩ := item_pieces h
  rw [itemBytes_eq hr]
  have hx : TextOK x.tok.text := hT x.tok (by rw [← htok]; simp)
  have hxs : ∀ y ∈ xs, InnerBrk 0 y ∧ TextOK y.tok.text := fun y hy =>
    ⟨hin y hy, hT y.tok (by rw [← htok]; exact List.mem_cons_of_mem _ (List.mem_map_of_mem hy))⟩
  obtain ⟨hq, -⟩ := layB_quiet x xs hxs
  obtain ⟨hne, hlf⟩ := hx
  unfold ItemQuiet
  cases hb : bytesOf x.tok.text with
  | nil => exact absurd hb hne
  | cons c w =>
    rw [hb] at hlf
    have hc : c ≠ 10 := by intro e; apply hlf; simp [e]
    have hw : 10 ∉ w := fun e => hlf (by simp [e])
    refine ⟨c, w ++ layB (some x) xs, by rw [List.cons_append], hc, ?_⟩
    rw [quietAfter_append false w, lastLF_false_noLF w hw]
    exact ⟨quiet_noLF w hw, hq⟩

end RenderInv

end Kernel
