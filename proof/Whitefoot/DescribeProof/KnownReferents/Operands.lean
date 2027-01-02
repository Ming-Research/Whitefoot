module

public import Whitefoot.DescribeProof.KnownReferents.Inputs
public import Whitefoot.DescribeProof.KnownReferents.Places

/-!
# Operands of the source and of a row over held values (part L8, #2193)

A row reads operands as written, except that a move of a generated holding
variable can stand for an entire operand. `Seen` keeps the tree in which the
reading checks a node, so that the same check applies to every subscript
and both endpoints. `source_inputs` supplies the hypotheses of the induction
over evaluations, also for a row that uses the generated variables.
-/

@[expose] public section


namespace Kernel.DescribeProof.KnownReferents

open RootTypes (Own Each Fit exprNames names_live names_apart own_child HeldAtoms written_single
  written_node written_leaf written_prod place_shape suffix_kids referent_written node_of)
open StateProof (mem_of_lookup)

variable {σ : StateSetting} {src : Source} {prm : RowParams} {sp : SourceStateParams σ}
  {consts : List (String × Owned)} {f : SourceFn} {q : SPos} {m : PartMove} {rd : ActReads σ}
  {a p t : Tree} {x : Tok} {steps : List Tree} {bare : Bool}

/-- An executable node and the tree that lists it at this position. The
tree can stop before a guard, so the derivation is needed only for the node. -/
structure Seen (f : SourceFn) (q : SPos) (a : Tree) : Prop where
  derived : Each RootTypes.Derived a
  listed : ∃ t, DeliveryProof.size t ≤ (t.tokens.length + 1) * 128 ∧ Own t a ∧
    ∀ e ∈ typedTrees t, (q, e) ∈ typedExprs f

theorem Seen.kid (h : Seen f q t) (ha : a ∈ t.kids) (is : a.prod ∈ exprNames) : Seen f q a := by
  obtain ⟨s, le, own, all⟩ := h.listed
  refine ⟨h.derived.kid ha, s, le, own_child le own ha (names_live _ is) ?_, all⟩
  unfold Listed.nestedIn
  rw [(names_apart _ is).1, (names_apart _ is).2, Bool.and_false] <;> rfl

theorem Seen.atom (h : Seen f q a) (is : a.prod = "atom") : (q, atomExpr a) ∈ typedExprs f := by
  obtain ⟨_, _, own, all⟩ := h.listed
  exact all _ (Listed.trees_atom own (.inl is))

theorem Seen.place (h : Seen f q p) (is : p.prod = "place") : (q, placeExpr p) ∈ typedExprs f := by
  obtain ⟨_, _, own, all⟩ := h.listed
  exact all _ (Listed.trees_place own is)

/-- Reading a moved part in the first row uses the place itself, with no
move marker. -/
inductive Operand (f : SourceFn) (q : SPos) (m : PartMove) : Tree → Prop
  | atom {a : Tree} : a.prod = "atom" → Seen f q (m.written a) → Operand f q m a
  | part {p : Tree} : p.prod = "place" → Seen f q (m.written p) → Operand f q m (.node "atom" [p])

/-- The names of a row include its temporary bindings. Both ways of looking
up a referent avoid fixed bindings, also inside an atomic guard. -/
structure RowNames (sp : SourceStateParams σ) (f : SourceFn) (q : SPos) (m : PartMove) (rd : ActReads σ) : Prop where
  names : ∀ x, rd.names.lookup x = (m.names q ++ scopeAt f q).lookup x
  atoms : HeldAtoms m.held
  refers : ∀ r R, rd.referent r = some R → ¬(sourceFixes sp f).Whole R
  place : ∀ r rp, rd.place r = some rp → ¬(sourceFixes sp f).Whole rp.root
  measure : ∀ p b how, rd.measure p = some (b, how) → ∃ s, p.kids = b.kids ++ [s] ∧ isReferentStep s = false
  fixed : ∀ r, (sourceFixes sp f).Whole r → rd.fixed r = true

theorem RowNames.scope (w : RowNames sp f q m rd) {y : String} (source : y.toList.head? ≠ some '#') :
    rd.names.lookup y = (scopeAt f q).lookup y := by
  rw [w.names, RootTypes.lookup_append]
  unfold PartMove.names
  rw [RootTypes.lookup_names, RootTypes.not_held w.atoms source] <;> rfl

theorem lower_atom {s : Tree} {o : Tok} {rest : List Tree} (h : Each Fit s)
    (hk : s.kids = .leaf o :: a :: rest) (range : hasNode s.kids "range_tail" = true) : a.prod = "atom" := by
  cases s with
  | leaf _ => cases hk
  | node pr ks =>
    obtain ⟨_, _, _, _, shape, _⟩ := h.self.1 range
    have hk : ks = .leaf o :: a :: rest := hk
    have eq := (List.cons.inj (List.cons.inj (hk.symm.trans shape)).2).1
    rw [eq] <;> rfl

/-- Offsets of a place in the second row are checked on the original tree.
The rewritten steps keep the production of each child. -/
theorem seen_offsets (atoms : HeldAtoms m.held) (seen : Seen f q (m.written p))
    (hk : p.kids = .node "pbase" [.leaf x] :: steps) : Offsets (Operand f q m) steps := by
  obtain ⟨_, prods, shape, _⟩ := place_shape atoms (seen.derived.imp fun _ h => h.fit) hk
  intro s hs o a rest kids
  have suffix := prods s hs
  have step := seen.kid (a := m.written s) (by
    rw [shape]
    exact List.mem_cons_of_mem _ (List.mem_map_of_mem hs)) (by rw [written_prod atoms, suffix]; decide)
  have mapped : (m.written s).kids = .leaf o :: m.written a :: rest.map m.written := by
    rw [suffix_kids suffix, kids, List.map_cons, List.map_cons, written_leaf]
  have atom : a.prod = "atom" → Operand f q m a := fun is =>
    .atom is (step.kid (by rw [mapped]; exact List.mem_cons_of_mem _ List.mem_cons_self)
      (by rw [written_prod atoms, is]; decide))
  refine ⟨atom, fun dots hi found => ?_⟩
  have member : Tree.node "range_tail" [m.written dots, m.written hi] ∈ (m.written s).kids := by
    rw [mapped]
    have eq : m.written (.node "range_tail" [dots, hi]) = .node "range_tail" [m.written dots, m.written hi] :=
      written_node (by decide) (by decide)
    rw [← eq]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map_of_mem (List.mem_of_find?_eq_some found)))
  have lo := lower_atom (step.derived.imp fun _ h => h.fit) mapped (RootTypes.has_kid member rfl)
  have tail := step.kid member (show "range_tail" ∈ exprNames by decide)
  have upper := RootTypes.tail_atom tail.derived.self
  refine ⟨atom ((written_prod atoms a).symm.trans lo), .atom ((written_prod atoms hi).symm.trans upper) ?_⟩
  exact tail.kid (List.mem_cons_of_mem _ List.mem_cons_self) (by rw [upper]; decide)

theorem source_path (w : RowNames sp f q m rd) (seen : Seen f q (m.written p))
    (use : throughReferent f q (m.written p) = true ∨ bare = true ∧ (m.written p).kids.length = 1) :
    PathInput (sourceFixes sp f) rd (Operand f q m) bare p := by
  intro x steps hk
  obtain ⟨_, prods, shape, plain⟩ := place_shape w.atoms (seen.derived.imp fun _ h => h.fit) hk
  refine ⟨fun r hr known => ?_, seen_offsets w.atoms seen hk⟩
  obtain ⟨R, points⟩ := known
  rw [w.scope plain] at hr
  rcases use with use | ⟨on, one⟩
  · right
    have first := through_first (steps := steps.map m.written) use (by rw [shape] <;> rfl) hr (Points.known points)
    cases steps with
    | nil => cases first
    | cons s rest =>
      have eq : isReferentStep (m.written s) = true := by simpa using first
      simpa using (referent_written w.atoms (prods s List.mem_cons_self)).symm.trans eq
  · left
    rw [shape] at one
    exact ⟨on, by simpa [Tree.kids] using one⟩

variable (reads : StateReading src prm sp consts) (hf : f ∈ src.fns)
include reads hf

theorem held_clear {y : String} (q : SPos) (word : y.toList.head? = some '#') :
    ¬(sourceFixes sp f).Whole (binderName y q) := by
  rintro ⟨R, pos, point⟩
  have head : (binderName y q).toList.head? = some '#' := by
    unfold binderName
    rw [String.toList_append, String.toList_append]
    cases hl : y.toList with
    | nil => rw [hl] at word; cases word
    | cons c l => rw [hl] at word; exact word
  rw [RootTypes.held_referent (RootTypes.words reads hf) head] at point
  cases point

/-- Nor does a name of that form in scope, which no source writes, stand for one. -/
theorem hidden_clear {y r : String} {q : SPos} (named : (scopeAt f q).lookup y = some r)
    (word : y.toList.head? = some '#') : ¬(sourceFixes sp f).Whole r := by
  rcases scope_from q _ _ _ (mem_of_lookup _ named) with mem | ⟨p, eq⟩
  · obtain ⟨p, _, eq⟩ := List.mem_map.1 mem
    cases eq
    rintro ⟨R, pos, point⟩
    rw [RootTypes.held_referent (RootTypes.words reads hf) word] at point
    cases point
  · have eq : r = binderName y p := eq
    rw [eq]
    exact held_clear reads hf p word

/-- A move of a generated holding variable cannot consume a source binding. -/
theorem held_path (w : RowNames sp f q m rd) {a : Tree} (held : m.held.lookup x.text = some a) :
    PathInput (sourceFixes sp f) rd (Operand f q m) false (.node "place" [.node "pbase" [.leaf x]]) := by
  intro y ss hk
  cases hk
  refine ⟨fun r hr known => ?_, fun s hs => by cases hs⟩
  rw [w.names, RootTypes.lookup_append] at hr
  unfold PartMove.names at hr
  rw [RootTypes.lookup_names, held] at hr
  cases hr
  exact absurd known (held_clear reads hf q (w.atoms _ (mem_of_lookup _ held)).1)

/-- The name in the read of a held offset stands for none either. -/
theorem slot_path (w : RowNames sp f q m rd) {o : Tok} {y : String}
    (saved : savedOffset? o (.node "place" [.node "pbase" [.leaf x]]) = some y) :
    PathInput (sourceFixes sp f) rd (Operand f q m) false (.node "place" [.node "pbase" [.leaf x]]) := by
  obtain ⟨_, _, kids, first, _⟩ := savedOffset_shape saved
  cases kids
  intro z ss hk
  cases hk
  refine ⟨fun r hr known => ?_, fun s hs => by cases hs⟩
  rw [w.names, RootTypes.lookup_append] at hr
  unfold PartMove.names at hr
  rw [RootTypes.lookup_names] at hr
  cases held : m.held.lookup x.text with
  | some a =>
    rw [held] at hr
    cases hr
    exact absurd known (held_clear reads hf q first)
  | none =>
    rw [held] at hr
    exact absurd known (hidden_clear reads hf hr first)

theorem read_input (w : RowNames sp f q m rd) (seen : Seen f q (m.written p)) (is : (m.written p).prod = "place") :
    PathInput (sourceFixes sp f) rd (Operand f q m) true p := by
  have use := copied reads hf (seen.place is)
  obtain ⟨ks, eq⟩ := node_of is (by decide)
  have checked : ((m.written p).kids.length == 1 || throughReferent f q (m.written p)) = true := by
    rw [eq] at use ⊢
    exact use
  apply source_path w seen
  rcases Bool.or_eq_true_iff.1 checked with h | h
  · exact .inr ⟨rfl, eq_of_beq h⟩
  · exact .inl h

/-- The name, shape and use conditions on a row give all five evaluations
their input conditions. -/
theorem source_inputs (w : RowNames sp f q m rd) : Inputs (sourceFixes sp f) rd (Operand f q m) := by
  refine ⟨w.refers, w.place, fun x r hr y => ?_, w.measure, w.fixed, ?_, ?_, ?_⟩
  · rw [w.names, RootTypes.lookup_append] at hr
    unfold PartMove.names at hr
    rw [RootTypes.lookup_names] at hr
    cases held : m.held.lookup x with
    | none =>
      rw [held] at hr
      exact scope_apart reads hf hr y
    | some a =>
      rw [held] at hr
      cases hr
      exact RootTypes.binder_no_referent _ y _
  · intro a amp p h hk
    cases h with
    | part is _ =>
      cases hk
      exact absurd is (show ("borrow_expr" : String) ≠ "place" by decide)
    | atom is seen =>
      obtain ⟨ks, rfl⟩ := node_of is (by decide)
      have hk : ks = [.node "borrow_expr" [amp, p]] := hk
      subst ks
      rw [written_single, written_node (p := "borrow_expr") (by decide) (by decide)] at seen
      change Seen f q (.node "atom" [.node "borrow_expr" [m.written amp, m.written p]]) at seen
      have borrow := seen.kid (a := .node "borrow_expr" [m.written amp, m.written p]) List.mem_cons_self (show "borrow_expr" ∈ exprNames by decide)
      have place := RootTypes.borrow_place borrow.derived.self
      have target := borrow.kid (a := m.written p) (List.mem_cons_of_mem _ List.mem_cons_self)
        (by rw [place]; decide)
      exact source_path w target (.inl (Bool.and_eq_true_iff.1 (copied reads hf (seen.atom rfl))).1)
  · intro a word p h hk
    cases h with
    | part _ _ => cases hk
    | atom is seen =>
      obtain ⟨ks, rfl⟩ := node_of is (by decide)
      have hk : ks = [.leaf word, p] := hk
      subst ks
      have original : m.written (.node "atom" [.leaf word, p]) = .node "atom" [.leaf word, m.written p] →
          PathInput (sourceFixes sp f) rd (Operand f q m) false p := by
        intro eq
        rw [eq] at seen
        intro x steps kids
        have inAtom : m.written p ∈ (Tree.node "atom" [.leaf word, m.written p]).kids :=
          List.mem_cons_of_mem _ List.mem_cons_self
        have fit := (seen.derived.kid inAtom).imp fun _ h => h.fit
        obtain ⟨_, _, shape, _⟩ := place_shape w.atoms fit kids
        have target := seen.kid inAtom (by rw [shape]; exact (show "place" ∈ exprNames by decide))
        exact source_path w target (.inl (copied reads hf (seen.atom rfl))) x steps kids
      cases hw : movedWhole? "atom" [.leaf word, p] with
      | none =>
        refine original ?_
        rw [RootTypes.written_kept hw (by decide), List.map_cons, written_leaf] <;> rfl
      | some y =>
        obtain ⟨_, _, t, e, name⟩ := RootTypes.moved_whole hw
        cases e
        rcases name with ⟨_, name⟩ | saved
        · cases held : m.held.lookup y with
          | none =>
            refine original ?_
            rw [RootTypes.written_unheld hw held, RootTypes.written_one (p := "place") _ (by decide) (by decide),
              RootTypes.written_base]
          | some a =>
            rw [← name] at held
            exact held_path reads hf w held
        · exact slot_path reads hf w saved
  · intro a p h hk
    cases h with
    | part is seen =>
      cases hk
      exact read_input reads hf w seen ((written_prod w.atoms _).trans is)
    | atom is seen =>
      obtain ⟨ks, rfl⟩ := node_of is (by decide)
      have hk : ks = [p] := hk
      subst ks
      rw [written_single] at seen
      intro x steps kids
      have fit := (seen.derived.kid (k := m.written p) List.mem_cons_self).imp fun _ h => h.fit
      obtain ⟨_, _, shape, _⟩ := place_shape w.atoms fit kids
      have target := seen.kid (a := m.written p) List.mem_cons_self (by rw [shape]; exact (show "place" ∈ exprNames by decide))
      exact read_input reads hf w target (by rw [shape] <;> rfl) x steps kids

end Kernel.DescribeProof.KnownReferents
