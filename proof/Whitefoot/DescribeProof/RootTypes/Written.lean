module

public import Whitefoot.DescribeProof.RootTypes.Selected
public import Whitefoot.DescribeProof.RootTypes.Trees

/-!
# A tree over held values and the tree the source wrote (#2031)

The second row of a statement that moves a part reads moves of the bindings
that hold its values, and `PartMove.written` gives the source's tree for one of
its trees. A name of such a binding starts with `#`, which no word of a source
does, so the rewriting changes the atoms alone: a place has the same base, the
same path and the same measure (`StepsAs.written`, `measured_written`), and a
call the same callee.
-/

@[expose] public section


namespace Kernel.DescribeProof.RootTypes

/-- The bindings that hold a part move's values have names no source writes,
and what they hold are atoms. -/
def HeldAtoms (held : List (String × Tree)) : Prop :=
  ∀ x ∈ held, x.1.toList.head? = some '#' ∧ ∃ ks, x.2 = .node "atom" ks

theorem HeldAtoms.nil : HeldAtoms [] := fun _ h => by cases h

/-! ## One node -/

/-- Nodes of two productions are two trees. -/
theorem node_apart {p q : String} {ks ls : List Tree} (apart : p ≠ q) : Tree.node p ks ≠ .node q ls :=
  fun e => apart (Tree.node.inj e).1

theorem moved_whole {p x : String} {kids : List Tree} (h : movedWhole? p kids = some x) :
    p = "atom" ∧ ∃ t, ((∃ w, kids = [.leaf w, .node "place" [.node "pbase" [.leaf t]]]) ∨
      kids = [.node "place" [.node "pbase" [.leaf t]]]) ∧ t.text = x := by
  unfold movedWhole? at h
  split at h
  · cases h
    exact ⟨rfl, _, .inl ⟨_, rfl⟩, rfl⟩
  · cases h
    exact ⟨rfl, _, .inr rfl, rfl⟩
  · cases h

/-- An atom of two parts that names a whole binding moves it. -/
theorem moved_two {p x : String} {a b : Tree} (h : movedWhole? p [a, b] = some x) :
    p = "atom" ∧ ∃ w t, [a, b] = [.leaf w, .node "place" [.node "pbase" [.leaf t]]] ∧ t.text = x := by
  obtain ⟨is, t, ⟨w, e⟩ | e, name⟩ := moved_whole h
  · exact ⟨is, w, t, e, name⟩
  · cases e

theorem not_whole {p : String} {kids : List Tree}
    (no : ∀ w t, kids ≠ [.leaf w, .node "place" [.node "pbase" [.leaf t]]])
    (bare : ∀ t, kids ≠ [.node "place" [.node "pbase" [.leaf t]]]) : movedWhole? p kids = none := by
  cases h : movedWhole? p kids with
  | none => rfl
  | some x =>
    obtain ⟨_, t, ⟨w, e⟩ | e, _⟩ := moved_whole h
    · exact absurd e (no w t)
    · exact absurd e (bare t)

variable {m : PartMove}

theorem writtenAll_map : ∀ ks : List Tree, m.writtenAll ks = ks.map m.written
  | [] => by rw [PartMove.writtenAll]; rfl
  | k :: ks => by rw [PartMove.writtenAll, writtenAll_map ks]; rfl

theorem written_leaf (t : Tok) : m.written (.leaf t) = .leaf t := by rw [PartMove.written]

theorem written_kept {p : String} {kids : List Tree} (h : movedWhole? p kids = none) (hc : p ≠ "callee") :
    m.written (.node p kids) = .node p (kids.map m.written) := by
  rw [PartMove.written, h]
  show (if (p == "callee") = true then Tree.node p kids else Tree.node p (m.writtenAll kids)) = _
  rw [ite_eq_right (by simpa using hc), writtenAll_map]

theorem written_callee (kids : List Tree) : m.written (.node "callee" kids) = .node "callee" kids := by
  have h : movedWhole? "callee" kids = none := by
    cases h : movedWhole? "callee" kids with
    | none => rfl
    | some x => exact absurd (moved_whole h).1 (by decide)
  rw [PartMove.written, h]
  show (if ("callee" == "callee") = true then Tree.node "callee" kids else Tree.node "callee" (m.writtenAll kids)) = _
  rw [ite_eq_left (by decide)]

theorem written_held {p x : String} {kids : List Tree} {a : Tree} (h : movedWhole? p kids = some x)
    (held : m.held.lookup x = some a) : m.written (.node p kids) = a := by
  rw [PartMove.written, h]
  exact congrArg (fun o => Option.getD o (.node p kids)) held

theorem written_unheld {p x : String} {kids : List Tree} (h : movedWhole? p kids = some x)
    (none_ : m.held.lookup x = none) : m.written (.node p kids) = .node p kids := by
  rw [PartMove.written, h]
  exact congrArg (fun o => Option.getD o (.node p kids)) none_

theorem written_node {p : String} {kids : List Tree} (atom : p ≠ "atom") (callee : p ≠ "callee") :
    m.written (.node p kids) = .node p (kids.map m.written) := by
  refine written_kept ?_ callee
  cases h : movedWhole? p kids with
  | none => rfl
  | some x => exact absurd (moved_whole h).1 atom

theorem written_one {p : String} (k : Tree) (atom : p ≠ "atom") (callee : p ≠ "callee") :
    m.written (.node p [k]) = .node p [m.written k] :=
  written_node atom callee

/-- An atom of one tree that is no whole binding. -/
theorem written_single (k : Tree) (no : ∀ t, k ≠ .node "place" [.node "pbase" [.leaf t]]) :
    m.written (.node "atom" [k]) = .node "atom" [m.written k] :=
  written_kept (not_whole (fun _ _ e => by cases e) fun t e => no t (List.cons.inj e).1) (by decide)

/-- An atom that reads one tree keeps it, or reads a binding that holds a value. -/
theorem written_read (k : Tree) : m.written (.node "atom" [k]) = .node "atom" [m.written k] ∨
    ∃ t a, k = .node "place" [.node "pbase" [.leaf t]] ∧ m.held.lookup t.text = some a ∧
      m.written (.node "atom" [k]) = a := by
  by_cases whole : ∃ t, k = .node "place" [.node "pbase" [.leaf t]]
  · obtain ⟨t, rfl⟩ := whole
    have is : movedWhole? "atom" [.node "place" [.node "pbase" [.leaf t]]] = some t.text := rfl
    cases held : m.held.lookup t.text with
    | some a => exact .inr ⟨t, a, rfl, held, written_held is held⟩
    | none =>
      have base : m.written (.node "pbase" [.leaf t]) = .node "pbase" [.leaf t] := by
        rw [written_node (by decide) (by decide), List.map_singleton, written_leaf]
      refine .inl ?_
      rw [written_unheld is held, written_node (p := "place") (by decide) (by decide), List.map_singleton, base]
  · exact .inl (written_single k fun t e => whole ⟨t, e⟩)

/-- An atom that reads one tree keeps it, where no binding of that name holds a value. -/
theorem written_bare (k : Tree)
    (free : ∀ t : Tok, k = .node "place" [.node "pbase" [.leaf t]] → m.held.lookup t.text = none) :
    m.written (.node "atom" [k]) = .node "atom" [m.written k] := by
  rcases written_read (m := m) k with same | ⟨t, a, e, held, _⟩
  · exact same
  · rw [free t e] at held
    cases held

theorem written_expr (a : Tree) : m.written (atomExpr a) = atomExpr (m.written a) :=
  written_node (by decide) (by decide)

theorem written_borrow (p : Tree) : m.written (borrowOf p) = borrowOf (m.written p) := by
  show m.written (atomExpr (.node "atom" [.node "borrow_expr" [wordLeaf "&", p]])) = _
  have inner : m.written (.node "borrow_expr" [wordLeaf "&", p]) =
      .node "borrow_expr" [m.written (wordLeaf "&"), m.written p] := written_node (by decide) (by decide)
  have word : m.written (wordLeaf "&") = wordLeaf "&" := written_leaf _
  rw [written_expr, written_single _ (fun _ => node_apart (by decide)), inner, word] <;> rfl

theorem map_same {f : Tree → Tree} : ∀ {ks : List Tree}, (∀ k ∈ ks, f k = k) → ks.map f = ks
  | [], _ => rfl
  | k :: ks, h => by rw [List.map_cons, h k List.mem_cons_self, map_same fun x hx => h x (List.mem_cons_of_mem _ hx)]

/-- A node over words alone is the source's own. -/
theorem written_words {s : Tree} (words : ∀ k ∈ s.kids, ∃ t, k = .leaf t) : m.written s = s := by
  cases s with
  | leaf t => exact written_leaf t
  | node p ks =>
    by_cases hc : p = "callee"
    · subst hc
      exact written_callee ks
    · have whole : movedWhole? p ks = none := not_whole (fun w t e => by
        obtain ⟨t', e'⟩ := words (.node "place" [.node "pbase" [.leaf t]])
          (by show _ ∈ ks; rw [e]; exact List.mem_cons_of_mem _ List.mem_cons_self)
        cases e') fun t e => by
        obtain ⟨t', e'⟩ := words (.node "place" [.node "pbase" [.leaf t]])
          (by show _ ∈ ks; rw [e]; exact List.mem_cons_self)
        cases e'
      have same : ks.map m.written = ks := map_same fun k hk => by
        obtain ⟨t, rfl⟩ := words k hk
        exact written_leaf t
      rw [written_kept whole hc, same]

theorem written_base (x : Tok) : m.written (.node "pbase" [.leaf x]) = .node "pbase" [.leaf x] :=
  written_words fun _ hk => ⟨x, List.mem_singleton.1 hk⟩

theorem suffix_kids {s : Tree} (is : s.prod = "psuffix") : (m.written s).kids = s.kids.map m.written := by
  cases s with
  | leaf t => exact absurd is (by simp [Tree.prod])
  | node p ks =>
    have is : p = "psuffix" := is
    subst is
    rw [written_node (p := "psuffix") (by decide) (by decide)] <;> rfl

variable (atoms : HeldAtoms m.held)
include atoms

theorem written_prod (t : Tree) : (m.written t).prod = t.prod := by
  cases t with
  | leaf t => rw [written_leaf]
  | node p kids =>
    cases h : movedWhole? p kids with
    | none =>
      by_cases hc : p = "callee"
      · subst hc
        rw [written_callee]
      · rw [written_kept h hc]
        exact Eq.refl p
    | some x =>
      cases ha : m.held.lookup x with
      | none => rw [written_unheld h ha]
      | some a =>
        obtain ⟨_, ks, e⟩ := atoms _ (StateProof.mem_of_lookup _ ha)
        have e : a = .node "atom" ks := e
        rw [written_held h ha, e]
        show "atom" = p
        exact (moved_whole h).1.symm

theorem has_written (q : String) : ∀ ks : List Tree, hasNode (ks.map m.written) q = hasNode ks q
  | [] => rfl
  | k :: ks => by
    have ih := has_written q ks
    unfold hasNode at ih ⊢
    rw [List.map_cons, List.any_cons, List.any_cons, written_prod atoms, ih]

/-- A word comes of that word. -/
theorem written_word {t : Tree} {w : Tok} (h : m.written t = .leaf w) : t = .leaf w := by
  cases t with
  | leaf t => rwa [written_leaf] at h
  | node p kids =>
    cases hm : movedWhole? p kids with
    | none =>
      by_cases hc : p = "callee"
      · subst hc
        rw [written_callee] at h
        cases h
      · rw [written_kept hm hc] at h
        cases h
    | some x =>
      cases ha : m.held.lookup x with
      | none =>
        rw [written_unheld hm ha] at h
        cases h
      | some a =>
        obtain ⟨_, ks, e⟩ := atoms _ (StateProof.mem_of_lookup _ ha)
        have e : a = .node "atom" ks := e
        rw [written_held hm ha, e] at h
        cases h

/-! ## The steps of a place -/

theorem range_written {s : Tree} (is : s.prod = "psuffix") :
    hasNode (m.written s).kids "range_tail" = hasNode s.kids "range_tail" := by
  rw [suffix_kids is, has_written atoms]

/-- Substitution changes the offset atom, but keeps the subscript that
resumes a place walk after a range. -/
theorem runElement_written {s : Tree} (is : s.prod = "psuffix") :
    runElementStep (m.written s) = runElementStep s := by
  unfold runElementStep
  rw [suffix_kids is]
  cases s.kids with
  | nil => rfl
  | cons o rest =>
    cases o with
    | leaf t =>
      cases rest with
      | nil => rw [List.map_cons, written_leaf, List.map_nil]
      | cons a more =>
        rw [List.map_cons, written_leaf, List.map_cons]
        dsimp only
        rw [written_prod atoms, has_written atoms]
    | node pr ks =>
      rw [List.map_cons]
      cases h : m.written (.node pr ks) with
      | leaf w => cases written_word atoms h
      | node _ _ => rfl

/-- Replacing the held operands leaves the final range at the same
position and rewrites its relative steps in order. -/
theorem runSuffix_written {front rest last tail : List Tree} {pr pr' : String}
    (is : ∀ s ∈ rest, s.prod = "psuffix")
    (cut : runSuffix? (.node pr front) rest = some (.node pr last, tail)) :
    runSuffix? (.node pr' (front.map m.written)) (rest.map m.written) =
      some (.node pr' (last.map m.written), tail.map m.written) := by
  have ranges : (rest.map m.written).any (fun s => hasNode s.kids "range_tail") =
      rest.any (fun s => hasNode s.kids "range_tail") := by
    clear cut
    induction rest with
    | nil => rfl
    | cons s ss ih =>
      rw [List.map_cons, List.any_cons, List.any_cons, range_written atoms (is s List.mem_cons_self)]
      rw [ih fun a ha => is a (List.mem_cons_of_mem _ ha)]
  unfold runSuffix? at cut ⊢
  rw [ranges]
  split at cut
  · next many =>
    rw [ite_eq_left many]
    have atStep : ∀ (test : Tree → Bool), (∀ s ∈ rest, test (m.written s) = test s) →
        ∀ i : Nat, (rest.map m.written)[i]?.any test = rest[i]?.any test := by
      intro test same i
      rw [List.getElem?_map]
      cases h : rest[i]? with
      | none => rfl
      | some a => exact same a (List.mem_of_getElem? h)
    have range := atStep (fun s => hasNode s.kids "range_tail") (fun s hs => range_written atoms (is s hs))
    have elem := atStep runElementStep (fun s hs => runElement_written atoms (is s hs))
    have head : (rest.map m.written).head?.any runElementStep = rest.head?.any runElementStep := by
      have eq := elem 0
      cases rest <;> exact eq
    unfold laterRun? at cut ⊢
    simp only [List.length_map, range, head, elem]
    obtain ⟨i, hit, cut⟩ := Option.bind_eq_some_iff.1 cut
    obtain ⟨a, first, cut⟩ := Option.bind_eq_some_iff.1 cut
    obtain ⟨b, between, cut⟩ := Option.bind_eq_some_iff.1 cut
    refine Option.bind_eq_some_iff.2 ⟨i, hit, Option.bind_eq_some_iff.2 ⟨a, first,
      Option.bind_eq_some_iff.2 ⟨b, between, ?_⟩⟩⟩
    change some (Tree.node pr (front ++ rest.take (i + 1)), rest.drop (i + 1)) = some (.node pr last, tail) at cut
    cases cut
    rw [List.map_append, List.map_take, List.map_drop] <;> rfl
  · next one =>
    rw [ite_eq_right one]
    cases cut
    rfl

theorem referent_written {s : Tree} (is : s.prod = "psuffix") : isReferentStep (m.written s) = isReferentStep s := by
  unfold isReferentStep
  rw [suffix_kids is]
  cases s.kids with
  | nil => rfl
  | cons a l =>
    cases l with
    | cons b l =>
      rw [List.map_cons, List.map_cons]
      generalize m.written a = a'
      cases a <;> cases a' <;> rfl
    | nil =>
      cases a with
      | leaf t =>
        have e : [Tree.leaf t].map m.written = [.leaf t] := by rw [List.map_cons, written_leaf, List.map_nil]
        rw [e]
      | node p ks =>
        rw [List.map_cons]
        cases h : m.written (.node p ks) with
        | leaf w => cases written_word atoms h
        | node _ _ => rfl

theorem StepAs.written {s : Tree} {st : SStep} (is : s.prod = "psuffix") (h : StepAs s st) :
    StepAs (m.written s) st := by
  obtain ⟨h1, h2, h3⟩ := h
  have words : (∀ i, st ≠ .index i) → wildStep s = some st → ∀ k ∈ s.kids, ∃ t, k = .leaf t := fun named w => by
    unfold wildStep at w
    split at w
    · next o f hk =>
      intro k mem
      rw [hk] at mem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl <;> exact ⟨_, rfl⟩
    · next o v o' f hk =>
      intro k mem
      rw [hk] at mem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩
    · split at w
      · cases w
        exact absurd rfl (named _)
      · cases w
    · cases w
  cases st with
  | field f =>
    rw [written_words (words (fun _ e => by cases e) h3)]
    exact ⟨h1, h2, h3⟩
  | payload v f =>
    rw [written_words (words (fun _ e => by cases e) h3)]
    exact ⟨h1, h2, h3⟩
  | index i =>
    obtain ⟨w, o, a, more, hk, ha⟩ := h3
    have kids : (m.written s).kids = .leaf o :: m.written a :: more.map m.written := by
      rw [suffix_kids is, hk, List.map_cons, List.map_cons, written_leaf]
    have ha' : (m.written a).prod = "atom" := (written_prod atoms a).trans ha
    refine ⟨(range_written atoms is).trans h1, ?_, ?_, o, _, _, kids, ha'⟩
    · unfold selectsMany at h2 ⊢
      rw [hk] at h2
      rw [kids]
      dsimp only at h2 ⊢
      rw [ha', has_written atoms]
      rwa [ha] at h2
    · unfold wildStep at w ⊢
      rw [hk] at w
      rw [kids]
      cases a with
      | leaf _ => exact absurd ha (by simp [Tree.prod])
      | node ap aks =>
        cases h : m.written (.node ap aks) with
        | leaf _ =>
          rw [h] at ha'
          exact absurd ha' (by simp [Tree.prod])
        | node _ _ => exact w

theorem StepsAs.written : ∀ {ss : List Tree} {path : SPath}, (∀ s ∈ ss, s.prod = "psuffix") → StepsAs ss path →
    StepsAs (ss.map m.written) path
  | [], [], _, _ => trivial
  | s :: _, _ :: _, is, ⟨h, hs⟩ =>
    ⟨h.written atoms (is s List.mem_cons_self), StepsAs.written (fun x hx => is x (List.mem_cons_of_mem _ hx)) hs⟩
  | [], _ :: _, _, h => False.elim h
  | _ :: _, [], _, h => False.elim h

theorem Below.written {steps : List Tree} {held : Bool} {path : SPath} (is : ∀ s ∈ steps, s.prod = "psuffix")
    (h : Below steps held path) : Below (steps.map m.written) held path := by
  obtain ⟨first, as⟩ := h
  refine ⟨?_, ?_⟩
  · cases steps with
    | nil => exact first
    | cons s l =>
      have first : (isReferentStep s || false) = held := first
      show (isReferentStep (m.written s) || false) = held
      rw [referent_written atoms (is s List.mem_cons_self), first]
  · cases held with
    | false => exact StepsAs.written atoms is as
    | true =>
      show StepsAs ((steps.map m.written).drop 1) path
      rw [← List.map_drop]
      exact StepsAs.written atoms (fun s hs => is s (List.mem_of_mem_drop hs)) as

/-! ## A place -/

/-- A place whose written tree is one the source writes is itself a place over
the same base, a source's name, and steps. -/
theorem place_shape {p : Tree} {x : Tok} {steps : List Tree} (fit : Each Fit (m.written p))
    (hk : p.kids = .node "pbase" [.leaf x] :: steps) :
    p = .node "place" (.node "pbase" [.leaf x] :: steps) ∧ (∀ s ∈ steps, s.prod = "psuffix") ∧
      m.written p = .node "place" (.node "pbase" [.leaf x] :: steps.map m.written) ∧
      x.text.toList.head? ≠ some '#' := by
  cases p with
  | leaf _ => cases hk
  | node q l =>
    have hk : l = .node "pbase" [.leaf x] :: steps := hk
    subst hk
    by_cases callee : q = "callee"
    · subst callee
      rw [written_callee] at fit
      exact absurd (fit.self.2.1 (has_kid List.mem_cons_self rfl)) (by decide)
    · have e : m.written (.node q (.node "pbase" [.leaf x] :: steps)) =
          .node q (.node "pbase" [.leaf x] :: steps.map m.written) := by
        have whole : movedWhole? q (.node "pbase" [.leaf x] :: steps) = none :=
          not_whole (fun _ _ e => by cases e) fun _ e => node_apart (by decide) (List.cons.inj e).1
        rw [written_kept whole callee, List.map_cons, written_base]
      rw [e] at fit
      have is : q = "place" := fit.self.2.1 (has_kid List.mem_cons_self rfl)
      subst is
      refine ⟨rfl, fun s hs => ?_, e, ?_⟩
      · rw [← written_prod atoms s]
        exact fit.self.2.2 rfl _ (List.mem_map_of_mem hs)
      · exact ((fit.kid (k := .node "pbase" [.leaf x]) List.mem_cons_self).kid (k := .leaf x) List.mem_cons_self).self

omit atoms in
/-- The measure a place ends in is the written place's. -/
theorem measured_words {prm : RowParams} {src : Source} {p : Tree} (h : (measured? prm src p).isSome = true) :
    ∃ q ks, p = .node q ks ∧ (measured? prm src (m.written p)).isSome = true := by
  cases p with
  | leaf _ => cases h
  | node q ks =>
    refine ⟨q, ks, rfl, ?_⟩
    unfold measured? namedLast? at h ⊢
    cases last : ks.getLast? with
    | none =>
      have last : (Tree.node q ks).kids.getLast? = none := last
      rw [last] at h
      cases h
    | some s =>
      have last' : (Tree.node q ks).kids.getLast? = some s := last
      rw [last'] at h
      dsimp only at h
      have ⟨a, b, two⟩ : ∃ a b, s.kids = [.leaf a, .leaf b] := by
        split at h
        · next a b two => exact ⟨a, b, two⟩
        · cases h
      have words : ∀ k ∈ s.kids, ∃ t, k = .leaf t := fun k hk => by
        rw [two] at hk
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with rfl | rfl <;> exact ⟨_, rfl⟩
      have same : (m.written (.node q ks)).kids.getLast? = some s := by
        by_cases callee : q = "callee"
        · subst callee
          rw [written_callee]
          exact last
        · rw [written_kept (not_whole (fun w t e => ?_) fun t e => ?_) callee]
          · show (ks.map m.written).getLast? = _
            rw [List.getLast?_map, last]
            exact congrArg some (written_words words)
          · rw [e] at last
            cases last
            cases two
          · rw [e] at last
            cases last
            cases two
      rw [same]
      dsimp only
      rw [two] at h ⊢
      dsimp only at h ⊢
      cases hm : prm.measure src s with
      | none => simp [hm] at h
      | some how => simp [hm]

omit atoms in
/-- The measure a place ends in is the one the written place ends in. -/
theorem measured_same {prm : RowParams} {src : Source} {p b : Tree} {how : MeasureRead}
    (h : measured? prm src p = some (b, how)) : ∃ b', measured? prm src (m.written p) = some (b', how) := by
  unfold measured? at h ⊢
  obtain ⟨⟨base, s⟩, named, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨is, measure, same⟩ := Option.map_eq_some_iff.1 h
  cases same
  suffices ∃ base', namedLast? (m.written p) = some (base', s) by
    obtain ⟨base', eq⟩ := this
    refine ⟨base', ?_⟩
    rw [eq, Option.bind_some]
    dsimp only
    rw [measure, Option.map_some]
  unfold namedLast? at named ⊢
  split at named
  · next last step =>
    split at named
    · next u w two =>
      have is : last = s := congrArg Prod.snd (Option.some.inj named)
      have words : ∀ k ∈ last.kids, ∃ t, k = .leaf t := fun k hk => by
        rw [two] at hk
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with rfl | rfl <;> exact ⟨_, rfl⟩
      have same : (m.written p).kids.getLast? = some last := by
        cases p with
        | leaf _ => cases step
        | node q ks =>
          have step : ks.getLast? = some last := step
          by_cases callee : q = "callee"
          · subst callee
            rw [written_callee]
            exact step
          · rw [written_kept (not_whole (fun w t e => ?_) fun t e => ?_) callee]
            · show (ks.map m.written).getLast? = _
              rw [List.getLast?_map, step]
              exact congrArg some (written_words words)
            · rw [e] at step
              cases step
              cases two
            · rw [e] at step
              cases step
              cases two
      rw [same]
      dsimp only
      rw [two]
      exact ⟨_, congrArg (fun s => some (_, s)) is⟩
    · cases named
  · cases named

theorem measured_none {prm : RowParams} {src : Source} {x : Tok} {steps : List Tree}
    (is : ∀ s ∈ steps, s.prod = "psuffix")
    (h : measured? prm src (.node "place" (.node "pbase" [.leaf x] :: steps)) = none) :
    measured? prm src (.node "place" (.node "pbase" [.leaf x] :: steps.map m.written)) = none := by
  cases back : measured? prm src (.node "place" (.node "pbase" [.leaf x] :: steps.map m.written)) with
  | none => rfl
  | some r =>
    exfalso
    unfold measured? namedLast? at back h
    have last : (Tree.node "place" (.node "pbase" [.leaf x] :: steps.map m.written)).kids.getLast? =
        ((Tree.node "place" (.node "pbase" [.leaf x] :: steps)).kids.getLast?).map m.written := by
      have e : Tree.node "pbase" [.leaf x] :: steps.map m.written =
          (Tree.node "pbase" [.leaf x] :: steps).map m.written := by rw [List.map_cons, written_base]
      show (Tree.node "pbase" [.leaf x] :: steps.map m.written).getLast? =
        ((Tree.node "pbase" [.leaf x] :: steps).getLast?).map m.written
      rw [e, List.getLast?_map]
    rw [last] at back
    cases at_ : (Tree.node "place" (.node "pbase" [.leaf x] :: steps)).kids.getLast? with
    | none =>
      rw [at_] at back
      cases back
    | some s =>
      rw [at_] at back h
      rw [Option.map_some] at back
      dsimp only at back h
      have two : ∃ a b, (m.written s).kids = [.leaf a, .leaf b] := by
        split at back
        · next a b two => exact ⟨a, b, two⟩
        · cases back
      obtain ⟨a, b, two⟩ := two
      have words : s.kids = [.leaf a, .leaf b] := by
        have mem : s ∈ Tree.node "pbase" [.leaf x] :: steps := List.mem_of_getLast? at_
        rcases List.mem_cons.1 mem with rfl | hs
        · rw [written_base] at two
          cases two
        · rw [suffix_kids (is s hs)] at two
          cases hk : s.kids with
          | nil =>
            rw [hk] at two
            cases two
          | cons k l =>
            rw [hk, List.map_cons] at two
            injection two with e1 e2
            cases l with
            | nil => cases e2
            | cons k2 l =>
              rw [List.map_cons] at e2
              injection e2 with e2 e3
              cases l with
              | cons _ _ => cases e3
              | nil => rw [written_word atoms e1, written_word atoms e2]
      have same : m.written s = s := written_words fun k hk => by
        rw [words] at hk
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with rfl | rfl <;> exact ⟨_, rfl⟩
      rw [same, words] at back
      rw [words] at h
      dsimp only at back h
      cases hm : prm.measure src s with
      | none => simp [hm] at back
      | some how => simp [hm] at h

/-- A run borrow stays one. -/
theorem run_written {q q' : String} {b : Tree} {above : List Tree} {s : Tree} {run : RunBorrow}
    (is : s.prod = "psuffix") (h : runBorrow? (.node q (b :: (above ++ [s]))) = some run) :
    ∃ run', runBorrow? (.node q' (b :: (above.map m.written ++ [m.written s]))) = some run' := by
  have own : ∀ (l : List Tree) (z : Tree), (b :: (l ++ [z])).getLast? = some z := fun l z => by
    rw [← List.cons_append]
    exact List.getLast?_concat
  unfold runBorrow? at h
  obtain ⟨last, hl, h⟩ := Option.bind_eq_some_iff.1 h
  have hl : (b :: (above ++ [s])).getLast? = some last := hl
  rw [own] at hl
  cases hl
  split at h
  · next o lo rest hk =>
    obtain ⟨tail, hf, h⟩ := Option.bind_eq_some_iff.1 h
    split at h
    · next d hi =>
      have kids : (m.written s).kids = .leaf o :: m.written lo :: rest.map m.written := by
        rw [suffix_kids is, hk, List.map_cons, List.map_cons, written_leaf]
      have found : (rest.map m.written).find? (fun k => k.prod == "range_tail") =
          some (.node "range_tail" [m.written d, m.written hi]) := by
        rw [List.find?_map]
        have same : ((fun k : Tree => k.prod == "range_tail") ∘ m.written) = fun k => k.prod == "range_tail" :=
          funext fun k => by
            show ((m.written k).prod == "range_tail") = _
            rw [written_prod atoms]
        rw [same, hf]
        exact congrArg some (written_node (by decide) (by decide))
      have last : (Tree.node q' (b :: (above.map m.written ++ [m.written s]))).kids.getLast? = some (m.written s) :=
        own (above.map m.written) (m.written s)
      refine Option.isSome_iff_exists.1 ?_
      unfold runBorrow?
      rw [last]
      simp only [Option.bind_eq_bind, Option.bind_some, kids, found] <;> rfl
    · cases h
  · cases h

end Kernel.DescribeProof.RootTypes
