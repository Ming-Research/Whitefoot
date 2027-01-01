module

public import Whitefoot.DescribeProof.RootTypes.Operands

/-!
# The type of the root a reference refers to (#2031)

`referentAt` names the root a reference binding refers to the whole of, over
the references it was made from. Each `let` on the way borrows the whole of a
binding or of a referent, or copies a reference, so the source gives both ends
one type (`let_refers`). So the root is a binding of the type the reference
refers to, or the referent of a binding that refers to that type
(`referent_type`).
-/

@[expose] public section


namespace Kernel.DescribeProof.RootTypes

open DeliveryProof (kid_ref inv_seqCons inv_seqNil inv_term inv_alt)
open StateProof StateProof.Extend

/-! ## A `let` of one name -/

theorem paren_formed :
    (match formSegment 0 (bytesOf "(") with
     | Except.ok [u] => u.shape == Shape.punct
     | _ => false) = true := by
  decide +kernel

/-- A `let` whose value is not a call's results or a place writes one name. -/
theorem let_right {s r : Tree} (h : Derived s) (is : s.prod = "let_stmt") (mem : r ∈ s.kids)
    (right : r.prod ∈ letRights) :
    ∃ k x o, s = .node "let_stmt" [.leaf k, .leaf x, .leaf o, r] ∧ x.shape = .lower := by
  obtain ⟨ks, rfl⟩ := node_of is (by decide)
  have mem : r ∈ ks := mem
  cases r with
  | leaf _ => exact absurd (show "" ∈ letRights from right) (by decide)
  | node q l =>
  have right : q ∈ letRights := right
  obtain ⟨pr, hp, shape⟩ := h
  have rhs : pr.rhs = .seq [.k "let", .alt [
      .seq [.term .ident, .k "=", .alt [.r "ordinary_let_rhs", .r "propagate_let_rhs", .r "value_match", .r "value_if"]],
      .seq [.k "(", .term .ident, .plus (.seq [.k ",", .term .ident]), .k ")", .k "=", .r "call", .k ";"],
      .seq [.alt [.term .typeid, .r "type_path"], .k "(",
        .opt (.alt [.seq [.r "fieldbind_list", .opt (.seq [.k ",", .k ".."])], .k ".."]), .k ")", .k "=",
        .opt (.k "move"), .r "place", .k ";"]]] :=
    DeliveryProof.rhs_of (n := "let_stmt") (by decide +kernel) hp
  rw [rhs] at shape
  obtain ⟨_, _, rfl, h1, t1⟩ := inv_seqCons shape
  obtain ⟨k, rfl, _⟩ := inv_term h1
  obtain ⟨m, _, rfl, h2, t2⟩ := inv_seqCons t1
  cases inv_seqNil t2
  obtain ⟨y, hy, g⟩ := inv_alt h2
  have mem : Tree.node q l ∈ m := by
    rcases List.mem_append.1 mem with mem | mem
    · cases List.mem_singleton.1 mem
    · rwa [List.append_nil] at mem
  have named := kid_ref g mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl | rfl
  · obtain ⟨_, _, rfl, g1, g2⟩ := inv_seqCons g
    obtain ⟨x, rfl, ident⟩ := inv_term g1
    obtain ⟨_, _, rfl, g3, g4⟩ := inv_seqCons g2
    obtain ⟨o, rfl, _⟩ := inv_term g3
    obtain ⟨right_, _, rfl, g5, g6⟩ := inv_seqCons g4
    cases inv_seqNil g6
    obtain ⟨t, rfl⟩ : ∃ t, right_ = [t] := by
      obtain ⟨z, hz, g7⟩ := inv_alt g5
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl <;> (obtain ⟨_, e⟩ := ref_one g7; exact ⟨_, e⟩)
    have low : x.shape = .lower := eq_of_beq (Bool.and_eq_true_iff.1 ident).1
    simp only [List.mem_append, List.mem_singleton, List.not_mem_nil, or_false] at mem
    rcases mem with mem | mem | mem
    · cases mem
    · cases mem
    · subst mem
      exact ⟨k, x, o, rfl, low⟩
  · simp only [letRights, List.mem_cons, List.not_mem_nil, or_false] at right
    rcases right with rfl | rfl | rfl | rfl <;> exact absurd named (by decide +kernel)
  · simp only [letRights, List.mem_cons, List.not_mem_nil, or_false] at right
    rcases right with rfl | rfl | rfl | rfl <;> exact absurd named (by decide +kernel)

/-- A `let` with an ordinary right side writes one name. -/
theorem let_shape {s rhs : Tree} (h : Derived s) (is : s.prod = "let_stmt")
    (right : s.kids.find? (·.prod == "ordinary_let_rhs") = some rhs) :
    ∃ k x o, s = .node "let_stmt" [.leaf k, .leaf x, .leaf o, rhs] ∧ x.shape = .lower :=
  let_right h is (List.mem_of_find?_eq_some right) (by
    have named : rhs.prod = "ordinary_let_rhs" := eq_of_beq (by have is := List.find?_some right; exact is)
    rw [named]
    decide)

/-- Such a `let` binds its name after it. -/
theorem let_binds {s0 rhs : Tree} {k x o : Tok} (hs : s0.stmt = .node "let_stmt" [.leaf k, .leaf x, .leaf o, rhs])
    (low : x.shape = .lower) (shaped : x.readable = true) : bindsAfter s0 = [x.text] := by
  have paren : x.text ≠ "(" := fun e => by
    have p := readable_text paren_formed (by decide) shaped e
    rw [low] at p
    cases p
  have form : formOf (.node "let_stmt" [.leaf k, .leaf x, .leaf o, rhs]) = none := by
    simp [formOf, low, paren]
  unfold bindsAfter
  dsimp only
  rw [hs, form] <;> rfl

variable {σ : StateSetting} {src : Source} {prm : RowParams} {sp : SourceStateParams σ} {f : SourceFn}
  {bound : List (String × Owned)} {rootTy : String → Option σ.Ty} {pageTy : σ.Ty → Option σ.Ty} {pos : SPos}

/-- A binding has the type the form of its statement gives it. -/
theorem MapGiven.binding (map : MapGiven prm sp src f rootTy pageTy) (here : pos ∈ fnPositions f) {s0 : Tree}
    (hs : stmtAt f.body pos = some s0) {b : String} {ty : Option σ.Ty} (mem : (b, ty) ∈ introduced prm sp src f pos s0) :
    ∃ t, ty = some t ∧ Fixed prm sp src f b t := by
  suffices all : ∀ rootTy pageTy, MapGiven prm sp src f rootTy pageTy → ∃ t, ty = some t ∧ rootTy b = some t by
    obtain ⟨t, e, _⟩ := all _ _ map
    refine ⟨t, e, fun rootTy' pageTy' map' => ?_⟩
    obtain ⟨t', e', h⟩ := all _ _ map'
    cases e.symm.trans e'
    exact h
  intro rootTy pageTy map
  refine map.given (ty, rootTy b) ?_
  unfold typeEquations
  refine List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨(pos, s0), ?_, ?_⟩))
  · unfold statementsOf
    exact List.mem_filterMap.2 ⟨pos, here, by rw [hs]; rfl⟩
  · exact List.mem_map.2 ⟨(b, ty), mem, rfl⟩

/-- A `let`'s expression is typed at the statement, and its name has the
expression's type. -/
theorem let_typed (reads : StateReading src prm sp bound) (hf : f ∈ src.fns) (map : MapGiven prm sp src f rootTy pageTy)
    (here : pos ∈ fnPositions f) {s0 : Tree} (hs : stmtAt f.body pos = some s0) (is : s0.stmt.prod = "let_stmt")
    {w : Tree} {x : Tok} {rest : List Tree} {rhs e : Tree} (hk : s0.stmt.kids = w :: .leaf x :: rest)
    (right : s0.stmt.kids.find? (·.prod == "ordinary_let_rhs") = some rhs)
    (expr : rhs.kids.find? (·.prod == "expr") = some e) :
    Root s0.stmt ∧ beforeGuard s0 = s0.stmt ∧ Own s0.stmt e ∧ e.prod = "expr" ∧
      ∃ ty, sp.exprTy f pos e = some ty ∧ Fixed prm sp src f (binderName x.text pos) ty := by
  have R : Root s0.stmt := root_of (down_stmt (each_down Derived)
    (down_stmtAt (each_down Derived) (body_derived reads hf) hs))
  obtain ⟨k, x', o, shape, low⟩ := let_shape R.derived.self is right
  have same : x = x' := by
    rw [shape] at hk
    have hk := (List.cons.inj (List.cons.inj hk).2).1
    cases hk
    rfl
  subst same
  have shaped : x.readable = true := (R.derived.kid (k := .leaf x) (by rw [hk]; simp)).self
  have isRhs : rhs.prod = "ordinary_let_rhs" := eq_of_beq (by have is := List.find?_some right; exact is)
  have isExpr : e.prod = "expr" := eq_of_beq (by have is := List.find?_some expr; exact is)
  have noOutcome : propagated? s0.stmt = none := by
    have none_ : s0.stmt.kids.find? (·.prod == "propagate_let_rhs") = none := by
      refine List.find?_eq_none.2 fun y hy => ?_
      rw [shape] at hy
      have hy : y ∈ [Tree.leaf k, .leaf x, .leaf o, rhs] := hy
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      have word : ¬(("" : String) == "propagate_let_rhs") = true := by decide
      rcases hy with rfl | rfl | rfl | rfl
      · exact word
      · exact word
      · exact word
      · rw [isRhs]
        decide
    unfold propagated?
    rw [none_] <;> rfl
  have own : Own s0.stmt rhs := by
    refine own_child R.small (Own.self (t := s0.stmt) (by rw [is]; decide)) (List.mem_of_find?_eq_some right)
      (by rw [isRhs]; decide) ?_
    unfold Listed.nestedIn
    rw [isRhs, is] <;> rfl
  have whole : beforeGuard s0 = s0.stmt :=
    Listed.no_guard (by rw [is]; decide) (no_when R.derived (by rw [is]; decide))
  refine ⟨R, whole, own.kid R (List.mem_of_find?_eq_some expr) (by rw [isExpr]; decide), isExpr, ?_⟩
  refine map.binding here hs (b := binderName x.text pos) (ty := sp.exprTy f pos e) ?_
  unfold introduced
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ ?_)))
  simp [is, noOutcome, right, expr, let_binds shape low shaped]

/-! ## The whole of what a place starts from -/

/-- A place whose last tree is one word borrows no run. -/
theorem no_run {p l : Tree} {t : Tok} (last : p.kids.getLast? = some l) (one : l.kids = [.leaf t]) :
    runBorrow? p = none := by
  simp [runBorrow?, last, one]

/-- Such a place ends in no subscript, so a borrow of it selects no entries. -/
theorem no_entries {key : Tree → Option KeyOffset} {p l : Tree} {t : Tok} (last : p.kids.getLast? = some l)
    (one : l.kids = [.leaf t]) : entriesBorrow? key p = none := by
  simp [entriesBorrow?, placedLast?, last, one]

/-- Such a place names no measure. -/
theorem no_measure {p l : Tree} {t : Tok} (last : p.kids.getLast? = some l) (one : l.kids = [.leaf t]) :
    measured? prm src p = none := by
  simp [measured?, namedLast?, last, one]

theorem reached_whole (o : Option σ.Ty) (held : Bool) : reachedTy pageTy o held [] = startTy o held := by
  unfold reachedTy
  cases startTy o held with
  | none => rfl
  | some t =>
    show reachedPath pageTy t [] = some t
    unfold reachedPath
    rfl

/-- A typed place that is the whole of a binding, or of its referent, has the
type of that. -/
theorem whole_type (map : MapGiven prm sp src f rootTy pageTy) {pr : String} {y : Tok} {steps : List Tree} {b : String}
    (mem : (pos, placeExpr (.node pr (.node "pbase" [.leaf y] :: steps))) ∈ typedExprs f)
    (hb : (scopeAt f pos).lookup y.text = some b) {held : Bool} (below : Below steps held []) {l : Tree} {t : Tok}
    (last : (Tree.node "pbase" [.leaf y] :: steps).getLast? = some l) (one : l.kids = [.leaf t]) :
    ∃ ty, startTy (rootTy b) held = some ty ∧
      sp.exprTy f pos (placeExpr (.node pr (.node "pbase" [.leaf y] :: steps))) = some ty := by
  have fixed := fixed_place (prm := prm) (sp := sp) (src := src) (rootTy := rootTy) (pageTy := pageTy) (f := f) pos pr
    (.node "pbase" [.leaf y] :: steps)
  rw [no_measure (p := .node pr (.node "pbase" [.leaf y] :: steps)) last one, ite_eq_right (by decide),
    sourcePlaceTy_plain (no_entries (p := .node pr (.node "pbase" [.leaf y] :: steps)) last one)] at fixed
  unfold selectedTy at fixed
  rw [parts_below (p := .node pr (.node "pbase" [.leaf y] :: steps)) rfl (sourceRoot_scope hb) below] at fixed
  obtain ⟨ty, e, h⟩ := map.expr mem fixed
  have e : reachedTy pageTy (rootTy b) held [] = some ty := e
  rw [reached_whole] at e
  exact ⟨ty, e, h⟩

/-- What a place with no step but a referent's starts from is of the type a
reference to it refers to. -/
theorem let_refers (reads : StateReading src prm sp bound) (hf : f ∈ src.fns) (map : MapGiven prm sp src f rootTy pageTy)
    (here : pos ∈ fnPositions f) {s0 : Tree} (hs : stmtAt f.body pos = some s0) {r : String} {p : Tree}
    (from_ : FromLet s0.stmt pos r p) {y : Tok} {steps : List Tree} (hk : p.kids = .node "pbase" [.leaf y] :: steps)
    {b : String} (hb : (scopeAt f pos).lookup y.text = some b) {held : Bool} (below : Below steps held [])
    {l : Tree} {t : Tok} (last : (Tree.node "pbase" [.leaf y] :: steps).getLast? = some l) (one : l.kids = [.leaf t]) :
    startTy (rootTy b) held = (rootTy r).bind σ.referent := by
  obtain ⟨is, w, x, rest, rhs, e, ak, kids, same, right, expr, atom, refers⟩ := from_
  obtain ⟨R, whole, own, isExpr, ty, hty, hroot⟩ := let_typed reads hf map here hs is kids right expr
  have hroot := hroot _ _ map
  rw [same] at hroot
  have listed : ∀ {e}, e ∈ typedTrees s0.stmt → (pos, e) ∈ typedExprs f := fun h =>
    Listed.typed_at here hs (by rw [whole]; exact h)
  have typed : (pos, e) ∈ typedExprs f := listed (Listed.trees_expr own isExpr)
  obtain ⟨ek, rfl⟩ := node_of isExpr (by decide)
  have atom : ek = [.node "atom" ak] := atom
  subst atom
  unfold referredPlace? at refers
  split at refers
  · next amp p' hak =>
    cases refers
    have hak : ak = [.node "borrow_expr" [amp, p]] := hak
    subst hak
    have outright : borrowedOutright (.node "expr" [.node "atom" [.node "borrow_expr" [amp, p]]]) = some p := by
      unfold borrowedOutright
      have none_ : runBorrow? p = none := no_run (by rw [hk]; exact last) one
      show (if (runBorrow? p).isSome = true then none else some p) = _
      rw [none_] <;> rfl
    obtain ⟨u, hu, hp⟩ := reads.types.borrows f hf _ typed p ty outright hty
    have noDescriptor : descriptorBorrow? (prm.storage src) p = none := by
      have suffix : p.kids.getLast? = some l := by rw [hk]; exact last
      simp [descriptorBorrow?, suffix, one]
    unfold BorrowTarget at hp
    rw [noDescriptor] at hp
    have atomOwn := own.kid R List.mem_cons_self (show "atom" ∈ exprNames by decide)
    have borrow := atomOwn.kid R List.mem_cons_self (show "borrow_expr" ∈ exprNames by decide)
    cases p with
    | leaf _ => cases hk
    | node pr ks =>
      have hk : ks = .node "pbase" [.leaf y] :: steps := hk
      subst hk
      have isPlace : pr = "place" :=
        ((borrow.derived R).kid (k := .node pr (.node "pbase" [.leaf y] :: steps))
          (List.mem_cons_of_mem _ List.mem_cons_self)).self.fit.2.1 rfl
      subst isPlace
      have place := borrow.kid R (List.mem_cons_of_mem _ List.mem_cons_self) (show "place" ∈ exprNames by decide)
      obtain ⟨v, h1, h2⟩ := whole_type map (listed (Listed.trees_place place rfl)) hb below last one
      have hp : sp.exprTy f pos (placeExpr (.node "place" (.node "pbase" [.leaf y] :: steps))) = some u := hp
      rw [hp] at h2
      cases h2
      rw [h1, hroot, Option.bind_some, hu]
  · next base hak =>
    cases refers
    have hak : ak = [.node "place" [base]] := hak
    subst hak
    obtain ⟨e1, e2⟩ := List.cons.inj (show [base, .node "psuffix" [wordLeaf "^"]] = _ from hk)
    subst e1 e2
    have ref : true = held := below.1
    subst ref
    obtain ⟨v, h1, h2⟩ := whole_type (steps := []) (held := false) (pr := "place") map typed hb ⟨rfl, trivial⟩ rfl rfl
    have h1 : rootTy b = some v := h1
    have h2 : sp.exprTy f pos (.node "expr" [.node "atom" [.node "place" [.node "pbase" [.leaf y]]]]) = some v := h2
    rw [hty] at h2
    cases h2
    rw [h1, hroot] <;> rfl
  · cases refers

/-! ## The references on the way -/

/-- The referent the code introduces with a reference binding is named by it. -/
theorem static_name {r root : String} (h : (staticRefs f pos).lookup r = some root) : root = referentName r := by
  have mem := StateProof.mem_of_lookup _ h
  unfold staticRefs at mem
  rcases List.mem_append.1 mem with mem | mem
  · obtain ⟨x, _, e⟩ := List.mem_map.1 mem
    cases e
    rfl
  · obtain ⟨at_, _, mem⟩ := List.mem_flatMap.1 mem
    split at mem
    · split at mem
      · obtain ⟨⟨x, t⟩, _, e⟩ := List.mem_map.1 mem
        cases e
        rfl
      · cases mem
    · cases mem

theorem mapM_nil {α β : Type} {g : α → Option β} : ∀ {l : List α}, l.mapM g = some [] → l = []
  | [], _ => rfl
  | a :: l, h => by
    rw [List.mapM_cons] at h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
    cases h

/-- Where the steps read below a reference add no path and no run, there are
none. -/
theorem empty_below {above : ReferentPlace} {below : List Tree} {path payload : SPath}
    (wild : wildPath (below.partition fun s => hasNode s.kids "range_tail").2 = some path)
    (noPath : above.path ++ path ++ payload = [])
    (noRun : (above.run || !(below.partition fun s => hasNode s.kids "range_tail").1.isEmpty) = false) :
    below = [] ∧ payload = [] ∧ above.path = [] ∧ above.run = false := by
  rw [List.partition_eq_filter_filter] at wild noRun
  dsimp only at wild noRun
  obtain ⟨noPath, noPayload⟩ := List.append_eq_nil_iff.1 noPath
  obtain ⟨noAbove, noSel⟩ := List.append_eq_nil_iff.1 noPath
  obtain ⟨noRun, noRange⟩ := Bool.or_eq_false_iff.1 noRun
  subst noSel
  refine ⟨List.eq_nil_iff_forall_not_mem.2 fun s mem => ?_, noPayload, noAbove, noRun⟩
  have selected := mapM_nil wild
  cases ranged : hasNode s.kids "range_tail" with
  | true =>
    have mem : s ∈ below.filter fun s => hasNode s.kids "range_tail" := List.mem_filter.2 ⟨mem, ranged⟩
    cases e : below.filter fun s => hasNode s.kids "range_tail" with
    | nil =>
      rw [e] at mem
      cases mem
    | cons _ _ =>
      rw [e] at noRange
      cases noRange
  | false =>
    refine List.eq_nil_iff_forall_not_mem.1 selected s (List.mem_filter.2 ⟨List.mem_filter.2 ⟨mem, ?_⟩, ?_⟩)
    · simp [ranged]
    · simp [ranged]

/-- What a reference to a whole root says of the root's type: it is a binding
of the type the reference `r` refers to, or the referent of a binding that
refers to that type. -/
def Refers (σ : StateSetting) (f : SourceFn) (rootTy : String → Option σ.Ty) (root r : String) : Prop :=
  (∃ b ∈ bindingRoots f, root = referentName b ∧ (rootTy b).bind σ.referent = (rootTy r).bind σ.referent) ∨
    (root ∈ bindingRoots f ∧ rootTy root = (rootTy r).bind σ.referent)

theorem within_refers (reads : StateReading src prm sp bound) (hf : f ∈ src.fns)
    (map : MapGiven prm sp src f rootTy pageTy) : ∀ (n : Nat) (at_ : SPos) (r : String) (rp : ReferentPlace),
    referentWithin f (fnPositions f) n at_ r = some rp → r ∈ bindingRoots f → rp.path = [] → rp.run = false →
      Refers σ f rootTy rp.root r := by
  intro n
  induction n with
  | zero =>
    intro at_ r rp h
    unfold referentWithin at h
    cases h
  | succ n ih =>
    intro at_ r rp h bound path run
    unfold referentWithin at h
    obtain ⟨_, h⟩ := guarded h
    split at h
    · next root static =>
      cases h
      exact .inl ⟨r, bound, static_name static, rfl⟩
    · obtain ⟨⟨formed, p, payload⟩, source, h⟩ := Option.bind_eq_some_iff.1 h
      dsimp only at h
      split at h
      · next y steps hk =>
        obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨here, s0, hs, from_⟩ := source_of source
        have from_ : payload = [] → FromLet s0.stmt formed r p := fun none_ => by
          rcases from_ with ⟨from_, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, e⟩
          · exact from_
          · rw [none_] at e
            cases e
        have bound' := scope_root here hb
        cases steps with
        | nil =>
          obtain ⟨_, start, h⟩ := Option.bind_eq_some_iff.1 h
          cases start
          obtain ⟨sel, wild, h⟩ := Option.bind_eq_some_iff.1 h
          cases h
          obtain ⟨_, none_, _, _⟩ := empty_below (above := { root := b }) (below := []) wild path run
          exact .inr ⟨bound',
            let_refers reads hf map here hs (from_ none_) hk hb (held := false) ⟨rfl, trivial⟩ rfl rfl⟩
        | cons s rest =>
          dsimp only at h
          split at h
          · next ref =>
            obtain ⟨_, start, h⟩ := Option.bind_eq_some_iff.1 h
            obtain ⟨above, inner, e⟩ := Option.map_eq_some_iff.1 start
            cases e
            obtain ⟨sel, wild, h⟩ := Option.bind_eq_some_iff.1 h
            cases h
            obtain ⟨last, none_, noAbove, noRun⟩ := empty_below (above := above) (below := rest) wild path run
            subst last
            obtain ⟨t, one⟩ : ∃ t, s.kids = [.leaf t] := by
              unfold isReferentStep at ref
              split at ref
              · next t ht => exact ⟨t, ht⟩
              · cases ref
            have same : (rootTy b).bind σ.referent = (rootTy r).bind σ.referent :=
              let_refers reads hf map here hs (from_ none_) hk hb (held := true)
                ⟨by simp [ref], trivial⟩ (l := s) rfl one
            rcases ih formed b above inner bound' noAbove noRun with ⟨b', hb', e, h⟩ | ⟨h1, h2⟩
            · exact .inl ⟨b', hb', e, h.trans same⟩
            · exact .inr ⟨h1, h2.trans same⟩
          · obtain ⟨_, start, h⟩ := Option.bind_eq_some_iff.1 h
            cases start
            obtain ⟨sel, wild, h⟩ := Option.bind_eq_some_iff.1 h
            cases h
            obtain ⟨last, _⟩ := empty_below (above := { root := b }) (below := s :: rest) wild path run
            cases last
      · cases h

/-- The root a reference binding refers to the whole of has the type it refers
to. -/
theorem referent_type (reads : StateReading src prm sp bound) (hf : f ∈ src.fns)
    (map : MapGiven prm sp src f rootTy pageTy) {r root : String} (bound : r ∈ bindingRoots f)
    (h : referentAt f pos r = some root) : Refers σ f rootTy root r := by
  unfold referentAt referentPlaceAt at h
  obtain ⟨rp, within, h⟩ := Option.bind_eq_some_iff.1 h
  split at h
  · next whole =>
    cases h
    obtain ⟨empty, run⟩ := Bool.and_eq_true_iff.1 whole
    exact within_refers reads hf map _ _ _ _ within bound (List.isEmpty_iff.1 empty) (by simpa using run)
  · cases h

/-- So where each binding's root and each binding's referent have the source's
types, so has each root a reference refers to. -/
theorem roots_referent (reads : StateReading src prm sp bound) (hf : f ∈ src.fns)
    (map : MapGiven prm sp src f rootTy pageTy) {st : State σ}
    (bindings : ∀ b ∈ bindingRoots f, ∀ ver, st.rootVer b = some ver → st.tyOf ver = rootTy b)
    (own : ∀ b ∈ bindingRoots f, ∀ ver, st.rootVer (referentName b) = some ver →
      st.tyOf ver = (rootTy b).bind σ.referent) :
    ∀ b ∈ bindingRoots f, ∀ root, root = referentName b ∨ referentAt f pos b = some root →
      ∀ ver, st.rootVer root = some ver → st.tyOf ver = (rootTy b).bind σ.referent := by
  intro b hb root is ver hv
  rcases is with rfl | is
  · exact own b hb ver hv
  · rcases referent_type reads hf map hb is with ⟨b', hb', rfl, same⟩ | ⟨h, same⟩
    · exact (own b' hb' ver hv).trans same
    · exact (bindings root h ver hv).trans same

end Kernel.DescribeProof.RootTypes
