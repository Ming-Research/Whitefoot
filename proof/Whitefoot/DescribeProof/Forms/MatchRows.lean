module

public import Whitefoot.DescribeProof.Forms.MatchTrees
public import Whitefoot.DescribeProof.Forms.ReferenceMatched
public import Whitefoot.DescribeProof.Forms.ValueMatched

/-!
# The rows of a match go on by their edges (part L8, #2122)

A match has one of four scrutinees: a place reached through a reference, a
place of its own, read or moved, a measure, or another expression. `match_takes`
finds which by the grammar of an atom (`atom_kids`) and gives the lemma of that
case what the case needs.
-/

@[expose] public section


namespace Kernel

namespace FormsProof

open DescribeProof DescribeProof.Formed DeliveryProof

/-- The statement `s` is a match on the value of `c`, or binds the value of
one. -/
def Matches (s c : Tree) : Prop :=
  (s.prod = "match_stmt" ∧ s.kids.find? (·.prod == "expr") = some c) ∨
    (s.prod = "let_stmt" ∧ formOf s = none ∧ ∃ w, valueForm? s = some w ∧ w.prod = "value_match" ∧
      w.kids.find? (·.prod == "expr") = some c)

/-! ## The trees -/

section Kids

open Ebnf

variable {ks : List Tree}

theorem chk_atom_kids : rhsIs "atom" (.alt [.term .literal, .seq [k "move", r "place"], r "place", r "borrow_expr"]) =
    true := by decide +kernel
theorem chk_borrow_kids : rhsIs "borrow_expr" (.seq [k "&", r "place"]) = true := by decide +kernel

/-- An atom is a literal, a moved place, a place or a borrow. -/
theorem atom_kids (h : Shapes (.ref "atom") [.node "atom" ks]) :
    (∃ t, ks = [.leaf t]) ∨ (∃ t ps, ks = [.leaf t, .node "place" ps]) ∨ (∃ ps, ks = [.node "place" ps]) ∨
      ∃ t ps, ks = [.node "borrow_expr" [.leaf t, .node "place" ps]] := by
  obtain ⟨q, hq, hk⟩ := shapes_kids h
  rw [rhs_of chk_atom_kids hq] at hk
  obtain ⟨x, mem, hk⟩ := inv_alt hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl
  · obtain ⟨t, rfl, _⟩ := inv_term hk
    exact .inl ⟨t, rfl⟩
  · obtain ⟨_, _, rfl, h1, rest1⟩ := inv_seqCons hk
    obtain ⟨t, rfl, _⟩ := inv_term h1
    obtain ⟨_, _, rfl, h2, rest2⟩ := inv_seqCons rest1
    obtain ⟨_, ps, rfl, _, _⟩ := inv_ref h2
    obtain rfl := inv_seqNil rest2
    exact .inr (.inl ⟨t, ps, rfl⟩)
  · obtain ⟨_, ps, rfl, _, _⟩ := inv_ref hk
    exact .inr (.inr (.inl ⟨ps, rfl⟩))
  · obtain ⟨_, cs, rfl, hq, hk⟩ := inv_ref hk
    rw [rhs_of chk_borrow_kids hq] at hk
    obtain ⟨_, _, rfl, h1, rest1⟩ := inv_seqCons hk
    obtain ⟨t, rfl, _⟩ := inv_term h1
    obtain ⟨_, _, rfl, h2, rest2⟩ := inv_seqCons rest1
    obtain ⟨_, ps, rfl, _, _⟩ := inv_ref h2
    obtain rfl := inv_seqNil rest2
    exact .inr (.inr (.inr ⟨t, ps, rfl⟩))

/-- A match has an arm. -/
theorem matched_arm {p : String} (test : p = "match_stmt" ∨ p = "value_match")
    (h : Shapes (.ref p) [.node p ks]) : ∃ cs, Tree.node "arm" cs ∈ ks := by
  obtain ⟨q, hq, hk⟩ := shapes_kids h
  have hk : Shapes (.seq (matchPre ++ armsTail)) ks := by
    rcases test with rfl | rfl
    · rwa [rhs_of chk_match hq] at hk
    · rwa [rhs_of chk_vmatch hq] at hk
  obtain ⟨front, rest, rfl, _, h1⟩ := inv_seqApp hk
  unfold armsTail at h1
  obtain ⟨_, _, rfl, _, rest1⟩ := inv_seqCons h1
  obtain ⟨_, _, rfl, h2, _⟩ := inv_seqCons rest1
  obtain ⟨_, _, rfl, h3, _⟩ := inv_plus h2
  obtain ⟨_, cs, rfl, _, _⟩ := inv_ref h3
  exact ⟨cs, by simp⟩

end Kids

section Trees

variable {s c p : Tree}

theorem Matches.prod (is : Matches s c) : c.prod = "expr" := by
  rcases is with ⟨_, expr⟩ | ⟨_, _, w, _, _, expr⟩ <;>
  · have found := List.find?_some expr
    exact eq_of_beq found

theorem Matches.grown (is : Matches s c) (grown : Grown s) : Grown c := by
  rcases is with ⟨_, expr⟩ | ⟨_, _, w, form, _, expr⟩
  · exact grown.kid (List.mem_of_find?_eq_some expr)
  · exact (grown.value form).kid (List.mem_of_find?_eq_some expr)

theorem Matches.self (is : Matches s c) : s.stmt = s := by
  refine stmt_self ?_
  rcases is with ⟨kind, _⟩ | ⟨kind, _⟩ <;> rw [kind] <;> decide

theorem Matches.kind (is : Matches s c) : s.prod ≠ "for_stmt" ∧ s.prod ≠ "atomic_stmt" := by
  rcases is with ⟨kind, _⟩ | ⟨kind, _⟩ <;> rw [kind] <;> decide

theorem Matches.expr (is : Matches s c) : ((valueForm? s).getD s).kids.find? (·.prod == "expr") = some c := by
  rcases is with ⟨kind, expr⟩ | ⟨_, _, w, form, _, expr⟩
  · have none_ : valueForm? s = none := by simp [valueForm?, kind]
    rw [none_]
    exact expr
  · rw [form]
    exact expr

theorem Matches.testKind (is : Matches s c) : testKind? s = some "match_stmt" := by
  rcases is with ⟨kind, _⟩ | ⟨_, _, w, form, test, _⟩
  · have none_ : valueForm? s = none := by simp [valueForm?, kind]
    simp [testKind?, none_, kind]
  · simp [testKind?, form, test]

theorem Matches.test (is : Matches s c) : (testKind? s).getD s.prod = "match_stmt" := by
  rw [is.testKind]
  rfl

/-- A match of the source has an arm. -/
theorem Matches.arms (is : Matches s c) (grown : Grown s) : armsOf s ≠ [] := by
  suffices some_ : ∃ a, a ∈ armsOf s by
    obtain ⟨a, mem⟩ := some_
    exact List.ne_nil_of_mem mem
  unfold armsOf
  rw [is.self]
  dsimp only
  rcases is with ⟨kind, _⟩ | ⟨_, _, w, form, test, _⟩
  · have none_ : valueForm? s = none := by simp [valueForm?, kind]
    obtain ⟨ks, eq⟩ := node_of_prod (by decide) kind
    obtain ⟨cs, mem⟩ := matched_arm (.inl rfl) (grown _ _ eq)
    refine ⟨.node "arm" cs, List.mem_filter.2 ⟨?_, by simp [Tree.prod]⟩⟩
    rw [none_, eq]
    exact mem
  · obtain ⟨ks, eq⟩ := node_of_prod (by decide) test
    obtain ⟨cs, mem⟩ := matched_arm (.inr rfl) (grown.value form _ _ eq)
    refine ⟨.node "arm" cs, List.mem_filter.2 ⟨?_, by simp [Tree.prod]⟩⟩
    rw [form, eq]
    exact mem

/-- The place a scrutinee reaches through a reference is a place. -/
theorem through_place (grown : Grown c) (named : scrutineeThrough? c = some p) : ∃ ps, p = .node "place" ps := by
  unfold scrutineeThrough? at named
  split at named
  · rename_i amp q kids
    simp only [Option.some.injEq] at named
    subst named
    have atom := grown.kid (k := .node "atom" [.node "borrow_expr" [amp, q]]) (by rw [kids]; exact List.mem_cons_self)
    rcases atom_kids (atom _ _ rfl) with ⟨_, eq⟩ | ⟨_, _, eq⟩ | ⟨_, eq⟩ | ⟨_, ps, eq⟩
    · simp at eq
    · simp at eq
    · simp at eq
    · simp only [List.cons.injEq, Tree.node.injEq, and_true, true_and] at eq
      exact ⟨ps, eq.2⟩
  · split at named
    · rename_i is
      simp only [Option.some.injEq] at named
      subst named
      exact node_of_prod (by decide) (eq_of_beq (Bool.and_eq_true_iff.1 is).1)
    · cases named
  · cases named

/-- What a scrutinee moves is a place. -/
theorem moved_place (grown : Grown c) {w : Tok} (kids : c.kids = [.node "atom" [.leaf w, p]]) :
    ∃ ps, p = .node "place" ps := by
  have atom := grown.kid (k := .node "atom" [.leaf w, p]) (by rw [kids]; exact List.mem_cons_self)
  rcases atom_kids (atom _ _ rfl) with ⟨_, eq⟩ | ⟨_, ps, eq⟩ | ⟨_, eq⟩ | ⟨_, _, eq⟩
  · simp at eq
  · simp only [List.cons.injEq, and_true] at eq
    exact ⟨ps, eq.2⟩
  · simp at eq
  · simp at eq

/-- An expression of one atom is that node. -/
theorem expr_node (is : c.prod = "expr") {ks : List Tree} (kids : c.kids = ks) : c = .node "expr" ks := by
  obtain ⟨cs, rfl⟩ := node_of_prod (by decide) is
  rw [← kids]
  rfl

/-- A binding on its own names no measure. -/
theorem binding_unmeasured {prm : RowParams} {src : Source} (x : Tok) :
    measured? prm src (.node "place" [.node "pbase" [.leaf x]]) = none := by
  simp [measured?, namedLast?, Tree.kids]

section Acts

variable {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {rd : ActReads σ}
  {fuel : Nat} {tag v : String} {ps : List Tree} {acts : List (Act σ)}

/-- A place that is the whole of a root, reached through no reference, is a
binding's name alone. -/
theorem whole_binding {q : PlaceAt} (place : placeActs rd tag fuel (.node "place" ps) = some (acts, q))
    (direct : q.through = none) (whole : q.path = []) (own : ∀ r, q.root = some r → constantOfRoot r = none) :
    ∃ x b, ps = [.node "pbase" [.leaf x]] ∧ rd.names.lookup x.text = some b := by
  cases fuel with
  | zero => simp [placeActs] at place
  | succ n =>
    unfold placeActs at place
    simp only [Tree.kids] at place
    split at place
    · rename_i x steps
      obtain ⟨b, look, place⟩ := Option.bind_eq_some_iff.1 place
      split at place
      · obtain ⟨_, _, place⟩ := Option.bind_eq_some_iff.1 place
        obtain ⟨⟨_, _⟩, _, place⟩ := Option.bind_eq_some_iff.1 place
        obtain ⟨⟨_, _⟩, _, place⟩ := Option.bind_eq_some_iff.1 place
        cases place
        cases direct
      · split at place
        · split at place
          · obtain ⟨⟨_, _⟩, _, eq⟩ := Option.map_eq_some_iff.1 place
            cases eq
            cases direct
          · obtain ⟨⟨_, _⟩, below, eq⟩ := Option.map_eq_some_iff.1 place
            cases eq
            exact absurd whole (stepsActs_some below)
        · cases place
          exact ⟨x, b, rfl, ActReads.base_own look (own b rfl)⟩
    · cases place

/-- A scrutinee that moves a place names a binding. -/
theorem moved_binding {w : Tok} (kids : c.kids = [.node "atom" [.leaf w, .node "place" ps]])
    (gives : exprActs prm sp src rd σ.truth fuel tag c = some (acts, v)) :
    ∃ x b, ps = [.node "pbase" [.leaf x]] ∧ rd.names.lookup x.text = some b := by
  have atom : atomActs rd tag fuel (.node "atom" [.leaf w, .node "place" ps]) = some (acts, v) := by
    unfold exprActs at gives
    rw [kids] at gives
    exact gives
  cases fuel with
  | zero => simp [atomActs] at atom
  | succ n =>
    simp only [atomActs, Tree.kids] at atom
    obtain ⟨⟨as, q⟩, place, atom⟩ := Option.bind_eq_some_iff.1 atom
    dsimp only at atom
    split at atom
    · next root rooted direct =>
      split at atom
      · next empty =>
        obtain ⟨empty, own⟩ := Bool.and_eq_true_iff.1 empty
        exact whole_binding place direct (List.isEmpty_iff.1 empty) fun r is => by
          cases rooted.symm.trans is
          exact writableRoot_iff.1 own
      · cases atom
    · cases atom

end Acts

end Trees

/-! ## What the reading says of them -/

section Reading

variable {σ : StateSetting} {src : Source} {prm : RowParams} {sp : SourceStateParams σ} {bound : List (String × Owned)}
  {fn : SourceFn} {pos : SPos} {s0 c : Tree}

/-- A match has no guard. -/
theorem Matches.whole (is : Matches s0.stmt c) (grown : Grown s0.stmt) : beforeGuard s0 = s0.stmt := by
  rcases is with ⟨kind, _⟩ | ⟨kind, form, _⟩
  · refine Listed.no_guard (by rw [kind]; decide) ?_
    obtain ⟨ks, eq⟩ := node_of_prod (by decide) kind
    rw [eq]
    exact node_unguarded (grown _ _ eq) (by decide +kernel)
  · exact unguarded grown (.inr ⟨kind, form⟩)

theorem Matches.own {s : Tree} (is : Matches s c) : c ∈ ownNodes true 3 s := by
  have expr := is.prod
  have self : ∀ n, c ∈ ownNodes true (n + 1) c := fun n => Listed.own_self (by simp [Listed.erased, expr])
  rcases is with ⟨kind, found⟩ | ⟨kind, _, w, form, test, found⟩
  · exact Listed.own_kid (n := 2) (List.mem_of_find?_eq_some found) (by rw [kind]; decide)
      (by simp [Listed.nestedIn, expr]) (self 1)
  · have there : w ∈ s.kids := by
      unfold valueForm? at form
      split at form
      · exact List.mem_of_find?_eq_some form
      · cases form
    exact Listed.own_kid (n := 2) there (by rw [kind]; decide) (by simp [Listed.nestedIn, test, kind])
      (Listed.own_kid (n := 1) (List.mem_of_find?_eq_some found) (by rw [test]; decide)
        (by simp [Listed.nestedIn, expr]) (self 0))

variable (here : pos ∈ fnPositions fn) (stands : stmtAt fn.body pos = some s0) (grown : Grown s0.stmt)
  (is : Matches s0.stmt c)
include here stands grown is

/-- What a match of the source dispatches on is typed. -/
theorem dispatched_typed : (pos, dispatchedExpr c) ∈ typedExprs fn := by
  refine Listed.typed_at here stands ?_
  rw [is.whole grown]
  refine Listed.trees_dispatched (Listed.own_le is.own (by omega)) is.prod fun p named => ?_
  obtain ⟨_, rfl⟩ := through_place (is.grown grown) named
  rfl

/-- So is the place a scrutinee moves. -/
theorem moved_inside {w : Tok} {p : Tree} (kids : c.kids = [.node "atom" [.leaf w, p]]) (place : p.prod = "place") :
    (pos, placeExpr p) ∈ typedExprs fn := by
  refine Listed.typed_at here stands ?_
  rw [is.whole grown]
  have inner : p ∈ ownNodes true 3 c :=
    Listed.own_kid (n := 2) (c := .node "atom" [.leaf w, p]) (by rw [kids]; exact List.mem_cons_self)
      (by simp [Listed.erased, is.prod]) (by simp [Listed.nestedIn, Tree.prod])
      (Listed.own_kid (n := 1) (c := p) (by simp [Tree.kids]) (by simp [Listed.erased, Tree.prod])
        (by simp [Listed.nestedIn, place]) (Listed.own_self (n := 0) (by simp [Listed.erased, place])))
  exact Listed.trees_place (Listed.own_near (Listed.own_trans 3 3 is.own inner) (by omega)) place

variable (reads : StateReading src prm sp bound) (mem : fn ∈ src.fns)
include reads mem

/-- A match of the source dispatches on a value of a type. -/
theorem scrutinee_type : ∃ ty, sp.exprTy fn pos (dispatchedExpr c) = some ty := by
  refine Option.isSome_iff_exists.1 (reads.places.matched fn mem (pos, s0)
    (List.mem_filterMap.2 ⟨pos, here, by rw [stands]; rfl⟩) ?_ c is.expr)
  rw [← arms_inner is.self]
  exact is.arms grown

/-- A binding a scrutinee moves has the type of the scrutinee. -/
theorem moved_type {w x : Tok} {b : String}
    (kids : c.kids = [.node "atom" [.leaf w, .node "place" [.node "pbase" [.leaf x]]]])
    (look : (scopeAt fn pos).lookup x.text = some b) :
    sp.exprTy fn pos (placeExpr (.node "place" [.node "pbase" [.leaf x]])) = sp.exprTy fn pos c := by
  obtain ⟨rootTy, pageTy, map⟩ := RootTypes.map_read reads mem
  have parts : placeParts fn pos (.node "place" [.node "pbase" [.leaf x]]) = some (b, false, RootTypes.anyOffset []) :=
    RootTypes.parts_below (x := x) (steps := []) rfl (sourceRoot_scope look) ⟨rfl, trivial⟩
  have reached : selectedTy sp rootTy pageTy fn pos (.node "place" [.node "pbase" [.leaf x]]) =
      some (reachedTy pageTy (rootTy b) false (RootTypes.anyOffset [])) := by
    unfold selectedTy
    rw [parts]
  have through : scrutineeThrough? c = none := by simp [scrutineeThrough?, kids]
  have inside := dispatched_typed here stands grown is
  unfold dispatchedExpr at inside
  rw [through] at inside
  have shape : c = atomExpr (.node "atom" [.leaf w, .node "place" [.node "pbase" [.leaf x]]]) := expr_node is.prod kids
  obtain ⟨t, one, typed⟩ := map.toMapGiven.expr inside (by rw [shape]; exact (RootTypes.fixed_move pos w _).trans reached)
  obtain ⟨t', two, typed'⟩ := map.toMapGiven.expr (moved_inside here stands grown is kids rfl) (by
    refine (RootTypes.fixed_place pos _ _).trans ?_
    rw [binding_unmeasured]
    exact reached)
  rw [typed, typed']
  exact two.symm.trans one

/-- The value of a measure has no tag. -/
theorem measure_untagged {p : Tree} (measured : (measured? prm src p).isSome = true) (whole : placeExpr p = dispatchedExpr c)
    {ty : σ.Ty} (type : sp.exprTy fn pos (dispatchedExpr c) = some ty) (v : Owned) (typed : σ.typed v ty = true) :
    tagOf v = none := by
  obtain ⟨rootTy, pageTy, map⟩ := RootTypes.map_read reads mem
  have fixed : fixedType prm sp src rootTy pageTy fn pos (dispatchedExpr c) = some (some (σ.int 64 false)) := by
    rw [← whole]
    cases p with
    | leaf t => simp [measured?, namedLast?, Tree.kids] at measured
    | node q ks =>
      refine (RootTypes.fixed_place pos q ks).trans ?_
      rw [measured]
      rfl
  obtain ⟨t, one, typed'⟩ := map.toMapGiven.expr (dispatched_typed here stands grown is) fixed
  obtain ⟨own, ints, queries, _⟩ := reads.occurrence
  obtain rfl : ty = σ.int 64 false := by
    rw [type] at typed'
    exact (Option.some.inj typed').trans (Option.some.inj one).symm
  obtain ⟨_, rfl⟩ := ints _ _ _ _ (queries.ints 64 false) typed
  rfl

end Reading

/-! ## The row -/

section Row

variable {prm : RowParams} {src : Source} {act : ActId} {fn : SourceFn} {pi : PosInfo} {name : String} {pos : SPos}
  {caller : Option SiteCaller} {c p : Tree}

theorem Matches.row (is : Matches pi.stmt c) (direct : scrutineeThrough? c = none) (call : callOf prm src c = none)
    (object : objectOf prm src c = none) (library : instanceOf? prm src name none c = none) :
    stmtRow (fun q _ => q) prm src posInfo ⟨name, pos, 0, caller⟩ act fn pi =
      withExpr prm src act pi.scope pi.fuel c
        (dispatched prm src act fn ⟨name, pos, 0, caller⟩ pi.stmt [] pi.next none) := by
  rcases is with ⟨kind, expr⟩ | ⟨kind, bound, _, form, test, expr⟩
  · exact match_row kind expr direct call object library
  · exact value_match_row kind bound form test expr direct call object library

theorem Matches.measured_row (is : Matches pi.stmt c) (through : scrutineeThrough? c = some p)
    (measured : (measured? prm src p).isSome = true) :
    stmtRow (fun q _ => q) prm src posInfo ⟨name, pos, 0, caller⟩ act fn pi =
      withExpr prm src act pi.scope pi.fuel (dispatchedExpr c)
        (dispatched prm src act fn ⟨name, pos, 0, caller⟩ pi.stmt [] pi.next none) := by
  rcases is with ⟨kind, expr⟩ | ⟨kind, bound, _, form, test, expr⟩
  · exact measured_match_row kind expr through measured
  · exact measured_value_match_row kind bound form test expr through measured

theorem Matches.through_row (is : Matches pi.stmt c) (through : scrutineeThrough? c = some p)
    (measured : (measured? prm src p).isSome = false) :
    stmtRow (fun q _ => q) prm src posInfo ⟨name, pos, 0, caller⟩ act fn pi =
      withPlace prm src act pi.scope pi.fuel p fun q => .read q.place
        (dispatched prm src act fn ⟨name, pos, 0, caller⟩ pi.stmt [] pi.next (some q)) := by
  rcases is with ⟨kind, expr⟩ | ⟨kind, bound, _, form, test, expr⟩
  · exact through_match_row kind expr through measured
  · exact through_value_match_row kind bound form test expr through measured

end Row

section Takes

variable {R : Reader} {src : SourceProgram} {env : Env} {entryStart : EntryStart} {received : entryStart.Formed}
  {m : Machine SourcePt} {prior : List (Machine SourcePt)}
  {s : StrandId} {f : Frame SourcePt} {st0 : State (R.setting src)} {inputs held : SValuation → Prop}
  {a : ArrivalAt (R.setting src)} {strand : Strand SourcePt} {fn : SourceFn} {pi : PosInfo}
  {rd : ActReads (R.setting src)} {fuel : Nat} {written : Tree → Tree} {name : String} {pos : SPos}
  {caller : Option SiteCaller} {acc : List RowEvent}

/-- **The row of a match goes on by the edge of the arm it enters.**

- `reached`, `moves`: what the scrutinee reaches or moves is a place.
- `named`: the read of a place that is the scrutinee names a value of its type
  (`scrutinee_named`).
- `counted`: a measure's value has no tag.
- `plain`: what is moved is no reference parameter.
- `spares`, `fresh`: of the binding only the acts have that holds the
  value of a match (`value_match_takes`). -/
theorem match_takes
    (row : AtRow R src env entryStart m prior s f st0 strand fn ⟨name, pos, 0, caller⟩ pi rd fuel written)
    (history : ReadsTrace (R.setting src) (R.history src))
    (reads : PlaceReads R src m prior s f st0 inputs strand fn rd fuel written)
    (nearer : ∀ near, fuel = near + 1 → PlaceReads R src m prior s f st0 inputs strand fn rd near written)
    (forms : PlaceForms R src m prior s f st0 inputs strand fn rd fuel written)
    {c : Tree} (is : Matches pi.stmt c)
    (reached : ∀ p, scrutineeThrough? c = some p → ∃ ps, p = .node "place" ps)
    (moves : ∀ w p, c.kids = [.node "atom" [.leaf w, p]] → ∃ ps, p = .node "place" ps)
    (call : callOf (R.params src) (R.source src) c = none)
    (declared : declaredCall? (R.params src) (R.stateParams src) (R.source src) fn.name c = none)
    (object : objectOf (R.params src) (R.source src) c = none)
    (measure : rd.measure = measured? (R.params src) (R.source src))
    (inside : (f.point.pos, written (dispatchedExpr c)) ∈ typedExprs fn) {ty : (R.setting src).Ty}
    (type : rd.exprTy (dispatchedExpr c) = some ty)
    (named : scrutineeThrough? c = none → ∀ moved p, ScrutineeOf c moved p → rd.measure p = none →
      PlaceNamed R src f st0 rd fuel p (firstName pos "scrutinee") ty)
    (counted : ∀ p, (measured? (R.params src) (R.source src) p).isSome = true → placeExpr p = dispatchedExpr c →
      ∀ v, (R.setting src).typed v ty = true → tagOf v = none)
    (fits : ∀ v, (R.setting src).typed v ty = true →
      SelectsArm (R.setting src) (R.params src) (R.source src) (armsOf pi.stmt) ty v)
    (arms : ArmsRead (R.setting src) (R.params src) (R.source src) (armsOf pi.stmt) ty)
    (full : ∀ v, (R.setting src).typed v ty = true → ∀ heap tag parts, v = .agg heap tag parts →
      ∀ step i, StepsTo (R.setting src) ty v step i → ∃ u, (partsOf v)[i]? = some (some u))
    (plain : ∀ w x, c.kids = [.node "atom" [.leaf w, .node "place" [.node "pbase" [.leaf x]]]] → ∀ near acts q root,
      placeActs rd (firstName pos "scrutinee") near (.node "place" [.node "pbase" [.leaf x]]) = some (acts, q) →
        q.root = some root → (st0.applyAll acts).formal? root = none)
    (spares : ∀ acts v acc b out w, exprActs (R.params src) (R.stateParams src) (R.source src) rd (R.setting src).truth fuel
        s!"{pos}.{0} {"scrutinee"}" (dispatchedExpr c) = some (acts, v) → OnEdge R src f st0 acts →
      Along R src m prior s f st0 inputs acts b out →
      (∃ next, RowPrefix strand.reach (Code.rowAt (R.code src) f.point f.act) m.store next b.store acc) →
      (∀ u, out u → CoversUnder (R.setting src) (st0.applyAll acts) b u →
        contentIn (evalAll (R.setting src) u (st0.applyAll acts)) ((st0.applyAll acts).canon v) = some (.owned w)) →
      tagOf w ≠ none → Spares (st0.applyAll acts) f.readAct b (scrutineeName pos))
    (fresh : ∀ (k : Nat) (a : Tree), (armsOf pi.stmt)[k]? = some a →
      ∀ x ∈ armBinders a, binderName x.2 (pos ++ [k]) ≠ scrutineeName pos)
    (stays : ∀ k, leavesAtomic fn.body pos pos (leavePhase k) = false)
    (quiet : ∀ k, leavingRootsBy posInfo fn pos 0 pos (leavePhase k)
      ((boundIn pi.stmt k (pos ++ [k])).map (·.2)) = [])
    (begun : Begun R src m prior s f st0 inputs strand fn ⟨name, pos, 0, caller⟩ pi acc a held) :
    Takes R src m prior s f st0 inputs strand fn ⟨name, pos, 0, caller⟩ pi rd fuel a.store acc := by
  have origin : RowOrigin R src f fn rd f.point.pos written c := by
    rcases is with ⟨kind, found⟩ | ⟨kind, _, w, form, test, found⟩
    · exact row.childOrigin rfl (by rw [kind]; decide) (List.mem_of_find?_eq_some found)
        (.inl (RootTypes.found_prod found))
    · exact row.sideOrigin rfl kind (EntryCalls.value_side form).1 (.inr (.inr (.inr test))) found
  have throughOrigin : ∀ p, scrutineeThrough? c = some p → RowOrigin R src f fn rd f.point.pos written p := by
    intro p named
    unfold scrutineeThrough? at named
    split at named
    · rename_i amp q kids
      have equal := Option.some.inj named
      subst p
      have atom := origin.kid (u := .node "atom" [.node "borrow_expr" [amp, q]]) (by rw [kids]; exact List.mem_cons_self)
      have borrow := atom.kid (u := .node "borrow_expr" [amp, q]) List.mem_cons_self
      exact borrow.kid (List.mem_cons_of_mem _ List.mem_cons_self)
    · rename_i q _ kids
      split at named
      · have equal := Option.some.inj named
        subst p
        exact (origin.kid (u := .node "atom" [q]) (by rw [kids]; exact List.mem_cons_self)).kid List.mem_cons_self
      · cases named
    · cases named
  have dispatch : RowOrigin R src f fn rd f.point.pos written (dispatchedExpr c) := by
    unfold dispatchedExpr
    cases eq : scrutineeThrough? c with
    | none => exact origin
    | some p => exact ((throughOrigin p eq).wrap (p := "atom") (by decide)).wrap (p := "expr") (by decide)
  obtain ⟨loops, holds⟩ := is.kind
  rcases matched_edges (prm := R.params src) (sp := R.stateParams src) (src := R.source src) (fn := fn) (name := name)
    (pos := pos) (caller := caller) (rd := rd) (fuel := fuel) is.test is.expr declared with none_ | ⟨acts, v, gives, _⟩
  · exact absurd none_ row.some_
  cases through : scrutineeThrough? c with
  | some p =>
    obtain ⟨ps, rfl⟩ := reached _ through
    have shown : dispatchedExpr c = placeExpr (.node "place" ps) := by
      unfold dispatchedExpr
      rw [through]
      rfl
    cases measured : (measured? (R.params src) (R.source src) (.node "place" ps)).isSome with
    | true =>
      refine value_match_takes row history is.self loops holds is.test is.expr declared (is.measured_row through measured)
        (fun w pl eq => ?_) inside dispatch type (.inr (counted _ measured shown.symm)) fits arms full spares fresh stays
        quiet begun
      rw [shown] at eq
      simp [placeExpr, Tree.kids] at eq
    | false =>
      have none_ : measured? (R.params src) (R.source src) (.node "place" ps) = none :=
        Option.isNone_iff_eq_none.1 (by rw [← Option.not_isSome, measured]; rfl)
      rw [shown] at inside type
      exact reference_match_takes row reads forms is.self loops holds is.test is.expr declared through (throughOrigin _ through)
        (is.through_row through measured) (by rw [measure]; exact none_) (.inl inside) inside type fits arms stays quiet
        begun
  | none =>
    have same : dispatchedExpr c = c := by
      unfold dispatchedExpr
      rw [through]
    rw [same] at gives
    have steps := is.row (name := name) (pos := pos) (caller := caller) (act := f.readAct) (fn := fn) (pi := pi) through
      call object (no_instance gives name none)
    by_cases taken : ∃ w pl, c.kids = [.node "atom" [.leaf w, pl]]
    · obtain ⟨w, pl, kids⟩ := taken
      obtain ⟨ps, rfl⟩ := moves w pl kids
      obtain ⟨x, _, rfl, _⟩ := moved_binding kids gives
      have of : ScrutineeOf c true (.node "place" [.node "pbase" [.leaf x]]) := .inl ⟨rfl, w, kids⟩
      have none_ : rd.measure (.node "place" [.node "pbase" [.leaf x]]) = none := by
        rw [measure]
        exact binding_unmeasured x
      exact place_match_takes (moved := true) row nearer is.self loops holds is.test is.expr declared through steps
        of ((origin.kid (u := .node "atom" [.leaf w, .node "place" [.node "pbase" [.leaf x]]])
          (by rw [kids]; exact List.mem_cons_self)).kid (List.mem_cons_of_mem _ List.mem_cons_self))
        none_ (binding_unmeasured x) (.inr (.inl rfl)) (named through _ _ of none_) fits arms (fun _ => plain w x kids) stays quiet begun
    · by_cases placed : ∃ ps, c.kids = [.node "atom" [.node "place" ps]] ∧
          measured? (R.params src) (R.source src) (.node "place" ps) = none
      · obtain ⟨ps, kids, none_⟩ := placed
        have whole : c = placeExpr (.node "place" ps) := expr_node is.prod kids
        have of : ScrutineeOf c false (.node "place" ps) := .inr ⟨rfl, kids⟩
        have unmeasured : rd.measure (.node "place" ps) = none := by
          rw [measure]
          exact none_
        rw [same, whole] at inside
        exact place_match_takes (moved := false) row nearer is.self loops holds is.test is.expr declared through steps
          of ((origin.kid (u := .node "atom" [.node "place" ps]) (by rw [kids]; exact List.mem_cons_self)).kid
            List.mem_cons_self) unmeasured none_ (.inl inside) (named through _ _ of unmeasured) fits arms
          (fun no => by cases no) stays quiet begun
      · refine value_match_takes row history is.self loops holds is.test is.expr declared (by rw [same]; exact steps)
          (fun w pl eq => taken ⟨w, pl, by rw [same] at eq; exact eq⟩) inside dispatch type ?_ fits arms full spares fresh
          stays quiet begun
        by_cases named : ∃ pl, c.kids = [.node "atom" [pl]] ∧ pl.prod = "place"
        · obtain ⟨pl, kids, place⟩ := named
          obtain ⟨ps, rfl⟩ := node_of_prod (by decide) place
          refine .inr (counted (.node "place" ps) ?_ (by rw [same]; exact (expr_node is.prod kids).symm))
          cases known : measured? (R.params src) (R.source src) (.node "place" ps) with
          | none => exact absurd ⟨ps, kids, known⟩ placed
          | some _ => rfl
        · exact .inl fun pl eq place => named ⟨pl, by rw [same] at eq; exact eq, place⟩

end Takes

end FormsProof

end Kernel
