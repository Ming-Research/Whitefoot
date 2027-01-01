module

public import Whitefoot.BorrowRoots
public import Whitefoot.DescribeProof.MemberInputNames
public import Whitefoot.DescribeProof.RowStatements
public import Whitefoot.DescribeProof.KnownReferents.Lists
public import Whitefoot.DescribeProof.KnownReferents.Statements

/-!
# Each source row borrows storage alone (part L8, #2350)

`BorrowsStorage` speaks of the source's own trees. The second row of a
statement that moves a part reads trees over held values. Writing the held
values back leaves the base, the referent steps and the last bare subscript of
a borrowed place as they are, so the condition holds of that row too
(`operand_ok`). Hence every row of a source fits the condition of
`RowStatements.lean`, with the owned bindings in scope as the ones a new
reference may start at (`point_fits`).
-/

@[expose] public section


namespace Kernel.DescribeProof.RowTargets

open KnownReferents (Args Seen RowSource)
open RootTypes (Each Fit HeldAtoms Back noMove place_shape written_node written_kept written_single written_leaf
  written_prod written_none written_callee referent_written not_whole lookup_append lookup_names not_held node_of
  found_prod root_of stmt_derived)
open DeliveryProof (production_mem kid_ref)
open StateProof (mem_of_lookup)

variable {σ : StateSetting} {src : Source} {prm : RowParams} {sp : SourceStateParams σ}
  {consts : List (String × Owned)} {f : SourceFn} {q : SPos} {m : PartMove} {rd : ActReads σ}
  {s s0 a p : Tree} {n : String}

/-- A binding in scope at a position that is no reference variable. -/
def Owner (f : SourceFn) (q : SPos) (n : String) : Prop :=
  (∃ x, (scopeAt f q).lookup x = some n) ∧ isReference f ((fnPositions f).length + 1) n = false

theorem storage_base {x : Tok} {steps : List Tree} (ok : startsAtStorage f q p = true)
    (kids : p.kids = .node "pbase" [.leaf x] :: steps) (direct : steps.any isReferentStep = false)
    (look : (scopeAt f q).lookup x.text = some n) : Owner f q n := by
  unfold startsAtStorage at ok
  rw [kids] at ok
  have ok : (steps.any isReferentStep || ((scopeAt f q).lookup x.text).all fun r =>
      !isReference f ((fnPositions f).length + 1) r) = true := ok
  rw [direct, look] at ok
  have ok : (!isReference f ((fnPositions f).length + 1) n) = true := ok
  exact ⟨⟨_, look⟩, by simpa using ok⟩

theorem place_written (atoms : HeldAtoms m.held) (fit : Each Fit (m.written p))
    (ok : startsAtStorage f q (m.written p) = true) : PlaceOk (m.names q ++ scopeAt f q) (Owner f q) p := by
  rintro n ⟨x, ss, kids, direct, look⟩
  obtain ⟨_, prods, shape, plain⟩ := place_shape atoms fit kids
  rw [lookup_append] at look
  unfold PartMove.names at look
  rw [lookup_names, not_held atoms plain] at look
  have look : (scopeAt f q).lookup x.text = some n := look
  refine storage_base (steps := ss.map m.written) ok (by rw [shape] <;> rfl) ?_ look
  refine List.any_eq_false.mpr fun t ht => ?_
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
  rw [referent_written atoms (prods u hu)]
  exact List.any_eq_false.mp direct u hu

private theorem no_callee {ks l : List Tree} (d : RootTypes.Derived (.node "place" ks)) :
    Tree.node "callee" l ∉ ks := by
  intro mem
  have direct : ∀ r ∈ grammar, r.name = "place" → "callee" ∉ DeliveryProof.refsE r.rhs := by decide +kernel
  obtain ⟨pr, hp, kids⟩ := d
  exact direct pr (production_mem hp).1 (production_mem hp).2 (kid_ref kids mem)

/-- The key set of a place over held values is that of the written place, and a
bare one is written there as it stands. -/
theorem set_written (atoms : HeldAtoms m.held) (d : Each RootTypes.Derived (m.written p)) (is : p.prod = "place")
    (ok : selectsAtStorage prm src f q (m.written p) = true) {map set : Tree}
    (chosen : entriesBorrow? (prm.key src) p = some (map, set)) :
    PlaceOk (m.names q ++ scopeAt f q) (Owner f q) set := by
  obtain ⟨l, rfl⟩ := node_of is (by decide)
  have whole : m.written (.node "place" l) = .node "place" (l.map m.written) :=
    written_node (by decide) (by decide)
  unfold entriesBorrow? at chosen
  obtain ⟨⟨map', step, set'⟩, placed, chosen⟩ := Option.bind_eq_some_iff.mp chosen
  dsimp only at chosen
  split at chosen
  case isFalse => cases chosen
  rename_i key
  have named : set' = set := congrArg Prod.snd (Option.some.inj chosen)
  rw [← named]
  unfold placedLast? at placed
  split at placed
  case h_2 => cases placed
  rename_i last at_
  split at placed
  case h_2 => cases placed
  rename_i o ks c kids
  have parts := Option.some.inj placed
  have one : last = step := congrArg (·.2.1) parts
  have two : Tree.node "place" ks = set' := congrArg (·.2.2) parts
  rw [one] at at_ kids
  rw [← two]
  rintro n ⟨x, ss, shape, direct, look⟩
  have shape : ks = .node "pbase" [.leaf x] :: ss := shape
  subst shape
  cases step with
  | leaf _ => cases kids
  | node pr l' =>
    have kids : l' = [.leaf o, .node "atom" [.node "place" (.node "pbase" [.leaf x] :: ss)], .leaf c] := kids
    subst kids
    have at_ : l.getLast? = some
        (.node pr [.leaf o, .node "atom" [.node "place" (.node "pbase" [.leaf x] :: ss)], .leaf c]) := at_
    have inside := List.mem_map_of_mem (f := m.written) (List.mem_of_getLast? at_)
    rw [whole] at d ok
    have callee : pr ≠ "callee" := by
      rintro rfl
      rw [written_callee] at inside
      exact no_callee d.self inside
    have written : m.written (.node pr [.leaf o, .node "atom" [.node "place" (.node "pbase" [.leaf x] :: ss)],
        .leaf c]) = .node pr [.leaf o, .node "atom" [m.written (.node "place" (.node "pbase" [.leaf x] :: ss))],
        .leaf c] := by
      rw [written_kept (not_whole fun _ _ e => absurd (congrArg List.length e) (by simp)) callee, List.map_cons, List.map_cons, List.map_cons,
        List.map_nil, written_leaf, written_leaf, written_single]
    rw [written] at inside
    have fit : Each Fit (m.written (.node "place" (.node "pbase" [.leaf x] :: ss))) :=
      (((d.kid inside).kid (k := .node "atom" [m.written (.node "place" (.node "pbase" [.leaf x] :: ss))])
        (List.mem_cons_of_mem _ List.mem_cons_self)).kid List.mem_cons_self).imp fun _ h => h.fit
    obtain ⟨_, _, same, _⟩ := place_shape atoms fit rfl
    have ends : (Tree.node "place" (l.map m.written)).kids.getLast? = some (.node pr [.leaf o,
        .node "atom" [.node "place" (.node "pbase" [.leaf x] :: ss.map m.written)], .leaf c]) := by
      change (l.map m.written).getLast? = _
      rw [List.getLast?_map, at_, Option.map_some, written, same]
    have found : placedLast? (.node "place" (l.map m.written)) = some
        (.node "place" (l.map m.written).dropLast, .node pr [.leaf o,
          .node "atom" [.node "place" (.node "pbase" [.leaf x] :: ss.map m.written)], .leaf c],
          .node "place" (.node "pbase" [.leaf x] :: ss.map m.written)) := by
      unfold placedLast?
      rw [ends] <;> rfl
    unfold selectsAtStorage at ok
    rw [found] at ok
    have ok : (startsAtStorage f q (.node "place" (.node "pbase" [.leaf x] :: ss.map m.written)) ||
        ((Tree.node "place" (.node "pbase" [.leaf x] :: ss.map m.written)).kids.length == 1 &&
          decide (prm.key src (.node pr [.leaf o,
            .node "atom" [.node "place" (.node "pbase" [.leaf x] :: ss.map m.written)], .leaf c]) ≠ some .set))) =
        true := ok
    rcases Bool.or_eq_true_iff.mp ok with start | bare
    · exact place_written atoms fit (by rw [same]; exact start) n ⟨x, ss, rfl, direct, look⟩
    · obtain ⟨one, other⟩ := Bool.and_eq_true_iff.mp bare
      have one : (Tree.node "place" (.node "pbase" [.leaf x] :: ss.map m.written)).kids.length = 1 := eq_of_beq one
      have empty : ss = [] := by simpa [Tree.kids] using one
      subst empty
      exact absurd key (of_decide_eq_true other)

/-- No binding of a source function has the name of an opened state. -/
theorem root_unopened (reads : StateReading src prm sp consts) (hf : f ∈ src.fns) (root : n ∈ bindingRoots f) :
    namesOpened n = false := by
  unfold bindingRoots at root
  rcases List.mem_append.mp root with param | body
  · exact unopened_plain (RootTypes.param_char reads hf param (by decide))
  obtain ⟨q, _, mem⟩ := List.mem_flatMap.mp body
  split at mem
  · rcases List.mem_append.mp mem with declared | captures
    · rcases List.mem_append.mp declared with after | block
      · obtain ⟨x, _, rfl⟩ := List.mem_map.mp after
        exact binder_unopened _ _
      · obtain ⟨k, _, h⟩ := List.mem_flatMap.mp block
        obtain ⟨x, _, rfl⟩ := List.mem_map.mp h
        exact binder_unopened _ _
    · split at captures
      · simp only [countedCaptures, List.mem_cons, List.not_mem_nil, or_false] at captures
        rcases captures with rfl | rfl
        all_goals exact hidden_unopened _ _
      · cases captures
  · cases mem

/-- Each operand a row reads borrows storage, if it borrows at all. -/
theorem operand_ok (store : BorrowsStorage src prm) (hf : f ∈ src.fns) (atoms : HeldAtoms m.held)
    (h : KnownReferents.Operand f q m a) : AtomOk prm src (m.names q ++ scopeAt f q) (Owner f q) a := by
  intro w p hk
  cases h with
  | part is _ =>
    cases hk
    exact absurd is (show ("borrow_expr" : String) ≠ "place" by decide)
  | atom is seen =>
    obtain ⟨ks, rfl⟩ := node_of is (by decide)
    have hk : ks = [.node "borrow_expr" [w, p]] := hk
    subst ks
    rw [written_single, written_node (p := "borrow_expr") (by decide) (by decide)] at seen
    change Seen f q (.node "atom" [.node "borrow_expr" [m.written w, m.written p]]) at seen
    have borrow := seen.kid (a := .node "borrow_expr" [m.written w, m.written p]) List.mem_cons_self
      (show "borrow_expr" ∈ RootTypes.exprNames by decide)
    have place := RootTypes.borrow_place borrow.derived.self
    have target := borrow.kid (a := m.written p) (List.mem_cons_of_mem _ List.mem_cons_self)
      (by rw [place]; decide)
    have checked : (startsAtStorage f q (m.written p) && selectsAtStorage prm src f q (m.written p)) = true :=
      store f hf _ (seen.atom rfl)
    obtain ⟨start, select⟩ := Bool.and_eq_true_iff.mp checked
    have is : p.prod = "place" := (written_prod atoms p).symm.trans place
    exact ⟨is, place_written atoms (target.derived.imp fun _ h => h.fit) start,
      fun _ _ chosen => set_written atoms target.derived is select chosen⟩

variable (store : BorrowsStorage src prm) (reads : StateReading src prm sp consts) (hf : f ∈ src.fns)
include store reads hf

omit reads in
private theorem args_ok (atoms : HeldAtoms m.held) {e : Tree} (h : Args (KnownReferents.Operand f q m) e) :
    Args (AtomOk prm src (m.names q ++ scopeAt f q) (Owner f q)) e :=
  fun a ha => operand_ok store hf atoms (h a ha)

omit store in
theorem scope_free (hs : stmtAt f.body q = some s0) (atoms : HeldAtoms m.held) :
    ScopeFree (m.names q ++ scopeAt f q) := by
  intro x n look
  rw [lookup_append] at look
  unfold PartMove.names at look
  rw [lookup_names] at look
  cases held : m.held.lookup x with
  | none =>
    rw [held] at look
    have root := RootTypes.scope_root (mem_bodyPositions hs) look
    exact ⟨MemberStacks.bindingNotInput reads hf root, root_unopened reads hf root⟩
  | some b =>
    rw [held] at look
    cases look
    refine hash_free ?_ (binder_unopened _ _)
    have hash := (atoms _ (mem_of_lookup _ held)).1
    unfold binderName
    rw [String.toList_append, String.toList_append]
    cases hl : x.toList with
    | nil => rw [hl] at hash; cases hash
    | cons c l => rw [hl] at hash; exact hash

omit store in
private theorem counted_free (hs : stmtAt f.body q = some s0) (b : Back s0 m s) (is : s.prod = "for_stmt")
    (r : SPos) : ArgFree (binderName ((bindsIn s 0).headD "") r) := by
  refine ⟨?_, binder_unopened _ _⟩
  have eq := (RootTypes.same_back b (.inl is)).2
  have self := RootTypes.stmt_same (s := s) (by rw [b.prod]; exact RootTypes.stmt_bare_at reads hf hs)
  cases binds : bindsIn s 0 with
  | nil =>
    intro z same
    have chars := congrArg String.toList same
    rw [String.toList_append, RootTypes.binder_chars] at chars
    have head := congrArg List.head? chars
    change some '%' = some '@' at head
    cases head
  | cons x l =>
    have mem : x ∈ bindsIn s0 0 := by
      have all : bindsIn s0 0 = bindsIn s 0 := by
        unfold bindsIn
        rw [self, eq]
      rw [all, binds]
      exact List.mem_cons_self
    obtain ⟨u, below, t, ht, rfl⟩ := RootTypes.in_wrote x mem
    exact MemberStacks.tokenKey (((stmt_derived reads hf hs).below below).kid ht).self r

theorem row_fits (hs : stmtAt f.body q = some s0) (row : RowSource prm sp src f q m rd s0 s) :
    Fits (AtomOk prm src (m.names q ++ scopeAt f q) (Owner f q)) s := by
  have atoms := row.names.atoms
  have up : ∀ {e : Tree}, Args (KnownReferents.Operand f q m) e →
      Args (AtomOk prm src (m.names q ++ scopeAt f q) (Owner f q)) e := args_ok store hf atoms
  have back : s.prod ≠ "let_stmt" → Back s0 m s := fun ne =>
    row.other fun is => ne (RootTypes.kind_plain is (by decide) (by decide))
  refine ⟨fun e found test => ?_, fun is e he => ?_, fun is c l kids => ?_, fun is c found => ?_,
    fun v e form found => ?_, fun is r e part found => ?_, fun is r => ?_⟩
  · have ne : s.prod ≠ "let_stmt" := fun is => by
      rw [is] at test
      exact absurd test (by decide)
    have b := back ne
    have none_ : valueForm? s = none := by
      have no : ¬ (s.prod == "let_stmt") = true := fun h => ne (eq_of_beq h)
      unfold valueForm?
      rw [ite_eq_right no]
    by_cases is : s.prod = "match_stmt"
    · have kind : (testKind? s).getD s.prod = "match_stmt" := by
        unfold testKind?
        rw [none_, Option.getD_none, is] <;> rfl
      exact up (KnownReferents.dispatch reads hf hs b row.names kind (by
        unfold RootTypes.matched
        rw [none_]
        exact found)).args
    · refine up (KnownReferents.child_args reads hf hs b ?_ (List.mem_of_find?_eq_some found) (found_prod found))
      simp only [tests, List.mem_cons, List.not_mem_nil, or_false] at test
      rcases test with h | h | h | h | h
      all_goals first
        | exact absurd h is
        | (rw [h]; decide)
  · obtain ⟨mem, expr⟩ := List.mem_filter.mp he
    exact up (KnownReferents.child_args reads hf hs (back (by rw [is]; decide)) (by rw [is]; decide) mem
      (eq_of_beq expr))
  · exact up (KnownReferents.standalone_args reads hf hs (back (by rw [is]; decide)) is kids)
  · exact up (KnownReferents.wrapped_args reads hf hs (row.right (by decide) (by decide) found) (by rw [is]; decide)
      (List.mem_of_find?_eq_some found) (found_prod found))
  · have kind : v.prod = "value_if" ∨ v.prod = "value_match" := by
      have form := form
      unfold valueForm? at form
      split at form
      · have hit := List.find?_some (p := fun k : Tree => k.prod == "value_if" || k.prod == "value_match") form
        rcases Bool.or_eq_true_iff.mp hit with h | h
        · exact .inl (eq_of_beq h)
        · exact .inr (eq_of_beq h)
      · cases form
    have expr : (RootTypes.matched s).kids.find? (·.prod == "expr") = some e := by
      unfold RootTypes.matched
      rw [form]
      exact found
    rcases kind with h | h
    · have kind : (testKind? s).getD s.prod = "if_stmt" := by
        unfold testKind?
        rw [form, Option.getD_some, h] <;> rfl
      exact up (KnownReferents.condition_args reads hf hs (row.other (by rw [kind]; decide)) kind expr)
    · have kind : (testKind? s).getD s.prod = "match_stmt" := by
        unfold testKind?
        rw [form, Option.getD_some, h] <;> rfl
      exact up (KnownReferents.dispatch reads hf hs (row.other (by rw [kind]; decide)) row.names kind expr).args
  · rcases part with right | right
    · exact up (KnownReferents.right_args reads hf hs (row.right (by decide) (by decide) right) is (by decide)
        (by decide) (by decide) right found)
    · exact up (KnownReferents.right_args reads hf hs (row.right (by decide) (by decide) right) is (by decide)
        (by decide) (by decide) right found)
  · exact counted_free reads hf hs (back (by rw [is]; decide)) is r

/-- What the first row of a part move evaluates into its held slots. -/
theorem held_ok (hs : stmtAt f.body q = some s) {ph : Nat} (held : m ∈ heldMoves prm src f q ph) :
    ∀ x ∈ m.held, AtomOk prm src (scopeAt f q) (Owner f q) x.2 := by
  intro x hx w p kids
  have R := root_of (stmt_derived reads hf hs)
  have whole := (KnownReferents.moved_row hs R held).1
  have read := (RootTypes.held_reads (RootTypes.body_derived reads hf) hs held x hx).2
  rw [whole] at read
  obtain ⟨⟨ks, eq⟩, _, form⟩ := read
  have shape : x.2 = .node "atom" [.node "borrow_expr" [w, p]] := by
    rw [eq] at kids ⊢
    have kids : ks = [.node "borrow_expr" [w, p]] := kids
    rw [kids]
  have plain : heldAtom x.2 = x.2 := by rw [shape] <;> rfl
  rw [plain] at form
  rcases form with own | ⟨p', hp, _, is⟩
  · have seen : Seen f q (noMove.written x.2) := by
      rw [written_none rfl]
      exact ⟨own.derived R, s.stmt, R.small, own,
        fun e he => Listed.typed_at (mem_bodyPositions hs) hs (by rw [whole]; exact he)⟩
    exact operand_ok store hf (m := noMove) .nil (.atom (by rw [shape] <;> rfl) seen) w p kids
  · rw [shape] at hp
    cases hp
    exact absurd is (show ("borrow_expr" : String) ≠ "place" by decide)

omit store reads hf in
private theorem stage_at {caller : String} {ph i : Nat} {second : Bool} {es : List Tree}
    (stage : listStage? prm src caller s ph = some (es, i, second)) (j : Nat) :
    listStage? prm src caller s (20 + 2 * j) = some (es, j, false) := by
  have list := (KnownReferents.stage_list stage).2
  unfold listStage? at stage ⊢
  split at stage
  case isFalse => cases stage
  rename_i is
  dsimp only at stage
  split at stage
  case isFalse => cases stage
  rename_i many
  have half : (20 + 2 * j - 20) / 2 = j := by omega
  have even : (20 + 2 * j - 20) % 2 = 0 := by omega
  have zero : ¬ 20 + 2 * j = 0 := by omega
  have later : 20 ≤ 20 + 2 * j := by omega
  rw [ite_eq_left is]
  dsimp only
  rw [ite_eq_left many, ite_eq_right zero, ite_eq_left later, half, even, list] <;> rfl

omit store reads hf in
private theorem whole_held (hs : stmtAt f.body q = some s) (moves : partMove? (scopeAt f q) s.stmt = some m) :
    m ∈ heldMoves prm src f q 1 := by
  have none_ : listStage? prm src f.name s.stmt 1 = none := by
    unfold listStage?
    dsimp only
    repeat' split
    all_goals first
      | rfl
      | omega
  unfold heldMoves
  rw [hs]
  dsimp only
  rw [none_, moves]
  exact List.mem_cons_self

omit store reads hf in
/-- A binding in scope at an atomic statement's guard that is no reference
variable is in scope at the statement: the statement binds references. -/
theorem guard_owner (hs : stmtAt f.body q = some s) (is : s.stmt.prod = "atomic_stmt")
    (own : Owner f (q ++ [0, 0]) n) : Owner f q n := by
  obtain ⟨⟨x, look⟩, plain⟩ := own
  refine ⟨⟨x, ?_⟩, plain⟩
  rw [RootTypes.guard_scope hs is, lookup_append] at look
  cases e : (boundIn s.stmt 0 (q ++ [0])).lookup x with
  | none => rw [e] at look; exact look
  | some r =>
    rw [e] at look
    obtain rfl : r = n := Option.some.inj look
    rw [RootTypes.bound_atomic is] at e
    obtain ⟨y, hy, shape⟩ := List.mem_map.mp (mem_of_lookup _ e)
    obtain ⟨blk, hb⟩ := RootTypes.atomic_block is
    have refers : isReference f ((fnPositions f).length + 1) r = true := by
      unfold isReference
      refine Bool.or_eq_true_iff.mpr (.inr (List.any_eq_true.mpr ⟨q, mem_bodyPositions hs, ?_⟩))
      rw [hs]
      refine Bool.or_eq_true_iff.mpr (.inr (Bool.and_eq_true_iff.mpr ⟨by simp [is], List.any_eq_true.mpr
        ⟨0, List.mem_range.mpr (List.getElem?_eq_some_iff.mp hb).1, List.any_eq_true.mpr
          ⟨y, List.mem_reverse.mp hy, beq_iff_eq.mpr (Prod.mk.inj shape).2⟩⟩⟩))
    rw [refers] at plain
    cases plain

/-- At each position of a source function, whose borrows start at storage, a
row's new references start at owned bindings in scope there. -/
theorem point_fits {pt : SourcePt} {pi : PosInfo} (name : pt.fn = f.name) (info : posInfo f pt.pos = some pi) :
    PointFits prm src (Owner f pt.pos) pt pi := by
  unfold posInfo at info
  obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.mp info
  have R := root_of (stmt_derived reads hf hs)
  have none_ : noMove.names pt.pos ++ scopeAt f pt.pos = scopeAt f pt.pos := rfl
  have free : ScopeFree (scopeAt f pt.pos) := by
    have h := scope_free reads hf hs (m := noMove) .nil
    rwa [none_] at h
  refine ⟨free, fun _ => ?_, fun m moves => held_ok store reads hf hs (whole_held hs moves), fun m moves => ?_,
    fun ph es i second stage e he => ?_, ?_⟩
  · have h := row_fits store reads hf hs (KnownReferents.row_plain reads hf hs)
    rwa [none_] at h
  · have held := whole_held (prm := prm) (src := src) hs moves
    exact ⟨scope_free reads hf hs (KnownReferents.slot_atoms reads hf hs held),
      row_fits store reads hf hs (KnownReferents.row_second reads hf hs moves held)⟩
  · rw [name] at stage
    have stage : listStage? prm src f.name s.stmt ph = some (es, i, second) := stage
    obtain ⟨is, list⟩ := KnownReferents.stage_list stage
    obtain ⟨j, at_⟩ := List.mem_iff_getElem?.mp he
    have mem := he
    rw [list] at mem
    obtain ⟨inside, expr⟩ := List.mem_filter.mp mem
    have expr := eq_of_beq expr
    have own := (RootTypes.Own.self (t := s.stmt) (by rw [is]; decide)).kid R inside (by rw [expr]; decide)
    have seen := KnownReferents.stmt_seen reads hf hs (by rw [is]; decide) (by rw [is]; decide) own
    have slot : ∀ m, partMove? (scopeAt f pt.pos) (.node "return_stmt" [e]) = some m →
        m ∈ heldMoves prm src f pt.pos (20 + 2 * j) := by
      intro m moves
      unfold heldMoves
      rw [hs]
      dsimp only
      rw [stage_at stage j]
      dsimp only
      rw [at_, Option.bind_some, moves]
      exact List.mem_cons_self
    refine ⟨?_, fun m moves => held_ok store reads hf hs (slot m moves), fun m moves => ?_⟩
    · have plain : Seen f pt.pos (noMove.written e) := by rw [written_none rfl]; exact seen
      have h := args_ok store hf .nil (KnownReferents.seen_args .nil plain expr)
      rwa [none_] at h
    · have atoms := KnownReferents.slot_atoms reads hf hs (slot m moves)
      have source : e ∈ rowExprs s.stmt := by rw [rowExprs, is]; exact mem
      obtain ⟨back, kind⟩ := KnownReferents.list_restored expr (RootTypes.row_written R source) moves
      exact ⟨scope_free reads hf hs atoms,
        args_ok store hf atoms (KnownReferents.seen_args atoms (by rw [back]; exact seen) kind)⟩
  · intro kind g found
    have kind : s.stmt.prod = "atomic_stmt" := kind
    have guard : atomicGuard? s.stmt = some g := (Option.filter_eq_some_iff.mp found).1
    obtain ⟨seen, expr⟩ := KnownReferents.guard_seen reads hf hs kind guard
    have operands := args_ok store hf .nil (KnownReferents.seen_args (q := pt.pos ++ [0, 0]) (m := noMove) .nil
      (by rw [written_none (m := noMove) rfl]; exact seen) expr)
    show ScopeFree (boundIn s.stmt 0 (pt.pos ++ [0]) ++ scopeAt f pt.pos) ∧
      Args (AtomOk prm src (boundIn s.stmt 0 (pt.pos ++ [0]) ++ scopeAt f pt.pos) (Owner f pt.pos)) g
    constructor
    · intro y r look
      have root := RootTypes.guard_root (mem_bodyPositions hs) hs kind look
      exact ⟨MemberStacks.bindingNotInput reads hf root, root_unopened reads hf root⟩
    · intro a ha
      have ok := (operands a ha).mono fun n own => guard_owner hs kind own
      rw [RootTypes.guard_scope hs kind] at ok
      exact ok

#print axioms point_fits

end Kernel.DescribeProof.RowTargets
