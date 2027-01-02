module

public import Whitefoot.DescribeProof.Expressions.CallTaken

/-!
# Where the first argument of an update was written (part L8, #2154)

A row after a part move can contain moves of temporary bindings. The first
argument of an update is never one of those. The only list of arguments in
the call gives both the atom inspected by `isInPlaceUpdate` and the first
one passed by `callOf`. Its place starts with the same word as the assignment
target, and no source word starts with the marker of a held value.
-/

@[expose] public section


namespace Kernel.DescribeProof.CallTaken

open RootTypes
open DeliveryProof (inv_seqCons inv_alt inv_term)

section Source

variable {m : PartMove} {ck : List Tree}

/-- A source place begins with a source word, even when its subscripts
have been replaced by held operands. -/
private theorem target_word {target : Tree} (atoms : HeldAtoms m.held) (is : target.prod = "place")
    (d : Each RootTypes.Derived (m.written target)) :
    ∃ t rest, target.tokens = t :: rest ∧ t.text.toList.head? ≠ some '#' := by
  obtain ⟨ks, rfl⟩ := node_of is (by decide)
  rw [written_node (p := "place") (by decide) (by decide)] at d
  obtain ⟨pr, hp, shape⟩ := d.self
  have rhs : pr.rhs = .seq [.r "pbase", .star (.r "psuffix")] :=
    DeliveryProof.rhs_of (n := "place") (by decide +kernel) hp
  rw [rhs] at shape
  obtain ⟨_, _, eq, base, _⟩ := inv_seqCons shape
  obtain ⟨bs, rfl⟩ := ref_one base
  cases ks with
  | nil => cases eq
  | cons b ks =>
    have head : m.written b = .node "pbase" bs := (List.cons.inj eq).1
    have base := d.kid (k := m.written b) List.mem_cons_self
    rw [head] at base
    obtain ⟨pr', hp', shape'⟩ := base.self
    have rhs' : pr'.rhs = .alt [.term .ident, .seq [.k "entry", .k "(", .term .ident,
        .star (.r "psuffix"), .k ")"]] :=
      DeliveryProof.rhs_of (n := "pbase") (by decide +kernel) hp'
    rw [rhs'] at shape'
    have first : ∃ t more, bs = .leaf t :: more := by
      obtain ⟨x, mem, form⟩ := inv_alt shape'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with rfl | rfl
      · obtain ⟨t, rfl, _⟩ := inv_term form
        exact ⟨t, [], rfl⟩
      · obtain ⟨_, _, rfl, one, _⟩ := inv_seqCons form
        obtain ⟨t, rfl, _⟩ := inv_term (t := .fixed "entry") one
        exact ⟨t, _, rfl⟩
    obtain ⟨t, more, rfl⟩ := first
    have prod : b.prod = "pbase" := (written_prod atoms b).symm.trans (congrArg Tree.prod head)
    obtain ⟨bk, rfl⟩ := node_of prod (by decide)
    rw [written_node (p := "pbase") (by decide) (by decide)] at head
    cases bk with
    | nil => cases head
    | cons b bk =>
      have first := (List.cons.inj (Tree.node.inj head).2).1
      obtain rfl := written_word atoms first
      exact ⟨t, Tree.tokensList bk ++ Tree.tokensList ks, rfl, readable_head
        (base.kid (k := .leaf t) List.mem_cons_self).self⟩

private theorem only_args (atoms : HeldAtoms m.held) (d : Each RootTypes.Derived (.node "call" (ck.map m.written)))
    {k : Tree} (hk : k ∈ ck) (is : argLists.contains k.prod = true) :
    ck.find? (fun x => x.prod == "atom_list" || x.prod == "fieldinit_list") = some k := by
  have few := few_kids (S := argLists) (by decide) call_lists d.self
  have prods : (ck.map m.written).map Tree.prod = ck.map Tree.prod := by
    rw [List.map_map]
    exact List.map_congr_left fun x _ => written_prod atoms x
  rw [among_prods, prods, ← among_prods] at few
  have same : ∀ x : Tree, (x.prod == "atom_list" || x.prod == "fieldinit_list") = argLists.contains x.prod :=
    fun _ => by simp only [argLists, List.contains_cons, List.contains_nil, Bool.or_false]
  cases h : ck.find? (fun x => x.prod == "atom_list" || x.prod == "fieldinit_list") with
  | none =>
    have no := List.find?_eq_none.1 h k hk
    rw [same, is] at no
    exact absurd rfl no
  | some x =>
    have yes := List.find?_some h
    rw [same] at yes
    rw [one_among few (List.mem_of_find?_eq_some h) hk yes is]

def firstArg : Tree → Option Tree
  | .node "atom_list" (a :: _) => some a
  | .node "fieldinit_list" (.node _ [_, _, a] :: _) => some a
  | _ => none

private theorem first_passed (atoms : HeldAtoms m.held)
    (d : Each RootTypes.Derived (.node "call" (ck.map m.written))) {a : Tree}
    (pick : ck.findSome? firstArg = some a) (is : a.prod = "atom") :
    ∃ n rest, callArgs ck = (n, a) :: rest := by
  obtain ⟨k, hk, hit⟩ := List.exists_of_findSome?_eq_some pick
  unfold firstArg at hit
  split at hit
  · next a' tail =>
    injection hit with eq
    subst a
    rw [args_atoms (only_args atoms d hk (by rfl)), List.filter_cons, is]
    exact ⟨none, _, rfl⟩
  · next tag x sep a' tail =>
    injection hit with eq
    subst a
    have fields := d.kid (List.mem_map.2 ⟨_, hk, rfl⟩)
    rw [written_node (p := "fieldinit_list") (by decide) (by decide), List.map_cons] at fields
    obtain ⟨pr, hp, shape⟩ := fields.self
    have rhs : pr.rhs = .seq [.r "fieldinit", .star (.seq [.k ",", .r "fieldinit"])] :=
      DeliveryProof.rhs_of (n := "fieldinit_list") (by decide +kernel) hp
    rw [rhs] at shape
    obtain ⟨_, _, eq, one, _⟩ := inv_seqCons shape
    obtain ⟨ks, rfl⟩ := ref_one one
    have head : m.written (.node tag [x, sep, a']) = .node "fieldinit" ks := (List.cons.inj eq).1
    have prod : tag = "fieldinit" := (written_prod atoms (.node tag [x, sep, a'])).symm.trans
      (congrArg Tree.prod head)
    subst tag
    have field := fields.kid (k := m.written (.node "fieldinit" [x, sep, a'])) List.mem_cons_self
    rw [written_node (p := "fieldinit") (by decide) (by decide)] at field
    obtain ⟨n, _, _, eq⟩ := fieldinit_shape field.self
    obtain rfl := written_word atoms (List.cons.inj eq).1
    rw [args_inits (only_args atoms d hk (by rfl))]
    exact ⟨some n.text, _, rfl⟩
  · cases hit

private theorem target_tokens {s : Tree} {e : Tree} (expr : s.kids.find? (·.prod == "expr") = some e)
    (kids : e.kids = [.node "call" ck]) (update : isInPlaceUpdate s.kids = true) :
    ∃ target a p moves, s.kids.find? (·.prod == "place") = some target ∧
      ck.findSome? firstArg = some a ∧ a.prod = "atom" ∧ updatedPlace? a = some (p, moves) ∧
      p.tokens.map (·.text) = target.tokens.map (·.text) := by
  obtain ⟨ks, rfl⟩ := node_of (found_prod expr) (by decide)
  have kids : ks = [.node "call" ck] := kids
  subst kids
  unfold isInPlaceUpdate at update
  rw [expr] at update
  cases target : s.kids.find? (·.prod == "place") with
  | none => rw [target] at update; cases update
  | some p =>
    rw [target] at update
    change (match ck.findSome? firstArg with
      | some (.node "atom" [q]) | some (.node "atom" [.leaf _, q]) => q.tokens.map (·.text) == p.tokens.map (·.text)
      | _ => false) = true at update
    split at update
    · next q hit => exact ⟨p, _, q, false, rfl, hit, rfl, by cases q <;> rfl, eq_of_beq update⟩
    · next _ q hit => exact ⟨p, _, q, true, rfl, hit, rfl, rfl, eq_of_beq update⟩
    · cases update

private theorem update_test {prm : RowParams} {src : Source} {s : Tree} {u : UpdateCall}
    (update : updateOf prm src s = some u) : isInPlaceUpdate s.kids = true := by
  unfold updateOf at update
  split at update
  · split at update
    · assumption
    · cases update
  · cases update

private theorem call_head {prm : RowParams} {src : Source} {e a b : Tree} {x : String} {g : SourceFn}
    {rest : List (String × Tree)} {more : List (Option String × Tree)} {label : Option String}
    (kids : e.kids = [.node "call" ck]) (head : callArgs ck = (label, b) :: more)
    (call : callOf prm src e = some (g, (x, a) :: rest)) : a = b := by
  unfold callOf at call
  split at call
  · next ck' kids' =>
    cases kids.symm.trans kids'
    split at call
    · cases call
    · split at call
      · obtain ⟨g', _, same⟩ := Option.map_eq_some_iff.1 call
        have args := (Prod.mk.inj same).2
        rw [head] at args
        cases pars : g'.params with
        | nil => rw [pars] at args; cases args
        | cons p ps =>
          rw [pars] at args
          exact (congrArg Prod.snd (List.cons.inj args).1).symm
      · cases call
  · cases call

private theorem source_move {o : Tok} {p : Tree} (atoms : HeldAtoms m.held)
    (plain : ∀ x : Tok, p.tokens.map (·.text) = [x.text] → x.text.toList.head? ≠ some '#') :
    m.written (.node "atom" [.leaf o, p]) = .node "atom" [.leaf o, m.written p] := by
  cases whole : movedWhole? "atom" [.leaf o, p] with
  | none => rw [written_kept whole (by decide), List.map_cons, written_leaf]; rfl
  | some x =>
    obtain ⟨_, _, t, eq, rfl⟩ := moved_own whole fun _ _ same => by
      cases same
      exact savedOffset_named fun x base => plain x (by
        cases p with
        | leaf _ => cases base
        | node pr ks =>
          have base : ks = [.node "pbase" [.leaf x]] := base
          subst base
          rfl)
    cases eq
    rw [written_unheld whole (not_held atoms (plain t rfl)),
      written_node (p := "place") (by decide) (by decide), List.map_singleton, written_base]

variable {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {bound : List (String × Owned)}
  {fn : SourceFn} {pos : SPos} {p a : Tree}

private theorem place_of_atom (reads : StateReading src prm sp bound) (hf : fn ∈ src.fns)
    (atoms : HeldAtoms m.held) (typed : (pos, m.written (atomExpr a)) ∈ typedExprs fn)
    (is : a.prod = "atom") {moves : Bool} (updated : updatedPlace? a = some (p, moves))
    (plain : ∀ x : Tok, p.tokens.map (·.text) = [x.text] → x.text.toList.head? ≠ some '#')
    {x : Tok} {steps : List Tree} (base : p.kids = .node "pbase" [.leaf x] :: steps) :
    p.prod = "place" ∧ (pos, m.written (placeExpr p)) ∈ typedExprs fn := by
  obtain ⟨ks, rfl⟩ := node_of is (by decide)
  rw [written_expr] at typed
  change _ ∧ (pos, m.written (atomExpr (.node "atom" [p]))) ∈ typedExprs fn
  rw [written_expr, written_single]
  have shapes : (∃ o, ks = [.leaf o, p]) ∨ ks = [p] := by
    unfold updatedPlace? at updated
    rw [show (Tree.node "atom" ks).kids = ks from rfl] at updated
    split at updated
    · cases updated
      exact .inl ⟨_, rfl⟩
    · cases updated
      exact .inr rfl
    · cases updated
  rcases shapes with ⟨o, rfl⟩ | rfl
  · rw [source_move atoms plain] at typed
    have fit := typed_fit reads hf _ typed
    have fitP : Each Fit (m.written p) :=
      (fit.kid (k := .node "atom" [.leaf o, m.written p]) List.mem_cons_self).kid
        (List.mem_cons_of_mem _ List.mem_cons_self)
    obtain ⟨eq, _, form, _⟩ := place_shape atoms fitP base
    exact ⟨congrArg Tree.prod eq, move_place reads hf (x := x) (steps := steps.map m.written) typed (by rw [form]; rfl)⟩
  · rw [written_single] at typed
    have fit := typed_fit reads hf _ typed
    have fitP : Each Fit (m.written p) :=
      (fit.kid (k := .node "atom" [m.written p]) List.mem_cons_self).kid List.mem_cons_self
    exact ⟨congrArg Tree.prod (place_shape atoms fitP base).1, typed⟩

end Source

open CallPoints

/-- The reading types the target as a place, even if it was passed by move.
The first written operand is the same for a source function and an instance. -/
theorem first_typed {R : Reader} {src : SourceProgram} {fn : SourceFn} {pt : SourcePt} {s e a place : Tree}
    {rd : ActReads (R.setting src)} {written : Tree → Tree} {fuel : Nat} {moves : Bool}
    (reads : R.Reads src) (at_ : At R src pt fn s rd fuel written)
    (kind : s.prod = "set_stmt") (test : isInPlaceUpdate s.kids = true)
    (expr : s.kids.find? (·.prod == "expr") = some e) {ck : List Tree} (kids : e.kids = [.node "call" ck])
    (first : ∀ label b more, callArgs ck = (label, b) :: more → a = b)
    (updated : updatedPlace? a = some (place, moves))
    (typed : a.prod = "atom" ∧ (pt.pos, written (atomExpr a)) ∈ typedExprs fn)
    {name : String} {acts : List (Act (R.setting src))} {q : PlaceAt}
    (placed : placeActs rd name fuel place = some (acts, q)) :
    place.prod = "place" ∧ (pt.pos, written (placeExpr place)) ∈ typedExprs fn := by
  obtain ⟨m, atoms, back, source⟩ := at_.sourceKids e (.assigned kind expr)
  obtain ⟨target, b, p, _, lhs, pick, is, taken, words⟩ := target_tokens expr kids test
  obtain ⟨t, rest, starts, plain⟩ := target_word atoms (found_prod lhs) (source _ (List.mem_of_find?_eq_some lhs))
  have d := source e (List.mem_of_find?_eq_some expr)
  have ek := found_prod expr
  have args : Each RootTypes.Derived (.node "call" (ck.map m.written)) := by
    have here : m.written (.node "call" ck) ∈ (m.written e).kids := by
      rw [kids_back (by rw [ek]; decide) (by rw [ek]; decide), kids]
      exact List.mem_cons_self
    have callTree := d.kid here
    rwa [written_node (p := "call") (by decide) (by decide)] at callTree
  obtain ⟨_, _, head⟩ := first_passed atoms args pick is
  have same := first _ _ _ head
  subst b
  have eq := (Prod.mk.inj (Option.some.inj (taken.symm.trans updated))).1
  rw [eq, starts, List.map_cons] at words
  rw [back] at typed ⊢
  cases fuel with
  | zero => rw [placeActs] at placed; cases placed
  | succ fuel =>
    rw [placeActs] at placed
    split at placed
    · next x steps base =>
      refine place_of_atom reads at_.mem atoms typed.2 typed.1 updated (fun y one => ?_) base
      rw [(List.cons.inj (one.symm.trans words)).1]
      exact plain
    · cases placed

theorem target_typed {R : Reader} {src : SourceProgram} {fn : SourceFn} {pt : SourcePt} {s e a : Tree}
    {rd : ActReads (R.setting src)} {written : Tree → Tree} {fuel : Nat} {u : UpdateCall}
    (reads : R.Reads src) (at_ : At R src pt fn s rd fuel written)
    (kind : s.prod = "set_stmt") (update : updateOf (R.params src) (R.source src) s = some u)
    (expr : s.kids.find? (·.prod == "expr") = some e) {ck : List Tree} (kids : e.kids = [.node "call" ck])
    (call : callOf (R.params src) (R.source src) e = some (u.fn, (u.param, a) :: u.rest))
    (updated : updatedPlace? a = some (u.place, u.moves))
    (typed : a.prod = "atom" ∧ (pt.pos, written (atomExpr a)) ∈ typedExprs fn)
    {name : String} {acts : List (Act (R.setting src))} {q : PlaceAt}
    (placed : placeActs rd name fuel u.place = some (acts, q)) :
    u.place.prod = "place" ∧ (pt.pos, written (placeExpr u.place)) ∈ typedExprs fn :=
  first_typed reads at_ kind (update_test update) expr kids (fun _ _ _ head => call_head kids head call)
    updated typed placed

theorem updated_kid {a place : Tree} {moves : Bool} (updated : updatedPlace? a = some (place, moves)) :
    place ∈ a.kids := by
  unfold updatedPlace? at updated
  split at updated
  · next eq => rw [eq, ← (Prod.mk.inj (Option.some.inj updated)).1]; simp
  · next eq => rw [eq, ← (Prod.mk.inj (Option.some.inj updated)).1]; simp
  · cases updated

end Kernel.DescribeProof.CallTaken
