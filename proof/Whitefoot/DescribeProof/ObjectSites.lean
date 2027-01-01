module

public import Whitefoot.DescribeProof.Expressions.HeldOrigins
public import Whitefoot.DescribeProof.Forms.Start
public import Whitefoot.DescribeProof.Forms.Taken
public import Whitefoot.DescribeProof.ObjectRows
public import Whitefoot.DescribeProof.Expressions.EdgeTypes
public import Whitefoot.DescribeProof.RootTypes.Proved

/-!
# The argument an object is made with (#2011)

A row that makes an object evaluates one atom and makes the object with its
value (`created_argued`). The atom is one the reading types, and each edge of
the point evaluates it by the acts the code lists for the object
(`listed_edge`). So those acts leave their name a value with a type
(`created_listed`), and where the row runs, the name stands for the value the
object is made with, which is of that type (`created_value`) [SHARE-1].

Nothing here formalizes a sentence of the specification: it is proof machinery
over the symbolic code.
-/

@[expose] public section


namespace Kernel.DescribeProof.RootTypes

/-! ## The argument is a node of the statement -/

variable {s0 s e c : Tree} {m : PartMove} {scope : List (String × String)}

/-- A statement carried out as it stands is its own. -/
theorem back_plain : Back s0 noMove s0.stmt :=
  ⟨HeldAtoms.nil, rfl, (map_same fun k _ => written_none (m := noMove) rfl k).symm, .inl (written_none (m := noMove) rfl)⟩

/-- The statement a second row carries out is the source's, once the held values
are written back, where the source's is no destructuring. -/
theorem back_second (derived : Each Derived s0.stmt) (moves : partMove? scope s0.stmt = some m)
    (atoms : HeldAtoms m.held)
    (side : m.stmt.prod = "let_stmt" → ∃ k ∈ m.stmt.kids, letParts.contains k.prod = true ∧ k.prod ≠ "place") :
    Back s0 m m.stmt := by
  have R := root_of derived
  obtain ⟨e, he, a, ha, moved⟩ := partMove_moves moves
  have carries : SourceStarts.Carries scope s0.stmt m.stmt := .inr ⟨m, moves, rfl⟩
  have apart : s0.stmt.prod = "let_stmt" → ∀ k ∈ s0.stmt.kids, k.prod ≠ "place" := by
    intro is k hk place
    obtain ⟨k', hk', part, other⟩ := side (carries.prod.trans is)
    have mem : k'.prod ∈ s0.stmt.kids.map Tree.prod := by
      rw [← carries.sides is]
      exact List.mem_map.2 ⟨k', hk', rfl⟩
    obtain ⟨k0, hk0, same⟩ := List.mem_map.1 mem
    obtain ⟨ks, eq⟩ := node_of is (by decide)
    have here := derived.self
    rw [eq] at here
    have few : (among letParts s0.stmt.kids).length ≤ 1 := by
      rw [eq]
      exact few_kids (by decide) let_parts here
    have one := one_among few hk0 hk (by rw [same]; exact part) (by rw [place]; decide)
    exact other (same.symm.trans ((congrArg Tree.prod one).trans place))
  obtain ⟨_, prod, whole⟩ := restored moves (fun e he => row_written R he) (derived.imp fun _ h => h.fit) derived.self
    apart
  have other : s0.stmt.prod ≠ "atom" ∧ s0.stmt.prod ≠ "callee" := by
    constructor <;> intro is <;>
    · unfold rowExprs at he
      rw [is] at he
      have he : e ∈ ([] : List Tree) := he
      cases he
  refine ⟨atoms, prod, ?_, .inr ⟨e, he, a, ha, moved⟩⟩
  rw [← kids_back (by rw [prod]; exact other.1) (by rw [prod]; exact other.2), whole]

/-- The statements whose row evaluates an expression. -/
theorem call_plain : ∀ q ∈ ["let_stmt", "if_stmt", "match_stmt", "value_if", "value_match", "set_stmt", "give_stmt",
    "expr_stmt", "return_stmt"], q ∉ guardNames ∧ q ≠ "" ∧ Listed.erased true q = false := by decide

theorem rights_kids : ∀ q ∈ letRights, q ≠ "atom" ∧ q ≠ "callee" := by decide

/-- The call a row evaluates is one of the statement's own. -/
theorem call_own (R : Root s0.stmt) (b : Back s0 m s) (at_ : RowCall s e) (kids : e.kids = [c])
    (call : c.prod = "call") :
    s0.stmt.prod ∉ guardNames ∧ s0.stmt.prod ≠ "" ∧ Own s0.stmt (m.written c) := by
  have callee : (m.written c).prod ∈ exprNames := by
    rw [written_prod b.atoms, call]
    decide
  have inner : ∀ {x : Tree}, Own s0.stmt (m.written x) → x.prod = "expr" → x.kids = [c] → Own s0.stmt (m.written c) := by
    intro x own is ks
    refine own.kid R ?_ callee
    rw [kids_back (by rw [is]; decide) (by rw [is]; decide), ks]
    exact List.mem_map.2 ⟨c, List.mem_cons_self, rfl⟩
  have plain : ∀ {k : String}, s.prod = k → k ∈ ["let_stmt", "if_stmt", "match_stmt", "value_if", "value_match",
      "set_stmt", "give_stmt", "expr_stmt", "return_stmt"] →
      s0.stmt.prod ∉ guardNames ∧ s0.stmt.prod ≠ "" ∧ Listed.erased true s0.stmt.prod = false := by
    intro k is mem
    rw [← b.prod, is]
    exact call_plain k mem
  have direct : ∀ {k : String}, s.prod = k → k ∈ ["let_stmt", "if_stmt", "match_stmt", "value_if", "value_match",
      "set_stmt", "give_stmt", "expr_stmt", "return_stmt"] → ∀ x ∈ s.kids, x.prod ∈ exprNames →
      Own s0.stmt (m.written x) := by
    intro k is mem x hx name
    refine (Own.self (plain is mem).2.2).kid R ?_ (by rw [written_prod b.atoms]; exact name)
    rw [b.kids]
    exact List.mem_map.2 ⟨x, hx, rfl⟩
  have right : s.prod = "let_stmt" → ∀ r ∈ s.kids, r.prod ∈ letRights → ∀ x ∈ r.kids, x.prod ∈ exprNames →
      Own s0.stmt (m.written x) := by
    intro is r hr side x hx name
    have mem : m.written r ∈ s0.stmt.kids := by
      rw [b.kids]
      exact List.mem_map.2 ⟨r, hr, rfl⟩
    refine (right_own R (b.prod.symm.trans is) mem (by rw [written_prod b.atoms]; exact side)).kid R ?_
      (by rw [written_prod b.atoms]; exact name)
    rw [kids_back (rights_kids _ side).1 (rights_kids _ side).2]
    exact List.mem_map.2 ⟨x, hx, rfl⟩
  have expr : ∀ {x : Tree}, x.prod = "expr" → x.prod ∈ exprNames := fun is => by rw [is]; decide
  cases at_ with
  | @tuple c' kind _ found =>
    cases kids
    obtain ⟨one, two, _⟩ := plain kind (by decide)
    exact ⟨one, two, direct kind (by decide) _ (List.mem_of_find?_eq_some found) (by rw [call]; decide)⟩
  | @value v e kind form found =>
    obtain ⟨one, two, _⟩ := plain kind (by decide)
    obtain ⟨_, mem, side⟩ := value_right form
    have is := found_prod found
    exact ⟨one, two, inner (right kind v mem side _ (List.mem_of_find?_eq_some found) (expr is)) is kids⟩
  | @bound rhs e kind _ side found =>
    obtain ⟨one, two, _⟩ := plain kind (by decide)
    have is := found_prod found
    exact ⟨one, two, inner (right kind rhs (List.mem_of_find?_eq_some side) (by rw [found_prod side]; decide) _
      (List.mem_of_find?_eq_some found) (expr is)) is kids⟩
  | @passed rhs e kind _ side found =>
    obtain ⟨one, two, _⟩ := plain kind (by decide)
    have is := found_prod found
    exact ⟨one, two, inner (right kind rhs (List.mem_of_find?_eq_some side) (by rw [found_prod side]; decide) _
      (List.mem_of_find?_eq_some found) (expr is)) is kids⟩
  | tested kind found =>
    have is := found_prod found
    rcases kind with kind | kind | kind | kind <;>
    · obtain ⟨one, two, _⟩ := plain kind (by decide)
      exact ⟨one, two, inner (direct kind (by decide) _ (List.mem_of_find?_eq_some found) (expr is)) is kids⟩
  | assigned kind found =>
    have is := found_prod found
    obtain ⟨one, two, _⟩ := plain kind (by decide)
    exact ⟨one, two, inner (direct kind (by decide) _ (List.mem_of_find?_eq_some found) (expr is)) is kids⟩
  | given kind found =>
    have is := found_prod found
    obtain ⟨one, two, _⟩ := plain kind (by decide)
    exact ⟨one, two, inner (direct kind (by decide) _ (List.mem_of_find?_eq_some found) (expr is)) is kids⟩
  | @alone c' rest kind whole =>
    cases kids
    obtain ⟨one, two, _⟩ := plain kind (by decide)
    exact ⟨one, two, direct kind (by decide) _ (by rw [whole]; exact List.mem_cons_self) (by rw [call]; decide)⟩
  | returned kind exprs =>
    have mem : e ∈ s.kids.filter (·.prod == "expr") := by
      rw [exprs]
      exact List.mem_cons_self
    obtain ⟨mem, is⟩ := List.mem_filter.1 mem
    have is := eq_of_beq is
    obtain ⟨one, two, _⟩ := plain kind (by decide)
    exact ⟨one, two, inner (direct kind (by decide) _ mem (expr is)) is kids⟩

/-- An argument of a call of the statement's own is an atom of its own. -/
theorem argument_own {t a : Tree} (R : Root t) (atoms : HeldAtoms m.held) {ck : List Tree}
    (own : Own t (m.written (.node "call" ck))) (arg : a ∈ (callArgs ck).map (·.2)) :
    Own t (m.written a) ∧ a.prod = "atom" := by
  have down : ∀ {p : String} {ks : List Tree} {k : Tree}, Own t (m.written (.node p ks)) → p ≠ "atom" → p ≠ "callee" →
      k ∈ ks → k.prod ∈ exprNames → Own t (m.written k) := by
    intro p ks k own atom callee mem is
    rw [written_node atom callee] at own
    exact own.kid R (show m.written k ∈ ks.map m.written from List.mem_map.2 ⟨k, mem, rfl⟩)
      (by rw [written_prod atoms]; exact is)
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 arg
  unfold callArgs at hp
  split at hp
  · next as found =>
    have list := down own (by decide) (by decide) (List.mem_of_find?_eq_some found)
      (show "atom_list" ∈ exprNames by decide)
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hp
    obtain ⟨mem, is⟩ := List.mem_filter.1 hb
    have is := eq_of_beq is
    exact ⟨down list (by decide) (by decide) mem (by rw [is]; decide), is⟩
  · next q fs _ found =>
    have named := List.find?_some found
    have names : q = "atom_list" ∨ q = "fieldinit_list" := by
      rcases Bool.or_eq_true_iff.1 named with h | h
      · exact .inl (eq_of_beq h)
      · exact .inr (eq_of_beq h)
    have list := down own (by decide) (by decide) (List.mem_of_find?_eq_some found)
      (show q ∈ exprNames by rcases names with h | h <;> rw [h] <;> decide)
    obtain ⟨i, hi, h⟩ := List.mem_filterMap.1 hp
    obtain ⟨mem, is⟩ := List.mem_filter.1 hi
    obtain ⟨ks, rfl⟩ := node_of (eq_of_beq is) (by decide)
    have init := down list (by rcases names with h | h <;> rw [h] <;> decide)
      (by rcases names with h | h <;> rw [h] <;> decide) mem (show "fieldinit" ∈ exprNames by decide)
    split at h
    · next n c b hk =>
      cases h
      have hk : ks = [.leaf n, c, b] := hk
      subst hk
      have derived := (init.derived R).self
      rw [written_node (by decide) (by decide)] at derived
      have derived : Derived (.node "fieldinit" [m.written (.leaf n), m.written c, m.written b]) := derived
      have atom : b.prod = "atom" := (written_prod atoms b).symm.trans (field_atom derived)
      exact ⟨down init (by decide) (by decide)
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) (by rw [atom]; decide), atom⟩
    · cases h
  · cases hp

theorem object_argument {prm : RowParams} {src : Source} {op : ObjectOp} {as : List Tree}
    (h : objectOf prm src e = some (op, as)) : ∃ ck, e.kids = [.node "call" ck] ∧ (callArgs ck).map (·.2) = as := by
  unfold objectOf at h
  split at h
  · next ck kids =>
    split at h
    · cases h
    · split at h
      · cases h
        exact ⟨ck, kids, rfl⟩
      · cases h
  · cases h

/-- The one expression of a result list's stage that moves a part, over the
values its first row held, is the source's once they are written back. -/
theorem taken_expr (moved : partMove? scope (.node "return_stmt" [e]) = some m) (W : Written e) :
    rowExprs m.stmt = [(rowExprs m.stmt).headD e] ∧
      ((rowExprs m.stmt).headD e).prod = "expr" ∧ m.written ((rowExprs m.stmt).headD e) = e := by
  have one : ∀ {x : Tree}, x.prod = "expr" → rowExprs (.node "return_stmt" [x]) = [x] := by
    intro x is
    show [x].filter (·.prod == "expr") = [x]
    simp [is]
  obtain ⟨_, es', stmt, back, prods⟩ := partMove_restored moved fun x hx => by
    rw [one W.prod] at hx
    rw [List.mem_singleton.1 hx]
    exact W
  rw [one W.prod] at back
  obtain ⟨e1, l1, rfl, back1, rest⟩ := List.map_eq_cons_iff.1 back
  cases List.map_eq_nil_iff.1 rest
  have is := prods e1 List.mem_cons_self
  have kids : (withRowExprs (.node "return_stmt" [e]) [e1]).kids = [e1] := by
    show refill (·.prod == "expr") [e] [e1] = [e1]
    simp [refill, W.prod]
  have head : rowExprs m.stmt = [e1] := by
    rw [stmt, kids]
    exact one is
  rw [head]
  exact ⟨rfl, is, back1⟩

end Kernel.DescribeProof.RootTypes

namespace Kernel.DescribeProof.ObjectRows

open OwedRows CallEdges EntryCalls
open RootTypes (Each HeldAtoms noMove scopeReads heldReads root_of node_of no_when back_plain back_second call_own
  argument_own object_argument taken_expr written_prod written_expr written_none kids_back stage_return stage_exprs
  stage_held unstaged_held row_written)

section Point

variable {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {f : SourceFn} {p : SourcePt}
  {s0 : Tree} {m : PartMove} {e a : Tree} {op : ObjectOp}

/-! ## The reading types the argument -/

theorem argument_typed {s : Tree} (here : p.pos ∈ fnPositions f) (stands : stmtAt f.body p.pos = some s0)
    (derived : Each RootTypes.Derived s0.stmt) (b : RootTypes.Back s0 m s) (at_ : RowCall s e)
    (object : objectOf prm src e = some (op, [a])) :
    a.prod = "atom" ∧ (p.pos, m.written (atomExpr a)) ∈ typedExprs f := by
  have R := root_of derived
  obtain ⟨ck, kids, args⟩ := object_argument object
  obtain ⟨other, node, own⟩ := call_own R b at_ kids rfl
  obtain ⟨own, atom⟩ := argument_own R b.atoms own (a := a) (by rw [args]; exact List.mem_cons_self)
  refine ⟨atom, ?_⟩
  rw [written_expr]
  refine Listed.typed_at here stands ?_
  rw [Listed.no_guard node (no_when derived other)]
  exact Listed.trees_atom own (.inl ((written_prod b.atoms a).trans atom))

section Stage

variable {es : List Tree} {i : Nat} {second : Bool} (stage : listStage? prm src f.name s0.stmt p.phase = some (es, i, second))
  (there : es[i]? = some e)
include stage there

theorem listed_kid : e ∈ s0.stmt.kids ∧ e.prod = "expr" := by
  have list : es = s0.stmt.kids.filter (·.prod == "expr") := stage_exprs stage
  have mem := List.mem_of_getElem? there
  rw [list] at mem
  obtain ⟨mem, is⟩ := List.mem_filter.1 mem
  exact ⟨mem, eq_of_beq is⟩

theorem listed_typed (here : p.pos ∈ fnPositions f) (stands : stmtAt f.body p.pos = some s0)
    (derived : Each RootTypes.Derived s0.stmt) (atoms : HeldAtoms m.held) {e' : Tree} (back : m.written e' = e)
    (is : e'.prod = "expr") (object : objectOf prm src e' = some (op, [a])) :
    a.prod = "atom" ∧ (p.pos, m.written (atomExpr a)) ∈ typedExprs f := by
  have R := root_of derived
  have returns := (stage_return stage).1
  obtain ⟨mem, expr⟩ := listed_kid stage there
  have own := (RootTypes.Own.self (t := s0.stmt) (by rw [returns]; decide)).kid R mem (by rw [expr]; decide)
  obtain ⟨ck, kids, args⟩ := object_argument object
  have call : RootTypes.Own s0.stmt (m.written (.node "call" ck)) := by
    rw [← back] at own
    refine own.kid R ?_ ?_
    · rw [kids_back (by rw [is]; decide) (by rw [is]; decide), kids]
      exact List.mem_map.2 ⟨_, List.mem_cons_self, rfl⟩
    · rw [written_prod atoms]
      exact (show "call" ∈ RootTypes.exprNames by decide)
  obtain ⟨own, atom⟩ := argument_own R atoms call (a := a) (by rw [args]; exact List.mem_cons_self)
  refine ⟨atom, ?_⟩
  rw [written_expr]
  refine Listed.typed_at here stands ?_
  rw [Listed.no_guard (by rw [returns]; decide) (no_when derived (by rw [returns]; decide))]
  exact Listed.trees_atom own (.inl ((written_prod atoms a).trans atom))

end Stage

/-! ## The point evaluates it -/

/-- The row at the point and each edge from it make an object with the value of
the atom `a`, whose names they read by `rd`; the source writes `a` as `w` says,
and the reading types it there. -/
structure Argued (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (f : SourceFn) (p : SourcePt)
    (rd : ActReads σ) (fuel : Nat) (w : Tree → Tree) (a : Tree) : Prop where
  edges : ∀ ed ∈ symEdgesOf prm sp src f p, Made rd fuel a ed
  reads : ∃ tree, (tree, rd, fuel, p.pos, w) ∈ rowReads prm sp src f p ∧ HeldOrigin.FromRow prm src f p tree w (atomExpr a)
  atom : a.prod = "atom"
  typed : (p.pos, w (atomExpr a)) ∈ typedExprs f

theorem own_reading (stands : stmtAt f.body p.pos = some s0) :
    (s0.stmt, scopeReads prm sp src f p.pos, s0.stmt.tokens.length * 4 + 8, p.pos, id) ∈ rowReads prm sp src f p := by
  unfold rowReads
  rw [stands]
  exact List.mem_append_left _ List.mem_cons_self

theorem held_reading (caller : p.caller = none) (stands : stmtAt f.body p.pos = some s0) (mem : m ∈ heldMoves prm src f p.pos p.phase) :
    (m.stmt, heldReads m p.pos (scopeReads prm sp src f p.pos), s0.stmt.tokens.length * 4 + 8, p.pos, m.written) ∈
      rowReads prm sp src f p := by
  unfold rowReads
  rw [stands, SPt.of_plain caller]
  exact List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_map.2 ⟨m, mem, rfl⟩))

variable (here : p.pos ∈ fnPositions f) (stands : stmtAt f.body p.pos = some s0)
  (derived : Each RootTypes.Derived s0.stmt)
include here stands derived

theorem argued_first (stage : listStage? prm src f.name s0.stmt p.phase = none) (zero : p.phase = 0)
    (still : partMove? (scopeAt f p.pos) s0.stmt = none) (at_ : RowCall s0.stmt e)
    (object : objectOf prm src e = some (op, [a])) :
    Argued prm sp src f p (scopeReads prm sp src f p.pos) (s0.stmt.tokens.length * 4 + 8) id a := by
  obtain ⟨atom, typed⟩ := argument_typed here stands derived back_plain at_ object
  have rowed : Rowed f p s0 s0.stmt := .inl ⟨zero, still, rfl⟩
  refine ⟨?_, ⟨s0.stmt, own_reading stands, .inl rfl⟩, atom, ?_⟩
  · unfold symEdgesOf
    simp only [stands, stage, still]
    exact stmtEdges_made (rd := scopeReads prm sp src f p.pos) zero (rowed_side derived rowed) at_ object
  · rw [written_none (m := noMove) rfl] at typed
    exact typed

theorem argued_second (caller : p.caller = none) (stage : listStage? prm src f.name s0.stmt p.phase = none) (eleven : p.phase = afterPartMove)
    (moves : partMove? (scopeAt f p.pos) s0.stmt = some m) (atoms : HeldAtoms m.held) (at_ : RowCall m.stmt e)
    (object : objectOf prm src e = some (op, [a])) :
    Argued prm sp src f p (heldReads m p.pos (scopeReads prm sp src f p.pos)) (s0.stmt.tokens.length * 4 + 8) m.written
      a := by
  obtain ⟨atom, typed⟩ := argument_typed here stands derived
    (back_second derived moves atoms fun is => let_side is at_) at_ object
  have rowed : Rowed f p s0 m.stmt := .inr (.inl ⟨eleven, m, moves, rfl⟩)
  have one := rowed_side derived rowed
  have mem : m ∈ heldMoves prm src f p.pos p.phase := by
    rw [unstaged_held stands stage, moves]
    exact List.mem_singleton.2 rfl
  obtain ⟨ck, kids, args⟩ := object_argument object
  have source := HeldOrigin.ordinary (prm := prm) (src := src) (pt := p) stands moves at_ kids
  refine ⟨?_, ⟨m.stmt, held_reading caller stands mem, source.argument (by
    rw [operandsOf, kids]
    change a ∈ (callArgs ck).map (·.2)
    rw [args]
    exact List.mem_cons_self)⟩, atom, typed⟩
  · have later : (p.phase == 0) = false := by rw [eleven]; rfl
    have second : (p.phase == afterPartMove) = true := beq_iff_eq.2 eleven
    unfold symEdgesOf
    simp only [stands, stage, moves, later, second, Bool.false_eq_true, ↓reduceIte]
    intro ed mem
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 mem
    obtain ⟨⟨acts, v, name, ty, rest, nm, made, eq, value⟩, called, exit⟩ :=
      stmtEdges_made (rd := heldReads m p.pos (scopeReads prm sp src f p.pos)) (pt := { p with phase := 0 }) rfl one at_
        object x hx
    simp only [called]
    refine ⟨⟨acts, v, name, ty, rest ++ ((if x.dst.phase == 16 then [] else m.names p.pos).map fun (_, r) => .leave r),
      nm, made, ?_, value⟩, rfl, exit⟩
    rw [eq]
    exact List.append_assoc acts (Act.own name ty :: rest) _

variable {es : List Tree} {i : Nat} {second : Bool}

theorem argued_listed (stage : listStage? prm src f.name s0.stmt p.phase = some (es, i, second)) (there : es[i]? = some e)
    (whole : partMove? (scopeAt f p.pos) (.node "return_stmt" [e]) = none)
    (object : objectOf prm src e = some (op, [a])) :
    Argued prm sp src f p (scopeReads prm sp src f p.pos) (s0.stmt.tokens.length * 4 + 8) id a := by
  obtain ⟨atom, typed⟩ := listed_typed (m := noMove) stage there here stands derived HeldAtoms.nil
    (written_none (m := noMove) rfl e) (listed_kid stage there).2 object
  refine ⟨?_, ⟨s0.stmt, own_reading stands, .inl rfl⟩, atom, ?_⟩
  · unfold symEdgesOf
    simp only [stands, stage]
    exact listEdges_whole (rd := scopeReads prm sp src f p.pos) there whole object
  · rw [written_none (m := noMove) rfl] at typed
    exact typed

theorem argued_taken (caller : p.caller = none) (stage : listStage? prm src f.name s0.stmt p.phase = some (es, i, true)) (there : es[i]? = some e)
    (moved : partMove? (scopeAt f p.pos) (.node "return_stmt" [e]) = some m) (atoms : HeldAtoms m.held)
    (object : objectOf prm src ((rowExprs m.stmt).headD e) = some (op, [a])) :
    Argued prm sp src f p (heldReads m p.pos (scopeReads prm sp src f p.pos)) (s0.stmt.tokens.length * 4 + 8) m.written
      a := by
  have W : RootTypes.Written e := by
    refine row_written (root_of derived) ?_
    obtain ⟨mem, is⟩ := listed_kid stage there
    unfold rowExprs
    rw [(stage_return stage).1]
    exact List.mem_filter.2 ⟨mem, beq_iff_eq.2 is⟩
  obtain ⟨one, is, back⟩ := taken_expr moved W
  obtain ⟨atom, typed⟩ := listed_typed stage there here stands derived atoms back is object
  have mem : m ∈ heldMoves prm src f p.pos p.phase := by
    rw [stage_held stands stage, there, Option.bind_some, moved]
    exact List.mem_singleton.2 rfl
  obtain ⟨ck, kids, args⟩ := object_argument object
  have source := HeldOrigin.staged caller stands stage there moved one
  refine ⟨?_, ⟨m.stmt, held_reading caller stands mem, source.argument (by
    rw [operandsOf, kids]
    change a ∈ (callArgs ck).map (·.2)
    rw [args]
    exact List.mem_cons_self)⟩, atom, typed⟩
  unfold symEdgesOf
  simp only [stands, stage]
  exact listEdges_second (rd := scopeReads prm sp src f p.pos) there moved object

end Point

/-! ## The row -/

section Row

variable {σ : StateSetting} {prm : RowParams} {sp : SourceStateParams σ} {src : Source} {f : SourceFn} {p : SourcePt}
  {s0 : Tree} {act : ActId}

/-- The row makes no object, or makes one with the value of the atom each edge
of the point evaluates. -/
def Argues (prm : RowParams) (sp : SourceStateParams σ) (src : Source) (f : SourceFn) (p : SourcePt) (act : ActId)
    (row : Row SourcePt) : Prop :=
  RowFinishes Uncreated row ∨ ∃ op rd fuel w a d n, Argued prm sp src f p rd fuel w a ∧
    row = withAtom prm src act rd.names fuel a fun h => ObjectOp.apply op h d n

theorem Single.argued {P : Tree → Prop} {scope : List (String × String)} {fuel fuel' : Nat} {row : Row SourcePt}
    {rd : ActReads σ} {w : Tree → Tree} (h : Single prm src P act scope fuel' row) (names : scope = rd.names)
    (fuels : fuel' = fuel)
    (all : ∀ e op a, P e → objectOf prm src e = some (op, [a]) → Argued prm sp src f p rd fuel w a) :
    Argues prm sp src f p act row := by
  subst names fuels
  rcases h with quiet | ⟨e, op, a, d, n, at_, object, eq⟩
  · exact Or.inl quiet
  · exact Or.inr ⟨op, rd, _, w, a, d, n, all e op a at_ object, eq⟩

/-- The row at a point with an edge makes no object, or makes one with the value
of the atom each edge evaluates. -/
theorem sourceRow_argued (caller : p.caller = none) (fn_ : src.fn? p.fn = some f) (named : p.fn = f.name)
    (stands : stmtAt f.body p.pos = some s0) (here : p.pos ∈ fnPositions f) (derived : Each RootTypes.Derived s0.stmt)
    (held : ∀ m ∈ heldMoves prm src f p.pos p.phase, HeldAtoms m.held)
    (phase : listStage? prm src f.name s0.stmt p.phase = none → (p.phase = 0 ∨ TransferAt prm src f p s0) ∨
      laterAt s0.stmt.prod p.phase = true ∨ p.phase = afterPartMove ∧ (partMove? (scopeAt f p.pos) s0.stmt).isSome = true ∨
        AtGuard p s0.stmt) :
    Argues prm sp src f p act (sourceRowOf prm src posInfo p act) := by
  by_cases joined : TransferAt prm src f p s0
  · obtain ⟨_, _, _, _, _, _, _, _, row⟩ := joined.row caller fn_ stands act
    rw [row]
    exact Or.inl (RowFinishes.of_tailRow fun _ _ => True.intro)
  obtain ⟨pi, info, st, sc, fu, _⟩ := FormsProof.position_info stands
  unfold sourceRowOf sourceRowWith
  simp only [caller, fn_, info]
  cases stage : listStage? prm src p.fn pi.stmt p.phase with
  | some x =>
    obtain ⟨es, i, second⟩ := x
    dsimp only
    rw [st, named] at stage
    cases there : es[i]? with
    | none =>
      refine Or.inl ?_
      unfold listRow
      simp only [there]
      exact .outside _
    | some e =>
      cases moved : partMove? pi.scope (.node "return_stmt" [e]) with
      | none =>
        refine Single.argued (rd := scopeReads prm sp src f p.pos) (w := id) (listRow_whole there moved) sc fu
          fun e' op a is object => ?_
        subst is
        exact argued_listed here stands derived stage there (by rw [← sc]; exact moved) object
      | some m =>
        cases second with
        | false => exact Or.inl (listRow_first there moved)
        | true =>
          have moved' : partMove? (scopeAt f p.pos) (.node "return_stmt" [e]) = some m := by
            rw [← sc]
            exact moved
          refine Single.argued (rd := heldReads m p.pos (scopeReads prm sp src f p.pos)) (w := m.written)
            (listRow_second there moved)
            (show m.names p.pos ++ pi.scope = m.names p.pos ++ scopeAt f p.pos from by rw [sc]) fu
            fun e' op a is object => ?_
          subst is
          refine argued_taken here stands derived caller stage there moved' (held m ?_) object
          rw [stage_held stands stage, there, Option.bind_some, moved']
          exact List.mem_singleton.2 rfl
  | none =>
    dsimp only
    rw [st, named] at stage
    have phase := (phase stage).imp_left fun first => first.resolve_right joined
    cases moved : partMove? pi.scope pi.stmt with
    | none =>
      dsimp only
      have moved' := moved
      rw [sc, st] at moved'
      rcases phase with zero | later | ⟨_, moves⟩ | guard
      · exact Single.argued (rd := scopeReads prm sp src f p.pos) (w := id) stmtRow_single sc fu
          fun e op a at_ object => argued_first here stands derived stage zero moved' (by rw [← st]; exact at_) object
      · exact Or.inl (stmtRow_uncreated (by rw [st]; exact later))
      · rw [moved'] at moves
        cases moves
      · exact Single.argued (rd := scopeReads prm sp src f p.pos) (w := id) stmtRow_single sc fu
          fun e op a at_ object => (rowCall_plain at_ (by rw [st]; exact guard.2)).elim
    | some m =>
      dsimp only
      have moved' := moved
      rw [sc, st] at moved'
      by_cases zero : p.phase = 0
      · rw [ite_eq_left zero]
        exact Or.inl holdRow_uncreated
      · rw [ite_eq_right zero]
        rcases phase with first | later | ⟨eleven, _⟩ | guard
        · exact absurd first zero
        · have other : p.phase ≠ afterPartMove := fun h => later_eleven (h ▸ later)
          refine Or.inl (stmtRow_uncreated ?_)
          show laterAt m.stmt.prod (if p.phase = afterPartMove then 0 else p.phase) = true
          rw [ite_eq_right other, Formed.partMove_prod moved']
          exact later
        · refine Single.argued (rd := heldReads m p.pos (scopeReads prm sp src f p.pos)) (w := m.written) stmtRow_single
            (show m.names p.pos ++ pi.scope = m.names p.pos ++ scopeAt f p.pos from by rw [sc]) fu
            fun e op a at_ object => argued_second here stands derived caller stage eleven moved' (held m ?_) at_ object
          rw [unstaged_held stands stage, moved']
          exact List.mem_singleton.2 rfl
        · exact (Kernel.partMove_not_atomic moved' ((Formed.partMove_prod moved').trans guard.2)).elim

end Row

/-! ## The code's list -/

section Source

open _root_.Kernel.DescribeProof.Formed (liveEdges partOf)

variable {R : Reader} {src : SourceProgram}

theorem part_objects (reads : R.Reads src) {f : SourceFn} (hf : f ∈ (R.source src).fns) :
    (partOf R src f).objects = (liveEdges (R.params src) (R.stateParams src) (R.source src) f).filterMap
      fun e => e.object.map (SPt.of e.src, ·) := by
  obtain ⟨sig, entry, _⟩ := reads.entry f hf
  have built : ∀ settled, (buildFn (R.params src) (R.stateParams src) (R.source src) f settled).objects =
      (liveEdges (R.params src) (R.stateParams src) (R.source src) f).filterMap
        fun e => e.object.map (SPt.of e.src, ·) := by
    intro settled
    unfold buildFn
    rw [entry]
    rfl
  unfold partOf settledFn
  dsimp only
  split
  · exact built _
  · split
    · exact built _
    · exact built _

theorem symbolic_objects (R : Reader) (src : SourceProgram) :
    (R.symbolic src).objects = (R.source src).fns.flatMap fun f => (partOf R src f).objects := by
  change ((R.source src).fns.map (partOf R src)).flatMap (·.objects) = _
  rw [List.flatMap_map]

variable {env : Env} {start : EntryStart} {m : Machine SourcePt}
  {prior : List (Machine SourcePt)} {s : StrandId} {f : Frame SourcePt} {strand : Strand SourcePt} {fn : SourceFn}
  {s0 : Tree} {st0 : State (R.setting src)} {inputs : SValuation → Prop} {store : Store} {evs : List RowEvent}
  {kind : ObjKind} {walk : Owned → List ObjId} {v : Owned} {dest : Place} {next : SourcePt}

/-- A row that makes an object makes it with the value of the atom each edge of
its point evaluates. -/
theorem created_argued (H : FormsProof.Here R src m prior s f strand fn s0 st0 inputs) (accepts : R.Accepts src)
    (reads : R.Reads src) {reach : StrandReach}
    (ran : execRow reach (Code.rowAt (R.code src) f.point f.act) m.store [] =
      .ok store evs (.create kind walk v dest next)) :
    ∃ op rd fuel w a d n,
      Argued (R.params src) (R.stateParams src) (R.source src) fn f.point rd fuel w a ∧
        Code.rowAt (R.code src) f.point f.act =
          withAtom (R.params src) (R.source src) f.act rd.names fuel a fun h => ObjectOp.apply op h d n := by
  obtain ⟨some_, _, here⟩ := H.listed accepts reads
  have argues : Argues (R.params src) (R.stateParams src) (R.source src) fn f.point f.act
      (sourceRowOf (R.params src) (R.source src) posInfo f.point f.act) :=
    sourceRow_argued H.caller H.fn_ H.named H.stands here (RootTypes.stmt_derived reads H.mem H.stands)
      (fun m hm x hx =>
        let all := RootTypes.held_reads (RootTypes.body_derived reads H.mem) H.stands hm x hx
        ⟨all.1, all.2.1⟩)
      fun stage => symEdges_later H.stands some_ stage
  have row := H.source_of_non_goto ran (by rintro _ eq; cases eq)
  rw [row] at ran ⊢
  exact argues.resolve_left fun quiet => own_execRow_finishes reach quiet ran

/-- An entry of the code's list at the point is an edge's of it. -/
theorem listed_edge (H : FormsProof.Here R src m prior s f strand fn s0 st0 inputs) (reads : R.Reads src)
    {acts : List (Act (R.setting src))} {x : String} (listed : (SPt.of f.point, acts, x) ∈ (R.symbolic src).objects) :
    ∃ e ∈ symEdgesOf (R.params src) (R.stateParams src) (R.source src) fn f.point, e.object = some (acts, x) := by
  rw [symbolic_objects] at listed
  obtain ⟨g, hg, mem⟩ := List.mem_flatMap.1 listed
  rw [part_objects reads hg] at mem
  obtain ⟨e, he, eq⟩ := List.mem_filterMap.1 mem
  obtain ⟨⟨acts', x'⟩, object, eq⟩ := Option.map_eq_some_iff.1 eq
  obtain ⟨own, named, caller⟩ := Formed.edge_from (.inl he)
  have eq : (SPt.of e.src, acts', x') = (SPt.of f.point, acts, x) := eq
  obtain ⟨same, eq⟩ := Prod.mk.inj eq
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
  rw [SPt.of_plain caller, SPt.of_plain H.caller] at same
  have point : e.src = f.point := RootTypes.source_same (congrArg SPt.fn same) (congrArg SPt.pos same)
    (congrArg SPt.phase same) (caller.trans H.caller.symm)
  rw [point] at own named
  obtain rfl : g = fn := Formed.same_of_nodup_map reads.functionKeys g hg fn H.mem (named.symm.trans H.named)
  exact ⟨e, own, object⟩

/-- The code lists the object a row makes, with the acts that evaluate what it is
made with, a value with a type. -/
theorem created_listed (H : FormsProof.Here R src m prior s f strand fn s0 st0 inputs) (accepts : R.Accepts src)
    (reads : R.Reads src) (laws : StateLaws (R.setting src)) {reach : StrandReach}
    (ran : execRow reach (Code.rowAt (R.code src) f.point f.act) m.store [] =
      .ok store evs (.create kind walk v dest next)) :
    ∃ acts x ty, (SPt.of f.point, acts, x) ∈ (R.symbolic src).objects ∧
      (st0.applyAll acts).tyOf ((st0.applyAll acts).canon x) = some ty := by
  obtain ⟨g, hg, named, t0, stands, e, he, from_⟩ := Formed.point_edge accepts reads H.caller H.state
  obtain rfl : g = fn := Formed.same_of_nodup_map reads.functionKeys g hg fn H.mem (named.symm.trans H.named)
  have own := (Formed.edge_from he).1
  rw [from_] at own
  obtain ⟨_, _, _, _, _, _, _, argued, _⟩ := created_argued H accepts reads ran
  have made := argued.edges e own
  obtain ⟨acts, y, name, ty, rest, nm, object, eq, value⟩ := made.acts
  have live : e ∈ liveEdges (R.params src) (R.stateParams src) (R.source src) g := by
    refine he.resolve_right fun ending => ?_
    have ends := (List.mem_filter.1 ending).1
    rw [Formed.fnEdges_eq] at ends
    have ends := (List.mem_filter.1 ends).2
    rw [made.exit] at ends
    cases ends
  obtain ⟨taken, begins, _, transfer⟩ := (H.listed accepts reads).2.1 e own
  obtain ⟨after, taken_⟩ := begins.1 acts _ eq (Formed.atom_rootless value).plain
  have formed := H.formed _ transfer
  rw [taken_] at formed
  obtain ⟨ty', typed⟩ := atom_typed laws value (StateProof.Extend.wellFormed_iff.1 H.wellFormed)
    (RootTypes.formed_append formed).1
  refine ⟨acts, y, ty', ?_, typed⟩
  rw [symbolic_objects]
  refine List.mem_flatMap.2 ⟨g, hg, ?_⟩
  rw [part_objects reads hg]
  exact List.mem_filterMap.2 ⟨e, live, by rw [object, from_]; rfl⟩

/-! ## The value -/

/-- An object operation that ends in making an object has its value, and leaves
the store as it was. -/
theorem apply_created {r : StrandReach} {op : ObjectOp} {h : Held} {d : Place} {n : SourcePt} {t : Store}
    {acc : List RowEvent} (ran : execRow r (op.apply h d n) t acc = .ok store evs (.create kind walk v dest next)) :
    h = .owned v ∧ store = t := by
  unfold ObjectOp.apply at ran
  split at ran
  · simp only [execRow] at ran
    cases ran
    exact ⟨rfl, rfl⟩
  · simp only [execRow] at ran
    cases ran
  · refine False.elim (own_execRow_finishes (Q := Uncreated) r (RowFinishes.read _ _ fun x => ?_) ran)
    split
    · exact .finish _ True.intro
    · exact .outside _
  · simp only [execRow] at ran
    cases ran

/-- Where a row that makes an object runs, the acts the code lists for the object
are taken, up to the store the row leaves, and the name they give what the object
is made with has the object's value, which is of the name's type. -/
theorem created_value (H : FormsProof.Here R src m prior s f strand fn s0 st0 inputs) (covered : RunsCovered)
    (accepts : R.Accepts src) (reads : R.Reads src) (laws : StateLaws (R.setting src))
    (sound : DerivesSound (R.setting src) (R.derives src)) (validity : ReadsTrace (R.setting src) (R.history src))
    (expressions : ExpressionsTake R src env start m prior)
    (ran : execRow strand.reach (Code.rowAt (R.code src) f.point f.act) m.store [] =
      .ok store evs (.create kind walk v dest next))
    {acts : List (Act (R.setting src))} {x : String} (listed : (SPt.of f.point, acts, x) ∈ (R.symbolic src).objects) :
    ∃ b out u, FormsProof.Along R src m prior s f st0 inputs acts b out ∧ FormsProof.OnEdge R src f st0 acts ∧
      b.store = store ∧ (st0.applyAll acts).tyOf ((st0.applyAll acts).canon x) = some u ∧
      typedHeld (R.setting src) (.owned v) u = true ∧
      ∀ z, out z → CoversUnder (R.setting src) (st0.applyAll acts) b z →
        contentIn (evalAll (R.setting src) z (st0.applyAll acts)) ((st0.applyAll acts).canon x) = some (.owned v) := by
  obtain ⟨op, rd, fuel, w, a, d, n, argued, row⟩ := created_argued H accepts reads ran
  obtain ⟨e, own, object⟩ := listed_edge H reads listed
  obtain ⟨acts', x', name, ty, rest, nm, object', eq, value⟩ := (argued.edges e own).acts
  cases object.symm.trans object'
  obtain ⟨tree, reading, origin⟩ := argued.reads
  have typed := argued.typed
  obtain ⟨ak, rfl⟩ := node_of argued.atom (by decide)
  have gives : exprActs (R.params src) (R.stateParams src) (R.source src) rd (R.setting src).truth fuel nm
      (atomExpr (.node "atom" ak)) = some (acts, x) := by
    unfold exprActs
    exact value
  -- The acts begin an edge of the point.
  obtain ⟨taken, begins, _, transfer⟩ := (H.listed accepts reads).2.1 e own
  obtain ⟨after, taken_⟩ := begins.1 acts _ eq (Formed.atom_rootless value).plain
  rw [taken_] at transfer
  have edge : FormsProof.OnEdge R src f st0 acts := ⟨after, transfer⟩
  have formed := (RootTypes.formed_append (H.formed _ transfer)).1
  -- The row evaluates the atom as an expression.
  let k : Held → Row SourcePt := fun h => ObjectOp.apply op h d n
  have whole : Code.rowAt (R.code src) f.point f.act =
      withExpr (R.params src) (R.source src) f.readAct rd.names fuel (atomExpr (.node "atom" ak)) k := by
    rw [row, H.own]
    rfl
  have stood : FormsProof.Stood R src m s f st0 strand
      (withExpr (R.params src) (R.source src) f.readAct rd.names fuel (atomExpr (.node "atom" ak)) k) [] []
      (R.reading src m prior s f) := by
    rw [← whole]
    exact FormsProof.Stood.start validity
  have ran : execRow strand.reach
      (withExpr (R.params src) (R.source src) f.readAct rd.names fuel (atomExpr (.node "atom" ak)) k)
      (R.reading src m prior s f).store [] = .ok store evs (.create kind walk v dest next) := by
    rw [← whole]
    exact ran
  obtain ⟨fin, walked_, _⟩ := FormsProof.ends_expr (P := SourcePt) (r := strand.reach) (R.params src) (R.source src)
    f.readAct rd.names fuel (atomExpr (.node "atom" ak)) (R.reading src m prior s f).store
  -- A successful creation receives an owned value, so this walk cannot
  -- end by returning a borrowed place.
  have present : BorrowAtEnd (atomExpr (.node "atom" ak)) fin := by
    rintro _ t events p keys rfl
    have goes := walked_ k []
    rw [goes] at ran
    have impossible := (apply_created (op := op) (d := d) (n := n) (h := .ref p keys) ran).1
    cases impossible
  have inRow := H.along.inRow (acts := acts) stood.valid.validWith edge
  have took := (expressions.values s f strand H.ready H.at_ fn H.fn_ tree rd fuel f.point.pos w reading
    (atomExpr (.node "atom" ak)) typed (origin.origin reading) nm acts x gives _ _ inputs []
    inRow).2 (by
      cases role : (R.code src).preparationNames f.point with
      | none => rfl
      | some names =>
        have actual : execRow strand.reach (Code.rowAt (R.code src) f.point f.act)
            (R.reading src m prior s f).store [] = .ok store evs (.create kind walk v dest next) := by
          rw [whole]
          exact ran
        obtain ⟨_, eq⟩ := ((H.preparing names role).2 _ _).1 _ _ _ actual
        cases eq) ⟨k, _, stood.path, FormsProof.keepsComplete_refl _⟩ fin walked_ present
  obtain ⟨gave, _⟩ := FormsProof.walked H.along (Formed.expr_rootless gives) edge (fun ne => absurd rfl ne) took
  cases fin with
  | stops why =>
    have stops : execRow strand.reach
        (withExpr (R.params src) (R.source src) f.readAct rd.names fuel (atomExpr (.node "atom" ak)) k)
        (R.reading src m prior s f).store [] = .stuck why := walked_ k []
    rw [stops] at ran
    cases ran
  | gives t' events h =>
    have goes : execRow strand.reach
        (withExpr (R.params src) (R.source src) f.readAct rd.names fuel (atomExpr (.node "atom" ak)) k)
        (R.reading src m prior s f).store [] = execRow strand.reach (k h) t' ([] ++ events) := walked_ k []
    rw [goes] at ran
    obtain ⟨rfl, rfl⟩ := apply_created (op := op) (d := d) (n := n) (h := h) ran
    obtain ⟨b, out, along, _, same, _, says⟩ := gave _ _ _ rfl
    -- The name has a type, which is the one the reading gives the atom.
    obtain ⟨u, given, val⟩ := inRow.1.given accepts reads laws H.fn_ reading typed gives
    obtain ⟨_, _, z, admits, covers⟩ := taken_covers covered R src accepts reads laws sound formed H.state
      (traced_run H.walked.traced) along.taken
    refine ⟨b, out, u, along, edge, same, val, (says z admits covers).2 u given, fun z admits covers => ?_⟩
    exact (says z admits covers).1

end Source

end Kernel.DescribeProof.ObjectRows
