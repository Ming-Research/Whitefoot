module

public import Whitefoot.SourceCallRows
public import Whitefoot.DescribeProof.EntryCalls
public import Whitefoot.DescribeProof.Forms.SecondOperands
public import Whitefoot.DescribeProof.KnownReferents.UpdateArgument

/-!
# A call's row consumes every held operand (part L8, #2187)

A statement that moves a part holds its operands in bindings that leave scope
on the edge of its second row. Where that row ends in a call, the edge is the
one the return goes on by, so no reference may lead into such a binding from
the call on. The call the row makes is the statement's own expression over the
replaced operands (`replaced_call`), it writes one argument for each parameter,
and an update keeps its target alone out of the held ones (`second_update`).
Its row therefore evaluates each operand that uses a held binding, which
consumes the binding (`stmtRow_spent`).
-/

@[expose] public section


namespace Kernel.DescribeProof

open FormsProof EntryCalls KnownReferents
open RootTypes (letParts among one_among node_of stmt_derived root_of Each Fit)
open _root_.Kernel.DescribeProof.Formed (partMove_prod)

/-! ## The expression of the second row -/

section Replaced

variable {s e n x k : Tree}

/-- What the row of a `let` statement reads its expression from. -/
def rowPart (s k : Tree) : Option Tree :=
  if k.prod == "call" then some (.node "expr" [k])
  else if letRights.contains k.prod then k.kids.find? (·.prod == "expr")
  else if k.prod == "place" && hasLeaf s.kids "move" then some (.node "expr" [.node "atom" [wordLeaf "move", k]])
  else none

/-- A child of a `let` statement with another expression. -/
def letKid (n k : Tree) : Tree :=
  if k.prod == "call" then ((([n] : List Tree).flatMap Tree.kids).find? (·.prod == "call")).getD k
  else if letRights.contains k.prod then .node k.prod (refill (·.prod == "expr") k.kids [n])
  else if k.prod == "place" then
    (((([n] : List Tree).flatMap Tree.kids).flatMap Tree.kids).find? (·.prod == "place")).getD k
  else k

private theorem right_part {w : String} (is : letRights.contains w = true) : letParts.contains w = true := by
  have mem := List.contains_iff_mem.1 is
  simp only [letRights, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl <;> decide

private theorem let_row (lets : s.prod = "let_stmt") (one : rowExprs s = [e])
    (side : (among letParts s.kids).length ≤ 1) (mem : k ∈ s.kids) (part : letParts.contains k.prod = true) :
    rowPart s k = some e := by
  have found : ∃ k0 ∈ s.kids, rowPart s k0 = some e := by
    have h : (s.kids.findSome? (rowPart s)).toList = [e] := by
      rw [← one]
      unfold rowExprs
      rw [lets] <;> rfl
    cases f : s.kids.findSome? (rowPart s) with
    | none =>
      rw [f] at h
      cases h
    | some e0 =>
      rw [f] at h
      cases h
      exact List.exists_of_findSome?_eq_some f
  obtain ⟨k0, mem0, at0⟩ := found
  have part0 : letParts.contains k0.prod = true := by
    unfold rowPart at at0
    split at at0
    · next is =>
      rw [eq_of_beq is]
      decide
    · split at at0
      · next is => exact right_part is
      · split at at0
        · next is =>
          rw [eq_of_beq (Bool.and_eq_true_iff.1 is).1]
          decide
        · cases at0
  obtain rfl := one_among side mem0 mem part0 part
  exact at0

private theorem let_kid (lets : s.prod = "let_stmt") {k' : Tree} (mem : k' ∈ (withRowExprs s [n]).kids) :
    ∃ k ∈ s.kids, letKid n k = k' := by
  have eq : (withRowExprs s [n]).kids = s.kids.map (letKid n) := by
    unfold withRowExprs
    rw [lets] <;> rfl
  rw [eq] at mem
  exact List.mem_map.1 mem

/-- With its one expression replaced, a statement's row makes the call the new
expression is. -/
theorem replaced_call (one : rowExprs s = [e]) (is : n.prod = "expr")
    (single : ∀ c, e = .node "expr" [c] → ∃ c', n = .node "expr" [c'])
    (kept : ∀ c, c.prod = "call" → e = .node "expr" [c] → ∃ c', c'.prod = "call" ∧ n = .node "expr" [c'])
    (side : s.prod = "let_stmt" → (among letParts s.kids).length ≤ 1)
    (call : RowCall (.node s.prod (withRowExprs s [n]).kids) x) : x = n := by
  have fits : (n.prod == "expr") = true := by
    rw [is]
    rfl
  by_cases lets : s.prod = "let_stmt"
  · obtain ⟨k', mem', away, part, gives⟩ :=
      let_side (show (Tree.node s.prod (withRowExprs s [n]).kids).prod = "let_stmt" from lets) call
    obtain ⟨k, mem, rfl⟩ := let_kid lets mem'
    by_cases c : k.prod = "call"
    · have isCall : (k.prod == "call") = true := by
        rw [c]
        rfl
      have row := let_row lets one (side lets) mem (by rw [c]; decide)
      unfold rowPart at row
      rw [ite_eq_left isCall] at row
      obtain ⟨c', isc, rfl⟩ := kept k c (Option.some.inj row).symm
      have eq : letKid (.node "expr" [c']) k = c' := by
        unfold letKid
        rw [ite_eq_left isCall]
        simp [Tree.kids, isc]
      rw [eq] at gives
      unfold sideExpr at gives
      rw [ite_eq_left isc] at gives
      exact (Option.some.inj gives).symm
    · have noCall : ¬ (k.prod == "call") = true := by simpa using c
      by_cases r : letRights.contains k.prod = true
      · have row := let_row lets one (side lets) mem (right_part r)
        unfold rowPart at row
        rw [ite_eq_right noCall, ite_eq_left r] at row
        have eq : letKid n k = .node k.prod (refill (·.prod == "expr") k.kids [n]) := by
          unfold letKid
          rw [ite_eq_right noCall, ite_eq_left r]
        rw [eq] at gives
        unfold sideExpr at gives
        rw [ite_eq_right (show ¬ (Tree.node k.prod (refill (·.prod == "expr") k.kids [n])).prod = "call" from c)] at gives
        have gives : (refill (·.prod == "expr") k.kids [n]).find? (·.prod == "expr") = some x := gives
        rw [refill_find fits _ row] at gives
        exact (Option.some.inj gives).symm
      · exfalso
        by_cases p : k.prod = "place"
        · have isPlace : (k.prod == "place") = true := by
            rw [p]
            rfl
          refine away ?_
          unfold letKid
          rw [ite_eq_right noCall, ite_eq_right r, ite_eq_left isPlace]
          cases f : ((([n] : List Tree).flatMap Tree.kids).flatMap Tree.kids).find? (·.prod == "place") with
          | none => exact p
          | some q => exact RootTypes.found_prod f
        · have noPlace : ¬ (k.prod == "place") = true := by simpa using p
          have eq : letKid n k = k := by
            unfold letKid
            rw [ite_eq_right noCall, ite_eq_right r, ite_eq_right noPlace]
          rw [eq] at part
          have mem := List.contains_iff_mem.1 part
          simp only [letParts, List.mem_cons, List.not_mem_nil, or_false] at mem
          rcases mem with w | w | w | w | w | w
          · exact c w
          · exact r (by rw [w]; decide)
          · exact r (by rw [w]; decide)
          · exact r (by rw [w]; decide)
          · exact r (by rw [w]; decide)
          · exact p w
  · have other := other_evaluates (show (Tree.node s.prod (withRowExprs s [n]).kids).prod ≠ "let_stmt" from lets) call
    by_cases bare : s.prod = "expr_stmt"
    · cases ks : s.kids with
      | nil => simp [rowExprs, bare, ks] at one
      | cons c rest =>
        have eq : Tree.node "expr" [c] = e := by simpa [rowExprs, bare, ks] using one
        have written : (withRowExprs s [n]).kids = refill (fun _ => true) s.kids ([n].flatMap Tree.kids) := by
          unfold withRowExprs
          split
          · rfl
          · next h => exact absurd h lets
          · next h _ => exact absurd bare h
        obtain ⟨c', rfl⟩ := single c eq.symm
        have gives : otherExpr (.node s.prod (withRowExprs s [.node "expr" [c']]).kids) = some (.node "expr" [c']) := by
          unfold otherExpr
          rw [ite_eq_left (show (Tree.node s.prod (withRowExprs s [.node "expr" [c']]).kids).prod = "expr_stmt" from bare)]
          show (withRowExprs s [.node "expr" [c']]).kids.head?.map (fun c => Tree.node "expr" [c]) = _
          rw [written, ks]
          rfl
        exact Option.some.inj (other.symm.trans gives)
    · have kids : (withRowExprs s [n]).kids = refill (·.prod == "expr") s.kids [n] := by
        unfold withRowExprs
        split
        · next h => exact absurd h bare
        · next h => exact absurd h lets
        · rfl
      rw [kids] at other
      unfold otherExpr at other
      rw [ite_eq_right (show ¬ (Tree.node s.prod (refill (·.prod == "expr") s.kids [n])).prod = "expr_stmt" from bare)]
        at other
      by_cases ret : s.prod = "return_stmt"
      · rw [ite_eq_left (show (Tree.node s.prod (refill (·.prod == "expr") s.kids [n])).prod = "return_stmt" from ret)]
          at other
        have all : s.kids.filter (·.prod == "expr") = [e] := (SourceStarts.return_rows ret).symm.trans one
        have only : (refill (·.prod == "expr") s.kids [n]).filter (·.prod == "expr") = [n] :=
          refill_filter _ _ (by rw [all]; rfl) fun m mem => by
            rw [List.mem_singleton.1 mem]
            exact fits
        have other : ((refill (·.prod == "expr") s.kids [n]).filter (·.prod == "expr")).head? = some x := other
        rw [only] at other
        exact (Option.some.inj other).symm
      · rw [ite_eq_right (show ¬ (Tree.node s.prod (refill (·.prod == "expr") s.kids [n])).prod = "return_stmt" from ret)]
          at other
        have found : s.kids.find? (·.prod == "expr") = some e := by
          unfold rowExprs at one
          split at one
          all_goals first
            | (next h => exact absurd h ret)
            | (next h => exact absurd h bare)
            | (next h => exact absurd h lets)
            | cases one; done
            | (cases f : s.kids.find? (·.prod == "expr") with
              | none =>
                rw [f] at one
                cases one
              | some e0 =>
                rw [f] at one
                cases one
                rfl)
        have other : (refill (·.prod == "expr") s.kids [n]).find? (·.prod == "expr") = some x := other
        rw [refill_find fits _ found] at other
        exact (Option.some.inj other).symm

/-- A statement but a return has one expression in its row, or none. -/
private theorem row_few (ret : s.prod ≠ "return_stmt") : rowExprs s = [] ∨ ∃ e, rowExprs s = [e] := by
  have few : ∀ o : Option Tree, o.toList = [] ∨ ∃ e, o.toList = [e] := fun o => by
    cases o with
    | none => exact .inl rfl
    | some e => exact .inr ⟨e, rfl⟩
  unfold rowExprs
  split
  all_goals first
    | (next h => exact absurd h ret)
    | exact few _
    | exact .inl rfl

/-- A `let` statement has one right side. -/
private theorem let_few (R : RootTypes.Root s) (kind : s.prod = "let_stmt") : (among letParts s.kids).length ≤ 1 := by
  obtain ⟨ks, eq⟩ := node_of kind (by decide)
  have here := R.derived.self
  rw [eq] at here ⊢
  exact RootTypes.few_kids (by decide) RootTypes.let_parts here

/-- The replaced operands of the expression whose call a second row makes, and
the expression they replace. -/
theorem second_row {scope : List (String × String)} {m : PartMove}
    (written : ∀ e ∈ rowExprs s, RootTypes.Written e)
    (side : s.prod = "let_stmt" → (among letParts s.kids).length ≤ 1) (moves : partMove? scope s = some m) (call : RowCall m.stmt x) :
    ∃ e ops, rowExprs s = [e] ∧ RootTypes.Written e ∧ x = withOperands e ops ∧
      ops.length = (operandsOf e).length ∧ (∀ a ∈ ops, a.prod = "atom") ∧ m.written x = e ∧ RootTypes.Numbered m.held ∧
      m.stmt = .node s.prod (withRowExprs s [x]).kids ∧
      (∀ z ∈ m.held, ∃ a ∈ ops.drop (updateOperands s), UsesSlot z.1 a) ∧
      (updateOperands s = 0 → ∀ a as, operandsOf e = a :: as →
        ∃ ended bs, ops = (holdOperand scope ended [] a).1 :: bs) := by
  obtain ⟨e, one⟩ : ∃ e, rowExprs s = [e] := by
    by_cases ret : s.prod = "return_stmt"
    · have kind : m.stmt.prod = "return_stmt" := (partMove_prod moves).trans ret
      have only : m.stmt.kids.filter (·.prod == "expr") = [x] := by
        cases call with
        | returned _ exprs => exact exprs
        | tested other => rcases other with other | other | other | other <;> simp [kind] at other
        | tuple other => simp [kind] at other
        | value other => simp [kind] at other
        | bound other => simp [kind] at other
        | passed other => simp [kind] at other
        | assigned other => simp [kind] at other
        | given other => simp [kind] at other
        | alone other => simp [kind] at other
      obtain ⟨e0, _, all, _⟩ := SourceStarts.moved_return moves ret only
      exact ⟨e0, (SourceStarts.return_rows ret).trans all⟩
    · refine (row_few ret).resolve_left fun none_ => ?_
      obtain ⟨e, mem, _⟩ := RootTypes.partMove_moves moves
      rw [none_] at mem
      cases mem
  have W := written e (by rw [one]; exact List.mem_cons_self)
  have prods : ∀ ops, (withOperands e ops).prod = "expr" := fun _ => W.prod
  have same : ∀ ops, m.stmt = .node s.prod (withRowExprs s [withOperands e ops]).kids → x = withOperands e ops := by
    intro ops stmt
    rw [stmt] at call
    refine replaced_call one (prods ops) (fun c eq => ?_) (fun c is eq => ?_) side call
    · rw [eq]
      exact withOperands_one c ops
    · obtain ⟨ck, rfl⟩ := node_of is (by decide)
      rw [eq]
      unfold withOperands
      exact ⟨_, (rfl : (Tree.node "call" _).prod = "call"), rfl⟩
  obtain ⟨ops, stmt, len, atoms, uses, first⟩ := second_uses_rest moves one W
  obtain ⟨ops', stmt', _, back, numbered, _⟩ := moved_written moves one W
  have eq := same ops stmt
  refine ⟨e, ops, one, W, eq, len, atoms, ?_, numbered, by rw [eq]; exact stmt, uses, first⟩
  rw [same ops' stmt']
  exact back

end Replaced

/-! ## The target of an update -/

section Update

theorem token_desc : ∀ {t : Tree} {tok : Tok}, tok ∈ t.tokens → DeliveryProof.Desc (.leaf tok) t
  | .leaf t, tok, mem => by
    obtain rfl := List.mem_singleton.1 (show tok ∈ [t] from mem)
    exact .refl _
  | .node p ks, tok, mem => by
    obtain ⟨n, there, inside⟩ := DeliveryProof.mem_tokensList.1 (show tok ∈ Tree.tokensList ks from mem)
    have := List.sizeOf_lt_of_mem there
    exact .kid there (token_desc inside)
termination_by t => sizeOf t

/-- A place the row cannot go on from: it does not start with a name. -/
def Baseless (p : Tree) : Prop := ∀ w steps, p.kids ≠ .node "pbase" [.leaf w] :: steps

private theorem apart_find {is q : Tree → Bool} (off : ∀ k, is k = true → q k = false) :
    ∀ (ks ns : List Tree), (∀ n ∈ ns, is n = true) → (refill is ks ns).find? q = ks.find? q
  | [], ns, _ => by cases ns <;> simp only [refill]
  | k :: ks, [], _ => by rw [refill_nil]
  | k :: ks, n :: ns, all => by
    simp only [refill]
    split
    · next hk =>
      have new : ¬ q n = true := by
        rw [off n (all n List.mem_cons_self)]
        exact Bool.false_ne_true
      have old : ¬ q k = true := by
        rw [off k hk]
        exact Bool.false_ne_true
      rw [List.find?_cons_of_neg new, List.find?_cons_of_neg old]
      exact apart_find off ks ns fun x mem => all x (List.mem_cons_of_mem _ mem)
    · next hk =>
      rw [List.find?_cons, List.find?_cons, apart_find off ks (n :: ns) all]

/-- Where the second row updates in place, so does the statement the source
wrote, whose first operand is then no held one; or the row ends at the place it
would update. A held binding's name is none a source writes, so the target of
the statement is not such a binding. -/
theorem second_update {scope : List (String × String)} {s : Tree} {m : PartMove} (R : RootTypes.Root s)
    (moves : partMove? scope s = some m) (kind : m.stmt.prod = "set_stmt") {x a : Tree}
    (found : m.stmt.kids.find? (·.prod == "expr") = some x) (first : FirstArgument x a)
    (update : isInPlaceUpdate m.stmt.kids = true) :
    updateOperands s = 1 ∨ ∀ p mv, updatedPlace? a = some (p, mv) → Baseless p := by
  by_cases own : isInPlaceUpdate s.kids = true
  · exact .inl (by simp [updateOperands, own])
  right
  have none_ : updateOperands s = 0 := by simp [updateOperands, own]
  have sets : s.prod = "set_stmt" := (partMove_prod moves).symm.trans kind
  obtain ⟨e, ops, one, W, eq, len, atoms, back, numbered, stmt, _, heads⟩ :=
    second_row (fun _ => RootTypes.row_written R) (let_few R) moves (.assigned kind found)
  obtain ⟨ck', n, rest, kids', args'⟩ := first
  obtain ⟨ck, kids, eqck⟩ := withOperands_call (ck' := ck') W.prod atoms (by rw [← eq]; exact kids')
  have operands : operandsOf e = argumentsOf ck := by
    unfold operandsOf
    rw [kids]
    rfl
  have moved : argumentsOf ck' = ops := by
    rw [eqck]
    exact call_operands_moved (W.call ck kids) atoms (by rw [len, operands]; exact List.length_map _)
  have ops_ : ops = a :: rest.map (·.2) := by
    rw [← moved]
    unfold argumentsOf
    rw [args']
    rfl
  cases args : callArgs ck with
  | nil =>
    rw [ops_, operands] at len
    unfold argumentsOf at len
    rw [args] at len
    cases len
  | cons b more =>
    obtain ⟨w, a0⟩ := b
    have whole : operandsOf e = a0 :: more.map (·.2) := by
      rw [operands]
      unfold argumentsOf
      rw [args]
      rfl
    obtain ⟨ended, bs, shape⟩ := heads none_ a0 _ whole
    obtain rfl : a = (holdOperand scope ended [] a0).1 := (List.cons.inj (ops_.symm.trans shape)).1
    have fit : Each Fit s := R.derived.imp fun _ h => h.fit
    have source : s.kids.find? (·.prod == "expr") = some e := by
      cases f : s.kids.find? (·.prod == "expr") with
      | none => simp [rowExprs, sets, f] at one
      | some e0 =>
        have same : e0 = e := by simpa [rowExprs, sets, f] using one
        rw [same]
    have prodX : (x.prod == "expr") = true := by have is := List.find?_some found; exact is
    have replaced : m.stmt.kids = refill (·.prod == "expr") s.kids [x] := by
      rw [stmt]
      unfold withRowExprs
      rw [sets] <;> rfl
    have targets : m.stmt.kids.find? (·.prod == "place") = s.kids.find? (·.prod == "place") := by
      rw [replaced]
      refine apart_find (fun k is => ?_) _ _ fun n mem => by rw [List.mem_singleton.1 mem]; exact prodX
      have is : (k.prod == "expr") = true := is
      show (k.prod == "place") = false
      rw [eq_of_beq is]
      decide
    cases left : s.kids.find? (·.prod == "place") with
    | none =>
      simp [isInPlaceUpdate, targets, left] at update
    | some target =>
      have atomsHeld : RootTypes.HeldAtoms m.held := fun z mem => by
        have all : RootTypes.HeldReads s m.held := RootTypes.partMove_reads moves fun e' he a ha => by
          rcases RootTypes.row_sourced R he with S | ⟨_, _, is, _⟩
          · obtain ⟨own, atom⟩ := RootTypes.operands_own R S a ha
            exact RootTypes.own_operand R own atom
          · rw [sets] at is
            exact absurd is (by decide)
        exact ⟨(all z mem).1, (all z mem).2.1⟩
      have derived : Each RootTypes.Derived e := R.derived.kid (List.mem_of_find?_eq_some source)
      have second := update_reads (target := target) (a := (holdOperand scope ended [] a0).1) atomsHeld (eq_of_beq prodX)
        (by rw [back]; exact derived) found (targets.trans left) ⟨ck', n, rest, kids', args'⟩
      let plain : PartMove := { ended := [], held := [], stmt := s }
      have was := update_reads (m := plain) (target := target) (a := a0) .nil W.prod
        (by rw [RootTypes.written_fit (m := plain) .nil e W.fit]; exact derived) source left ⟨ck, w, more, kids, args⟩
      have no : aimsAt target (some a0) = false := by
        rw [← was]
        exact Bool.eq_false_iff.2 own
      have aims : aimsAt target (some (holdOperand scope ended [] a0).1) = true := second.symm.trans update
      rcases holdOperand_first (scope := scope) ended a0 with same | ⟨amp, p, q, before, after⟩ | same
      · rw [same, no] at aims
        cases aims
      · intro place mv picked w' steps base
        unfold updatedPlace? at picked
        rw [after] at picked
        cases picked
        obtain rfl : amp = .node "pbase" [.leaf w'] := (List.cons.inj base).1
        have borrow : Fit (.node "borrow_expr" [.node "pbase" [.leaf w'], p]) :=
          ((RootTypes.operand_fit W.fit a0 (by rw [whole]; exact List.mem_cons_self)).kid
            (by rw [before]; exact List.mem_cons_self)).self
        exact absurd (borrow.2.1 rfl) (by decide)
      · exfalso
        rw [same] at aims
        have value : (Tree.node "place" [.node "pbase" [wordLeaf s!"#held{0}"]]).tokens.map (·.text) =
            [s!"#held{0}"] := by simp [Tree.tokens, Tree.tokensList, wordLeaf]
        have texts : [s!"#held{0}"] = target.tokens.map (·.text) := by
          rw [← value]
          exact eq_of_beq aims
        cases toks : target.tokens with
        | nil =>
          rw [toks] at texts
          cases texts
        | cons tok tail =>
          rw [toks] at texts
          have text : s!"#held{0}" = tok.text := (List.cons.inj texts).1
          have word : tok.text.toList.head? ≠ some '#' :=
            fit.kid (List.mem_of_find?_eq_some left) _ (token_desc (by rw [toks]; exact List.mem_cons_self))
          exact word (by rw [← text]; exact RootTypes.held_name 0)

end Update

/-! ## The rows that end in a call -/

section Spent

variable {r : StrandReach} {p : Place} {row : Row SourcePt} {prm : RowParams} {src : Source} {act : ActId}
  {scope : List (String × String)} {fuel : Nat} {x y : String}

/-- Where the row ends in a call, it consumes the place `p`, and puts no
reference anywhere after that. -/
def Spent (r : StrandReach) (p : Place) (row : Row SourcePt) : Prop := ∀ s acc t events ctl,
  execRow r row s acc = .ok t events ctl → ctl.Calls →
    ∃ pre v more, events = pre ++ .access { kind := .consume, place := p } v :: more ∧ ∀ ev ∈ more, ¬ Binds ev

/-- A control that neither enters a body nor invokes the host. -/
def NoCall : Control SourcePt → Prop
  | .call .. | .host .. => False
  | _ => True

theorem Spent.of_finishes (h : RowFinishes NoCall row) : Spent r p row := by
  intro _ _ _ _ ctl ran calls
  have no := own_execRow_finishes r h ran
  cases ctl <;> first | exact False.elim no | cases calls

theorem Spent.of_spends (h : Spends r p row) : Spent r p row := fun s acc t events _ ran _ =>
  h s acc t events _ ran

theorem Spent.of_ite {c : Prop} [Decidable c] {a b : Row SourcePt} (yes : c → Spent r p a) (no : ¬c → Spent r p b) :
    Spent r p (if c then a else b) := by
  split
  · exact yes (by assumption)
  · exact no (by assumption)

theorem quiet_enterTarget {t : CallTarget} {hs : List Held} {dest : Place} {resume : Option SourcePt} :
    Quiet r (enterTarget (fun q _ => q) t hs dest resume) := by
  unfold enterTarget withPassed
  repeat' first
    | exact quiet_outside _
    | exact quiet_finish _
    | dsimp only
    | split

theorem spends_callRow (straight : r.redirect = []) (there : scope.lookup x = some y) {g : SourceFn}
    {as : List (String × Tree)} (use : ∃ a ∈ as.map (·.2), UsesSlot x a) {dests : List Place}
    {resume : Option SourcePt} :
    Spends r (.binding act y) (callRow (fun q _ => q) prm src act scope fuel g as dests resume) := by
  unfold callRow withArgs
  refine spends_slots straight there use fun hs => ?_
  cases resume with
  | none => exact quiet_outside _
  | some q =>
    first
      | exact quiet_finish _
      | (dsimp only
         exact quiet_finish _)
      | (split
         exact quiet_finish _)

theorem spent_callRow (straight : r.redirect = []) (there : scope.lookup x = some y) {g : SourceFn}
    {as : List (String × Tree)} (use : ∃ a ∈ as.map (·.2), UsesSlot x a) {dests : List Place}
    {resume : Option SourcePt} :
    Spent r (.binding act y) (callRow (fun q _ => q) prm src act scope fuel g as dests resume) :=
  .of_spends (spends_callRow straight there use)

theorem spends_targetRow (straight : r.redirect = []) (there : scope.lookup x = some y) {t : CallTarget}
    {as : List Tree} (use : ∃ a ∈ as, UsesSlot x a) {dest : Place} {resume : Option SourcePt} :
    Spends r (.binding act y) (targetRow (fun q _ => q) prm src act scope fuel t as dest resume) :=
  spends_slots straight there use fun _ => quiet_enterTarget

theorem spent_targetRow (straight : r.redirect = []) (there : scope.lookup x = some y) {t : CallTarget}
    {as : List Tree} (use : ∃ a ∈ as, UsesSlot x a) {dest : Place} {resume : Option SourcePt} :
    Spent r (.binding act y) (targetRow (fun q _ => q) prm src act scope fuel t as dest resume) :=
  .of_spends (spends_targetRow straight there use)

private theorem stops_baseless {q : Tree} (off : Baseless q) {k : KeyedPlace → Row SourcePt} :
    Stops r (withPlace prm src act scope fuel q k) := by
  cases fuel with
  | zero =>
    rw [withPlace]
    exact stops_outside _
  | succ fuel =>
    rw [withPlace]
    split
    · next w steps kids => exact absurd kids (off w steps)
    · exact stops_outside _

private theorem spends_updated {q : Tree} {moves : Bool} {enter : Place → Held → Row SourcePt} {to : Place}
    (rest : Baseless q ∨ ∀ l h, Spends r to (enter l h)) :
    Spends r to (takeUpdated prm src act scope fuel q moves enter) := by
  unfold takeUpdated
  rcases rest with off | rest
  · exact (stops_baseless off).spends _
  · refine ((spends_operands to).operands prm src act scope fuel).2.1 q _ (fun _ => .outside "") fun l => ?_
    split
    · exact (spends_operands to).consume (l := fun _ => .outside "") l.place true (rest l.place)
    · exact (spends_operands to).read (l := fun _ => .outside "") l.place (rest l.place)

theorem spent_updateRow (straight : r.redirect = []) (there : scope.lookup x = some y) {u : UpdateCall}
    (use : Baseless u.place ∨ ∃ a ∈ u.rest.map (·.2), UsesSlot x a) {resume : Option SourcePt} :
    Spent r (.binding act y) (updateRow (fun q _ => q) prm src act scope fuel u resume) := by
  refine .of_spends ?_
  unfold updateRow
  refine spends_updated (use.imp_right fun use l h => ?_)
  unfold withArgs
  refine spends_slots straight there use fun hs => ?_
  cases resume with
  | none => exact quiet_outside _
  | some q =>
    first
      | exact quiet_finish _
      | (dsimp only
         exact quiet_finish _)
      | (split
         exact quiet_finish _)

theorem spent_targetUpdateRow (straight : r.redirect = []) (there : scope.lookup x = some y) {u : TargetUpdate}
    (use : Baseless u.place ∨ ∃ a ∈ u.rest, UsesSlot x a) {resume : Option SourcePt} :
    Spent r (.binding act y) (targetUpdateRow (fun q _ => q) prm src act scope fuel u resume) := by
  refine .of_spends ?_
  unfold targetUpdateRow
  exact spends_updated (use.imp_right fun use l h => spends_slots straight there use fun _ => quiet_enterTarget)

/-- Each call a statement can make evaluates an operand that uses the binding
`x`, past the target of an update. -/
structure HeldUse (prm : RowParams) (src : Source) (caller : String) (s : Tree) (x : String) : Prop where
  calls : ∀ {e g as}, callOf prm src e = some (g, as) → RowCall s e → ∃ a ∈ as.map (·.2), UsesSlot x a
  targets : ∀ {e t ts}, instanceOf? prm src caller none e = some (t, ts) → RowCall s e → ∃ a ∈ ts, UsesSlot x a
  updates : ∀ {u}, s.prod = "set_stmt" → updateOf prm src s = some u →
    Baseless u.place ∨ ∃ a ∈ u.rest.map (·.2), UsesSlot x a
  targetUpdates : ∀ {u}, s.prod = "set_stmt" → targetUpdateOf? prm src caller s = some u →
    Baseless u.place ∨ ∃ a ∈ u.rest, UsesSlot x a

theorem spent_boundTarget (straight : r.redirect = []) (there : scope.lookup x = some y) {caller : String} {s : Tree}
    (use : HeldUse prm src caller s x) {t : CallTarget} (kind : s.prod = "let_stmt")
    (form : (formOf s).map (·.2) = some "tuple") {ts : List Tree}
    (found : ((s.kids.find? (·.prod == "call")).bind fun c => instanceOf? prm src caller none (.node "expr" [c])) =
      some (t, ts)) {dest : Place} {resume : Option SourcePt} :
    Spent r (.binding act y) (targetRow (fun q _ => q) prm src act scope fuel t ts dest resume) := by
  obtain ⟨c, call, found⟩ := Option.bind_eq_some_iff.1 found
  exact spent_targetRow straight there (use.targets found (.tuple kind form call))

private theorem quiet_start {t : CallTarget} {ts : List Tree} {dest : Option Place} {resume : Option SourcePt} :
    RowFinishes NoCall (startTargetRow (fun q _ => q) prm src act scope fuel t ts dest resume) :=
  RowFinishes.of_startTargetRow fun _ _ _ _ _ => True.intro

/-- The call the row of a statement makes. -/
local macro "row_call" : tactic => `(tactic| first
  | exact .tuple (by assumption) (by simp only [*, Option.map_some]) (by assumption)
  | exact .value (by assumption) (by assumption) (by assumption)
  | exact .bound (by assumption) (by assumption) (by assumption) (by assumption)
  | exact .passed (by assumption) (by assumption) (by assumption) (by assumption)
  | exact .tested (.inl (by assumption)) (by assumption)
  | exact .tested (.inr (.inl (by assumption))) (by assumption)
  | exact .tested (.inr (.inr (.inl (by assumption)))) (by assumption)
  | exact .assigned (by assumption) (by assumption)
  | exact .given (by assumption) (by assumption)
  | exact .alone (by assumption) (by assumption)
  | exact .returned (by assumption) (by assumption))

set_option maxHeartbeats 8000000 in
/-- The row of a statement that ends in a call consumes a binding each of its
calls uses. -/
theorem stmtRow_spent {info : PosLookup} {pt : SourcePt} {f : SourceFn} {pi : PosInfo} (straight : r.redirect = [])
    (there : pi.scope.lookup x = some y) (use : HeldUse prm src pt.fn pi.stmt x) :
    Spent r (.binding act y) (stmtRow (fun q _ => q) prm src info pt act f pi) := by
  have jump : ∀ {est own : List String} {first : List (Place × (Owned → List ObjId))} {ph : Nat}
      {target : Option Arrival}, RowFinishes NoCall
        (edge (fun q _ => q) prm info f act pt.pos ph est target first own) :=
    RowFinishes.of_edge (fun _ => True.intro) fun _ _ _ _ => True.intro
  simp only [stmtRow, routeReturn]
  refine Spent.of_ite (fun _ => .of_finishes jump) (fun _ => ?_)
  repeat' first
    | with_reducible exact RowFinishes.outside _
    | with_reducible exact jump
    | with_reducible apply RowFinishes.write
    | with_reducible apply RowFinishes.of_writeAll
    | (with_reducible apply RowFinishes.consume; intro)
    | (with_reducible apply RowFinishes.read; intro)
    | (with_reducible apply RowFinishes.of_withArgs; intro)
    | (with_reducible apply RowFinishes.of_withPlace; intro)
    | (with_reducible apply RowFinishes.of_withHandles; intro)
    | (with_reducible apply RowFinishes.of_withAtom; intro)
    | (with_reducible apply RowFinishes.of_withExpr; intro)
    | (with_reducible apply RowFinishes.of_withExprs; intro)
    | (with_reducible apply RowFinishes.of_takeHeld; intro)
    | (with_reducible apply RowFinishes.of_takeOne; intro)
    | (with_reducible apply RowFinishes.of_propagateCont <;> intro)
    | (with_reducible show RowFinishes _ (startTargetRow _ _ _ _ _ _ _ _ _ _)
       exact quiet_start)
    | (with_reducible show RowFinishes _ (tailRow _ _ _ _ _ _ _ _ _ _)
       exact RowFinishes.of_tailRow fun _ _ => True.intro)
    | (with_reducible show RowFinishes _ (ObjectOp.apply _ _ _ _)
       exact finishes_apply (fun _ _ _ => True.intro) fun _ => True.intro)
    | (with_reducible refine RowFinishes.finish _ ?_
       exact True.intro)
    | (with_reducible show Spent _ _ (callRow _ _ _ _ _ _ _ _ _ _)
       exact spent_callRow straight there (use.calls (by assumption) (by row_call)))
    | (with_reducible show Spent _ _ (targetRow _ _ _ _ _ _ _ _ _ _)
       first
         | exact spent_targetRow straight there (use.targets (by assumption) (by row_call))
         | exact spent_boundTarget straight there use (by assumption) (by simp only [*, Option.map_some])
             (by assumption))
    | (with_reducible show Spent _ _ (targetUpdateRow _ _ _ _ _ _ _ _)
       exact spent_targetUpdateRow straight there (use.targetUpdates (by assumption) (by assumption)))
    | (with_reducible show Spent _ _ (updateRow _ _ _ _ _ _ _ _)
       exact spent_updateRow straight there (use.updates (by assumption) (by assumption)))
    | ((first
         | with_reducible show Spent _ _ (.outside _)
         | with_reducible show Spent _ _ (.finish _)
         | with_reducible show Spent _ _ (.read _ _)
         | with_reducible show Spent _ _ (.write _ _ _)
         | with_reducible show Spent _ _ (edge _ _ _ _ _ _ _ _ _ _ _)
         | with_reducible show Spent _ _ (withExpr _ _ _ _ _ _ _)
         | with_reducible show Spent _ _ (withExprs _ _ _ _ _ _ _)
         | with_reducible show Spent _ _ (withPlace _ _ _ _ _ _ _)
         | with_reducible show Spent _ _ (withAtom _ _ _ _ _ _ _)
         | with_reducible show Spent _ _ (withHandles _ _ _ _ _ _ _)
         | with_reducible show Spent _ _ (withArgs _ _ _ _ _ _ _)
         | with_reducible show Spent _ _ (takeOne _ _ _)
         | with_reducible show Spent _ _ (takeHeld _ _)
         | with_reducible show Spent _ _ (startTargetRow _ _ _ _ _ _ _ _ _ _)
         | with_reducible show Spent _ _ (tailRow _ _ _ _ _ _ _ _ _ _))
       refine Spent.of_finishes ?_)
    | dsimp only
    | split

end Spent

/-! ## The held bindings after the call -/

section Held

variable {σ : StateSetting} {src : Source} {prm : RowParams} {sp : SourceStateParams σ}
  {bound : List (String × Owned)}

section Arguments

variable {f : SourceFn} {scope : List (String × String)} {m : PartMove} {s : Tree} {z : String × Tree}

/-- The arguments of the call the second row makes use each held binding, past
the target of an update, and there is one for each parameter of a function of
the source. -/
private theorem second_arguments (reads : StateReading src prm sp bound) (hf : f ∈ src.fns)
    (written : ∀ e ∈ rowExprs s, RootTypes.Written e)
    (side : s.prod = "let_stmt" → (among letParts s.kids).length ≤ 1)
    (typed : ∀ e ∈ rowExprs s, ∃ x ∈ statementsOf f, e ∈ rowExprs x.2.stmt)
    (moves : partMove? scope s = some m) (held : z ∈ m.held) {x : Tree} (call : RowCall m.stmt x) {ck' : List Tree}
    (kids' : x.kids = [.node "call" ck']) :
    (∃ a ∈ (argumentsOf ck').drop (updateOperands s), UsesSlot z.1 a) ∧
      ∀ name g, resolveCall prm src (.node "call" ck') = .function name → src.fn? name = some g →
        (callArgs ck').length = g.params.length := by
  obtain ⟨e, ops, one, W, eq, len, atoms, _, _, _, uses, _⟩ := second_row written side moves call
  obtain ⟨ck, kids, eqck⟩ := withOperands_call (ck' := ck') W.prod atoms (by rw [← eq]; exact kids')
  have operands : operandsOf e = argumentsOf ck := by
    unfold operandsOf
    rw [kids]
    rfl
  have moved : argumentsOf ck' = ops := by
    rw [eqck]
    exact call_operands_moved (W.call ck kids) atoms (by rw [len, operands]; exact List.length_map _)
  refine ⟨by rw [moved]; exact uses z held, fun name g target found => ?_⟩
  obtain ⟨y, there, inRow⟩ := typed e (by rw [one]; exact List.mem_cons_self)
  rw [eqck, call_resolved] at target
  have count := reads.arguments f hf y there e inRow ck kids name g target found
  have same : (argumentsOf ck').length = (argumentsOf ck).length := by rw [moved, len, operands]
  simpa [argumentsOf, count] using same

private theorem second_calls (reads : StateReading src prm sp bound) (hf : f ∈ src.fns)
    (written : ∀ e ∈ rowExprs s, RootTypes.Written e)
    (side : s.prod = "let_stmt" → (among letParts s.kids).length ≤ 1)
    (typed : ∀ e ∈ rowExprs s, ∃ x ∈ statementsOf f, e ∈ rowExprs x.2.stmt)
    (moves : partMove? scope s = some m) (held : z ∈ m.held) {e : Tree} (call : RowCall m.stmt e) {g : SourceFn}
    {as : List (String × Tree)} (called : callOf prm src e = some (g, as)) :
    ∃ a ∈ (as.map (·.2)).drop (updateOperands s), UsesSlot z.1 a := by
  unfold callOf at called
  split at called
  · next ck kids =>
    split at called
    · cases called
    · split at called
      · next name target =>
        obtain ⟨g', found, eq⟩ := Option.map_eq_some_iff.1 called
        obtain ⟨uses, count⟩ := second_arguments reads hf written side typed moves held call kids
        have all : ((((callArgs ck).zip g'.params).map fun ((n, a), p) => (n.getD p, a)).map (·.2)) =
            argumentsOf ck := by
          rw [List.map_map]
          refine Eq.trans ?_ (congrArg (List.map (·.2)) (List.map_fst_zip (Nat.le_of_eq (count name g' target found))))
          rw [List.map_map]
          exact List.map_congr_left fun ⟨⟨_, _⟩, _⟩ _ => rfl
        rw [← (Prod.mk.inj eq).2, all]
        exact uses
      · cases called
  · cases called

private theorem second_targets (reads : StateReading src prm sp bound) (hf : f ∈ src.fns)
    (written : ∀ e ∈ rowExprs s, RootTypes.Written e)
    (side : s.prod = "let_stmt" → (among letParts s.kids).length ≤ 1)
    (typed : ∀ e ∈ rowExprs s, ∃ x ∈ statementsOf f, e ∈ rowExprs x.2.stmt)
    (moves : partMove? scope s = some m) (held : z ∈ m.held) {e : Tree} (call : RowCall m.stmt e) {caller : String}
    {u : CallTarget} {ts : List Tree} (called : instanceOf? prm src caller none e = some (u, ts)) :
    ∃ a ∈ ts.drop (updateOperands s), UsesSlot z.1 a := by
  obtain ⟨ck, kids, eq⟩ := instance_args called
  rw [show ts = argumentsOf ck from eq]
  exact (second_arguments reads hf written side typed moves held call kids).1

end Arguments

/-- An expression a statement's row evaluates is one of a statement listed. -/
private theorem row_listed {f : SourceFn} {pos : SPos} {t : Tree} (stands : stmtAt f.body pos = some t) {e : Tree}
    (mem : e ∈ rowExprs t.stmt) : ∃ x ∈ statementsOf f, e ∈ rowExprs x.2.stmt :=
  ⟨(pos, t), List.mem_filterMap.2 ⟨pos, mem_bodyPositions stands, by rw [stands]; rfl⟩, mem⟩

/-- Each call the second row of a statement can make uses each held binding. -/
theorem held_use (reads : StateReading src prm sp bound) {f : SourceFn} (hf : f ∈ src.fns) {pos : SPos} {t : Tree}
    (stands : stmtAt f.body pos = some t) {scope : List (String × String)} {m : PartMove}
    (moves : partMove? scope t.stmt = some m) (caller : String) {z : String × Tree} (held : z ∈ m.held) :
    HeldUse prm src caller m.stmt z.1 := by
  have R := root_of (stmt_derived reads hf stands)
  have written : ∀ e ∈ rowExprs t.stmt, RootTypes.Written e := fun _ => RootTypes.row_written R
  have typed : ∀ e ∈ rowExprs t.stmt, ∃ x ∈ statementsOf f, e ∈ rowExprs x.2.stmt := fun _ => row_listed stands
  have calls : ∀ {e g as}, callOf prm src e = some (g, as) → RowCall m.stmt e →
      ∃ a ∈ (as.map (·.2)).drop (updateOperands t.stmt), UsesSlot z.1 a := fun called call =>
    second_calls reads hf written (let_few R) typed moves held call called
  have targets : ∀ {e u ts}, instanceOf? prm src caller none e = some (u, ts) → RowCall m.stmt e →
      ∃ a ∈ ts.drop (updateOperands t.stmt), UsesSlot z.1 a := fun called call =>
    second_targets reads hf written (let_few R) typed moves held call called
  -- An update leaves out its first argument alone.
  have rest : ∀ {a : Tree} {as : List Tree}, updateOperands t.stmt = 1 →
      (∃ b ∈ (a :: as).drop (updateOperands t.stmt), UsesSlot z.1 b) → ∃ b ∈ as, UsesSlot z.1 b := by
    intro a as one uses
    rw [one] at uses
    exact uses
  refine ⟨fun called call => ?_, fun called call => ?_, fun {u} kind update => ?_, fun {u} kind update => ?_⟩
  · obtain ⟨a, mem, use⟩ := calls called call
    exact ⟨a, List.mem_of_mem_drop mem, use⟩
  · obtain ⟨a, mem, use⟩ := targets called call
    exact ⟨a, List.mem_of_mem_drop mem, use⟩
  · obtain ⟨e, a, expr, called, place⟩ := updateOf_call update
    have inPlace : isInPlaceUpdate m.stmt.kids = true := by
      unfold updateOf at update
      split at update
      · split at update
        · assumption
        · cases update
      · cases update
    rcases second_update R moves kind expr (first_call called) inPlace with one | off
    · exact .inr (rest one (calls called (.assigned kind expr)))
    · exact .inl (off _ _ place)
  · obtain ⟨e, a, expr, called, place, inPlace⟩ : ∃ e a, m.stmt.kids.find? (·.prod == "expr") = some e ∧
        instanceOf? prm src caller none e = some (u.target, a :: u.rest) ∧
          updatedPlace? a = some (u.place, u.moves) ∧ isInPlaceUpdate m.stmt.kids = true := by
      unfold targetUpdateOf? at update
      split at update
      · next called =>
        obtain ⟨e, expr, called⟩ := Option.bind_eq_some_iff.1 called
        split at update
        · next inPlace =>
          obtain ⟨⟨_, _⟩, place, eq⟩ := Option.map_eq_some_iff.1 update
          cases eq
          exact ⟨e, _, expr, called, place, inPlace⟩
        · cases update
      · cases update
    rcases second_update R moves kind expr (first_instance called) inPlace with one | off
    · exact .inr (rest one (targets called (.assigned kind expr)))
    · exact .inl (off _ _ place)

/-- After the row of a call, no valid reference selects a place of a binding
that held a moved operand. -/
theorem held_unselected (reads : StateReading src prm sp bound) {f : SourceFn} (hf : f ∈ src.fns) {pt : SourcePt}
    (found : src.fn? pt.fn = some f) (named : pt.fn = f.name) (caller : pt.caller = none) {t : Tree}
    (stands : stmtAt f.body pt.pos = some t) (stage : listStage? prm src f.name t.stmt pt.phase = none)
    (second : pt.phase = afterPartMove) {m : PartMove}
    (moves : statementMove? prm src f.name (scopeAt f pt.pos) t.stmt = some m)
    {M : Machine SourcePt} (recording : M.record = true) {s : StrandId} {r : StrandReach} (straight : r.redirect = [])
    {act : ActId} {u v : Store} {es : List RowEvent} {ctl : Control SourcePt}
    (ran : execRow r (sourceRowOf prm src posInfo pt act) u [] = .ok v es ctl)
    (calls : ctl.Calls) :
    ∀ x ∈ m.names pt.pos, Unselected (M.emit s (es.map RowEvent.toEvKind)).trace (.binding act x.2) := by
  intro x mem
  obtain ⟨z, held, rfl⟩ := List.mem_map.1 mem
  obtain ⟨pi, info, st, sc⟩ : ∃ pi, posInfo f pt.pos = some pi ∧ pi.stmt = t.stmt ∧ pi.scope = scopeAt f pt.pos := by
    unfold posInfo
    rw [stands]
    exact ⟨_, rfl, rfl, rfl⟩
  unfold sourceRowOf sourceRowWith at ran
  have stage' : listStage? prm src pt.fn pi.stmt pt.phase = none := by
    rw [named, st]
    exact stage
  rw [second] at stage'
  have on_ : statementMove? prm src pt.fn pi.scope pi.stmt = some m := by
    rw [sc, st, named]
    exact moves
  simp only [caller, found, info, stage', on_, second, show afterPartMove ≠ 0 by decide, ↓reduceIte] at ran
  obtain ⟨pre, w, more, rfl, quiet⟩ := stmtRow_spent (r := r) (x := z.1) (y := binderName z.1 pt.pos)
    (pt := { fn := pt.fn, pos := pt.pos }) (pi := { pi with stmt := m.stmt, scope := m.names pt.pos ++ pi.scope }) straight
    (held_lookup (scope := pi.scope) pt.pos held) (held_use reads hf stands (statementMove_some moves) pt.fn held)
    _ _ _ _ _ ran calls
  exact unselected_emit recording rfl rfl rfl rfl quiet

/-- The stage of a result list whose expression moves a part does too. -/
theorem listed_unselected (reads : StateReading src prm sp bound) {f : SourceFn} (hf : f ∈ src.fns) {pt : SourcePt}
    (found : src.fn? pt.fn = some f) (named : pt.fn = f.name) (caller : pt.caller = none) {t : Tree}
    (stands : stmtAt f.body pt.pos = some t) {xs : List Tree} {i : Nat} {second : Bool}
    (stage : listStage? prm src f.name t.stmt pt.phase = some (xs, i, second)) {x : Tree} (at_ : xs[i]? = some x)
    {m : PartMove} (moves : partMove? (scopeAt f pt.pos) (.node "return_stmt" [x]) = some m)
    {M : Machine SourcePt} (recording : M.record = true) {s : StrandId} {r : StrandReach} (straight : r.redirect = [])
    {act : ActId} {u v : Store} {es : List RowEvent} {ctl : Control SourcePt}
    (ran : execRow r (sourceRowOf prm src posInfo pt act) u [] = .ok v es ctl)
    (calls : ctl.Calls) :
    ∀ y ∈ (listedItem (scopeAt f pt.pos) i x).names pt.pos m, Unselected (M.emit s (es.map RowEvent.toEvKind)).trace (.binding act y.2) := by
  have no : ¬ BeginsNone 0 ctl := by cases ctl <;> first | exact fun h => h | cases calls
  intro y mem
  obtain ⟨z, held, rfl⟩ := List.mem_map.1 mem
  obtain ⟨returns, exprs, _⟩ := stage_facts stage
  have R := root_of (stmt_derived reads hf stands)
  have inside : x ∈ rowExprs t.stmt := by
    rw [SourceStarts.return_rows returns, ← exprs]
    exact List.mem_of_getElem? at_
  have W := RootTypes.row_written R inside
  have fits : (x.prod == "expr") = true := by
    rw [W.prod]
    rfl
  have one : rowExprs (.node "return_stmt" [x]) = [x] := by
    rw [SourceStarts.return_rows rfl]
    show [x].filter (·.prod == "expr") = [x]
    rw [List.filter_cons_of_pos (p := fun k : Tree => k.prod == "expr") fits, List.filter_nil]
  obtain ⟨pi, info, st, sc⟩ : ∃ pi, posInfo f pt.pos = some pi ∧ pi.stmt = t.stmt ∧ pi.scope = scopeAt f pt.pos := by
    unfold posInfo
    rw [stands]
    exact ⟨_, rfl, rfl, rfl⟩
  have on_ : partMove? pi.scope (.node "return_stmt" [x]) = some m := by
    rw [sc]
    exact moves
  unfold sourceRowOf sourceRowWith at ran
  have stage' : listStage? prm src pt.fn pi.stmt pt.phase = some (xs, i, second) := by
    rw [named, st]
    exact stage
  simp only [caller, found, info, stage', listRow, at_, listedItem, on_, ListedItem.evaluated] at ran
  cases second with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at ran
    exact False.elim (no (own_execRow_finishes r (holdRow_quiet (ph := 0)) ran))
  | true =>
    simp only [↓reduceIte] at ran
    -- The second row's statement is a return of the replaced expression.
    obtain ⟨ops, shape, _⟩ := second_uses_rest on_ one W
    have only : m.stmt = .node "return_stmt" [withOperands x ops] := by
      rw [shape]
      show Tree.node "return_stmt" (refill (·.prod == "expr") [x] [withOperands x ops]) = _
      simp only [refill, fits, ↓reduceIte]
    have prod : ((withOperands x ops).prod == "expr") = true := by
      show (x.prod == "expr") = true
      exact fits
    have exprs' : m.stmt.kids.filter (·.prod == "expr") = [withOperands x ops] := by
      rw [only]
      show [withOperands x ops].filter (·.prod == "expr") = _
      rw [List.filter_cons_of_pos (p := fun k : Tree => k.prod == "expr") prod, List.filter_nil]
    have kind : m.stmt.prod = "return_stmt" := by
      rw [only]
      rfl
    have head : (rowExprs m.stmt).headD x = withOperands x ops := by
      rw [SourceStarts.return_rows kind, exprs']
      rfl
    have call : RowCall m.stmt (withOperands x ops) := .returned kind exprs'
    rw [head] at ran
    have written : ∀ e ∈ rowExprs (.node "return_stmt" [x]), RootTypes.Written e := fun e mem => by
      rw [one] at mem
      rw [List.mem_singleton.1 mem]
      exact W
    have side : (Tree.node "return_stmt" [x]).prod = "let_stmt" →
        (among letParts (Tree.node "return_stmt" [x]).kids).length ≤ 1 := fun kind =>
          absurd (show "return_stmt" = "let_stmt" from kind) (by decide)
    have typed : ∀ e ∈ rowExprs (.node "return_stmt" [x]), ∃ y ∈ statementsOf f, e ∈ rowExprs y.2.stmt :=
      fun e mem => by
        rw [one] at mem
        rw [List.mem_singleton.1 mem]
        exact row_listed stands inside
    have there : ((listedItem pi.scope i x).names pt.pos m ++ pi.scope).lookup z.1 =
        some (binderName (listedKey i z.1) pt.pos) := by
      unfold ListedItem.names
      dsimp only [listedItem]
      generalize m.held = saved at held ⊢
      induction saved with
      | nil => cases held
      | cons a rest ih =>
        obtain ⟨key, atom⟩ := a
        rw [List.map_cons, List.cons_append, List.lookup_cons]
        by_cases same : z.1 = key
        · rw [same, beq_self_eq_true]
        · rw [beq_eq_false_iff_ne.2 same]
          exact ih ((List.mem_cons.1 held).resolve_left fun eq => same (congrArg Prod.fst eq))
    have result : ∃ pre v more, es = pre ++ .access { kind := .consume, place := .binding act (binderName (listedKey i z.1) pt.pos) } v ::
        more ∧ ∀ ev ∈ more, ¬ Binds ev := by
      split at ran
      · next g as called =>
        obtain ⟨a, mem, use⟩ := second_calls reads hf written side typed on_ held call called
        exact spends_callRow straight there ⟨a, List.mem_of_mem_drop mem, use⟩ _ _ _ _ _ ran
      · split at ran
        · next t' ts called =>
          obtain ⟨a, mem, use⟩ := second_targets reads hf written side typed on_ held call called
          exact spends_targetRow straight there ⟨a, List.mem_of_mem_drop mem, use⟩ _ _ _ _ _ ran
        · split at ran
          · exact False.elim (no (own_execRow_finishes r (Q := BeginsNone 0)
              (RowFinishes.of_withAtom fun h => finishes_apply (fun _ _ _ => True.intro) fun _ => True.intro) ran))
          · exact absurd ran (stops_outside _ _ _ _ _ _)
          · exact False.elim (no (own_execRow_finishes r (Q := BeginsNone 0)
              (RowFinishes.of_withExpr fun h => .write _ _ _ (.finish _ (show BeginsNone 0 (.goto _) from True.intro))) ran))
    obtain ⟨pre, w, more, rfl, quiet⟩ := result
    exact unselected_emit recording rfl rfl rfl rfl quiet

end Held

end Kernel.DescribeProof
