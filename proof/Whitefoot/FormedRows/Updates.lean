module

public import Whitefoot.FormedRows.Statements
public import Whitefoot.DescribeProof.KnownReferents.SetTargets
public import Whitefoot.DescribeProof.KnownReferents.UpdateArgument
public import Whitefoot.DescribeProof.ObjectSites
public import Whitefoot.ReadRecords.ValuesProof

/-! # The place taken by an in-place update

The update test compares spellings. A literal and a borrow are both
single-child atoms, but neither starts with the target's identifier.
-/

@[expose] public section


namespace Kernel.FormedRows

open DescribeProof.KnownReferents ReadRecords Ebnf
open DescribeProof.RootTypes (Each Back HeldAtoms)

variable {pi : PosInfo} {fuel : Nat} {a p s e target : Tree} {m : PartMove}

private theorem literal_ne {x t : Tok} (lit : Word t .literal) (id : Word x .ident) :
    t.text ≠ x.text := by
  intro eq
  have ts := lit.shaped
  have xs := id.shaped
  unfold Tok.shaped at ts xs
  rw [eq] at ts
  split at xs
  · next u formed =>
    rw [formed] at ts
    have same : t.shape = x.shape :=
      (eq_of_beq (Bool.and_eq_true_iff.mp ts).1).symm.trans (eq_of_beq (Bool.and_eq_true_iff.mp xs).1)
    have no := literal_ident lit.sat
    simp only [satisfies, same, eq] at no
    exact Bool.false_ne_true (no.symm.trans id.sat)
  · cases xs

def StartsIdent (target : Tree) : Prop :=
  ∃ x rest, Word x .ident ∧ target.tokens = x :: rest

private theorem starts {ks : List Tree} (h : Checked (.node "place" ks)) :
    StartsIdent (.node "place" ks) := by
  have shape := h.place
  cases shape with
  | base x ss _ =>
    have b := h.child (r := "pbase") (js := [.leaf x]) List.mem_cons_self
    have rhs := b.good.rhs (q := "pbase") rfl
      (e := .alt [.term .ident, .seq [.k "entry", .k "(", .term .ident, .star (.r "psuffix"), .k ")"]])
      (by decide +kernel)
    obtain ⟨_, which, body⟩ := DeliveryProof.inv_alt rhs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at which
    rcases which with rfl | rfl
    · obtain ⟨t, eq, sat⟩ := DeliveryProof.inv_term body
      cases eq
      exact ⟨_, _, ⟨b.good.leaf List.mem_cons_self, sat⟩, rfl⟩
    · obtain ⟨_, _, eq, _, more⟩ := seq_term body
      cases eq
      obtain ⟨_, _, eq, _, _⟩ := seq_term more
      cases eq

private theorem updated_path {moves : Bool} (arg : Operand fuel a) (id : StartsIdent target)
    (same : ∀ t, a.kids = [t] → t.tokens.map (·.text) = target.tokens.map (·.text))
    (picked : updatedPlace? a = some (p, moves)) : Path fuel p := by
  obtain ⟨x, rest, word, head⟩ := id
  obtain ⟨shape, enough⟩ := arg
  cases shape with
  | literal t lit _ =>
    have eq := same (.leaf t) rfl
    rw [head] at eq
    exact False.elim (literal_ne lit word (List.cons.inj eq).1)
  | borrow t amp place =>
    have eq := same _ rfl
    rw [head] at eq
    exact False.elim (word.ne (s := "&") (by decide +kernel) ((List.cons.inj eq).1.symm.trans amp))
  | read place | move _ place =>
    obtain ⟨x, ss, steps⟩ := place
    cases picked
    refine ⟨.base x ss steps, ?_⟩
    simp only [Tree.tokens, Tree.tokensList, List.length_append, List.length_cons, List.length_nil] at enough ⊢
    omega

open DescribeProof.RootTypes in
private theorem set_back (h : Checked pi.stmt) (is : pi.stmt.prod = "set_stmt") :
    ∃ m, Back pi.stmt m (effective pi) ∧ SameTarget pi.stmt (effective pi) := by
  have d : Each DescribeProof.RootTypes.Derived pi.stmt := shapes_derived h.good.shapes
    (fun t ht => by
      have shaped := h.good.tokens t (by simpa [Tree.tokensList] using ht)
      rw [Tok.readable, shaped, Bool.true_or]) _ List.mem_cons_self
  obtain ⟨ks, eq⟩ := node_of is (by decide)
  have plain : pi.stmt.stmt = pi.stmt := by rw [eq]; rfl
  have R := root_of d
  unfold effective
  cases moves : partMove? pi.scope pi.stmt with
  | none =>
    have b := back_plain (s0 := pi.stmt)
    rw [plain] at b
    exact ⟨_, b, fun _ => by rw [plain]; rfl⟩
  | some m =>
    have held : HeldReads pi.stmt m.held := by
      refine partMove_reads moves fun e he a ha => ?_
      rcases row_sourced R he with S | ⟨_, _, bad, _⟩
      · obtain ⟨own, atom⟩ := operands_own R S a ha
        exact own_operand R own atom
      · rw [is] at bad
        exact False.elim ((by decide : "set_stmt" ≠ "let_stmt") bad)
    have atoms : HeldAtoms m.held := fun x hx => ⟨(held x hx).1, (held x hx).2.1⟩
    rw [← plain] at d moves is
    exact ⟨m, second_back (s0 := pi.stmt) (root_of d) atoms moves
      (fun bad => False.elim ((by decide : "set_stmt" ≠ "let_stmt") (is.symm.trans bad))),
      same_target (s0 := pi.stmt) (root_of d) moves⟩


structure Assignment (fuel : Nat) (s : Tree) : Prop where
  left : ∃ t, s.kids.find? (·.prod == "place") = some t ∧ Path fuel t
  right : Selected fuel s
  update : ∀ e a p moves, s.kids.find? (·.prod == "expr") = some e → FirstArgument e a →
    isInPlaceUpdate s.kids = true → Operand fuel a → updatedPlace? a = some (p, moves) → Path fuel p

theorem assignment_after (h : Within (pi.fuel / 2) pi.stmt) (is : pi.stmt.prod = "set_stmt") :
    (∀ e ∈ rowExprs pi.stmt, Original pi.fuel e) ∧ Assignment pi.fuel (effective pi) := by
  obtain ⟨ks, eq⟩ := DescribeProof.RootTypes.node_of is (by decide)
  obtain ⟨all, selected⟩ := selected_after eq h (by decide)
  obtain ⟨m, back, unchanged⟩ := set_back h.toChecked is
  have plain : pi.stmt.stmt = pi.stmt := by rw [eq]; rfl
  have left := unchanged (effective_prod.trans is)
  rw [plain] at left
  obtain ⟨t, found⟩ := h.good.has is "place" (by decide +kernel)
  change pi.stmt.kids.find? (·.prod == "place") = some t at found
  have name : t.prod = "place" := eq_of_beq (List.find?_some (p := fun k : Tree => k.prod == "place") found)
  obtain ⟨ps, rfl⟩ := DescribeProof.RootTypes.node_of name (by decide)
  have path : Within pi.fuel (.node "place" ps) := by
    rw [eq] at h found
    exact (h.child (r := "place") (js := ps) (List.mem_of_find?_eq_some found)).full
  have hit := left.trans found
  refine ⟨all, ⟨_, hit, path.toChecked.place, by have := path.enough; omega⟩, selected, ?_⟩
  intro e a p moves right first update arg picked
  have d : Each DescribeProof.RootTypes.Derived pi.stmt := DescribeProof.RootTypes.shapes_derived h.good.shapes
    (fun t ht => by
      have shaped := h.good.tokens t (by simpa [Tree.tokensList] using ht)
      rw [Tok.readable, shaped, Bool.true_or]) _ List.mem_cons_self
  have source := back.find right
  rw [plain] at source
  have written := d.kid (List.mem_of_find?_eq_some source)
  have atom : a.prod = "atom" := by obtain ⟨_, rfl⟩ := arg.shape.node; rfl
  exact updated_path arg (starts path.toChecked)
    (fun _ => update_tokens back.atoms (eq_of_beq (List.find?_some (p := fun k : Tree => k.prod == "expr") right)) written right hit first update atom) picked


variable {prm : RowParams} {src : Source} {act : ActId} {scope : List (String × String)}
  {tail : Prop} {next : SourcePt → Prop} {resume : Option SourcePt}

private theorem take_updated {moves : Bool} {k : Place → Held → Row SourcePt}
    (path : Path fuel p) (ok : ∀ q v, Flows src tail next (k q v)) :
    Flows src tail next (takeUpdated prm src act scope fuel p moves k) := by
  unfold takeUpdated
  apply path.ends
  intro q
  split
  · exact .consume _ _ (ok _)
  · exact .read _ _ (ok _)

theorem Assignment.source {u : UpdateCall} (h : Assignment fuel s)
    (got : updateOf prm src s = some u) (ok : ∀ q, resume = some q → next q) :
    Flows src tail next (updateRow (fun q _ => q) prm src act scope fuel u resume) := by
  obtain ⟨e, found, expr⟩ := h.right
  unfold updateOf at got
  rw [found, Option.bind_some] at got
  split at got
  · next g x a rest called =>
    split at got
    · next update =>
      obtain ⟨⟨p, moves⟩, picked, rfl⟩ := Option.map_eq_some_iff.mp got
      have call := expr.call_of called
      have path := h.update _ _ _ _ found (first_call called) update
        (call.atoms a List.mem_cons_self) picked
      have args : Atoms fuel (rest.map (·.2)) := fun b mem =>
        call.atoms b (List.mem_cons_of_mem _ mem)
      unfold updateRow
      apply take_updated path
      intro q v
      apply args_ends args
      intro vs
      cases resume with
      | none => exact .outside _ (by decide +kernel)
      | some r => exact .finish _ ⟨.function call.found, ok r rfl⟩
    · cases got
  · cases got

theorem Assignment.external {u : TargetUpdate} {caller : String} (h : Assignment fuel s)
    (formed : SourceFormed prm src) (got : targetUpdateOf? prm src caller s = some u)
    (ok : ∀ q, resume = some q → next q) :
    Flows src tail next (targetUpdateRow (fun q _ => q) prm src act scope fuel u resume) := by
  obtain ⟨e, found, expr⟩ := h.right
  unfold targetUpdateOf? at got
  rw [found, Option.bind_some] at got
  split at got
  · next t a rest called =>
    split at got
    · next update =>
      obtain ⟨⟨p, moves⟩, picked, rfl⟩ := Option.map_eq_some_iff.mp got
      obtain ⟨atoms, supplied⟩ := expr.instance_of formed called
      have path := h.update _ _ _ _ found (first_instance called) update
        (atoms a List.mem_cons_self) picked
      have args : Atoms fuel rest := fun b mem => atoms b (List.mem_cons_of_mem _ mem)
      unfold targetUpdateRow
      apply take_updated path
      intro q v
      exact args.ends fun _ => supplied.enter ok
    · cases got
  · cases got

end Kernel.FormedRows
