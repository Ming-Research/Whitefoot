import Whitefoot.DescribeProof.KnownReferents.Syntax

/-!
# The operand updated in place (part L8, #2193)

The update test compares tokens of the target and the first written
argument. The call reads a list filtered by production and zipped with
the parameters. The first element survives both operations whenever the
call gives an update. This holds also for the tree over held operands.
-/

namespace Kernel.DescribeProof.KnownReferents

open RootTypes (Each HeldAtoms written_prod written_node written_word ref_one node_of fieldinit_shape)
open DeliveryProof (inv_seqCons)

variable {m : PartMove} {ck : List Tree} {a p e s : Tree} {src : Source} {prm : RowParams}

private def firstIn : Tree → Option Tree
  | .node "atom_list" (a :: _) => some a
  | .node "fieldinit_list" (.node _ [_, _, a] :: _) => some a
  | _ => none

private theorem list_head {ks : List Tree} {n t : String} (atoms : HeldAtoms m.held)
    (d : Each RootTypes.Derived (m.written (.node n ks)))
    (kind : (n = "atom_list" ∧ t = "atom") ∨ (n = "fieldinit_list" ∧ t = "fieldinit")) :
    ∃ a rest, ks = a :: rest ∧ a.prod = t ∧ Each RootTypes.Derived (m.written a) := by
  have ne : n ≠ "atom" ∧ n ≠ "callee" := by
    rcases kind with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  rw [written_node ne.1 ne.2] at d
  obtain ⟨pr, hp, shape⟩ := d.self
  have rhs : pr.rhs = .seq [.r t, .star (.seq [.k ",", .r t])] := by
    rcases kind with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact DeliveryProof.rhs_of (n := "atom_list") (by decide +kernel) hp
    · exact DeliveryProof.rhs_of (n := "fieldinit_list") (by decide +kernel) hp
  rw [rhs] at shape
  obtain ⟨_, _, eq, one, _⟩ := inv_seqCons shape
  obtain ⟨_, rfl⟩ := ref_one one
  cases ks with
  | nil => cases eq
  | cons a rest =>
    have head := (List.cons.inj eq).1
    exact ⟨a, rest, rfl, by rw [← written_prod atoms a, head]; rfl,
      d.kid (show m.written a ∈ (a :: rest).map m.written from List.mem_cons_self)⟩

private theorem init_head {ks : List Tree} (atoms : HeldAtoms m.held)
    (d : Each RootTypes.Derived (m.written (.node "fieldinit_list" ks))) :
    ∃ n c a rest, ks = .node "fieldinit" [.leaf n, c, a] :: rest := by
  obtain ⟨i, rest, rfl, prod, init⟩ := list_head atoms d (t := "fieldinit") (.inr ⟨rfl, rfl⟩)
  obtain ⟨kids, rfl⟩ := node_of prod (by decide)
  rw [written_node (by decide) (by decide)] at init
  obtain ⟨n, c, a, eq⟩ := fieldinit_shape init.self
  obtain ⟨x, xs, rfl, hx, tail⟩ := List.map_eq_cons_iff.1 eq
  obtain ⟨y, ys, rfl, _, last⟩ := List.map_eq_cons_iff.1 tail
  obtain ⟨z, rfl, _⟩ := List.map_eq_singleton_iff.1 last
  rw [written_word atoms hx]
  exact ⟨n, y, z, rest, rfl⟩

private theorem first_in_args (atoms : HeldAtoms m.held) {n : Option String} {rest : List (Option String × Tree)}
    (d : ∀ k ∈ ck, Each RootTypes.Derived (m.written k)) (args : callArgs ck = (n, a) :: rest) :
    ck.findSome? firstIn = some a := by
  induction ck with
  | nil => cases args
  | cons k ks ih =>
    by_cases test : (k.prod == "atom_list" || k.prod == "fieldinit_list") = true
    · have hit : (k :: ks).find? (fun k => k.prod == "atom_list" || k.prod == "fieldinit_list") = some k := by
        exact List.find?_cons_of_pos test
      unfold callArgs at args
      rw [hit] at args
      rcases Bool.or_eq_true_iff.1 test with is | is
      · obtain ⟨l, rfl⟩ := node_of (eq_of_beq is) (by decide)
        obtain ⟨x, xs, rfl, prod, _⟩ := list_head atoms (d _ List.mem_cons_self) (t := "atom") (.inl ⟨rfl, rfl⟩)
        simp only [List.filter_cons, prod, beq_self_eq_true, ↓reduceIte, List.map_cons] at args
        cases args
        rfl
      · obtain ⟨l, rfl⟩ := node_of (eq_of_beq is) (by decide)
        obtain ⟨w, c, x, xs, rfl⟩ := init_head atoms (d _ List.mem_cons_self)
        cases args
        rfl
    · have skip : firstIn k = none := by
        unfold firstIn
        split <;> first | rfl | exact absurd rfl test
      have next : (k :: ks).findSome? firstIn = ks.findSome? firstIn := by
        rw [List.findSome?_cons, skip] <;> rfl
      rw [next]
      apply ih (fun x h => d x (List.mem_cons_of_mem _ h))
      unfold callArgs at args ⊢
      rw [List.find?_cons, Bool.eq_false_iff.2 test] at args
      exact args

def FirstArgument (e a : Tree) : Prop :=
  ∃ ck n rest, e.kids = [.node "call" ck] ∧ callArgs ck = (n, a) :: rest

theorem first_call {g : SourceFn} {x : String} {rest : List (String × Tree)}
    (called : callOf prm src e = some (g, (x, a) :: rest)) : FirstArgument e a := by
  unfold callOf at called
  split at called
  · next ck hk =>
    split at called
    · cases called
    · split at called
      · obtain ⟨fn, _, eq⟩ := Option.map_eq_some_iff.1 called
        have names := (Prod.mk.inj eq).2
        cases args : callArgs ck with
        | nil => rw [args] at names; cases names
        | cons hd tail =>
          obtain ⟨n, arg⟩ := hd
          rw [args] at names
          cases params : fn.params with
          | nil => rw [params] at names; cases names
          | cons _ _ =>
            rw [params, List.zip_cons_cons, List.map_cons] at names
            cases names
            exact ⟨ck, n, tail, hk, args⟩
      · cases called
  · cases called

theorem first_instance {caller : String} {t : CallTarget} {rest : List Tree}
    (called : instanceOf? prm src caller none e = some (t, a :: rest)) : FirstArgument e a := by
  obtain ⟨ck, hk, eq⟩ := instance_args called
  obtain ⟨⟨n, arg⟩, tail, args, rfl, _⟩ := List.map_eq_cons_iff.1 eq.symm
  exact ⟨ck, n, tail, hk, args⟩

/-- Whether the written argument names the place whose tokens are the target's. -/
def aimsAt (target : Tree) : Option Tree → Bool
  | some (.node "atom" [t]) | some (.node "atom" [.leaf _, t]) =>
    t.tokens.map (·.text) == target.tokens.map (·.text)
  | _ => false

/-- The update test reads the call's first argument. -/
theorem update_reads {target : Tree}
    (atoms : HeldAtoms m.held) (is : e.prod = "expr") (d : Each RootTypes.Derived (m.written e))
    (found : s.kids.find? (·.prod == "expr") = some e) (left : s.kids.find? (·.prod == "place") = some target)
    (first : FirstArgument e a) : isInPlaceUpdate s.kids = aimsAt target (some a) := by
  obtain ⟨ck, n, tail, hk, args⟩ := first
  obtain ⟨ks, rfl⟩ := node_of is (by decide)
  have hk : ks = [.node "call" ck] := hk
  subst ks
  simp only [written_node (p := "expr") (by decide) (by decide), List.map_cons, List.map_nil,
    written_node (p := "call") (by decide) (by decide)] at d
  have kids : ∀ k ∈ ck, Each RootTypes.Derived (m.written k) := fun k mem =>
    (d.kid (k := .node "call" (ck.map m.written)) List.mem_cons_self).kid (List.mem_map_of_mem mem)
  have first := first_in_args atoms kids args
  unfold isInPlaceUpdate
  rw [left, found]
  change (match ck.findSome? firstIn with
    | some (.node "atom" [t]) | some (.node "atom" [.leaf _, t]) =>
      t.tokens.map (·.text) == target.tokens.map (·.text)
    | _ => false) = _
  rw [first] <;> rfl

theorem update_tokens {target : Tree}
    (atoms : HeldAtoms m.held) (is : e.prod = "expr") (d : Each RootTypes.Derived (m.written e))
    (found : s.kids.find? (·.prod == "expr") = some e) (left : s.kids.find? (·.prod == "place") = some target)
    (first : FirstArgument e a) (update : isInPlaceUpdate s.kids = true)
    (atom : a.prod = "atom") (read : a.kids = [p]) :
    p.tokens.map (·.text) = target.tokens.map (·.text) := by
  rw [update_reads atoms is d found left first] at update
  obtain ⟨ks, rfl⟩ := node_of atom (by decide)
  have read : ks = [p] := read
  subst ks
  exact eq_of_beq update

end Kernel.DescribeProof.KnownReferents
