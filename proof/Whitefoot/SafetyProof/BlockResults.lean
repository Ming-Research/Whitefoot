module

public import Whitefoot.SafetyProof.ExprResults

/-!
# The operations of a list of blocks have their rows' types [OP-17, STATE-3]

A list of acts made of blocks has its rows' types where each block has them in
the state it begins in (`ResultsTyped.laid`). The step of a counted loop's
binder adds one to the binder's value. Its row takes two operands of one
type and gives that type, which is the literal's (`counted_results`).
-/

@[expose] public section


namespace Kernel.SiteEdges

open StateProof StateProof.Extend DescribeProof DescribeProof.RootTypes
open RowBlocks (Laid)

variable {prm : RowParams} {src : Source} {st : SiteState src}

theorem ResultsTyped.ofRowFree {acts : List (Act (siteStateSetting src))} (free : RowFree acts) :
    ResultsTyped st acts := by
  intro before name r args ty after occ row rt split
  have plain := free (.row name r args ty) (by rw [split]; exact List.mem_append_right _ List.mem_cons_self)
  cases plain

theorem ResultsTyped.append {xs ys : List (Act (siteStateSetting src))} (h : ResultsTyped st xs)
    (h' : ResultsTyped (st.applyAll xs) ys) : ResultsTyped st (xs ++ ys) := by
  intro pre name r args ty post occ row rt eq read selected loud
  rcases List.append_eq_append_iff.1 eq with ⟨as, e1, e2⟩ | ⟨bs, e1, e2⟩
  · rw [e1, State.applyAll_append] at read
    exact h' as name r args ty post occ row rt e2 read selected loud
  · cases bs with
    | nil =>
      rw [List.append_nil] at e1
      rw [← e1] at read
      exact h' [] name r args ty post occ row rt e2.symm read selected loud
    | cons b bs =>
      obtain ⟨rfl, _⟩ := List.cons.inj e2
      exact h pre name r args ty bs occ row rt e1 read selected loud

theorem ResultsTyped.laid {E : List (Act (siteStateSetting src)) → Prop} {acts : List (Act (siteStateSetting src))}
    (h : Laid E acts) : ∀ {st : SiteState src},
      (∀ pre xs post, acts = pre ++ xs ++ post → E xs → ResultsTyped (st.applyAll pre) xs) →
      ResultsTyped st acts := by
  induction h with
  | free h => exact fun _ => .ofRowFree h
  | row h => exact fun each => each [] _ [] (by simp) h
  | @append xs ys _ _ ih ih' =>
    intro st each
    refine (ih fun pre zs post eq e => each pre zs (post ++ ys) (by rw [eq]; simp) e).append
      (ih' fun pre zs post eq e => ?_)
    have one := each (xs ++ pre) zs post (by rw [eq]; simp) e
    rw [State.applyAll_append] at one
    exact one

private theorem owned_of {t : MT} {u : Ty} (h : t.ownedTy? = some u) : t = .owned u := by
  cases t with
  | owned _ =>
    cases h
    rfl
  | ref _ => cases h
  | unread _ => cases h

theorem counted_results (laws : StateLaws (siteStateSetting src)) {xs : List (Act (siteStateSetting src))}
    (h : RowBlocks.Counted (siteSourceParams src prm) xs) (wf : WF st) (formed : st.actsFormed xs = true) :
    ResultsTyped st xs := by
  obtain ⟨root, a, one, next, ty, _, rfl⟩ := h
  intro pre name r args ty' post occ row rt eq read selected _
  obtain ⟨before, key, names, type⟩ := SiteResults.last_row
    (xs := ([.read a root [], .lit one (.int 64 false 1) ty] : List (Act (siteStateSetting src))))
    (RowBlocks.free_cons rfl (RowBlocks.free_cons rfl RowBlocks.free_nil)) eq
  rw [before, key, names] at read
  rw [type]
  have operands : st.actsFormed
      ([.read a root []] ++ [.lit one (.int 64 false 1) ty] : List (Act (siteStateSetting src))) = true :=
    (formed_append (xs := [.read a root [], .lit one (.int 64 false 1) ty]) (ys := [.row next _ [a, one] ty])
        formed).1
  obtain ⟨_, literal, _⟩ := last_formed laws wf operands
  have value : valueTy (st.applyAll [.read a root [], .lit one (.int 64 false 1) ty]) one = some ty :=
    value_lit literal
  obtain ⟨spelled, _, operands, _⟩ := readOccurrence_spec read
  rw [List.mapM_cons] at operands
  obtain ⟨t, _, operands⟩ := Option.bind_eq_some_iff.1 operands
  obtain ⟨us, rest, both⟩ := Option.bind_eq_some_iff.1 operands
  rw [List.mapM_cons] at rest
  obtain ⟨u, second, rest⟩ := Option.bind_eq_some_iff.1 rest
  obtain ⟨vs, rest, last⟩ := Option.bind_eq_some_iff.1 rest
  rw [List.mapM_nil] at rest
  cases rest
  cases last
  have types : occ.tys = [t, u] := (Option.some.inj both).symm
  have owned : MT.ownedTy? ty = some u :=
    (congrArg (fun x : Option MT => x.bind MT.ownedTy?) value).symm.trans second
  have add : occ.op = .add := by
    rw [count_parts] at spelled
    have same := spelled.symm.trans spell_add
    injection same with same
    injection same
  rw [types, add] at selected
  obtain ⟨mem, has, admitted⟩ := Op.select?_some selected
  have listed : row ∈ Op.rows .add := List.mem_filter.2 ⟨mem, has⟩
  rw [rows_add] at listed
  cases List.mem_singleton.1 listed
  have admitted : admitsInt2 id (Inventory.of []) [] .add occ.targs [t, u] = some rt := admitted
  unfold admitsInt2 at admitted
  dsimp only at admitted
  split at admitted
  · next both =>
    have same : t = u := (Ty.beq_iff _ _).1 (Bool.and_eq_true_iff.1 both).2
    have result : t = rt := Option.some.inj admitted
    rw [← result, same]
    exact owned_of owned
  · cases admitted

#print axioms ResultsTyped.laid
#print axioms counted_results

end Kernel.SiteEdges
