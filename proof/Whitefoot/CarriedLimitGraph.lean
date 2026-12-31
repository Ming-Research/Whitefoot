module

public import Whitefoot.CarriedLimit
public import Whitefoot.CarriedProofs

/-!
# The graph behind the limit on carried invariants

`carryGraph` is the graph of the types a root reaches (`graph_represents`),
and building it takes no more work than `buildBound` (`graph_costs`). A bound
on the work of a computation bounds each of its counters (`Costs`).
-/

@[expose] public section


namespace Kernel

namespace CarryLimit

open Carry

/-! ## Work -/

theorem get_add (a b : CarryCost) (k : Counter) : (a.add b).get k = a.get k + b.get k := by
  cases k <;> rfl

theorem get_zero (k : Counter) : ({} : CarryCost).get k = 0 := by
  cases k <;> rfl

theorem get_single (j k : Counter) (n : Nat) : (CarryCost.single j n).get k ≤ n := by
  cases j <;> cases k <;> first | exact Nat.le_refl n | exact Nat.zero_le n

/-- No counter of a computation exceeds a number. -/
def Costs {α : Type} (x : Counted α) (b : Nat) : Prop := ∀ k, x.cost.get k ≤ b

theorem Costs.mono {α : Type} {x : Counted α} {a b : Nat} (h : Costs x a) (hab : a ≤ b) :
    Costs x b := fun k => Nat.le_trans (h k) hab

theorem costs_pure {α : Type} (a : α) : Costs (pure a : Counted α) 0 :=
  fun k => Nat.le_of_eq (get_zero k)

theorem Costs.bind {α β : Type} {x : Counted α} {f : α → Counted β} {a b : Nat} (hx : Costs x a)
    (hf : Costs (f x.val) b) : Costs (x >>= f) (a + b) := fun k => by
  show (x.cost.add (f x.val).cost).get k ≤ _
  rw [get_add]
  exact Nat.add_le_add (hx k) (hf k)

theorem costs_tick (k : Counter) (n : Nat) : Costs (tick k n) n := fun j => get_single k j n

/-! ## Lists -/

theorem get_append {α : Type} {l : List α} {i : Nat} {a : α} (h : l[i]? = some a) (e : List α) :
    (l ++ e)[i]? = some a := by
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1]
  exact h

theorem get_lt {α : Type} {l : List α} {i : Nat} {a : α} (h : l[i]? = some a) : i < l.length :=
  (List.getElem?_eq_some_iff.1 h).1

theorem drop_of_get {α : Type} : ∀ (l : List α) (i : Nat) (a : α), l[i]? = some a →
    l.drop i = a :: l.drop (i + 1)
  | [], _, _, h => by simp at h
  | b :: l, 0, a, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    rfl
  | b :: l, i + 1, a, h => by
    rw [List.getElem?_cons_succ] at h
    exact drop_of_get l i a h

/-! ## Numbering the types -/

section Build

variable {Ty : Type} {same : Ty → Ty → Bool}

theorem internC_hit {t u : Ty} {us : List Ty} (h : same t u = true) :
    internC same t (u :: us) = tick .typeCompares 1 >>= fun _ => pure (0, u :: us) := by
  rw [internC, h] <;> rfl

theorem internC_miss {t u : Ty} {us : List Ty} (h : same t u = false) :
    internC same t (u :: us) = tick .typeCompares 1 >>= fun _ =>
      internC same t us >>= fun r => pure (r.1 + 1, u :: r.2) := by
  rw [internC, h] <;> rfl

theorem intern_costs (t : Ty) : ∀ seen, Costs (internC same t seen) seen.length
  | [] => by
    rw [internC]
    exact costs_pure _
  | u :: us => by
    rw [List.length_cons]
    cases h : same t u with
    | true =>
      rw [internC_hit h]
      exact Costs.mono (Costs.bind (costs_tick _ _) (costs_pure _)) (by omega)
    | false =>
      rw [internC_miss h]
      exact Costs.mono (Costs.bind (costs_tick _ _)
        (Costs.bind (intern_costs t us) (costs_pure _))) (by omega)

/-- What numbering a type gives: the types seen with it, and its index. -/
structure InternSpec (t : Ty) (seen : List Ty) (r : Nat × List Ty) : Prop where
  nodup : r.2.Nodup
  pre : ∃ e, r.2 = seen ++ e
  mem : ∀ x, x ∈ r.2 ↔ x ∈ seen ∨ x = t
  index : r.2[r.1]? = some t

theorem intern_spec (hsame : ∀ a b, same a b = true ↔ a = b) (t : Ty) : ∀ seen, seen.Nodup →
    InternSpec t seen (internC same t seen).val
  | [], _ => by
    have hv : (internC same t []).val = (0, [t]) := by rw [internC] <;> rfl
    rw [hv]
    exact ⟨by simp, ⟨[t], rfl⟩, by simp, rfl⟩
  | u :: us, hn => by
    cases h : same t u with
    | true =>
      have htu := (hsame t u).1 h
      have hv : (internC same t (u :: us)).val = (0, u :: us) := by rw [internC_hit h] <;> rfl
      rw [hv]
      refine ⟨hn, ⟨[], by simp⟩, ?_, by rw [htu] <;> rfl⟩
      intro x
      constructor
      · exact Or.inl
      · rintro (hx | hx)
        · exact hx
        · exact List.mem_cons.2 (Or.inl (hx.trans htu))
    | false =>
      have htu : t ≠ u := fun he => by rw [(hsame t u).2 he] at h; cases h
      have hn' := List.nodup_cons.1 hn
      have ih := intern_spec hsame t us hn'.2
      have hv : (internC same t (u :: us)).val =
          ((internC same t us).val.1 + 1, u :: (internC same t us).val.2) := by
        rw [internC_miss h] <;> rfl
      rw [hv]
      refine ⟨?_, ?_, ?_, ?_⟩
      · refine List.nodup_cons.2 ⟨?_, ih.nodup⟩
        intro hu
        rcases (ih.mem u).1 hu with hu | hu
        · exact hn'.1 hu
        · exact htu hu.symm
      · obtain ⟨e, he⟩ := ih.pre
        exact ⟨e, by show u :: _ = _; rw [he]; rfl⟩
      · intro x
        show x ∈ u :: _ ↔ _
        rw [List.mem_cons, List.mem_cons, ih.mem x, or_assoc]
      · show (u :: (internC same t us).val.2)[(internC same t us).val.1 + 1]? = _
        rw [List.getElem?_cons_succ]
        exact ih.index

/-- What building a node's steps gives: the types seen with those of the
parts, and the steps in order, each with its target. -/
structure StepsSpec (k : Nat) (ss : List (PartStep Ty)) (seen : List Ty)
    (q : List (GStep Ty) × List Ty) : Prop where
  nodup : q.2.Nodup
  pre : ∃ e, q.2 = seen ++ e
  mem : ∀ x, x ∈ q.2 ↔ x ∈ seen ∨ ∃ s ∈ ss, x = s.ty
  steps : q.1.map (fun s => (s.step, s.place)) = ss.zipIdx k
  costs : ∀ s ∈ q.1, s.cost = if s.step.isIndex then 1 else 0
  targets : ∀ s ∈ q.1, q.2[s.to]? = some s.step.ty

theorem steps_spec (hsame : ∀ a b, same a b = true ↔ a = b) :
    ∀ (ss : List (PartStep Ty)) (k : Nat) (seen : List Ty), seen.Nodup →
      StepsSpec k ss seen (stepsC same k ss seen).val ∧
        Costs (stepsC same k ss seen) (ss.length * ((stepsC same k ss seen).val.2.length + 1))
  | [], k, seen, hn => by
    rw [stepsC]
    refine ⟨⟨hn, ⟨[], (List.append_nil _).symm⟩, ?_, rfl, ?_, ?_⟩,
      Costs.mono (costs_pure _) (Nat.zero_le _)⟩
    · intro x
      show x ∈ seen ↔ _
      simp
    · intro s hs
      exact absurd hs List.not_mem_nil
    · intro s hs
      exact absurd hs List.not_mem_nil
  | s :: ss, k, seen, hn => by
    have hi := intern_spec hsame s.ty seen hn
    have hic := intern_costs (same := same) s.ty seen
    obtain ⟨ih, ihc⟩ := steps_spec hsame ss (k + 1) (internC same s.ty seen).val.2 hi.nodup
    have heq : stepsC same k (s :: ss) seen = tick .stepsBuilt 1 >>= fun _ =>
        internC same s.ty seen >>= fun r => stepsC same (k + 1) ss r.2 >>= fun q =>
          pure ({ place := k, step := s, cost := if s.isIndex then 1 else 0, to := r.1 } :: q.1,
            q.2) := by
      rw [stepsC]
    have hv : (stepsC same k (s :: ss) seen).val =
        ({ place := k, step := s, cost := if s.isIndex then 1 else 0,
           to := (internC same s.ty seen).val.1 } ::
            (stepsC same (k + 1) ss (internC same s.ty seen).val.2).val.1,
          (stepsC same (k + 1) ss (internC same s.ty seen).val.2).val.2) := by
      rw [heq] <;> rfl
    obtain ⟨e1, he1⟩ := hi.pre
    obtain ⟨e2, he2⟩ := ih.pre
    rw [hv]
    refine ⟨⟨ih.nodup, ⟨e1 ++ e2, ?_⟩, ?_, ?_, ?_, ?_⟩, ?_⟩
    · show (stepsC same (k + 1) ss (internC same s.ty seen).val.2).val.2 = _
      rw [he2, he1, List.append_assoc]
    · intro x
      show x ∈ (stepsC same (k + 1) ss (internC same s.ty seen).val.2).val.2 ↔ _
      rw [ih.mem x, hi.mem x]
      constructor
      · rintro ((h | h) | ⟨s', hs', h⟩)
        · exact Or.inl h
        · exact Or.inr ⟨s, List.mem_cons.2 (Or.inl rfl), h⟩
        · exact Or.inr ⟨s', List.mem_cons.2 (Or.inr hs'), h⟩
      · rintro (h | ⟨s', hs', h⟩)
        · exact Or.inl (Or.inl h)
        · rcases List.mem_cons.1 hs' with hs' | hs'
          · exact Or.inl (Or.inr (by rw [h, hs']))
          · exact Or.inr ⟨s', hs', h⟩
    · show (s, k) :: List.map _ _ = _
      rw [ih.steps, List.zipIdx_cons]
    · intro s' hs'
      rcases List.mem_cons.1 hs' with hs' | hs'
      · rw [hs']
      · exact ih.costs s' hs'
    · intro s' hs'
      show (stepsC same (k + 1) ss (internC same s.ty seen).val.2).val.2[s'.to]? = _
      rcases List.mem_cons.1 hs' with hs' | hs'
      · rw [hs', he2]
        exact get_append hi.index e2
      · exact ih.targets s' hs'
    · rw [heq]
      refine Costs.mono (Costs.bind (costs_tick _ _) (Costs.bind hic
        (Costs.bind ihc (costs_pure _)))) ?_
      show _ ≤ (ss.length + 1) *
        ((stepsC same (k + 1) ss (internC same s.ty seen).val.2).val.2.length + 1)
      have hle : seen.length ≤
          (stepsC same (k + 1) ss (internC same s.ty seen).val.2).val.2.length := by
        rw [he2, he1, List.length_append, List.length_append]
        omega
      rw [Nat.succ_mul]
      omega

end Build

/-! ## Building the graph -/

variable {base : RelSetting} {inp : CarryInputs base} {T : base.Ty}

theorem PartLeads.trans {a b c : base.Ty} (h : PartLeads base inp a b) :
    PartLeads base inp b c → PartLeads base inp a c := by
  induction h with
  | refl => exact id
  | step hs _ ih => exact fun h => .step hs (ih h)

/-- The steps and declarations of a list of nodes. -/
def stepSum {Ty : Type} (ns : List (GNode Ty)) : Nat := (ns.map fun n => n.steps.length).sum

def declSum {Ty : Type} (ns : List (GNode Ty)) : Nat := (ns.map fun n => n.decls.length).sum

/-- What the nodes from index `i` on give, `fin` being all the types. -/
structure NodesSpec (inp : CarryInputs base) (i : Nat) (seen fin : List base.Ty)
    (ns : List (GNode base.Ty)) : Prop where
  pre : ∃ e, fin = seen ++ e
  nodup : fin.Nodup
  sub : ∀ x ∈ fin, x ∈ inp.instances
  leads : ∀ x ∈ fin, ∃ y ∈ seen, PartLeads base inp y x
  tys : ns.map GNode.ty = fin.drop i
  steps : ∀ n ∈ ns, n.steps.map (fun s => (s.step, s.place)) = (inp.steps n.ty).zipIdx
  costs : ∀ n ∈ ns, ∀ s ∈ n.steps, s.cost = if s.step.isIndex then 1 else 0
  targets : ∀ n ∈ ns, ∀ s ∈ n.steps, fin[s.to]? = some s.step.ty
  decls : ∀ n ∈ ns, n.decls = declsOf (inp.declares n.ty)

theorem declsOf_length (is : List TypeInvariant) : (declsOf is).length = is.length := by
  unfold declsOf
  rw [List.length_map, List.length_zipIdx]

theorem nodes_spec (hsame : ∀ a b, base.sameTy a b = true ↔ a = b) (hcl : Closed base inp) :
    ∀ (fuel i : Nat) (seen : List base.Ty), seen.Nodup → (∀ x ∈ seen, x ∈ inp.instances) →
      i ≤ seen.length → inp.instances.length ≤ fuel + i →
      ∃ fin, NodesSpec inp i seen fin (nodesC inp fuel i seen).val ∧
        Costs (nodesC inp fuel i seen) ((fin.length + 1 - i) * (fin.length + 1) +
          stepSum (nodesC inp fuel i seen).val * (fin.length + 1) +
            declSum (nodesC inp fuel i seen).val)
  | 0, i, seen, hn, hsub, hi, hfuel => by
    classical
    have hle := List.Nodup.length_le_of_subset hn fun x hx => hsub x hx
    rw [nodesC]
    refine ⟨seen, ⟨⟨[], (List.append_nil _).symm⟩, hn, hsub, fun x hx => ⟨x, hx, .refl x⟩, ?_,
      ?_, ?_, ?_, ?_⟩, Costs.mono (costs_pure _) (Nat.zero_le _)⟩
    · show [] = _
      rw [List.drop_eq_nil_of_le (by omega)]
    all_goals
      intro n hn
      exact absurd hn List.not_mem_nil
  | fuel + 1, i, seen, hn, hsub, hi, hfuel => by
    cases hget : seen[i]? with
    | none =>
      have hlen := List.getElem?_eq_none_iff.1 hget
      have heq : nodesC inp (fuel + 1) i seen =
          tick .nodesBuilt (i + 1) >>= fun _ => pure [] := by
        rw [nodesC, hget] <;> rfl
      rw [heq]
      refine ⟨seen, ⟨⟨[], (List.append_nil _).symm⟩, hn, hsub, fun x hx => ⟨x, hx, .refl x⟩, ?_,
        ?_, ?_, ?_, ?_⟩, ?_⟩
      · show [] = _
        rw [List.drop_eq_nil_of_le hlen]
      · intro n hn
        exact absurd hn List.not_mem_nil
      · intro n hn
        exact absurd hn List.not_mem_nil
      · intro n hn
        exact absurd hn List.not_mem_nil
      · intro n hn
        exact absurd hn List.not_mem_nil
      · refine Costs.mono (Costs.bind (costs_tick _ _) (costs_pure _)) ?_
        have h1 : seen.length + 1 - i = 1 := by omega
        rw [h1, Nat.one_mul]
        omega
    | some u =>
      have hlt := get_lt hget
      have hu : u ∈ seen := mem_of_getElem? _ _ _ hget
      have heq : nodesC inp (fuel + 1) i seen =
          tick .nodesBuilt (i + 1) >>= fun _ => stepsC base.sameTy 0 (inp.steps u) seen >>=
            fun q => tick .declsBuilt (inp.declares u).length >>= fun _ =>
              nodesC inp fuel (i + 1) q.2 >>= fun rest =>
                pure ({ ty := u, steps := q.1, decls := declsOf (inp.declares u) } :: rest) := by
        rw [nodesC, hget] <;> rfl
      obtain ⟨hs, hsc⟩ := steps_spec hsame (inp.steps u) 0 seen hn
      have hv : (nodesC inp (fuel + 1) i seen).val =
          { ty := u, steps := (stepsC base.sameTy 0 (inp.steps u) seen).val.1,
            decls := declsOf (inp.declares u) } ::
          (nodesC inp fuel (i + 1) (stepsC base.sameTy 0 (inp.steps u) seen).val.2).val := by
        rw [heq] <;> rfl
      generalize hq : (stepsC base.sameTy 0 (inp.steps u) seen).val = q at hs hsc hv
      obtain ⟨e1, he1⟩ := hs.pre
      obtain ⟨fin, F, C⟩ := nodes_spec hsame hcl fuel (i + 1) q.2 hs.nodup
        (by
          intro x hx
          rcases (hs.mem x).1 hx with hx | ⟨s, hsm, hx⟩
          · exact hsub x hx
          · rw [hx]
            exact hcl.1 u (hsub u hu) s hsm)
        (by rw [he1, List.length_append]; omega) (by omega)
      obtain ⟨e2, he2⟩ := F.pre
      have hfin : fin = seen ++ (e1 ++ e2) := by rw [he2, he1, List.append_assoc]
      rw [hv]
      refine ⟨fin, ⟨⟨e1 ++ e2, hfin⟩, F.nodup, F.sub, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
      · intro x hx
        obtain ⟨y, hy, hyx⟩ := F.leads x hx
        rcases (hs.mem y).1 hy with hy | ⟨s, hsm, hy⟩
        · exact ⟨y, hy, hyx⟩
        · exact ⟨u, hu, .step hsm (by rw [← hy]; exact hyx)⟩
      · rw [drop_of_get fin i u (by rw [hfin]; exact get_append hget _), List.map_cons, F.tys]
      · intro n hn
        rcases List.mem_cons.1 hn with hn | hn
        · rw [hn]
          exact hs.steps
        · exact F.steps n hn
      · intro n hn
        rcases List.mem_cons.1 hn with hn | hn
        · rw [hn]
          exact hs.costs
        · exact F.costs n hn
      · intro n hn
        rcases List.mem_cons.1 hn with hn | hn
        · rw [hn]
          intro s hsm
          rw [he2]
          exact get_append (hs.targets s hsm) e2
        · exact F.targets n hn
      · intro n hn
        rcases List.mem_cons.1 hn with hn | hn
        · rw [hn]
        · exact F.decls n hn
      · have hlen : (inp.steps u).length = q.1.length := by
          have := congrArg List.length hs.steps
          rw [List.length_map, List.length_zipIdx] at this
          exact this.symm
        rw [heq]
        refine Costs.mono (Costs.bind (costs_tick _ _) (Costs.bind hsc
          (Costs.bind (costs_tick _ _) (Costs.bind (by rw [hq]; exact C) (costs_pure _))))) ?_
        have h1 : stepSum ({ ty := u, steps := q.1, decls := declsOf (inp.declares u) } ::
            (nodesC inp fuel (i + 1) q.2).val) =
              q.1.length + stepSum (nodesC inp fuel (i + 1) q.2).val := by
          unfold stepSum
          rw [List.map_cons, List.sum_cons]
        have h2 : declSum ({ ty := u, steps := q.1, decls := declsOf (inp.declares u) } ::
            (nodesC inp fuel (i + 1) q.2).val) =
              (inp.declares u).length + declSum (nodesC inp fuel (i + 1) q.2).val := by
          unfold declSum
          rw [List.map_cons, List.sum_cons]
          show (declsOf (inp.declares u)).length + _ = _
          rw [declsOf_length]
        have h3 : q.2.length ≤ fin.length := by
          rw [he2, List.length_append]
          omega
        have h4 : seen.length ≤ fin.length := by
          rw [hfin, List.length_append]
          omega
        have h5 : fin.length + 1 - i = (fin.length + 1 - (i + 1)) + 1 := by omega
        have h6 : q.1.length * (q.2.length + 1) ≤ q.1.length * (fin.length + 1) :=
          Nat.mul_le_mul_left _ (by omega)
        rw [h1, h2, h5, Nat.succ_mul, Nat.add_mul, hlen]
        omega

/-! ## What the graph represents -/

theorem graph_facts (hsame : ∀ a b, base.sameTy a b = true ↔ a = b) (hcl : Closed base inp)
    (hT : T ∈ inp.instances) :
    Represents base inp T (carryGraph inp T) ∧ (carryGraph inp T).size ≤ inp.instances.length ∧
      Costs (carryGraphC inp T) (buildBound (carryGraph inp T).size (carryGraph inp T).stepCount
        (carryGraph inp T).declCount) := by
  classical
  have h1 : [T].length ≤ inp.instances.length :=
    List.Nodup.length_le_of_subset (by simp) fun x hx => by
      rw [List.mem_singleton] at hx
      rw [hx]
      exact hT
  obtain ⟨fin, F, C⟩ := nodes_spec hsame hcl inp.instances.length 0 [T] (by simp)
    (by
      intro x hx
      rw [List.mem_singleton] at hx
      rw [hx]
      exact hT) (Nat.zero_le _) (Nat.le_refl _)
  have hg : (carryGraph inp T).nodes.toList =
      (nodesC inp inp.instances.length 0 [T]).val := rfl
  have hcost : (carryGraphC inp T).cost =
      ((nodesC inp inp.instances.length 0 [T]).cost.add {}) := rfl
  have htys : (carryGraph inp T).nodes.toList.map GNode.ty = fin := by
    rw [hg, F.tys, List.drop_zero]
  have hget : ∀ v : Nat, ((carryGraph inp T).nodes[v]?).map GNode.ty = fin[v]? := by
    intro v
    rw [← htys, List.getElem?_map, Array.getElem?_toList]
  have hsize : (carryGraph inp T).size = fin.length := by
    rw [← htys, List.length_map, Array.length_toList]
    rfl
  have hclosed : ∀ n ∈ (carryGraph inp T).nodes.toList, ∀ s ∈ inp.steps n.ty, s.ty ∈ fin := by
    intro n hn s hs
    rw [hg] at hn
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 hs
    have hmem : (s, k) ∈ (inp.steps n.ty).zipIdx :=
      (mem_zipIdx_iff _ 0 s k).2 ⟨Nat.zero_le _, by simpa using hk⟩
    rw [← F.steps n hn, List.mem_map] at hmem
    obtain ⟨gs, hgs, he⟩ := hmem
    have := F.targets n hn gs hgs
    rw [show s = gs.step from (congrArg Prod.fst he).symm]
    exact mem_of_getElem? _ _ _ this
  have hall : ∀ U d, PartLeads base inp U d → U ∈ fin → d ∈ fin := by
    intro U d h
    induction h with
    | refl => exact id
    | step hs _ ih =>
      intro hU
      rw [← htys, List.mem_map] at hU
      obtain ⟨n, hn, rfl⟩ := hU
      exact ih (hclosed n hn _ hs)
  obtain ⟨e, he⟩ := F.pre
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [hget, he]
    rfl
  · rw [htys]
    exact F.nodup
  · intro U
    rw [htys]
    constructor
    · intro hU
      obtain ⟨y, hy, h⟩ := F.leads U hU
      rw [List.mem_singleton] at hy
      rw [← hy]
      exact h
    · exact fun h => hall T U h (by rw [he]; exact List.mem_cons.2 (Or.inl rfl))
  · exact F.steps
  · exact F.costs
  · intro n hn s hs
    rw [hget]
    exact F.targets n hn s hs
  · exact F.decls
  · rw [hsize]
    exact List.Nodup.length_le_of_subset F.nodup fun x hx => F.sub x hx
  · intro k
    rw [hcost, get_add, get_zero]
    refine Nat.le_trans (Nat.add_le_add_right (C k) 0) ?_
    rw [hsize]
    show _ ≤ (fin.length + 1) * (fin.length + 1) + stepSum _ * (fin.length + 1) + declSum _
    exact Nat.le_refl _

end CarryLimit

end Kernel
