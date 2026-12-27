import Whitefoot.DescribeProof.HeldReferences.Edges

/-!
# The reference a joined version holds

Recording the input taken does not change which targets of a name in
that input are active. If the join makes a new version for a root, its
selected target is the input's with one condition added. That condition
does not affect how the target resolves in the store.
-/

namespace Kernel.DescribeProof.HeldReferences

open StateProof StateProof.Growing StateProof.Extend ClauseReads

variable {σ : StateSetting}

/-- Conditions on a target come either from the node that stored the
target or from a joined version on the way to it. -/
theorem target_unnamed {S : State σ} {j : String} (fresh : S.namesJoin j = false) :
    ∀ (n : Nat) (x : String), ∀ t ∈ S.targetsOf n x, condNamesJoin t.cond j = false
  | 0, _, _, mem => by cases mem
  | n + 1, x, t, mem => by
    unfold State.targetsOf State.targetsVia at mem
    split at mem
    · cases mem
    · next node found =>
      have free := (namesJoin_parts fresh).2.2 node (node?_mem found).1
      obtain ⟨name, kind, ty⟩ := node
      unfold State.targetInputs at mem
      dsimp only at mem
      split at mem
      · next ts =>
        subst_vars
        change ts.any (fun u : RefTarget => condNamesJoin u.cond j) = false at free
        simpa using List.any_eq_false.1 free t mem
      · next ts =>
        subst_vars
        change ts.any (fun u : RefTarget => condNamesJoin u.cond j) = false at free
        simpa using List.any_eq_false.1 free t mem
      · exact target_unnamed fresh n _ t mem
      · exact target_unnamed fresh n _ t mem
      · exact target_unnamed fresh n _ t mem
      · next j' _ =>
        subst_vars
        obtain ⟨⟨y, i⟩, _, incoming⟩ := List.mem_flatMap.1 mem
        change t ∈ (S.targetsOf n y).map (fun u => { u with cond := ⟨j', i⟩ :: u.cond }) at incoming
        obtain ⟨u, hm, rfl⟩ := List.mem_map.1 incoming
        change (j' == j) = false at free
        change ((j' == j) || condNamesJoin u.cond j) = false
        rw [free, target_unnamed fresh n y u hm, Bool.false_or]
      · cases mem

/-- A previous reference still selects the same target when the new
join's input number is set. Its root must have a version of the same
type in the new state. -/
theorem tracked_atJoin {S J : State σ} (wS : S.WellFormed = true) (wJ : J.WellFormed = true)
    (sub : ∀ n ∈ S.nodes, n ∈ J.nodes) (formal : ∀ r, J.formal? r = S.formal? r)
    {j : String} (fresh : S.namesJoin j = false) (i : Nat) {v : SValuation} (a : ArrivalAt σ)
    {x : String} (has : S.has x = true) {A : Place → σ.Ty → Prop}
    (roots : ∀ tg h ty, contentIn (evalAll σ v S) x = some h → targetAt σ S v a.store tg h ty = true →
      ∀ k b, S.rootVer tg.root = some k → S.tyOf k = some b → ∃ k', J.rootVer tg.root = some k' ∧ J.tyOf k' = some b)
    (was : Tracked σ S v a.store A x) : Tracked σ J (v.atJoin S a j i) a.store A x := by
  intro h t ty content typed ref known
  have keeps := Identities.keeps_atJoin fresh v a i
  rw [content_kept wS wJ sub keeps has] at content
  rw [tyOf_cases wS wJ sub (.inl has)] at typed
  rw [known_in wS wJ sub has] at known
  obtain ⟨tg, one, settled⟩ := was h t ty content typed ref known
  have ok := targetsOf_ok (wellFormed_iff.1 wS) S.nodes.length x
  have mem : tg ∈ S.targetsOf S.nodes.length x :=
    (List.mem_filter.1 (show tg ∈ (S.targetsOf S.nodes.length x).filter (RefTarget.selected v (evalAll σ v S))
      by rw [one]; exact List.mem_cons_self)).1
  have alike := target_alike wS wS wJ (fun _ h => h) sub (fun _ => rfl) formal keeps (ok tg mem)
    (fun _ => rfl) (roots tg h ty content settled.at_) settled.at_
  refine ⟨tg, ?_, settled_move alike settled⟩
  rw [targets_in wS wJ sub has]
  refine Eq.trans (List.filter_congr fun u hu => ?_) one
  have cond : (v.atJoin S a j i).holds u.cond = v.holds u.cond :=
    holds_retook v j (some i) u.cond (target_unnamed fresh _ _ _ hu)
  unfold RefTarget.selected
  rw [cond]
  cases choice : u.choice with
  | none => rfl
  | some c =>
    have named : S.has c = true := choice_has (ok u hu) c (by rw [choice]; exact List.mem_cons_self)
    change (_ && (contentIn (evalAll σ (v.atJoin S a j i) J) c).isSome) =
      (_ && (contentIn (evalAll σ v S) c).isSome)
    rw [content_kept wS wJ sub keeps named]

/-- The new condition distinguishes inputs but reads no part of the store. -/
theorem settled_cond {S : State σ} {v : SValuation} {s : Store} {A : Place → σ.Ty → Prop} {tg : RefTarget}
    {h : Held} {ty : σ.Ty} (was : Settled σ S v s A tg h ty) (c : Cond) :
    Settled σ S v s A { tg with cond := c } h ty :=
  ⟨was.at_, was.places, was.word, was.base, was.source,
    ⟨was.fixed.proj, was.fixed.proper, was.fixed.apart, was.fixed.source, was.fixed.slots, was.fixed.sunk⟩⟩

open JoinStages JoinCovered

/-- A join either uses the root's old version directly or puts its
name at the input taken in the new version's list. -/
theorem join_input {j : String} {fork : State σ} {inputs : List (State σ)} {i k : Nat} {S first J : State σ}
    {v : SValuation} (take : Take j fork inputs i k S first J v) {rv : String × String} (mem : rv ∈ J.roots) :
    ∃ y, S.rootVer rv.1 = some y ∧ J.tyOf rv.2 = J.tyOf y ∧
      (rv.2 = y ∨ (rv.2 = joinedVer j rv.1 ∧ ∃ (ins : List String) (ty : σ.Ty), ins[i]? = some y ∧
        (⟨rv.2, .ver (.joined j ins), ty⟩ : SNode σ) ∈ J.nodes)) := by
  rw [take.grows.roots] at mem
  rcases joinVersions_roots j inputs _ _ take.baseHas rv mem with ⟨q, hq, rfl⟩ | ⟨hm, no⟩
  · obtain ⟨y, from_⟩ := take.rootJoined q hq
    obtain ⟨ty, typed⟩ := tyOf_of_has (take.baseHas q hq)
    have node := joinVersions_nodes j inputs _ _ take.baseHas (fun q' _ => take.baseNew q'.1)
      take.rootsOnce q hq ty typed
    refine ⟨y, from_.root, from_.type, .inr ⟨rfl, _, ty, ?_, take.grows.nodes.subset node⟩⟩
    rw [List.getElem?_map, take.input]
    simp [from_.root]
  · refine ⟨rv.2, ?_, rfl, .inl rfl⟩
    cases all : (liveInputs σ inputs).all fun (_, s) => s.rootVer rv.1 == some rv.2 with
    | true => exact beq_iff_eq.1 (List.all_eq_true.1 all (i, S) take.taken)
    | false =>
      have joined : rv ∈ joinedRoots (liveInputs σ inputs) first :=
        List.mem_filter.2 ⟨hm, by show (!_) = true; rw [all]; rfl⟩
      exact absurd rfl (no rv joined)

/-- All the data of the reference are inherited together from the input
taken, including the slots of a slice of a saved range. -/
theorem tracked_joined {J : State σ} (wf : J.WellFormed = true) {v : SValuation} {j x y : String}
    {ins : List String} {i : Nat} {t : σ.Ty} (took : v.took j = some i) (input : ins[i]? = some y)
    (node : (⟨x, .ver (.joined j ins), t⟩ : SNode σ) ∈ J.nodes) (types : J.tyOf x = J.tyOf y)
    {s : Store} {A : Place → σ.Ty → Prop} (was : Tracked σ J v s A y) : Tracked σ J v s A x := by
  intro h tx ty content typed ref known
  obtain ⟨hy, active⟩ := joined_selected wf node input took (evalAll σ v J) known
  have same : contentIn (evalAll σ v J) x = contentIn (evalAll σ v J) y :=
    (node_content wf v node).trans (joined_content J v (evalAll σ v J) x t took input)
  obtain ⟨tg, one, settled⟩ := was h tx ty (same.symm.trans content) (types.symm.trans typed) ref hy
  refine ⟨_, ?_, settled_cond settled (⟨j, i⟩ :: tg.cond)⟩
  rw [active, one]
  rfl

end Kernel.DescribeProof.HeldReferences
