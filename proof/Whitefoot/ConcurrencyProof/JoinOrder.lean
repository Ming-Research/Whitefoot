import Whitefoot.ConcurrencyLemmas

/-! # Ordered child segments and the protected storage comparison (#1131)

`MemberJoinOrder` follows from six statements of `ConcurrencyLemmas.lean`:
the launch correspondence (`MemberJoinStart`, #1159), the effect of a step
on each path (`MemberJoinPaths`, #1160), the ordinary and object inputs of
each later child (`MemberJoinInputs`, #1161; `MemberJoinObjects`, #1162),
the replay in entry order (`MemberJoinSegments`, #1163) and the ordinary
storage after it (`MemberJoinStorage`, #1164), which also reads where the
children's isolated returns lie and that their views cover them
(`MemberChildSources`, #1595) and that siblings' returns leave each other's
inputs alone (`MemberJoinSiblingsApart`, #1598). The inputs compare each cut
with the actual launch and the child's isolated return from it; the replay
moves them to the varied start. The protected comparison splits on
`OrdinaryRoot` at the one completed prefix the replay gives.
-/

namespace Kernel

section
variable {C P : Type} [Code C P] {c : C} {env : Env} {T : Place → Owned → Prop} {m : Machine P}
  {y : StrandId} {st : Strand P} {b : MemberSite P}

/-- One more segment after a sequence of segments. -/
theorem JoinSegments.snoc {zs : List StrandId} {a q out : Machine P} {z : StrandId}
    (segments : JoinSegments c env T m y st b zs a q)
    (path : StepsAlone c env.solo y (fun x => z <+: x.originOf y) q out)
    (link : ∀ (i : Nat) (cl : Cell), b.cells[i]? = some cl →
      let p := st.reached cl.cell
      cl.family.Leaves (T cl.cell) cl.family.initialCopy (q.store.get? p)
        (m.store.get? (copyPlace (z, 0) i)) (out.store.get? p)) :
    JoinSegments c env T m y st b (zs ++ [z]) a out := by
  revert path link
  induction segments with
  | nil q₀ =>
    intro path link
    exact .cons z [] q₀ out out path link (.nil out)
  | cons z' zs' q' out' u' step link' _ ih =>
    intro path link
    exact .cons z' (zs' ++ [z]) q' out' out step link' (ih path link)

/-- The replayed children of a prefix form one sequence of segments from
the isolated launch, the same boundaries for every cell. -/
theorem JoinPrefix.segments {ids done rest : List StrandId} {after q : Machine P}
    (pre : JoinPrefix c env T m st b ids after done rest q) (hy : b.starter.id = y) :
    JoinSegments c env T m y st b done after q := by
  subst hy
  induction pre with
  | launch => exact .nil after
  | extend _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ replayed links ih =>
    exact ih.snoc replayed.path links

end

/-- #1131. The six parts give the ordered replay. -/
theorem memberJoinOrder_of (begun : MemberJoinStart) (paths : MemberJoinPaths)
    (inputs : MemberJoinInputs) (objects : MemberJoinObjects) (segments : MemberJoinSegments)
    (storage : MemberJoinStorage) (sources : MemberChildSources)
    (apart : MemberJoinSiblingsApart) : MemberJoinOrder := by
  intro replay C P Q _ c env J V den T m facts y k st b ids n start after next t ready paused
    launch launched available step reduced
  have ctx : JoinOrderInputs c env J V den T m y k st b ids n start after next t :=
    ⟨facts, ready, paused, launch, launched, available, step, reduced⟩
  have started := begun C P Q c env J V den T m y k st b ids n start after next t ctx
  have ordinary := inputs begun paths C P Q c env J V den T m y k st b ids n start after next t ctx
  have object := objects begun paths C P Q c env J V den T m y k st b ids n start after next t ctx
  obtain ⟨u, whole, counts, s, present, control⟩ :=
    segments replay begun paths C P Q c env J V den T m y k st b ids n start after next t ctx
      (fun done z rest q pre child key u position =>
        ⟨ordinary done z rest q pre child key u position,
          object.1 done z rest q pre child key u position
            (ordinary done z rest q pre child key u position)⟩)
  refine ⟨u, fun i cl hi => (started.initial i cl hi).1, whole.segments paused.id, counts,
    s, present, control, ?_⟩
  intro targets p kept outside
  rcases Classical.em (OrdinaryRoot p.root) with ord | ord
  · exact storage begun paths sources apart C P Q c env J V den T m y k st b ids n start after
      next t ctx u whole s present control targets p ord kept outside
  · exact object.2 u whole s present control targets p ord kept outside

end Kernel
