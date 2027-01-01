module

public import Whitefoot.DescribeProof.Expressions.LengthTransfers

/-! # The first installation needing a referent placement (#2272)

Split the actual prefix before the slice. An exchange of ordinary
bindings stays in the local prefix, including both of its writes.
At the first other block retain the arrival, its placements and the
remaining execution with the same valuation predicates.
-/

@[expose] public section

namespace Kernel.DescribeProof

open FormsProof _root_.Kernel.DescribeProof.Formed

namespace ProjectionStages

variable {σ : StateSetting} {xs : List (Act σ)}

inductive Special : List (Act σ) → Prop
  | exchange {as : List (Act σ)} {rd fuel name left right x}
      (made : exchangeActs rd fuel name left right = some (as, x))
      {act : Act σ} (mem : act ∈ as) (writes : act.writes = true)
      (other : ¬ LocalInstallation act) : Special as
  | openings {as : List (Act σ)} {sp rd tag items}
      (made : stateBinds sp rd tag items = some as) (nonempty : as ≠ []) : Special as

private theorem exchange_local {rd : ActReads σ} {fuel name left right x}
    (made : exchangeActs rd fuel name left right = some (xs, x))
    (writes : ∀ a ∈ xs, a.writes = true → LocalInstallation a) :
    ∀ a ∈ xs, LocalInstallation a := by
  unfold exchangeActs at made
  obtain ⟨⟨as, p⟩, first, made⟩ := Option.bind_eq_some_iff.1 made
  obtain ⟨⟨bs, q⟩, second, made⟩ := Option.bind_eq_some_iff.1 made
  obtain ⟨_, _, made⟩ := Option.bind_eq_some_iff.1 made
  obtain ⟨_, read1, made⟩ := Option.bind_eq_some_iff.1 made
  obtain ⟨_, read2, made⟩ := Option.bind_eq_some_iff.1 made
  obtain ⟨_, write1, made⟩ := Option.bind_eq_some_iff.1 made
  obtain ⟨_, write2, made⟩ := Option.bind_eq_some_iff.1 made
  cases made
  have write {z : PlaceAt} {v ver : String} {a : Act σ} (eq : z.writing v ver = some a) :
      a.writes = true := by
    unfold PlaceAt.writing at eq
    split at eq
    · cases eq; rfl
    · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp eq
      rfl
  intro a mem
  rcases List.mem_append.mp mem with front | tail
  · have ops := operand_walks rd fuel
    exact .operand (operand_append (ops.place _ _ _ first) (ops.place _ _ _ second) a front)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at tail
  rcases tail with rfl | rfl | rfl | rfl | rfl
  · exact .operand (reading_operand p _ _ read1)
  · exact .operand (reading_operand q _ _ read2)
  · exact writes _ mem (write write1)
  · exact writes _ mem (write write2)
  · exact .operand rfl

theorem Blocks.split_first (blocks : Blocks xs) :
    (∀ a ∈ xs, LocalInstallation a) ∨
    ∃ pre block tail, xs = pre ++ (block ++ tail) ∧
      (∀ a ∈ pre, LocalInstallation a) ∧ Special block ∧ Blocks tail := by
  have empty : ∀ a ∈ ([] : List (Act σ)), LocalInstallation a := fun _ mem => nomatch mem
  induction blocks with
  | ordinary steps => exact .inl steps
  | @exchange as rd fuel name left right x made =>
    by_cases h : ∀ a ∈ as, a.writes = true → LocalInstallation a
    · exact .inl (exchange_local made h)
    obtain ⟨a, bad⟩ := Classical.not_forall.mp h
    obtain ⟨mem, bad⟩ := Classical.not_forall.mp bad
    obtain ⟨writes, other⟩ := Classical.not_forall.mp bad
    exact .inr ⟨[], as, [], by simp, empty, .exchange made mem writes other, .ordinary empty⟩
  | @openings as sp rd tag items made =>
    by_cases nil : as = []
    · subst as; exact .inl empty
    exact .inr ⟨[], as, [], by simp, empty, .openings made nil, .ordinary empty⟩
  | @append as bs _ back ih jh =>
    rcases ih with front | ⟨pre, block, tail, eq, steps, hit, rest⟩
    · rcases jh with more | ⟨pre, block, tail, eq, steps, hit, rest⟩
      · exact .inl fun a mem => (List.mem_append.mp mem).elim (front a) (more a)
      · exact .inr ⟨as ++ pre, block, tail, by rw [eq, List.append_assoc],
          fun a mem => (List.mem_append.mp mem).elim (front a) (steps a), hit, rest⟩
    · exact .inr ⟨pre, block, tail ++ bs, by simp only [eq, List.append_assoc],
        steps, hit, .append rest back⟩

end ProjectionStages

theorem OperandPremises.projected_cut_cases {R : Reader} {src : SourceProgram}
    {m : Machine SourcePt} {past : List (Machine SourcePt)} {s : StrandId} {f : Frame SourcePt}
    {env : Env} {start : EntryStart} {received : start.Formed} {Q : Type} {E : Prop}
    {K : Walking (R.setting src) Q f.readAct E} {fn : SourceFn} {rd : ActReads (R.setting src)}
    {q : SPos} {written : Tree → Tree}
    (given : OperandPremises env start received m past s f K fn rd q written) (name : String)
    {S : State (R.setting src)} {cut : ArrivalAt (R.setting src)} {out : SValuation → Prop}
    {act : Act (R.setting src)} {later : List (Act (R.setting src))}
    (edge : Kernel.OnEdge R src m past s f (act :: later) S cut out)
    (slice : ProjectionStages.isSlice act = true)
    (admitted : ∃ v, out v ∧ CoversUnder (R.setting src) S cut v) :
    cut.store.root? (.binding f.readAct ("%" ++ name ++ " base")) = none ∨
    ∃ block tail T mid vals, ProjectionStages.Special block ∧ ProjectionStages.Blocks tail ∧
      Kernel.OnEdge R src m past s f ((block ++ tail) ++ act :: later) T mid vals ∧
      ActsTaken (R.setting src) T (block ++ tail) mid cut vals out ∧
      S = T.applyAll (block ++ tail) ∧ RootsPlaced R src m past s f mid ∧
      mid.store.root? (.binding f.readAct ("%" ++ name ++ " base")) = none := by
  obtain ⟨_, _, prem⟩ := given.premises
  obtain ⟨initial, entry, before, after, inputs, listed, rfl, origin, taken⟩ := edge
  rw [List.append_assoc, List.cons_append] at listed
  rcases (LengthEdges.before_slice prem.reads listed slice).split_first with steps |
    ⟨pre, block, tail, rfl, steps, hit, rest⟩
  · exact .inl (given.projected_after_local name listed origin taken steps admitted).2
  obtain ⟨mid, vals, front, back⟩ := taken_split pre taken
  rw [State.applyAll_append] at admitted ⊢
  rw [List.append_assoc pre] at listed
  have kept := given.projected_after_local name listed origin front steps (acts_back back admitted).1
  refine .inr ⟨block, tail, initial.applyAll pre, mid, vals, hit, rest, ?_, back, rfl, kept⟩
  exact ⟨initial, entry, pre, after, inputs, by simpa only [List.append_assoc, List.cons_append] using listed,
    rfl, origin, front⟩

end Kernel.DescribeProof
