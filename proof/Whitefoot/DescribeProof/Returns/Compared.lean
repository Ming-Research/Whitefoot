import Whitefoot.DescribeProof.EntryArrivals

/-!
# Comparing a call in the store in which its arguments were evaluated

The comparison reads through the arguments twice. An effect or a clause
uses the captured contents, and the terms that select positions are
evaluated in an entry frame with the arguments and the named constants.
Neither evaluation reads the callee's newly allocated bindings.
-/

namespace Kernel.DescribeProof.Returns

open StateProof

variable {σ : StateSetting} {s t : Store} {params : List (RootEntry σ.toRelSetting)}

private theorem frozen_same (st : State σ) (d : FormalReads)
    (held : ∀ e ∈ params, StoresAlike.HeldAgree s t e.held)
    (constants : ∀ x ty k, σ.constant x = some (ty, k) →
      s.get? ⟨.constant x, []⟩ = t.get? ⟨.constant x, []⟩) :
    let memo := params.map fun e => (entryVerName e.name, some e.held)
    frozenIndex st s memo d = frozenIndex st t memo d := by
  intro memo
  let τ : RelSetting := { σ.toRelSetting with History := Unit, refValid := fun _ _ => true }
  let roots : List (RootEntry τ) := d.params.filterMap fun x =>
    match st.tyOf (entryVerName x), contentIn memo (entryVerName x) with
    | some ty, some h => some { name := x, root := .binding ([], 0) x, held := h, ty }
    | _, _ => none
  let f : RelFrame τ := { entry := s, now := s, history := (), roots }
  have same : StoresAlike.Agree f s t := by
    refine ⟨?_, constants⟩
    intro e he
    obtain ⟨x, _, found⟩ := List.mem_filterMap.mp (show e ∈ roots from he)
    split at found <;> try contradiction
    rename_i ty h _ content
    obtain rfl := Option.some.inj found
    have lookup : memo.lookup (entryVerName x) = some (some h) := by
      unfold contentIn at content
      cases eq : memo.lookup (entryVerName x) with
      | none => rw [eq] at content; cases content
      | some w => exact congrArg some (show w = some h by rwa [eq] at content)
    obtain ⟨arg, mem, eq⟩ := List.mem_map.mp (show (_, _) ∈ memo from RelSubst.mem_of_lookup lookup)
    have value : arg.held = h := Option.some.inj (congrArg Prod.snd eq)
    exact value ▸ held arg mem
  funext term
  exact StoresAlike.evalInt_agree same term

theorem comparison_same (sig : EntrySig σ)
    (held : ∀ e ∈ params, StoresAlike.HeldAgree s t e.held)
    (constants : ∀ x ty k, σ.constant x = some (ty, k) →
      s.get? ⟨.constant x, []⟩ = t.get? ⟨.constant x, []⟩) :
    comparisonParts σ sig s params = comparisonParts σ sig t params := by
  unfold comparisonParts
  dsimp only
  congr 1
  apply listMapM_congr
  rintro ⟨r, d⟩ _
  dsimp only
  rw [frozen_same (entryRoots σ sig) d held constants]
  cases found : params.find? (fun e => e.name == d.parameter) with
  | none => rfl
  | some e =>
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [captureContents_agree e.held (held e (List.mem_of_find?_eq_some found))]

/-- The calling row may have taken a result destination. Each reference
passed still sees exactly what the argument arrival recorded. -/
theorem comparison_at_call {R : Reader} {src : SourceProgram} {st : State (R.setting src)}
    {before : List (Act (R.setting src))} {info : CallInfo (R.setting src)}
    {a a1 : ArrivalAt (R.setting src)} {inputs values : SValuation → Prop}
    {store : Store} {passed : List (String × Held)} {params : List (RootEntry (R.setting src).toRelSetting)}
    {v : SValuation} (sig : EntrySig (R.setting src))
    (gives : ArgumentsPassed R src st before info a inputs store passed a1 values)
    (hv : values v) (cov : CoversUnder (R.setting src) (st.applyAll before) a1 v)
    (args : ReturnArgs (R.setting src) (st.applyAll before) info v params)
    (constants : ∀ x ty k, (R.setting src).constant x = some (ty, k) →
      a1.store.get? ⟨.constant x, []⟩ = store.get? ⟨.constant x, []⟩) :
    comparedApart (R.setting src) sig a1.store params = comparedApart (R.setting src) sig store params := by
  have held : ∀ e ∈ params, StoresAlike.HeldAgree a1.store store e.held := by
    intro e he
    rcases (args.2.2 e he).2 with ⟨_, _, _, own, _⟩ | ⟨r, ty, ref, content, tp, refers, _⟩
    · rw [own]
      intro q hq
      cases hq
    · exact (gives.references v hv cov e.name r e.held e.ty ty ref content tp refers).2.2
  unfold comparedApart
  rw [comparison_same sig held constants]

end Kernel.DescribeProof.Returns
