import Whitefoot.SiteStates

namespace Kernel.MemberEntry

private theorem lookupEdit {α : Type} (edit : SPt → α → α)
    {xs : List (SPt × α)} {q : SPt} {i : α} (found : xs.lookup q = some i) :
    (xs.map fun (p, a) => (p, edit p a)).lookup q = some (edit q i) := by
  induction xs with
  | nil => cases found
  | cons x xs ih =>
    obtain ⟨p, a⟩ := x
    by_cases h : q = p
    · subst p
      simp only [List.lookup_cons, beq_self_eq_true, Option.some.injEq] at found
      subst i
      simp
    · simp only [List.map_cons, List.lookup_cons, beq_eq_false_iff_ne.mpr h] at found ⊢
      exact ih found

private theorem omitted {α : Type} (q : SPt) (xs : List (SPt × α)) :
    (xs.filter (·.1 != q)).lookup q = none := by
  simp
  intro a _ _ ne
  exact Ne.symm ne

variable {src : Source} {fn : String} {c : SrcCode (siteStateSetting src)} {m : SoloMember}

/-- Keep the original invariant indices at this layer. A later layer
numbers its survivors again. -/
theorem layerLookup {q : SPt} {i : Into (siteStateSetting src) SPt}
    (found : (m.code fn c).table.lookup q = some i) :
    let base := m.code fn c
    let dropped := match innerInvariants fn m base with
      | 0 => []
      | n => undrawn src fn m base (n+1) []
    (enterAlone src fn c m).table.lookup q = some (match i with
      | .header e acts h => .header e acts { h with invariants :=
          (h.invariants.zipIdx.filter fun x => !dropped.contains (q, x.2)).map (·.1) }
      | _ => i) := by
  let base := m.code fn c
  have without (lost : List (SPt × Nat)) :
      (base.without lost).table.lookup q = some (match i with
        | .header e acts h => .header e acts { h with invariants :=
            (h.invariants.zipIdx.filter fun x => !lost.contains (q, x.2)).map (·.1) }
        | _ => i) := by
    cases lost with
    | nil =>
      cases i <;> simp [SrcCode.without, base, found]
      have keep (l : List (HeaderInvariant × Nat)) : l.filter (fun _ => true) = l := by
        induction l <;> simp_all only [List.filter_cons, List.filter_nil, ite_true]
      rw [keep, List.zipIdx_map_fst]
    | cons x xs =>
      have edited := lookupEdit (fun p (a : Into (siteStateSetting src) SPt) => match a with
        | .header e acts h => .header e acts { h with invariants :=
            (h.invariants.zipIdx.filter fun v => !(x::xs).contains (p, v.2)).map (·.1) }
        | _ => a) found
      cases i <;> refine Eq.trans ?_ edited <;> apply congrArg (List.lookup q) <;>
        apply List.map_congr_left <;> rintro ⟨_, a⟩ _ <;> cases a <;> rfl
  dsimp only
  unfold enterAlone
  dsimp only
  cases innerInvariants fn m (m.code fn c) with
  | zero => exact without []
  | succ n => exact without _

private theorem nexts :
    (enterAlone src fn c m).nexts = (m.code fn c).nexts := by
  unfold enterAlone
  dsimp only
  split
  · rfl
  · unfold SrcCode.without
    split <;> rfl

variable {prm : RowParams} {f : SourceFn} {outer : List SoloMember} {p first : SPos}

theorem statementEntry {i : Into (siteStateSetting src) SPt} (later : first ≠ p)
    (found : (soloCode prm src f outer).table.lookup { fn := f.name, pos := p } = some i) :
    (soloCode prm src f (outer ++ [.statement first p])).table.lookup { fn := f.name, pos := p } =
      some (.step { fn := f.name, pos := first } []) := by
  let q : SPt := { fn := f.name, pos := p }
  let e : SPt := { fn := f.name, pos := first }
  have step : ((SoloMember.statement first p).code f.name (soloCode prm src f outer)).table.lookup q =
      some (.step e []) := by
    simp only [SoloMember.code, beq_eq_false_iff_ne.mpr later, Bool.false_eq_true, ite_false]
    have edited := lookupEdit (fun t (a : Into (siteStateSetting src) SPt) => if t == q then .step e [] else a) found
    simpa only [q, beq_self_eq_true, ite_true] using edited
  rw [soloCode, List.foldl_append, List.foldl_cons, List.foldl_nil]
  exact layerLookup step

theorem iterationEntry {e : SPt} {acts : List (Act (siteStateSetting src))} {h : HeaderInfo}
    (found : (soloCode prm src f outer).table.lookup { fn := f.name, pos := p, tag := "header" } =
      some (.header e acts h)) :
    let c := soloCode prm src f (outer ++ [.iteration p])
    let q : SPt := { fn := f.name, pos := p, tag := "header" }
    c.table.lookup q = some (.header e acts { h with writes := [], summaries := [], invariants := [] }) ∧
      c.nexts.lookup q = none := by
  let q : SPt := { fn := f.name, pos := p, tag := "header" }
  have step : ((SoloMember.iteration p).code f.name (soloCode prm src f outer)).table.lookup q =
      some (.header e acts { h with writes := [], summaries := [], invariants := [] }) := by
    have edited := lookupEdit (fun t (a : Into (siteStateSetting src) SPt) => match a with
      | .header x ys z => if t == q then .header x ys { z with writes := [], summaries := [], invariants := [] }
          else a
      | _ => a) found
    simp only [SoloMember.code]
    simp only [q, beq_self_eq_true, ite_true] at edited
    refine Eq.trans ?_ edited
    apply congrArg (List.lookup q)
    apply List.map_congr_left
    rintro ⟨x, i⟩ _
    cases i <;> rfl
  dsimp only
  rw [soloCode, List.foldl_append, List.foldl_cons, List.foldl_nil, nexts]
  exact ⟨layerLookup step, omitted q (soloCode prm src f outer).nexts⟩

#print axioms statementEntry
#print axioms iterationEntry

end Kernel.MemberEntry

namespace Kernel.MemberEntry

/-- A point selected after the last enterAlone uses the products of
that very code. Aliases and joins participate in the lookup too. -/
theorem scaledHistory {src : Source} {code : SrcCode (siteStateSetting src)}
    {st : State (siteStateSetting src)} {place : PlaceKind} {n : Nat}
    {goal : Stated} {steps : List ProofUse}
    (scaled : steps.any (fun | .scaled .. => true | _ => false) = true)
    (derived : siteDerivationFor src code st (.holds place n goal (some steps)) = true) :
    (∃ made, (productHistory st, made) ∈ (siteProducts src code).get) ∧
    ∀ made, (productHistory st, made) ∈ (siteProducts src code).get →
      derivesWith src made st (.holds place n goal (some steps)) = true := by
  let obligation := Obligation.holds place n goal (some steps)
  let paths := (siteProducts src code).get.filter fun x => x.1 == productHistory st
  change (if steps.any (fun | .scaled .. => true | _ => false) then
    !paths.isEmpty && paths.all (fun x => derivesWith src x.2 st obligation)
    else siteDerives src st obligation) = true at derived
  split at derived
  case isFalse absent => exact False.elim (absent scaled)
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at derived
  obtain ⟨nonempty,all⟩ := derived
  constructor
  · obtain ⟨⟨key,made⟩,mem⟩ := List.exists_mem_of_ne_nil _ nonempty
    obtain ⟨listed,same⟩ := List.mem_filter.mp mem
    have eq : key = productHistory st := beq_iff_eq.mp same
    subst key
    exact ⟨made, listed⟩
  · intro made listed
    exact List.all_eq_true.mp all (productHistory st,made) (List.mem_filter.mpr ⟨listed,beq_self_eq_true _⟩)

#print axioms scaledHistory

end Kernel.MemberEntry
