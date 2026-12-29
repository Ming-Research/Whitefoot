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
      simp only [List.lookup_cons, beq_self_eq_true, if_true, Option.some.injEq] at found
      subst i
      simp
    · simp only [List.map_cons, List.lookup_cons, beq_eq_false_iff_ne.mpr h, Bool.false_eq_true, if_false] at found ⊢
      exact ih found

private theorem omitted {α : Type} (q : SPt) (xs : List (SPt × α)) :
    (xs.filter (·.1 != q)).lookup q = none := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨p, a⟩ := x
    by_cases h : q = p
    · subst p; simpa using ih
    · simp [h, Ne.symm h, ih]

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

      cases i <;> simp [SrcCode.without, base, found, List.zipIdx_map_fst]
    | cons x xs =>
      exact lookupEdit (fun p (a : Into (siteStateSetting src) SPt) => match a with
        | .header e acts h => .header e acts { h with invariants :=
            (h.invariants.zipIdx.filter fun v => !(x::xs).contains (p, v.2)).map (·.1) }
        | _ => a) found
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
    simp only [SoloMember.code, beq_eq_false_iff_ne.mpr later, Bool.false_eq_true, if_false]
    have edited := lookupEdit (fun t (a : Into (siteStateSetting src) SPt) => if t == q then .step e [] else a) found
    simpa only [q, beq_self_eq_true, if_true] using edited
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
    simpa only [q, beq_self_eq_true, if_true] using edited
  dsimp only
  rw [soloCode, List.foldl_append, List.foldl_cons, List.foldl_nil, nexts]
  exact ⟨layerLookup step, omitted q (soloCode prm src f outer).nexts⟩

#print axioms statementEntry
#print axioms iterationEntry

end Kernel.MemberEntry
