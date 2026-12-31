module

public import Whitefoot.DescribeProof.ReferentVersions.OverlayPaths
public import Whitefoot.DescribeProof.ReferentVersions.HeaderContributions
public import Whitefoot.DescribeProof.ReferentVersions.ArgumentFields

/-! # The declared path of a contributed header write (#2263)

A write of the function's body that a header lists has a region of the
declaration whose static steps begin the listed place. The row entry
selected for that region ends at a path of fields and payloads above the
place, or names a measure.
-/

@[expose] public section


namespace Kernel.ReferentVersions

open StateProof DescribeProof

private theorem code_prefix (word : Option String) : ∀ (P Q : SPath),
    P.map SStep.code <+: Q.map SStep.code ++ word.toList.map RStep.measure → P <+: Q
  | [], _, _ => List.nil_prefix
  | s :: P, [], pre => by
    cases word with
    | none => cases List.prefix_nil.mp pre
    | some m =>
      have eq := (List.cons_prefix_cons.mp pre).1
      cases s <;> cases eq
  | s :: P, t :: Q, pre => by
    obtain ⟨head, tail⟩ := List.cons_prefix_cons.mp pre
    have same : s = t := by cases s <;> cases t <;> cases head <;> rfl
    exact List.cons_prefix_cons.mpr ⟨same, code_prefix word P Q tail⟩

private theorem initial_prefix : ∀ (P : SPath) (o : ObservationPath), (∀ x, SStep.index x ∉ P) →
    P.map placeStep <+: o → P.map SStep.code <+: initialSteps (o.map observedStep)
  | [], _, _, _ => List.nil_prefix
  | s :: P, [], _, pre => by cases List.prefix_nil.mp pre
  | s :: P, t :: o, static, pre => by
    obtain ⟨head, tail⟩ := List.cons_prefix_cons.mp pre
    subst head
    have more := initial_prefix P o (fun x h => static x (List.mem_cons_of_mem _ h)) tail
    cases s with
    | field f => exact List.cons_prefix_cons.mpr ⟨rfl, more⟩
    | payload v f => exact List.cons_prefix_cons.mpr ⟨rfl, more⟩
    | index x => exact absurd List.mem_cons_self (static x)

/-- The selected entry's own path is at or above the listed place. The
region may go on to a position or a window part, which the entry drops. -/
theorem PathAbove.of_region {σ : StateSetting} {ty : σ.Ty} {region : RowRegion} {steps : List RStep}
    {entry : List RowStep} {change : ChangedPlace}
    (cut : CutAt σ ty (region.region fun _ => none) entry) (fields : ∀ i, RowStep.measure i ∉ entry)
    (written : writtenAs region steps = true)
    (pre : staticSteps steps <+: change.known.map SStep.code ++ change.word.toList.map RStep.measure) :
    ∃ P, PathAbove P change ∧ Lands σ ty P (entry.map RowStep.part) := by
  obtain ⟨P, static, front, lands⟩ := cut.lands fields
  have first := initial_prefix P _ static front
  rw [region_steps written] at first
  exact ⟨P, ⟨static, code_prefix change.word P change.known (first.trans pre)⟩, lands⟩

namespace HeaderOrigins

variable {R : Reader} {w : Witness R} {permits : HostPermits} {src : SourceProgram}
    {env : Env} {start : EntryStart} {received : start.Formed} {g : SourceFn}
    {body : Body R.BodyTy} {q e : SPt} {acts : List (Act (R.setting src))}
    {h : HeaderInfo} {st : State (R.setting src)} {r ver : String} {d : FormalReads}
    {change : ChangedPlace} {ty : (R.setting src).Ty} {store : Store} {p : Place}
    {base : Place} {keys : List Place}

/-- From a contributed write to the entry of the ownership row for it. The
remaining case is an entry that names only a measure, and gives no typed cut. -/
theorem Contributes.declared (source : Contributes R w src g body d change)
    (row : FnRow R w src g body) (H : StaticPremises w permits src env start received)
    (hg : g ∈ (R.source src).fns) (name : e.fn = g.name)
    (into : SymCode.into (R.symbolic src) q = .header e acts h)
    (entry : R.stateAt src e = some st) (formal : (st.applyAll acts).formal? r = some d)
    (root : (st.applyAll acts).rootVer r = some ver) (type : (st.applyAll acts).tyOf ver = some ty)
    (held : captureTyped (R.setting src) ty d.mode store p (.ref base keys) = true) :
    ∃ b ∈ body.row, b.cat = .writes ∧ b.path.param = d.parameter ∧
      ((∃ P, PathAbove P change ∧ Lands (R.setting src) ty P b.path.below) ∨
        ∃ i, RowStep.measure i ∈ b.path.steps) := by
  obtain ⟨region, mem, steps, written, pre⟩ := source.region row H hg name into entry formal
  have listed := (header_formal H hg name into entry formal).1
  obtain ⟨b, member, write, param, selected, _⟩ :=
    row.selected_static H hg listed name r d ver ty formal root type region mem store p _ held (fun _ => none)
  refine ⟨b, member, write, param, ?_⟩
  by_cases measured : ∃ i, RowStep.measure i ∈ b.path.steps
  · exact .inr measured
  have cut : CutAt (R.setting src) ty (region.region fun _ => none) b.path.steps := selected
  exact .inl (PathAbove.of_region cut (fun i hi => measured ⟨i, hi⟩) written pre)

end HeaderOrigins

end Kernel.ReferentVersions
