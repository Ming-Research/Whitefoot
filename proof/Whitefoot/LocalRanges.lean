import Whitefoot.SiteJudgesProof

/-!
# Lexical range instances at a local proof (PRF-1, PRF-2)

A declaration supplies the spelling and arity even when no unconditional
fact was saved. A saved fact supplies its own reads at their original
versions. Bind those values before deriving any of the certificate's steps.
-/

namespace Kernel

structure LocalScope where
  requirements : List Stated
  loops : List (SPos × List HeaderInvariant)

namespace LocalScope

variable {σ : StateSetting}

/-- The innermost enclosing loop comes first. A position without header
invariants contributes no names. -/
def atPoint (sp : SourceStateParams σ) (f : SourceFn) (p : SPos) : LocalScope :=
  { requirements := ((sp.entry f).map (·.contract.requires)).getD []
    loops := (enclosing p).map fun q => (q, sp.headerInvariants f q) }

def scope {rs : RelSetting} (l : LocalScope) (base : Scope rs) : Scope rs :=
  { base with requires := l.requirements, headers := l.loops.flatMap Prod.snd }

theorem scope_at (sp : SourceStateParams σ) (f : SourceFn) (p : SPos)
    (base : Scope σ.toRelSetting) {sig : EntrySig σ} (found : sp.entry f = some sig) :
    let sc := (atPoint sp f p).scope base
    sc.requires = sig.contract.requires ∧ sc.headers = (enclosing p).flatMap (sp.headerInvariants f) := by
  simp [scope, atPoint, found, List.flatMap_map, Function.comp_def]

/-- Index before filtering, as stateAtEntry and the header do. -/
def ranges (l : LocalScope) : List (RangeClause × String) :=
  (l.loops.flatMap fun (q, hs) => hs.zipIdx.filterMap fun
    | (.range c, k) => some (c, s!"L{q} invariant {k}")
    | _ => none) ++
  l.requirements.zipIdx.filterMap fun
    | (.range c, k) => some (c, s!"entry requirement {k}")
    | _ => none

def bindReads (l : LocalScope) (st : State σ) : State σ :=
  let xs := l.ranges.flatMap fun (c, key) => ((CertifiedAt.heldRange st c.name key).map (·.2)).getD []
  xs.eraseDups.foldl (init := st) fun s x => boundTo s (heldName x) x

/-- Find the declaration first. A missing fact for an inner declaration
does not expose an outer declaration of the same name. -/
def selected (l : LocalScope) (st : State σ) (name : String) : Option Fact := do
  let (_, key) ← l.ranges.find? (·.1.name == name)
  st.facts.find? fun g => g.id == key && g.plain && match g.stated with
    | .range c => c.name == name
    | _ => false

open LaunchRange

def held (l : LocalScope) (st : State σ) (c : RangeClause) (vals : List Term) : Option Stated := do
  let g ← l.selected st c.name
  guard (factPresent st g)
  let actual ← savedFact σ g
  (NamedFact.range actual).instanceAt? vals

/-- Keep the type lookup and its held instances from the enclosing reader. -/
def setting (l : LocalScope) {derive : State σ → Obligation → Bool}
    (base : CertSetting σ.toRelSetting (stateDerivation σ derive)) :
    CertSetting σ.toRelSetting (stateDerivation σ derive) :=
  { base with held := fun st fact vals => match fact with
    | .range c => l.held st c vals
    | _ => base.held st fact vals }

/-- The range case of HeldSound, under the same formation, frame and
operand conditions as a captured type range at a separation certificate. -/
theorem held_sound {l : LocalScope} {st : State σ} {f : RelFrame σ.toRelSetting}
    {c : RangeClause} {vals : List Term} {s : Stated}
    (laws : StateLaws σ) (ints : σ.toRelSetting.IntsHaveNoParts)
    (wf : st.WellFormed = true) (model : Models σ st f)
    (inputs : ∀ g, l.selected st c.name = some g →
      FactReads σ f g ∧ ReadMapProof.StatedShaped g.stated ∧
      ∀ actual, savedFact σ g = some actual → InstanceInputs σ f actual vals)
    (got : l.held st c vals = some s) : Holds σ.toRelSetting f s := by
  obtain ⟨w, hw⟩ := model
  unfold held at got
  obtain ⟨g, hg, got⟩ := Option.bind_eq_some_iff.mp got
  obtain ⟨reads, shape, form⟩ := inputs g hg
  cases hp : factPresent st g with
  | false => simp [hp] at got
  | true =>
    simp only [hp, guard_true, pure_bind] at got
    obtain ⟨actual, ha, got⟩ := Option.bind_eq_some_iff.mp got
    obtain ⟨⟨ctx, formed⟩, distinct, values⟩ := form actual ha
    have holds := saved_holds laws wf hw hp reads shape ha
    change (if vals.length == actual.binders.length then
      some (rangeInstance actual [] vals) else none) = some s at got
    split at got
    · rename_i count
      cases got
      exact formedRangeInstanceSound _ f ctx .localInvariant actual vals
        (by decide) formed ints distinct (eq_of_beq count) values holds
    · cases got

end LocalScope
end Kernel
