module

public import Whitefoot.SiteJudges
public import Whitefoot.SiteTypesProof
public import Whitefoot.SiteHeldProof
public import Whitefoot.SourceHandles

/-! # What a named step of a source certificate reads -/

@[expose] public section


namespace Kernel

/-- The checked set contains the root and is closed under the steps of
TypeReaches. This is the type condition on an answer about a resolved
aggregate. The connection to an actual write still needs the store and
coverage premises of SourceHandles. -/
theorem SiteTypes.sharedFree_sound (d : SiteTypes) (t : Ty) (ok : d.sharedFree t = true) :
    ¬ d.cellsOf.cells.HoldsShared t := by
  obtain ⟨ts, _, checks⟩ := (Option.any_eq_true _ _).mp ok
  obtain ⟨root, all⟩ := Bool.and_eq_true_iff.mp checks
  have found : ∀ u : Ty, (ts.any fun v => (MT.owned v).same (.owned u)) = true → u ∈ ts := by
    intro u hu
    obtain ⟨v, hv, same⟩ := List.any_eq_true.mp hu
    have eq : v = u := MT.owned.inj ((MT.same_iff _ _).mp same)
    exact eq ▸ hv
  rintro ⟨u, reach, state⟩
  have mem : ∀ a b, TypeReaches d.cellsOf.cells a b → a ∈ ts → b ∈ ts := by
    intro a b path
    induction path with
    | refl => exact id
    | @step a v b handle child _ ih =>
      intro ha
      have next := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp all a ha)).2
      apply ih
      apply found
      apply List.all_eq_true.mp next v
      simpa only [SiteTypes.below, handle, Bool.false_eq_true, ite_false] using child
  have entry := List.all_eq_true.mp all u (mem t u reach (found t root))
  have absent := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp entry).1).2
  have noState := Option.isNone_iff_eq_none.mp absent
  rw [noState] at state
  cases state

namespace LaunchRange

variable {σ : StateSetting}

def RangeInputs (st : State σ) (f : RelFrame σ.toRelSetting) (v : Term) (args : List Term)
    (h : LaunchRange) : Prop :=
  BoundReads σ f h ∧ ReadMapProof.StatedShaped h.fact.stated ∧
    ∀ subs actual, h.indices st v = some subs → h.savedRange σ = some actual →
      InstanceInputs σ f actual (subs ++ args)

/-- Only the first successful candidate supplies the instance. -/
def SelectedInputs (st : State σ) (f : RelFrame σ.toRelSetting) (v : Term) (args : List Term)
    (hs : List LaunchRange) (pick : LaunchRange → Option Stated) : Prop :=
  ∀ h, hs.find? (fun a => (pick a).isSome) = some h → RangeInputs st f v args h

theorem selected {hs : List LaunchRange} {pick : LaunchRange → Option Stated} {s : Stated}
    (ok : hs.findSome? pick = some s) :
    ∃ h, hs.find? (fun a => (pick a).isSome) = some h ∧ pick h = some s := by
  induction hs with
  | nil => cases ok
  | cons a hs ih =>
    cases ha : pick a with
    | none =>
      simp [List.findSome?, ha] at ok
      obtain ⟨h, hit, eq⟩ := ih ok
      exact ⟨h, by simpa [List.find?, ha] using hit, eq⟩
    | some v =>
      simp [List.findSome?, ha] at ok
      exact ⟨a, by simp [List.find?, ha], by rw [ha, ok]⟩

end LaunchRange

namespace CertifiedAt

variable {src : Source} (l : CertifiedAt) (r : SoloReads src) {prm : RowParams}

/-- Lookup uses the declaration table instantiated at the first term.
The list of carried facts and the current versions are irrelevant here. -/
theorem typeLookup_at {t : Ty} {v : Term} {tbl : InvariantTable}
    (table : (SiteTypes.read src).table = some tbl)
    (ty : typeOf (siteStateSetting src).toRelSetting ((l.scope prm src).ctx.rootTy .localInvariant []) v =
      some (MT.owned t)) (name : String) (args : List Term) :
    typeLookup (l.settingWith prm src r) (l.scope prm src) name (v :: args) =
      ((tbl.at t).map (·.measures (SiteTypes.read src).base (MT.owned t))).findSome? (declaredNamed name) := by
  simp only [typeLookup, ty, settingWith, SiteTypes.declared, table]

/-- A type hit does not mask a lexical hit, even with a bad arity. -/
theorem collision {name : String} {args : List Term} {a b : NamedFact}
    (lexical : lexicalLookup (l.scope prm src) name = some a)
    (typed : typeLookup (l.settingWith prm src r) (l.scope prm src) name args = some b) :
    lookupNamed (l.settingWith prm src r) (l.scope prm src) name args =
      .error { name, found := [.lexical, .type], takes := none } := by
  simp only [lookupNamed, lexical, typed]

/-- A failed formation remains a failure. Filtering active instances
retains the original indices and the distinction between an instance and its template. -/
theorem judge_formation {R : SoloReader src}
    {j : StepJudge} (got : l.judge prm src R = some j) :
    j.written = (!prm.concrete l.f.name) ∧ ∃ reader st, R (l.pair.key false) = some reader ∧
      l.stateWith prm src reader = some st ∧ ∀ steps,
        j.form steps = (formSteps (l.settingWith prm src reader) (l.scope prm src) steps).map
          (fun ss => ss.filter fun s => !inactiveStep src (SiteTypes.read src) (l.scope prm src) s) := by
  unfold judge at got
  obtain ⟨reader, hr, got⟩ := Option.bind_eq_some_iff.mp got
  obtain ⟨st, hs, got⟩ := Option.bind_eq_some_iff.mp got
  cases got
  refine ⟨?_, reader, st, hr, hs, fun _ => rfl⟩
  change (l.scope prm src).concrete.isNone = _
  simp only [scope]
  cases prm.concrete l.f.name <;> rfl

/-- Both the step state and each access comparison pass through this
check after merging. Every captured read must still have its version. -/
theorem named_present {hs : List LaunchRange} {products : List (String × List (String × Bool))}
    {binder : String} {before after : State (siteStateSetting src)}
    (got : l.named prm src hs products binder before = some after) :
    ∀ h ∈ hs, h.present after = true := by
  unfold named at got
  obtain ⟨⟨a, b⟩, _, got⟩ := Option.bind_eq_some_iff.mp got
  obtain ⟨ty, _, got⟩ := Option.bind_eq_some_iff.mp got
  try dsimp only at got
  split at got
  · rename_i all
    cases got
    exact List.all_eq_true.mp all
  · cases got

def CapturedInputs (prm : RowParams) (st : State (siteStateSetting src))
    (f : RelFrame (siteStateSetting src).toRelSetting) (b : String) (c : RangeClause)
    (v : Term) (args : List Term) : Prop :=
  ∀ t, typeOf (siteStateSetting src).toRelSetting ((l.scope prm src).ctx.rootTy .localInvariant []) v = some t →
    ∀ hs, r.captured.get = some hs →
      LaunchRange.SelectedInputs st f v args hs (fun h => h.instanceOf st t b c v args)

/-- Specialization to the actual site's held reader. Only the shape,
binding and formation premises of the selected launch ranges are needed,
in addition to the ordinary L8 model of the consuming state. -/
theorem held_selected {st : State (siteStateSetting src)}
    {f : RelFrame (siteStateSetting src).toRelSetting} {w : SValuation}
    {b : String} {c : RangeClause} {v : Term} {args : List Term} {s : Stated}
    (laws : StateLaws (siteStateSetting src)) (ints : (siteStateSetting src).toRelSetting.IntsHaveNoParts)
    (wf : st.WellFormed = true) (model : ModelsUnder (siteStateSetting src) st f w)
    (premises : l.CapturedInputs r prm st f b c v args)
    (got : (l.settingWith prm src r).held st (.typeRange b c) (v :: args) = some s) :
    Holds (siteStateSetting src).toRelSetting f s := by
  simp only [settingWith] at got
  obtain ⟨t, ty, got⟩ := Option.bind_eq_some_iff.mp got
  obtain ⟨hs, launch, got⟩ := Option.bind_eq_some_iff.mp got
  obtain ⟨h, mem, selected⟩ := LaunchRange.selected got
  obtain ⟨reads, shape, inputs⟩ := premises t ty hs launch h mem
  exact LaunchRange.instance_holds laws ints wf model reads shape inputs selected

theorem held_type_range {st : State (siteStateSetting src)}
    {f : RelFrame (siteStateSetting src).toRelSetting} {w : SValuation}
    {b : String} {c : RangeClause} {v : Term} {args : List Term} {s : Stated}
    (laws : StateLaws (siteStateSetting src)) (ints : (siteStateSetting src).toRelSetting.IntsHaveNoParts)
    (wf : st.WellFormed = true) (model : ModelsUnder (siteStateSetting src) st f w)
    (premises : ∀ hs, r.captured.get = some hs → ∀ h ∈ hs,
      LaunchRange.BoundReads (siteStateSetting src) f h ∧ ReadMapProof.StatedShaped h.fact.stated ∧
      ∀ subs actual, h.indices st v = some subs → h.savedRange (siteStateSetting src) = some actual →
        LaunchRange.InstanceInputs (siteStateSetting src) f actual (subs ++ args))
    (got : (l.settingWith prm src r).held st (.typeRange b c) (v :: args) = some s) :
    Holds (siteStateSetting src).toRelSetting f s := by
  refine l.held_selected r laws ints wf model ?_ got
  exact fun _ _ hs launch h hit => premises hs launch h (List.mem_of_find?_eq_some hit)

end CertifiedAt

end Kernel
