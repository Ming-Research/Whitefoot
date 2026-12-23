import Fixtures.Chapter6Testing
import Whitefoot.TypeProof.EntryRequests
import Whitefoot.TypeProof.FullArguments
import Whitefoot.TypeProof.ModuleReports
import Whitefoot.TypeProof.SourceFormat
import Whitefoot.TypeProof.Typing

/-! # The input and the instance records of a source bundle (L3)

The entry returns unit [PROG-3]. With no dependencies, every call and
nominal request in its closure must come from this one source record.
-/

namespace Kernel.Modules.Fixtures.Views

open Kernel.L3
open Chapter6Testing

def program (items : List ItemView) : Program :=
  { host := {}, stdRoot := ["std"], graphs := [], main := .bundle [constructedFile],
    records := [(constructedFile, { items })] }

def bound : BoundUnit :=
  { walk := { order := [[]] }, modules := [bundleModule], own := [bundleModule],
    records := [(bundleModule, [constructedFile])] }

def entry : DeclRef := .decl bundleModule "main"

-- Select from the predicate of possible reports. A permutation gives
-- the very same predicate, including when there are no reports.
theorem selector : ∃ sel, SelectsByContent sel := by
  classical
  let pick := fun P : Rejection → Prop =>
    if h : ∃ r, P r then some (Classical.choose h) else none
  let reports := fun (xs : List (Stage × Rejection)) r => ∃ s, (s, r) ∈ xs
  refine ⟨fun xs => pick (reports xs), ?_, ?_, ?_⟩
  · intro xs ys perm
    apply congrArg pick
    funext r
    exact propext (exists_congr fun _ => perm.mem_iff)
  · intro xs r h
    change pick (reports xs) = some r at h
    unfold pick at h
    split at h
    · rename_i found
      cases h
      exact Classical.choose_spec found
    · contradiction
  · intro xs
    change pick (reports xs) = none ↔ xs = []
    cases xs with
    | nil => simp [pick, reports]
    | cons x xs =>
      have present : ∃ r, reports (x :: xs) r := ⟨x.2, x.1, List.mem_cons_self⟩
      simp [pick, present]

private def formed (items : List ItemView) : Bool :=
  let r : RecordView := { items }
  r.decls.all fun d => SourceRecord.paths constructedFile r d && SourceRecord.shape d

/-- Run every judgment of each selected module. The guards evaluate
this once per positive input. The equivalence below keeps the connection
to ModulesPass independent of the size of a concrete typing derivation. -/
def clean (l3 : L3Params) (p : Program) (u : BoundUnit) : Bool :=
  (u.modules.flatMap (tagged (chapter5Judgments fixtureParams ++ chapter6Judgments fixtureParams l3)
    (p.typed fixtureParams l3))).isEmpty

theorem clean_iff {p : Program} {u : BoundUnit} {l3 : L3Params}
    (input : SourceFormat p) (binds : boundUnit (p.typed fixtureParams l3) = .ok u) :
    clean l3 p u = true ↔ ∃ sel, ModulesPass fixtureParams l3 sel p u := by
  unfold clean
  rw [List.isEmpty_iff]
  constructor
  · intro ok
    obtain ⟨sel, hs⟩ := selector
    refine ⟨sel, ⟨hs, binds, ?_⟩, input⟩
    have nil := (hs.2.2 []).mpr rfl
    simp only [unitVerdicts, ok, List.filter_nil, List.nil_append, nil]
    apply List.findSome?_eq_none_iff.mpr
    intro m hm
    rw [List.flatMap_eq_nil_iff.mp ok m hm, List.filter_nil]
    exact nil
  · rintro ⟨sel, pass⟩
    apply List.flatMap_eq_nil_iff.mpr
    intro m hm
    unfold tagged
    apply List.flatMap_eq_nil_iff.mpr
    intro j hj
    exact List.map_eq_nil_iff.mpr (cleanJudgments pass.raw.selects pass.raw.verdict m hm j hj)

theorem bundleFormat {items : List ItemView}
    (raw : ({ items } : RecordView).untyped = { items })
    (shape : formed items = true) : SourceFormat (program items) := by
  apply SourceRecord.program_format
  · intro n
    have empty : ((program items).view n.interfaceFile).decls = [] := by
      have ne : n.interfaceFile ≠ constructedFile := fun h =>
        (by decide : "module.wfm" ≠ "constructed.wf") (congrArg Prod.snd h)
      simp only [Program.view, program, List.lookup_cons, beq_eq_false_iff_ne.mpr ne] <;> rfl
    simp [SourceRecord.interfaceRecorded, empty]
  · intro f r mem
    change (f, r) ∈ [(constructedFile, ({ items } : RecordView))] at mem
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp mem)
    unfold formed at shape
    exact ⟨raw, fun d hd => Bool.and_eq_true_iff.mp (List.all_eq_true.mp shape d hd)⟩

/-! ## An operation supplying a program type that has no request

The two u8 operands select u8 [OP-17]. Change just the supplied result
of imin to the declared struct Hidden, absent from every application.
-/

def hidden : Ty := .named (.program bundleModule "Hidden") [] [] []

private def altered : L3Params :=
  { l3Fixture with opResult := fun n args ts =>
      if n == "imin" then some hidden else l3Fixture.opResult n args ts }

private def minCall := callW (here "imin") (cat 30 55)
  [("", lit "1" "u8" (cat 37 41)), ("", lit "2" "u8" (cat 43 47))]

private def scalarMain : DeclView :=
  let base := unitFnAt "main" 100
  { base with site := cat 20 25, stmts := stmt (.call minCall) (cat 30 56) :: base.stmts }

private def scalarItems := [structOf "Hidden" [("x", tyP "u8")] 5, .decl scalarMain]

private def scalar := program scalarItems

#guard clean l3Fixture scalar bound
#guard clean altered scalar bound
-- OP-17 is what the altered table disagrees with, and only there.
#guard externalResults fixtureParams l3Fixture scalar
#guard !externalResults fixtureParams altered scalar
#guard !(typesOf (scalar.typed fixtureParams l3Fixture) ⟨entry, [], []⟩).contains (hidden.toTyRef 0)
#guard (typesOf (scalar.typed fixtureParams altered) ⟨entry, [], []⟩).contains (hidden.toTyRef 0)

private theorem scalarPass : ∃ sel, ModulesPass fixtureParams altered sel scalar bound := by
  apply (clean_iff (l3 := altered) (u := bound)
    (bundleFormat (items := scalarItems) rfl (by decide +kernel)) rfl).mp
  decide +kernel

private theorem scalarEntry : Entry fixtureParams altered scalar entry := by
  refine ⟨{ name := "main", path := ⟨.pkg, ["main"]⟩, site := default },
    ⟨List.mem_cons_self, rfl, ?_⟩, rfl, ?_⟩
  · exact ⟨constructedFile, scalarMain, rfl, rfl⟩
  · intro m hm
    change m ∈ [bundleModule] at hm
    rw [List.mem_singleton.mp hm]
    rfl

private def isHidden : Ty → Bool
  | .named id [] [] [] => decide (id = .program bundleModule "Hidden")
  | _ => false

private theorem hidden_mem {ts : List Ty} (found : ts.any isHidden = true) : hidden ∈ ts := by
  obtain ⟨t, ht, eq⟩ := List.any_eq_true.mp found
  unfold isHidden at eq
  split at eq
  · rw [of_decide_eq_true eq] at ht
    exact ht
  · cases eq

private theorem scalarRoot : TypeRoot fixtureParams altered scalar (root entry) hidden := by
  let sc := NameScope.of fixtureParams altered scalar bundleModule constructedFile scalarMain
  refine ⟨sc, hidden, ⟨bundleModule, constructedFile, scalarMain, rfl, rfl⟩, ?_, rfl⟩
  apply (valueType_iff _ _).mpr
  apply hidden_mem
  unfold sc
  decide +kernel

-- The executable readers characterize Requests and DirectRequest.
-- With no direct demand there is no parent for a field demand.
private theorem noDemand {d : NominalDemand} :
    ¬ Requested fixtureParams altered scalar (root entry) d := by
  have empty : Discovery.direct FullArguments.read fixtureParams altered scalar (root entry) = [] := by
    apply List.isEmpty_iff.mp
    decide +kernel
  have none : ∀ x, ¬ DirectRequest fixtureParams altered scalar (root entry) x := by
    intro x hx
    have mem := (Discovery.mem_direct FullArguments.reads).mpr hx
    rw [empty] at mem
    contradiction
  intro req
  induction req with
  | argument sc d hb hd hs => exact none d (.inl ⟨sc, hb, hd, hs⟩)
  | inferred s a d hi hd hs => exact none d (.inr (.inl ⟨a, hs.symm ▸ hi, hd⟩))
  | written sc s a b d hf hu hsub hd hs =>
    exact none d (.inr (.inr ⟨sc, a, b, hf, hs.symm ▸ hu, hsub, hd⟩))
  | nested _ _ _ _ _ _ _ _ _ _ ih => exact ih

private theorem noKey {a : Argument} : ¬ Needed fixtureParams altered scalar entry a := by
  rintro ⟨i, d, reach, req, _⟩
  cases reach with
  | refl => exact noDemand req
  | next =>
    rename_i step _
    obtain ⟨site, edge⟩ := step
    have mem := (Discovery.mem_edges FullArguments.reads).mpr edge
    have empty : Discovery.edges FullArguments.read fixtureParams altered scalar (root entry) = [] := by
      apply List.isEmpty_iff.mp
      decide +kernel
    rw [empty] at mem
    contradiction

private theorem noView (enc : Encoding) : ¬ ViewOf enc fixtureParams altered scalar := by
  intro view
  have roots := (view entry scalarEntry (root entry) (.refl _)).2.2.2.2.1
  obtain ⟨_, key, _⟩ := roots hidden scalarRoot hidden List.mem_cons_self
  exact noKey key

-- No encoder can supply a missing request. Module acceptance alone
-- therefore cannot guarantee a view for an arbitrary result supplier,
-- which is why `ViewSources` also takes `ExternalResults`.
example : (∃ sel, ModulesPass fixtureParams altered sel scalar bound) ∧
    ∀ enc, ¬ ViewOf enc fixtureParams altered scalar :=
  ⟨scalarPass, noView⟩

def written (l3 : L3Params) (p : Program) (i : L3.Instance) : List (Site × Inst) :=
  (Discovery.edges FullArguments.read fixtureParams l3 p i).map fun x => (x.1, encoding.pack x.2)

def recorded (l3 : L3Params) (p : Program) (i : L3.Instance) : List (Site × Inst) :=
  (callsOf fixtureParams (p.typed fixtureParams l3) (encoding.pack i)).filterMap fun
    | .inst j s => some (s, j)
    | .op .. => none

end Kernel.Modules.Fixtures.Views
