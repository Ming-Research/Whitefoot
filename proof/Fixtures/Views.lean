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

/-- The checks of one record that `RecordFormat` states, apart from the
judgment results it must not hold. -/
def recordFormed (x : FileId × RecordView) : Bool :=
  x.2.aliases.all SourceRecord.aliasClass && x.2.decls.all fun d =>
    SourceRecord.paths x.1 x.2 d && SourceRecord.shape d && SourceRecord.kindShape d

theorem recordFormat_of {f : FileId} {r : RecordView} (raw : r.untyped = r)
    (checked : recordFormed (f, r) = true) : SourceRecord.RecordFormat f r := by
  obtain ⟨aliases, decls⟩ := Bool.and_eq_true_iff.mp checked
  have each (d) (hd : d ∈ r.decls) := Bool.and_eq_true_iff.mp (List.all_eq_true.mp decls d hd)
  exact ⟨raw, fun d hd => Bool.and_eq_true_iff.mp (each d hd).1, fun d hd => (each d hd).2,
    fun a ha => List.all_eq_true.mp aliases a ha⟩

private def formed (items : List ItemView) : Bool :=
  recordFormed (constructedFile, { items })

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
  apply SourceRecord.program_format (paths := SourceRecord.module_paths rfl)
  · intro n
    have empty : ((program items).view n.interfaceFile).decls = [] := by
      have ne : n.interfaceFile ≠ constructedFile := fun h =>
        (by decide : "module.wfm" ≠ "constructed.wf") (congrArg Prod.snd h)
      simp only [Program.view, program, List.lookup_cons, beq_eq_false_iff_ne.mpr ne] <;> rfl
    simp [SourceRecord.interfaceRecorded, empty]
  · intro f r mem
    change (f, r) ∈ [(constructedFile, ({ items } : RecordView))] at mem
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp mem)
    exact recordFormat_of raw shape

/-! ## An operation supplying a program type that has no request

The two u8 operands select u8 [OP-17]. Change just the supplied result
of imin to the declared struct Hidden, absent from every application.
`ExternalResults` refuses that supplier. The typed records withhold the
result too, because no operand and no type argument names Hidden.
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

private def scalar := program [structOf "Hidden" [("x", tyP "u8")] 5, .decl scalarMain]

private def scalarTypes (l3 : L3Params) := typesOf (scalar.typed fixtureParams l3) ⟨entry, [], []⟩

#guard clean l3Fixture scalar bound
#guard externalResults fixtureParams l3Fixture scalar
#guard !externalResults fixtureParams altered scalar
#guard (scalarTypes l3Fixture).contains (Ty.u8.toTyRef 0)
#guard !(scalarTypes altered).contains (hidden.toTyRef 0)

/-! ## The instances written and recorded at each call -/

def written (l3 : L3Params) (p : Program) (i : L3.Instance) : List (Site × Inst) :=
  (Discovery.edges FullArguments.read fixtureParams l3 p i).map fun x => (x.1, encoding.pack x.2)

def recorded (l3 : L3Params) (p : Program) (i : L3.Instance) : List (Site × Inst) :=
  (callsOf fixtureParams (p.typed fixtureParams l3) (encoding.pack i)).filterMap fun
    | .inst j s => some (s, j)
    | .op .. => none

end Kernel.Modules.Fixtures.Views
