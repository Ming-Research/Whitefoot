import Whitefoot.TypeProof.Sources

/-! # Types of values at a successful entry

The entry supplies success of the executable checks. Recovering their
questions, following the arguments, and relating fields to written uses
are separate obligations. Only the last theorem combines their answers.
-/

namespace Kernel
namespace L3
open Modules (Params DeclRef)

/-- Keep the encoder, view and entry fixed across the instance arguments. -/
structure SuccessfulEntry where
  enc : Encoding
  pr : Params
  l3 : L3Params
  p : Modules.Program
  r : DeclRef
  faithful : EncodingFaithful enc
  modules : ∃ sel u, ModulesPass pr l3 sel p u
  inputs : ExternalResults pr l3 p
  view : ViewOf enc pr l3 p
  entry : Entry pr l3 p r
  success : EntrySuccess enc pr l3 p r

abbrev SuccessfulEntry.inv (e : SuccessfulEntry) := Inventory.ofProgram e.pr e.l3 e.p
abbrev SuccessfulEntry.reaches (e : SuccessfulEntry) := Reachable e.pr e.l3 e.p e.r
abbrev SuccessfulEntry.rootAt (e : SuccessfulEntry) := TypeRoot e.pr e.l3 e.p

/-- Each const expression checks its own inputs. Recover silence of the
whole list even before proving literal propagation. Read the selected
signature even when no body has been supplied. Both function and nominal
checks include the exchanges in each introduced member signature. -/
def RootChecks (e : SuccessfulEntry) : Prop :=
  ∀ i, e.reaches i →
    (∀ sc, instanceScope e.pr e.l3 e.p i.fn = some sc →
      let σ := typeParts i.args
      let ρ := constants i.args
      let φ := fnParts i.args
      instanceArgs e.inv (typeBinders sc.d.header.generics).length (e.enc.pack i).tys = some (σ, ρ) ∧
      instanceFns e.inv (e.enc.pack i).fns = some φ ∧
      constQuestions sc ρ = [] ∧
      ∀ q site, (q, site) ∈ functionQuestions (typeDecl sc e.inv).2 (some (σ, ρ, φ)) →
        judgeType9 e.inv [q] = .accept) ∧
    ∀ d, Requested e.pr e.l3 e.p i d →
      let ρ := constants d.args
      let sub := Ty.subst (typeParts d.args) ρ (fnParts d.args)
      constQuestions d.scope ρ = [] ∧
      (∀ pt owner q site, (pt, owner, q, site) ∈ rawExchanges d.scope sub →
        judgeType9 e.inv [q] = .accept) ∧
      (∀ gi q site, (gi, q, site) ∈ introducedExchanges d.scope sub →
        judgeType9 e.inv [q] = .accept) ∧
      ∀ f ∈ d.scope.d.fields,
        let t := sub (elabTy! d.scope none f.ty)
        let s := if f.payload then ValuePlace.payloadField else .field
        judgeType9 e.inv [⟨.value t, s, .targ⟩] = .accept

/-- A const slot of the declaration or of an introduced interface.
Elaboration at the written position and evaluation in the forwarded
environment agree on a literal in the receiving parameter's range. -/
def WrittenEvaluation (pr : Params) (l3 : L3Params) (p : Modules.Program) : Prop :=
  ∀ m ∈ p.unitModules, ∀ f d, (f, d) ∈ moduleDecls p m →
    let sc := NameScope.of pr l3 p m f d
    ∀ ρ : List CArg, ρ.length = (constBinders d.header.generics).length →
      (∀ c ∈ ρ, ∃ n, c = .lit n) → constQuestions sc ρ = [] →
      ∀ src σ, ConstContext sc ρ src σ →
      ∀ slot ty, WrittenConst src slot ty →
        let s := slot.sites.argument
        ∃ a n bits signed, elabConst slot.source slot.point s slot.value = .ok a ∧
          a.subst σ = .lit n ∧
          evalConstArg (some ty) (constNameInt slot.source slot.point s) (a.subst σ) = some (.ok n) ∧
          ty.intRange? = some (bits, signed) ∧ inRange bits signed n = true

/-- Subterm descends through function arguments as well as nominal ones,
before erasure of any position. -/
def LiteralArguments (xs : List Argument) : Prop :=
  ∀ x ∈ xs, ∀ c, Subterm x (.constant c) → ∃ n, c = .lit n

def EntryLiterals (e : SuccessfulEntry) : Prop :=
  ∀ i, e.reaches i → LiteralArguments i.args ∧
    ∀ d, Requested e.pr e.l3 e.p i d → LiteralArguments d.args

/-- The full vector can contain the declaration's own parameters. This
projection is available to the open walk as well as to a concrete one. -/
def FieldProjection (pr : Params) (l3 : L3Params) (p : Modules.Program) : Prop :=
  ∀ m file d, (m, file, d) ∈ p.nominals →
    let sc := NameScope.of pr l3 p m file d
    ∀ xs : List Argument, xs.map Argument.kind = header sc →
      ∀ f ∈ (elaborate sc d).allFields,
        ∃ w ∈ d.fields, ∃ a b, f.ty = elabTy! sc none w.ty ∧
          ItemAt sc none w.site w.ty a ∧ Use sc w.site a ∧ typePart a = some f.ty ∧
          substitute xs a = some b ∧ typePart b = some (f.ty.subst (typeParts xs) (constants xs) (fnParts xs))

def LayoutDescendants (e : SuccessfulEntry) : Prop :=
  ∀ i, e.reaches i → ∀ t, e.rootAt i t → Concrete e.inv t →
    ∀ u, Reach (layoutStepTys e.inv) t u → Concrete e.inv u ∧
      ∀ x ∈ rootNominals u, ∃ a, Needed e.pr e.l3 e.p e.r a ∧ typePart a = some x

/-- The repeating segment may begin strictly below the open instance. -/
def OpenLayoutCycle (pr : Params) (l3 : L3Params) (p : Modules.Program) : Prop :=
  let inv := Inventory.ofProgram pr l3 p
  ∃ m file d decl, (m, file, d) ∈ p.nominals ∧ inv.find? (.program m d.name) = some decl ∧
    CyclicBelow inv (ownInstance (.program m d.name) decl)

end L3
open L3

/-- Readback does not assume concrete roots. Only the placement conclusion
needs to exclude a run as the outermost value. -/
def RootInstanceChecks : Prop :=
  ∀ e : SuccessfulEntry, RootChecks e ∧
    ∀ i, e.reaches i → ∀ t, e.rootAt i t → Concrete e.inv t → ∃ s, PlacementHolds e.inv t s

def WrittenConstsEvaluate : Prop :=
  ∀ pr l3 sel p u, ModulesPass pr l3 sel p u → ExternalResults pr l3 p → WrittenEvaluation pr l3 p

def RootArgumentsLiteral : Prop :=
  ∀ e : SuccessfulEntry, RootChecks e → WrittenEvaluation e.pr e.l3 e.p → EntryLiterals e

def RootValuesConcrete : Prop :=
  ∀ e : SuccessfulEntry, RootChecks e → WrittenEvaluation e.pr e.l3 e.p → EntryLiterals e →
    ∀ i, e.reaches i → ∀ t, e.rootAt i t → Concrete e.inv t

def RootFieldsConcrete : Prop :=
  (∀ pr l3 sel p u, ModulesPass pr l3 sel p u → FieldProjection pr l3 p) ∧
  ∀ e : SuccessfulEntry, RootChecks e → WrittenEvaluation e.pr e.l3 e.p → EntryLiterals e →
    LayoutDescendants e

def RootCycleTransfer : Prop :=
  (∀ e : SuccessfulEntry, FieldProjection e.pr e.l3 e.p →
    ∀ i, e.reaches i → ∀ t, e.rootAt i t → Concrete e.inv t → CyclicBelow e.inv t →
      OpenLayoutCycle e.pr e.l3 e.p) ∧
  ∀ pr l3 sel p u, ModulesPass pr l3 sel p u → ¬ OpenLayoutCycle pr l3 p

theorem successfulRootsHold_of_parts (instances : RootInstanceChecks) (written : WrittenConstsEvaluate)
    (arguments : RootArgumentsLiteral) (values : RootValuesConcrete) (fields : RootFieldsConcrete)
    (cycles : RootCycleTransfer) : SuccessfulRootsHold := by
  intro enc faithful pr l3 sel p u pass inputs view r entry success i reach t root
  let e : SuccessfulEntry := ⟨enc, pr, l3, p, r, faithful, ⟨sel, u, pass⟩, inputs, view, entry, success⟩
  obtain ⟨checks, placed⟩ := instances e
  have evals := written pr l3 sel p u pass inputs
  have literals := arguments e checks evals
  have concrete := values e checks evals literals i reach t root
  have below := fields.2 e checks evals literals i reach t root concrete
  have transfer := cycles.1 e (fields.1 pr l3 sel p u pass)
  exact ⟨⟨placed i reach t root concrete, fun x path => (below x path).1⟩, concrete,
    fun cycle => cycles.2 pr l3 sel p u pass (transfer i reach t root concrete cycle)⟩

end Kernel
