module

public import Whitefoot.ReadProgram.Linkable
public import Whitefoot.ReadProgram.LinkCapacity
public import Whitefoot.TypeProof.ArgumentColumns
public import Whitefoot.TypeProof.NamelessTypes

/-! # Arguments of the supplied applications an entry reaches

Their constants are literals and their page elements have a layout, so the
steps that read them return a result. Linking needs neither: see
`OperandArguments`, which covers the functions no entry reaches as well. -/

@[expose] public section

namespace Kernel.ReadProgram.Parallel
open Prelude L3

private theorem selectedConsts {inv : Inventory} {app : Application} {sel : Specialization}
    (chosen : specializationOf app.name app.types app.consts inv = some sel) :
    sel.consts = app.consts.map (CArg.subst []) := by
  unfold specializationOf at chosen
  obtain ⟨_, _, built⟩ := Option.bind_eq_some_iff.mp chosen
  unfold Function.instantiate Function.instantiateIn at built
  obtain ⟨_, _, built⟩ := Option.bind_eq_some_iff.mp built
  obtain ⟨_, _, built⟩ := Option.bind_eq_some_iff.mp built
  obtain ⟨_, _, built⟩ := Option.bind_eq_some_iff.mp built
  obtain ⟨_, _, built⟩ := Option.bind_eq_some_iff.mp built
  split at built
  · obtain ⟨_, _, built⟩ := Option.bind_eq_some_iff.mp built
    obtain ⟨_, _, built⟩ := Option.bind_eq_some_iff.mp built
    obtain ⟨_, _, built⟩ := Option.bind_eq_some_iff.mp built
    obtain ⟨_, _, built⟩ := Option.bind_eq_some_iff.mp built
    cases Option.some.inj built
    rfl
  · contradiction

theorem reachedArguments {e : SuccessfulEntry} {xs : List Argument}
    {app : Application} {sel : Specialization}
    (reach : e.reaches ⟨.prel app.name, xs⟩)
    (types : app.types = typeParts xs) (consts : app.consts = constants xs)
    (chosen : specializationOf app.name app.types app.consts e.inv = some sel) :
    Ty.holdsNameList app.types = false ∧ sel.consts = app.consts ∧
      ∀ c ∈ app.consts, ∃ n, c = .lit n := by
  obtain ⟨selector, u, pass⟩ := e.modules
  have literals := rootArgumentsLiteral e (rootInstanceChecks e).1
    (writtenConstsEvaluate _ _ selector _ u pass)
  have lit : LiteralArguments xs := (literals _ reach).1
  have values : ∀ c ∈ app.consts, ∃ n, c = .lit n := by
    rw [consts]
    exact RootArguments.consts_literal lit
  refine ⟨by rw [types]; exact (Nameless.parts xs fun x hx c part => by
    obtain ⟨_, rfl⟩ := lit x hx c part
    rfl).1, ?_, values⟩
  rw [selectedConsts chosen]
  conv =>
    rhs
    rw [← List.map_id app.consts]
  apply List.map_congr_left
  intro c hc
  obtain ⟨n, rfl⟩ := values c hc
  rfl

/-- Follow only dependencies of the ceiling calculation. A nested type
argument behind a fixed-size wrapper need not be a layout dependency. -/
theorem pageLayout {e : SuccessfulEntry} {i : L3.Instance} {t root : Ty}
    (reach : e.reaches i) (value : e.rootAt i root)
    (path : Reach (layoutStepTys e.inv) root t) : ∃ pair, layoutOf e.inv t = some pair := by
  obtain ⟨sel, u, pass⟩ := e.modules
  have regular : Regular e.inv := (moduleVerdictSources _ _ sel _ u pass).2.2.1
  obtain ⟨stored, _, acyclic⟩ := successfulRootsHold e.enc e.faithful _ _ sel _ u pass
    e.view e.r e.entry e.success i reach root value
  refine layoutOfDescendants partTypesFinite regular
    (fun x hx => stored.2 x (RootCycles.reach_trans path hx)) ?_
  rintro ⟨x, hx, cycle⟩
  exact acyclic ⟨x, RootCycles.reach_trans path hx, cycle⟩

/-- A scalar used only as a type argument of paged_page_len has no
corresponding value in the caller. Its key and property row suffice. -/
theorem scalarPageLayout {e : SuccessfulEntry} {i : L3.Instance} {t : Ty}
    (reach : e.reaches i) (mem : t ∈ typeParts i.args)
    (scalar : match t with
      | .int .. | .float _ | .unit => True
      | _ => False) : ∃ pair, layoutOf e.inv t = some pair := by
  obtain ⟨sel, u, pass⟩ := e.modules
  have regular : Regular e.inv := (moduleVerdictSources _ _ sel _ u pass).2.2.1
  have applied := (e.view e.r e.entry i reach).2.2.2.2.2.1 t (key_mem mem)
  have one : ∃ pair, layoutPair e.inv 1 t = some pair := by
    cases t with
    | int b s =>
      rw [layoutPair]
      · unfold rowOf
        split <;> first | exact ⟨_, rfl⟩ | contradiction
      · exact fun _ _ _ _ h => nomatch h
    | float b =>
      rw [layoutPair]
      · unfold rowOf
        split <;> first | exact ⟨_, rfl⟩ | contradiction
      · exact fun _ _ _ _ h => nomatch h
    | unit => exact ⟨_, rfl⟩
    | _ => exact False.elim scalar
  obtain ⟨pair, h⟩ := one
  exact ⟨pair, (layoutDecides.1 e.inv regular t pair applied).mpr ⟨1, h⟩⟩

#print axioms scalarPageLayout
#print axioms pageLayout
#print axioms reachedArguments

end Kernel.ReadProgram.Parallel
