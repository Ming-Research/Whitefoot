module

public import Whitefoot.ReadProgram.Linkable
public import Whitefoot.TypeProof.Composition

/-! # Literal arguments of reachable supplied applications -/

@[expose] public section

namespace Kernel.ReadProgram.Parallel
open Prelude L3

/-- Function arguments nested in nominal types participate in holdsName
even though they have no effect on the layout. -/
theorem literalTypes (xs : List Argument) (literal : LiteralArguments xs) :
    Ty.holdsNameList (typeParts xs) = false ∧
    (constants xs).any CArg.holdsName = false ∧
    FnTy.holdsNameList (fnParts xs) = false := by
  cases xs with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons x xs =>
    have rest := literalTypes xs (fun y hy => literal y (List.mem_cons_of_mem _ hy))
    have head := literal x List.mem_cons_self
    cases x with
    | nominal d args =>
      obtain ⟨ts, cs, fs⟩ := literalTypes args
        (fun y hy c part => head c (.nominal d args y _ hy part))
      refine ⟨?_, rest.2⟩
      change (Ty.holdsName (.named d (typeParts args) (constants args) (fnParts args)) ||
        Ty.holdsNameList (typeParts xs)) = false
      rw [Ty.holdsName, ts, cs, fs, rest.1] <;> rfl
    | function r args =>
      obtain ⟨ts, cs, fs⟩ := literalTypes args
        (fun y hy c part => head c (.function r args y _ hy part))
      refine ⟨rest.1, rest.2.1, ?_⟩
      change (FnTy.holdsName (.fn r (typeParts args) (constants args) (fnParts args)) ||
        FnTy.holdsNameList (fnParts xs)) = false
      rw [FnTy.holdsName, ts, cs, fs, rest.2.2] <;> rfl
    | constant c =>
      obtain ⟨n, rfl⟩ := head c (.self _)
      exact rest
    | _ => exact rest
termination_by sizeOf xs
decreasing_by all_goals simp_wf <;> omega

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
  refine ⟨by rw [types]; exact (literalTypes xs lit).1, ?_, values⟩
  rw [selectedConsts chosen]
  conv =>
    rhs
    rw [← List.map_id app.consts]
  apply List.map_congr_left
  intro c hc
  obtain ⟨n, rfl⟩ := values c hc
  rfl

/-- Match each supplied application to its actual L3 expansion. The
remaining numeric bound and layout are independent of map inputs. -/
theorem linkReached {r : Parallel} {g : Given} {R : Reader} {src : SourceProgram}
    {formal : String → Nat → Option String} (read : readParallel g src = .ok r)
    (library : R.library src = r.library formal)
    (e : SuccessfulEntry) (inv : r.built.parts.inv = e.inv)
    (expanded : ∀ app ∈ r.outer.apps.map Prod.fst, app.name ∉ coveredImplementations →
      ∃ xs, e.reaches ⟨.prel app.name, xs⟩ ∧ app.types = typeParts xs ∧ app.consts = constants xs)
    (capacity : ∀ app ∈ r.outer.apps.map Prod.fst, app.name ∈ fixedStorage →
      ∀ n, CArg.lit n ∈ app.consts → n < 2^64)
    (page : ∀ app ∈ r.outer.apps.map Prod.fst, app.name = "paged_page_len" →
      ∀ t ∈ app.types, ∃ pair, layoutOf e.inv t = some pair)
    (inputs : Inputs) : ∃ c, R.codeFor src inputs = some c := by
  refine linkStatic read library ?_ inputs
  intro app mem other sel chosen
  rw [inv] at chosen ⊢
  obtain ⟨xs, reach, types, consts⟩ := expanded app mem other
  obtain ⟨closed, same, values⟩ := reachedArguments reach types consts chosen
  refine ⟨?_, page app mem, fun _ _ => closed⟩
  intro fixed a ha
  rw [same] at ha
  obtain ⟨n, rfl⟩ := values a ha
  exact ⟨n, rfl, capacity app mem fixed n ha⟩

#print axioms literalTypes
#print axioms reachedArguments
#print axioms linkReached

end Kernel.ReadProgram.Parallel
