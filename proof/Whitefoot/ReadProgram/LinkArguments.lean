module

public import Whitefoot.ReadProgram.Linkable
public import Whitefoot.ReadProgram.LinkCapacity
public import Whitefoot.TypeProof.ArgumentColumns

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
      unfold rowOf
      split <;> first | exact ⟨_, rfl⟩ | contradiction
    | float b =>
      rw [layoutPair]
      unfold rowOf
      split <;> first | exact ⟨_, rfl⟩ | contradiction
    | unit => exact ⟨_, rfl⟩
    | _ => exact False.elim scalar
  obtain ⟨pair, h⟩ := one
  exact ⟨pair, (layoutDecides.1 e.inv regular t pair applied).mpr ⟨1, h⟩⟩

/-- Check only the argument columns consumed by each builder. In particular,
a direct window operation need not have a separate reachable callee. -/
theorem linkSources {r : Parallel} {g : Given} {R : Reader} {src : SourceProgram}
    {formal : String → Nat → Option String} (read : readParallel g src = .ok r)
    (library : R.library src = r.library formal)
    (e : SuccessfulEntry) (inv : r.built.parts.inv = e.inv)
    (fixed : ∀ app ∈ r.outer.apps.map Prod.fst, app.name ∉ coveredImplementations →
      app.name ∈ fixedStorage → ∀ c ∈ app.consts, LinkCapacity.Origin e (.constant c))
    (window : ∀ app ∈ r.outer.apps.map Prod.fst, app.name ∉ coveredImplementations →
      ∀ row, windowRows.find? (·.op.spelling == app.name) = some row →
        ∃ xs, app.types = typeParts xs ∧ ∀ x ∈ xs, LinkCapacity.Origin e x)
    (page : ∀ app ∈ r.outer.apps.map Prod.fst, app.name = "paged_page_len" →
      ∀ t ∈ app.types, ∃ pair, layoutOf e.inv t = some pair)
    (inputs : Inputs) : ∃ c, R.codeFor src inputs = some c := by
  refine linkStatic read library ?_ inputs
  intro app mem other sel chosen
  rw [inv] at chosen ⊢
  refine ⟨?_, page app mem, ?_⟩
  · intro name a ha
    rw [selectedConsts chosen] at ha
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ha
    obtain ⟨n, rfl, small⟩ := (fixed app mem other name c hc).bound (.self _)
    exact ⟨n, rfl, small⟩
  · intro row lookup
    obtain ⟨xs, types, origins⟩ := window app mem other row lookup
    rw [types]
    refine (literalTypes xs ?_).1
    intro x hx v part
    obtain ⟨n, hn, _⟩ := (origins x hx).bound part
    exact ⟨n, hn⟩

/-- Match each supplied application to its actual L3 expansion. The
capacity bound comes from that same walk through the successful entry. -/
theorem linkReached {r : Parallel} {g : Given} {R : Reader} {src : SourceProgram}
    {formal : String → Nat → Option String} (read : readParallel g src = .ok r)
    (library : R.library src = r.library formal)
    (e : SuccessfulEntry) (inv : r.built.parts.inv = e.inv)
    (expanded : ∀ app ∈ r.outer.apps.map Prod.fst, app.name ∉ coveredImplementations →
      ∃ xs, e.reaches ⟨.prel app.name, xs⟩ ∧ app.types = typeParts xs ∧ app.consts = constants xs)
    (page : ∀ app ∈ r.outer.apps.map Prod.fst, app.name = "paged_page_len" →
      ∀ t ∈ app.types, ∃ pair, layoutOf e.inv t = some pair)
    (inputs : Inputs) : ∃ c, R.codeFor src inputs = some c := by
  refine linkSources read library e inv ?_ ?_ page inputs
  · intro app mem other _ c hc
    obtain ⟨xs, reach, _, consts⟩ := expanded app mem other
    rw [consts] at hc
    exact ⟨_, reach, .inl ⟨_, GeneratedProof.constant_mem hc, .self _⟩⟩
  · intro app mem other _ _
    obtain ⟨xs, reach, types, _⟩ := expanded app mem other
    exact ⟨xs, types, fun x hx => ⟨_, reach, .inl ⟨x, hx, .self _⟩⟩⟩

#print axioms scalarPageLayout
#print axioms pageLayout
#print axioms linkSources
#print axioms literalTypes
#print axioms reachedArguments
#print axioms linkReached

end Kernel.ReadProgram.Parallel
