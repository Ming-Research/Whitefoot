module

public import Whitefoot.ReadProgram.Linkable
public import Whitefoot.ReadProgram.NamelessValues
public import Whitefoot.ReadProgram.ReaderLinks
public import Whitefoot.ReadProgram.WrittenArguments
public import Whitefoot.ReadRecords.ProgramProof

/-! # Every accepted program links

A supplied application takes its types from the arguments its call writes or
from the types of its operands. Neither keeps the name of a constant, at any
instance the reader walks to, so every supplied row can be built. -/

@[expose] public section

namespace Kernel.ReadProgram
open L3 L3.ViewProof L3.LinkCapacity TypingState

variable {g : Given} {src : SourceProgram} {sel : Modules.Select} {u : Modules.BoundUnit}

private theorem returned {α : Type} {m : TM (Option α)} {Q : α → Prop} {s : TState} {x : α}
    (h : Returns m (Scope.WhenSome Q)) (eq : (m.run s).1 = some x) : Q x := by
  have held := h.run s
  rw [eq] at held
  exact held

/-- The types of every supplied application, written or read from operands. -/
theorem application_unnamed (passed : ModulesPass g.modules g.types sel (ReadRecords.readProgram src) u)
    {a : Prelude.Application} {s : Prelude.Specialization}
    (mem : (a, s) ∈ (outerOf (builtOf g src)).apps) : Ty.holdsNameList a.types = false := by
  obtain ⟨i, m, f, d, pt, c, ps, xs, φ, σ, ρ, ψ, w⟩ := application_written mem
  obtain ⟨j, settled, rfl⟩ := instances_decoded passed i (unit_instance w.unit)
  have body : Defined g.modules g.types (ReadRecords.readProgram src) j.fn
      (NameScope.of g.modules g.types (ReadRecords.readProgram src) m f d) := ⟨m, f, d, w.found, rfl⟩
  have supply := unnamed_supply passed
  have reading := settled.walked.reading passed body
  have supplied := returned (Scope.suppliedArguments (n := a.name) (ps := ps)
    (supply.rules settled (supply.kinds settled (.inl body)))
    (reading.inputs supply settled body (supply.constParam settled body)) w.written) w.args
  have back := settled.walked.decoded passed body
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (w.actuals.symm.trans back.1))
  obtain rfl := Option.some.inj (w.fns.symm.trans back.2)
  rw [Nameless.types_iff]
  intro t ht
  rw [w.types] at ht
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ht
  rcases supplied with ⟨read, _⟩ | ⟨⟨ms, us, has, ops, eq⟩, _⟩
  · exact ((reading.actuals supply settled body w.written _ read).1 v hv).closed
  · have inferred : xs = us.map XArg.ty := eq
    rw [inferred, RootValues.types_ty] at hv
    refine Scope.operandTypesIn (P := fun t => (AtInstance j t).holdsName = false) ?_ ops ?_ v hv
    · intro id x ts cs fs h
      have whole : (AtInstance j (.named id (x :: ts) cs fs)).holdsName = false := h
      rw [AtInstance, Ty.subst, substList_eq_map] at whole
      exact (Nameless.named_iff.mp whole).1 _ (List.mem_map.mpr ⟨x, List.mem_cons_self, rfl⟩)
    · intro t ht
      obtain ⟨mt, hm, rfl⟩ := List.mem_map.mp ht
      have held := has mt hm
      cases mt with
      | owned x => exact RootValues.InstanceType.closed held
      | ref k =>
        cases k with
        | one x => exact RootValues.InstanceType.closed held
        | run paged x =>
          have elem : (AtInstance j x).holdsName = false :=
            RootValues.InstanceType.closed held
          change (AtInstance j (.run paged x)).holdsName = false
          rw [AtInstance, Ty.subst, Ty.holdsName]
          exact elem
      | unread _ =>
        change (AtInstance j .unit).holdsName = false
        simp [AtInstance, Ty.subst, Ty.holdsName]

/-- Linking succeeds for every program the module checks accept, whichever
entry is selected and whatever it reaches. -/
theorem linkAccepted {r : Parallel} {R : Reader} {formal : String → Nat → Option String}
    (read : readParallel g src = .ok r) (library : R.library src = r.library formal)
    (passed : ModulesPass g.modules g.types sel (ReadRecords.readProgram src) u) (inputs : Inputs) :
    ∃ c, R.codeFor src inputs = some c := by
  refine Parallel.linkStatic read library ?_ inputs
  intro app mem
  obtain ⟨built, outer, _⟩ := Declarations.parallelOrigin read
  rw [outer, built] at mem
  obtain ⟨⟨a, s⟩, hs, rfl⟩ := List.mem_map.mp mem
  exact application_unnamed passed hs

/-- With a named entry, the check has judged every module of the bound unit,
the library's selected ones included. Without one it judges only the
program's own modules. -/
theorem modulesAccepted {α : Type} {pr : Modules.Params} {l3 : L3Params} {fuel : Nat}
    {checks : Modules.InstanceChecks α} {supplied : Modules.DeclRef → Bool} {p : Modules.Program}
    (content : Modules.SelectsByContent sel)
    (accepted : Modules.check pr fuel sel (chapter6Judgments pr l3) checks supplied (p.typed pr l3) = .accept)
    (entered : Modules.namedEntries (p.typed pr l3) ≠ []) : ∃ u, RawModulesPass pr l3 sel p u := by
  simp only [Modules.check] at accepted
  split at accepted <;> try contradiction
  rename_i u bound
  split at accepted <;> try contradiction
  cases entries : Modules.namedEntries (p.typed pr l3) with
  | nil => exact (entered entries).elim
  | cons first rest =>
    simp only [entries] at accepted
    exact ⟨u, content, bound, (Modules.composeEntries_accept accepted).1⟩

/-- Linking follows from a reader's own acceptance, where it judges the
modules of the program read here with the same parameters. -/
theorem linkReader {r : Parallel} {R : Reader} {formal : String → Nat → Option String}
    (read : readParallel g src = .ok r) (library : R.library src = r.library formal)
    (accepts : R.Accepts src) (params : R.moduleParams = g.modules)
    (judgments : R.judgments = chapter6Judgments g.modules g.types)
    (modules : R.modules src = typedProgram g src) (content : Modules.SelectsByContent R.select)
    (entered : Modules.namedEntries (typedProgram g src) ≠ []) (inputs : Inputs) :
    ∃ c, R.codeFor src inputs = some c := by
  have checked := accepts.modules
  rw [params, judgments, modules] at checked
  obtain ⟨_, raw⟩ := modulesAccepted (p := ReadRecords.readProgram src) content checked entered
  exact linkAccepted read library ⟨raw, ReadRecords.readProgram_format src⟩ inputs

/-- A reader gives an empty library where the build names no entry. Nothing
starts such a program, and its code still links. -/
theorem linkEmpty {R : Reader} (empty : (R.library src).applications = []) (inputs : Inputs) :
    ∃ c, R.codeFor src inputs = some c := by
  unfold Reader.codeFor Reader.executionCode
  dsimp only
  rw [empty]
  exact ⟨_, rfl⟩

#print axioms linkEmpty
#print axioms linkReader

end Kernel.ReadProgram
