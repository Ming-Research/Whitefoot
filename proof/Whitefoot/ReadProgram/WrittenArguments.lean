module

public import Whitefoot.ReadProgram.InstanceArguments
public import Whitefoot.ReadProgram.SourceProof
public import Whitefoot.ReadProgram.WindowProof

/-! # The written arguments of a supplied application

An application keeps the arguments of one written call at one instance of
the walk. Where the call writes them, no constant among them keeps a name or
a literal out of range, whether or not an entry reaches the caller. -/

@[expose] public section

namespace Kernel.ReadProgram
open L3 L3.ViewProof L3.LinkCapacity TypingState
open Modules (Inst ModId FileId DeclView CallW)

/-- The call and the instance an application is read from. -/
structure WrittenAt (b : Built) (a : Prelude.Application) (i : Inst) (m : ModId) (f : FileId)
    (d : DeclView) (pt : Nat) (c : CallW) (ps : List XParam) (xs : List XArg) (φ : List FnTy)
    (σ : List Ty) (ρ : List CArg) (ψ : List FnTy) : Prop where
  unit : ∃ x ∈ b.units, x.1.inst = some i
  found : Modules.definitionOf b.parts.raw i.fn = some (m, f, d)
  written : (pt, c) ∈ d.writtenCalls
  args : (Id.run ((Prelude.callArgs (typeDecl (NameScope.of b.parts.given.modules b.parts.given.types
    b.parts.raw m f d) b.parts.inv).2 (some pt) c a.name ps).run {})).1 = some (xs, φ)
  actuals : instanceArgs b.parts.inv (typeBinders d.header.generics).length i.tys = some (σ, ρ)
  fns : instanceFns b.parts.inv i.fns = some ψ
  types : a.types = (XArg.types xs).map (·.subst σ ρ ψ)
  consts : a.consts = (XArg.consts xs).map (·.subst ρ)
  key : ∃ fns, a.id = b.parts.name ⟨.prel a.name, a.types.map (Ty.toTyRef 0) ++ a.consts.map (CArg.toTyRef 0), fns⟩
  chosen : ∃ z, Prelude.specializationOf a.name a.types a.consts b.parts.inv = some z

private theorem written_unit {b : Built} {u : Piece} {tree : Option Tree} {call : OuterCall}
    {a : Prelude.Application} {s : Prelude.Specialization} (unit : (u, tree) ∈ b.units)
    (h : .inl call ∈ unitCalls b u tree) (named : call.called = .inl (a, s)) :
    ∃ i m f d pt c ps xs φ σ ρ ψ, WrittenAt b a i m f d pt c ps xs φ σ ρ ψ ∧
      u.inst = some i ∧ call.caller = u.name := by
  unfold unitCalls at h
  split at h
  · contradiction
  rename_i i inst
  split at h
  · contradiction
  rename_i m f d found
  obtain ⟨⟨pt, c⟩, written, got⟩ := List.mem_filterMap.mp h
  dsimp only at got
  split at got <;> try contradiction
  · split at got
    · rename_i pair made
      cases got
      cases named
      unfold applicationOf at made
      obtain ⟨_, _, made⟩ := Option.bind_eq_some_iff.mp made
      obtain ⟨⟨xs, φ⟩, args, made⟩ := Option.bind_eq_some_iff.mp made
      obtain ⟨⟨σ, ρ⟩, actuals, made⟩ := Option.bind_eq_some_iff.mp made
      obtain ⟨ψ, fns, made⟩ := Option.bind_eq_some_iff.mp made
      obtain ⟨keys, _, made⟩ := Option.bind_eq_some_iff.mp made
      obtain ⟨z, chosen, made⟩ := Option.bind_eq_some_iff.mp made
      cases made
      have scope : (typeDecl (NameScope.of b.parts.given.modules b.parts.given.types b.parts.raw m f d)
          b.parts.inv).2.sc.d = d := congrArg NameScope.d typeDecl_scope
      rw [scope] at actuals
      exact ⟨i, m, f, d, pt, c, _, xs, φ, σ, ρ, ψ, ⟨⟨_, unit, inst⟩, found, written, args, actuals, fns,
        rfl, rfl, ⟨keys, rfl⟩, z, chosen⟩, inst, rfl⟩
    · cases got
  · split at got
    · contradiction
    split at got <;> cases got
    contradiction
  all_goals cases got

/-- The call an application is read from, with the unit that writes it. -/
theorem call_written {b : Built} {call : OuterCall} {a : Prelude.Application} {s : Prelude.Specialization}
    (called : call ∈ (outerOf b).calls) (named : call.called = .inl (a, s)) :
    ∃ i m f d pt c ps xs φ σ ρ ψ, WrittenAt b a i m f d pt c ps xs φ σ ρ ψ ∧
      ∃ x ∈ b.units, x.1.inst = some i ∧ call.caller = x.1.name := by
  simp only [outerOf] at called
  obtain ⟨z, hz, eq⟩ := List.mem_filterMap.mp called
  obtain ⟨⟨u, tree⟩, unit, hu⟩ := List.mem_flatMap.mp hz
  cases z <;> cases eq
  obtain ⟨i, m, f, d, pt, c, ps, xs, φ, σ, ρ, ψ, w, inst, name⟩ := written_unit unit hu named
  exact ⟨i, m, f, d, pt, c, ps, xs, φ, σ, ρ, ψ, w, _, unit, inst, name⟩

theorem application_written {b : Built} {a : Prelude.Application} {s : Prelude.Specialization}
    (mem : (a, s) ∈ (outerOf b).apps) :
    ∃ i m f d pt c ps xs φ σ ρ ψ, WrittenAt b a i m f d pt c ps xs φ σ ρ ψ := by
  obtain ⟨call, called, named⟩ := application_call mem
  obtain ⟨i, m, f, d, pt, c, ps, xs, φ, σ, ρ, ψ, w, _⟩ := call_written called named
  exact ⟨i, m, f, d, pt, c, ps, xs, φ, σ, ρ, ψ, w⟩

/-- The unit of an instance has the instance's name. -/
theorem unit_named {g : Given} {src : SourceProgram} {i : Inst} {x : Piece × Option Tree}
    (mem : x ∈ (builtOf g src).units) (inst : x.1.inst = some i) :
    i ∈ (builtOf g src).parts.instances ∧ x.1.name = (builtOf g src).parts.name i := by
  obtain ⟨u, t⟩ := x
  change (u, t) ∈ builtUnits _ (unitsOf (partsOf g src)) at mem
  obtain ⟨⟨k, v⟩, hv, eq⟩ := List.mem_map.mp mem
  obtain ⟨rfl, _⟩ := Prod.mk.inj eq
  have inside : v ∈ unitsOf (partsOf g src) :=
    indexed_second (unitsOf (partsOf g src)) ▸ List.mem_map.mpr ⟨(k, v), hv, rfl⟩
  rcases List.mem_append.mp inside with nom | funs
  · rw [nominal_inst _ nom] at inst
    cases inst
  obtain ⟨j, hj, made⟩ := List.mem_filterMap.mp funs
  obtain rfl := Option.some.inj ((function_inst made).1.symm.trans inst)
  exact ⟨hj, (function_inst made).2⟩

theorem unit_instance {g : Given} {src : SourceProgram} {i : Inst}
    (unit : ∃ x ∈ (builtOf g src).units, x.1.inst = some i) : i ∈ (builtOf g src).parts.instances := by
  obtain ⟨_, mem, inst⟩ := unit
  exact (unit_named mem inst).1

theorem written_read {cx : TCtx} {pt : Point} {c : CallW} {n : String} {ps : List XParam}
    (ordinary : Prelude.implicitHeader n = false) :
    Returns (Prelude.callArgs cx pt c n ps)
      (fun r => ∀ x, r = some x → (expandArgs cx.sc pt c.site c.targs).1 = some x.1) := by
  have fail : ∀ x : List XArg × List FnTy, none = some x →
      (expandArgs cx.sc pt c.site c.targs).1 = some x.1 := fun _ h => nomatch h
  unfold Prelude.callArgs
  split
  · rename_i implicit
    rw [ordinary] at implicit
    cases implicit
  · unfold Prelude.writtenArgs
    split
    · exact returnsAfter fun _ => returnsAfter fun _ => returnsPure fail
    refine returnsAfter fun _ => ?_
    cases read : (expandArgs cx.sc pt c.site c.targs).1 with
    | none =>
      rw [read] at fail
      simp only
      exact returnsAfter fun _ => returnsPure fail
    | some xs =>
      rw [read] at fail
      simp only
      cases writtenFns cx.sc pt c.site c.targs with
      | none =>
        simp only
        exact returnsAfter fun _ => returnsPure fail
      | some φ =>
        simp only
        exact returnsPure fun x h => by
          cases h
          rfl

/-- Written arguments need neither a selected entry nor evaluation at a
literal vector. An operation that fails to fold may remain, a name may not. -/
theorem application_plain {g : Given} {src : SourceProgram} {sel : Modules.Select} {u : Modules.BoundUnit}
    (passed : ModulesPass g.modules g.types sel (ReadRecords.readProgram src) u)
    {a : Prelude.Application} {s : Prelude.Specialization}
    (mem : (a, s) ∈ (outerOf (builtOf g src)).apps) (ordinary : Prelude.implicitHeader a.name = false) :
    ∀ v ∈ a.consts, PlainConst v := by
  obtain ⟨i, m, f, d, pt, c, ps, xs, φ, σ, ρ, ψ, w⟩ := application_written mem
  obtain ⟨j, ⟨walked, plain⟩, rfl⟩ := instances_decoded passed i (unit_instance w.unit)
  have body : Defined g.modules g.types (ReadRecords.readProgram src) j.fn
      (NameScope.of g.modules g.types (ReadRecords.readProgram src) m f d) := ⟨m, f, d, w.found, rfl⟩
  have read := (written_read ordinary).run {} _ w.args
  rw [typeDecl_scope] at read
  obtain ⟨as, _, uses, _, consts, _⟩ := (walked.reading passed body).expand w.written
    (fun _ h => List.mem_append_right _ h) read
  have back := (walked.decoded passed body).1
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (w.actuals.symm.trans back))
  intro v hv
  rw [w.consts, consts] at hv
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hv
  exact substitutedPlain passed (walked.covered.scope body) plain
    (.inl ⟨c.site, .inr (uses _ (GeneratedProof.constant_mem hk))⟩) rfl (.self _)

#print axioms application_plain

end Kernel.ReadProgram
