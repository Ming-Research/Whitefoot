module

public import Whitefoot.ReadProgram.LinkArguments
public import Whitefoot.ReadProgram.ReachedCallees
public import Whitefoot.ReadProgram.WrittenArguments

/-! # The arguments of a supplied call the entry reaches

An application in a function no entry reaches may keep a slot count that does
not evaluate. Where the entry reaches the caller, its checks evaluated every
constant the call writes, so each is a literal in range, and they requested
every nominal of its type arguments, so each has a layout. -/

@[expose] public section

namespace Kernel.ReadProgram.Parallel
open L3 L3.LinkCapacity RootArguments

/-- The program an entry selects is the one read. -/
structure EntryOfProgram (e : SuccessfulEntry) (g : Given) (src : SourceProgram) : Prop where
  modules : e.pr = g.modules
  types : e.l3 = g.types
  program : e.p = ReadRecords.readProgram src

theorem reachedArguments {g : Given} {src : SourceProgram} {e : SuccessfulEntry}
    (same : EntryOfProgram e g src) {call : OuterCall} {a : Prelude.Application} {s : Prelude.Specialization}
    (mem : call ∈ (outerOf (builtOf g src)).calls) (named : call.called = .inl (a, s))
    (caller : EntryReaches e (builtOf g src) call.caller) (ordinary : Prelude.implicitHeader a.name = false) :
    (∀ t ∈ a.types, RootValues.Closed e t) ∧ ∀ v ∈ a.consts, ∃ n, v = .lit n ∧ n < 2^64 := by
  obtain ⟨k, reach, name⟩ := caller
  obtain ⟨i, m, f, d, pt, c, ps, xs, φ, σ, ρ, ψ, w, x, unit, inst, unitName⟩ := call_written mem named
  obtain ⟨inside, called⟩ := unit_named unit inst
  obtain rfl : i = e.enc.pack k := name_injective (called.symm.trans (unitName.symm.trans name))
  obtain ⟨sel, u, passed⟩ := e.modules
  have passed' : ModulesPass g.modules g.types sel (ReadRecords.readProgram src) u := by
    rw [← same.modules, ← same.types, ← same.program]
    exact passed
  obtain ⟨j, ⟨walked, _⟩, key⟩ := instances_decoded passed' _ inside
  have fn : k.fn = j.fn := by
    rw [← e.faithful.2.1 k, key, encoding_faithful.2.1 j]
  have body : Defined g.modules g.types (ReadRecords.readProgram src) j.fn
      (NameScope.of g.modules g.types (ReadRecords.readProgram src) m f d) := by
    have found := w.found
    rw [e.faithful.2.1 k, fn] at found
    exact ⟨m, f, d, found, rfl⟩
  have read := (written_read ordinary).run {} _ w.args
  rw [typeDecl_scope] at read
  have reading := walked.reading passed' body
  obtain ⟨as, _, uses, _, consts, _⟩ := reading.expand w.written
    (fun _ h => List.mem_append_right _ h) read
  have defined : Defined e.pr e.l3 e.p k.fn
      (NameScope.of g.modules g.types (ReadRecords.readProgram src) m f d) := by
    rw [fn, same.modules, same.types, same.program]
    exact body
  obtain ⟨_, kinds, _⟩ := definition_facts e (rootInstanceChecks e).1 k _ reach defined
  have back := ((rootInstanceChecks e).1 k reach).1 _ (instance_of_defined defined)
  have actual := w.actuals
  have inv : (builtOf g src).parts.inv = e.inv := by
    rw [SuccessfulEntry.inv, same.modules, same.types, same.program] <;> rfl
  rw [inv] at actual
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (actual.symm.trans back.1))
  have functions := w.fns
  rw [inv] at functions
  obtain rfl := Option.some.inj (functions.symm.trans back.2.1)
  have bounded := reached e k reach
  constructor
  · intro t ht
    rw [w.types] at ht
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp ht
    have home : RootValues.Reading e.pr e.l3 e.p
        (NameScope.of g.modules g.types (ReadRecords.readProgram src) m f d) := by
      rw [same.modules, same.types, same.program]
      exact reading
    exact ((home.actuals (entrySupply e) reach defined w.written _ read).1 z hz).closed
  intro v hv
  rw [w.consts, consts] at hv
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hv
  have used := uses _ (GeneratedProof.constant_mem hz)
  have full : fullArgument _ (L3.header _) (.constant z) = true :=
    reading.items.full c.site _ used _ (.self _)
  rw [fullArgument] at full
  have length := (const_length kinds).trans
    (show _ = (L3.header (NameScope.of g.modules g.types (ReadRecords.readProgram src) m f d)).count .const by
      rw [PartTypes.header_consts] <;> rfl)
  have closed : (z.subst (constants k.args)).closed = true :=
    inScope_closed (subst_scoped (Nat.le_of_eq length.symm) (fun y hy => by
      obtain ⟨n, rfl, _⟩ := bounded _ (GeneratedProof.constant_mem hy) y (.self _)
      rfl) z full)
  exact substituted e reach bounded defined (.inl ⟨c.site, .inr used⟩) rfl (.self _) closed

#print axioms reachedArguments

end Kernel.ReadProgram.Parallel
