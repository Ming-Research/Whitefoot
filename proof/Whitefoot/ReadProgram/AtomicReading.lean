module

public import Whitefoot.ReadProgram.Released
public import Whitefoot.ReadBodies.AtomicAuthority

/-! # Atomic authority at the ownership reader's actual inputs [SHARE-2] -/

@[expose] public section

namespace Kernel.ReadProgram

local instance atomicReadingTyEq : DecidableEq Ty := Ty.decEq

/-- The callback is indexed by the same function and node as the ownership
judgment. Missing signatures or write information leave no typing. -/
def Parallel.atomicReading (r : Parallel) (pr : Nat → Nat → Query Ty → Bool)
    (base : SourceTyping) : Option SourceTyping := do
  let inp ← Laws.ownershipInputs r.built r.outer
  r.calls.points.bodies.atomicTyping inp pr base

namespace Laws

theorem inputFields {b : Built} {o : Outer} {inp : ReadBodies.Inputs Ty}
    (found : ownershipInputs b o = some inp) :
    inp.src = b.source ∧ inp.prm = rowInputs b o (selectedOf b) ∧
    inp.atomicModules = b.atomicModules ∧ inp.types = b.types := by
  unfold ownershipInputs bodyInputs at found
  obtain ⟨_, _, eq⟩ := Option.bind_eq_some_iff.mp found
  cases eq
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Both modules come from declaration identities. In particular, resolving
a handle through an alias does not make the caller the state owner. -/
theorem atomicOwners {b : Built} {fn : String} {pos : SPos} {i : Nat}
    {writer owner : Modules.ModId}
    (found : b.atomicModules fn pos i = some (writer, owner)) :
    ∃ caller name handle id ts cs fs stateName,
      b.callable? fn = some caller ∧ caller.inst.fn = .decl writer name ∧
      b.handleAt fn pos i = some handle ∧
      b.relationInput.cells.state handle = some (.named id ts cs fs) ∧
      id.toRef b.parts.raw.stdRoot = .decl owner stateName := by
  unfold Built.atomicModules at found
  obtain ⟨caller, hc, found⟩ := Option.bind_eq_some_iff.mp found
  split at found <;> try solve | cases found
  rename_i name hcId
  obtain ⟨handle, hh, found⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨state, hs, found⟩ := Option.bind_eq_some_iff.mp found
  cases state <;> try solve | cases found
  rename_i id ts cs fs
  dsimp only at found
  cases ho : id.toRef b.parts.raw.stdRoot with
  | prel n => rw [ho] at found; cases found
  | decl m stateName =>
    rw [ho] at found
    cases found
    exact ⟨caller, name, handle, id, ts, cs, fs, stateName, hc, hcId, hh, hs, ho⟩

variable {g : Given} {p : SourceProgram} {r : Parallel}

/-- Installing the walk changes the release fields alone. Both authority
queries are exactly those of the executable rows. -/
theorem atomicInputs (read : readParallel g p = .ok r)
    {pr : Nat → Nat → Query Ty → Bool} {base ty : SourceTyping}
    (typed : r.atomicReading pr base = some ty) :
    ∃ inp, ownershipInputs r.built r.outer = some inp ∧
      inp.src = r.code.base.source ∧ inp.atomicModules = r.built.atomicModules ∧
      r.code.base.params = r.calls.points.bodies.params inp.tc inp.prm ∧
      inp.prm.settles = r.code.base.params.settles ∧
      inp.prm.readOnlyTarget = r.code.base.params.readOnlyTarget ∧
      r.calls.points.bodies.atomicTyping inp pr base = some ty := by
  obtain ⟨inp, found, installed⟩ := installedInputs read
  obtain ⟨source, rows, modules, _⟩ := inputFields found
  unfold Parallel.atomicReading at typed
  rw [found] at typed
  have src := (parallelSource read).2.2.1
  change r.code.base.source = (builtOf g p).source at src
  rw [← (parallelSource read).1] at src
  rw [← rows] at installed
  refine ⟨inp, found, source.trans src.symm, modules, installed, ?_, ?_, typed⟩
  · rw [installed]; rfl
  · rw [installed]; rfl

/-- Even an empty list of write sites requires a real begin node and a
binding there at the same ordinal. This is the body lookup, before the
site code checks the inverse source mapping. -/
theorem bindingNode {bodies : ReadBodies.ReadBodies Ty} {inp : ReadBodies.Inputs Ty}
    {pr : Nat → Nat → Query Ty → Bool} {fn : String} {pos : SPos} {k : Nat}
    {sites : Bool × List String}
    (read : bodies.bindingSites inp pr fn pos k = some sites) :
    ∃ i j name, bodies.nodeAt fn (pos, 0) = some (i, j) ∧
      ReadBodies.bindingAt bodies.prog i j k = some name := by
  unfold ReadBodies.ReadBodies.bindingSites at read
  obtain ⟨_, _, read⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨_, located, _⟩ := Option.bind_eq_some_iff.mp read
  unfold ReadBodies.ReadBodies.locatedAtomicWrites at located
  obtain ⟨_, writes, _⟩ := Option.bind_eq_some_iff.mp located
  unfold ReadBodies.ReadBodies.atomicWrites at writes
  obtain ⟨_, _, writes⟩ := Option.bind_eq_some_iff.mp writes
  obtain ⟨_, _, writes⟩ := Option.bind_eq_some_iff.mp writes
  obtain ⟨_, _, writes⟩ := Option.bind_eq_some_iff.mp writes
  obtain ⟨⟨_, _⟩, _, writes⟩ := Option.bind_eq_some_iff.mp writes
  obtain ⟨⟨i, j⟩, node, writes⟩ := Option.bind_eq_some_iff.mp writes
  obtain ⟨name, atNode, _⟩ := Option.bind_eq_some_iff.mp writes
  exact ⟨i, j, name, node, atNode⟩

end Laws
end Kernel.ReadProgram

#print axioms Kernel.ReadProgram.Laws.atomicOwners
#print axioms Kernel.ReadProgram.Laws.atomicInputs
#print axioms Kernel.ReadProgram.Laws.bindingNode
