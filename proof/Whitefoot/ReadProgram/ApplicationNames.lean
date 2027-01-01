module

public import Whitefoot.ReadProgram.ReachedArguments

/-! # An application's name fixes its arguments

The library keeps one application for each name. Calls in different
functions can share it, so what the entry's checks give the arguments of one
call holds of the kept application only if the name fixes them. The name
holds the tokens of the types and constants, which read back exactly where
each type is applied as its declaration says. -/

@[expose] public section

namespace Kernel.ReadProgram
open L3 L3.ViewProof L3.LinkCapacity

/-- The types an ordinary call writes are applied at every walked instance. -/
theorem WrittenAt.applied {g : Given} {src : SourceProgram} {sel : Modules.Select} {u : Modules.BoundUnit}
    (passed : ModulesPass g.modules g.types sel (ReadRecords.readProgram src) u)
    {a : Prelude.Application} {i m f d pt c ps xs φ σ ρ ψ}
    (w : WrittenAt (builtOf g src) a i m f d pt c ps xs φ σ ρ ψ)
    (ordinary : Prelude.implicitHeader a.name = false) :
    ∀ t ∈ a.types, Applied (Inventory.ofProgram g.modules g.types (ReadRecords.readProgram src)) t ∧
      Scoped 0 0 t := by
  obtain ⟨j, ⟨walked, _⟩, rfl⟩ := instances_decoded passed i (unit_instance w.unit)
  have body : Defined g.modules g.types (ReadRecords.readProgram src) j.fn
      (NameScope.of g.modules g.types (ReadRecords.readProgram src) m f d) := ⟨m, f, d, w.found, rfl⟩
  have read := (written_read ordinary).run {} _ w.args
  rw [typeDecl_scope] at read
  have reading := walked.reading passed body
  obtain ⟨as, _, uses, types, _⟩ := reading.expand w.written (fun _ h => List.mem_append_right _ h) read
  have back := walked.decoded passed body
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (w.actuals.symm.trans back.1))
  obtain rfl := Option.some.inj (w.fns.symm.trans back.2)
  intro t ht
  rw [w.types, types] at ht
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp ht
  obtain ⟨x, hx, part⟩ := PartTypes.mem_typeParts hz
  exact RootValues.applied_at walked.complete.1 walked.applied (walked.complete.2 _ (.inl body)).1
    (reading.items.valid c.site x (uses x hx) z part)

/-- A specialization has as many types and constants as its header asks. -/
private theorem counted {name : String} {ts : List Ty} {cs : List CArg} {inv : Inventory}
    {z : Prelude.Specialization} (chosen : Prelude.specializationOf name ts cs inv = some z) :
    ∃ f, Prelude.function? name = some f ∧
      ts.length = ((expandParams f.scope f.header.generics).map L3.kindOf).count .ty := by
  unfold Prelude.specializationOf at chosen
  obtain ⟨f, found, built⟩ := Option.bind_eq_some_iff.mp chosen
  refine ⟨f, found, ?_⟩
  unfold Prelude.Function.instantiate Prelude.Function.instantiateIn at built
  obtain ⟨_, agree, _⟩ := Option.bind_eq_some_iff.mp built
  have kinds : kindsAgree (expandParams f.scope f.header.generics)
      (ts.map XArg.ty ++ (cs.map (CArg.subst [])).map XArg.c) = true := by
    by_cases yes : kindsAgree (expandParams f.scope f.header.generics)
        (ts.map XArg.ty ++ (cs.map (CArg.subst [])).map XArg.c) = true
    · exact yes
    · simp [guard, yes, show (failure : Option Unit) = none from rfl] at agree
  unfold kindsAgree at kinds
  rw [eq_of_beq kinds, List.map_append, List.count_append]
  have one : ∀ xs : List Ty, ((xs.map XArg.ty).map XArg.kindOf).count .ty = xs.length := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.map_cons, XArg.kindOf, List.count_cons_self, ih, List.length_cons]
  have none : ∀ xs : List CArg, ((xs.map XArg.c).map XArg.kindOf).count .ty = 0 := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rw [List.map_cons, List.map_cons, XArg.kindOf, List.count_cons_of_ne (by decide)]
      exact ih
  rw [one, none] <;> rfl

private theorem typesBack {inv : Inventory} (decls : Declarations inv) :
    ∀ xs ys : List Ty, (∀ t ∈ xs, Applied inv t ∧ Scoped 0 0 t) → (∀ t ∈ ys, Applied inv t ∧ Scoped 0 0 t) →
      xs.map (Ty.toTyRef 0) = ys.map (Ty.toTyRef 0) → xs = ys
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, eq => nomatch eq
  | _ :: _, [], _, _, eq => nomatch eq
  | x :: xs, y :: ys, hx, hy, eq => by
    rw [List.map_cons, List.map_cons] at eq
    obtain ⟨head, tail⟩ := List.cons.inj eq
    have one := constReadback.2.1 inv 0 0 x [] 0 decls (hx x List.mem_cons_self).1 (hx x List.mem_cons_self).2
    have two := constReadback.2.1 inv 0 0 y [] 0 decls (hy y List.mem_cons_self).1 (hy y List.mem_cons_self).2
    dsimp only at one two
    rw [head] at one
    obtain rfl := (Prod.mk.inj (Option.some.inj (one.symm.trans two))).1
    rw [typesBack decls xs ys (fun t h => hx t (List.mem_cons_of_mem _ h))
      (fun t h => hy t (List.mem_cons_of_mem _ h)) tail]

private theorem constsBack : ∀ xs ys : List CArg, xs.map (CArg.toTyRef 0) = ys.map (CArg.toTyRef 0) → xs = ys
  | [], [], _ => rfl
  | [], _ :: _, eq => nomatch eq
  | _ :: _, [], eq => nomatch eq
  | x :: xs, y :: ys, eq => by
    rw [List.map_cons, List.map_cons] at eq
    obtain ⟨head, tail⟩ := List.cons.inj eq
    have one := constReadback.1 0 x [] 0
    have two := constReadback.1 0 y [] 0
    dsimp only at one two
    rw [head] at one
    obtain rfl := (Prod.mk.inj (Option.some.inj (one.symm.trans two))).1
    rw [constsBack xs ys tail]

/-- Two written calls whose applications share a name supply the same
function with the same types and constants. -/
theorem sameApplication {g : Given} {src : SourceProgram} {sel : Modules.Select} {u : Modules.BoundUnit}
    (passed : ModulesPass g.modules g.types sel (ReadRecords.readProgram src) u)
    {a a' : Prelude.Application} {i m f d pt c ps xs φ σ ρ ψ} {i' m' f' d' pt' c' ps' xs' φ' σ' ρ' ψ'}
    (w : WrittenAt (builtOf g src) a i m f d pt c ps xs φ σ ρ ψ)
    (w' : WrittenAt (builtOf g src) a' i' m' f' d' pt' c' ps' xs' φ' σ' ρ' ψ')
    (same : a.id = a'.id) (ordinary : Prelude.implicitHeader a.name = false) :
    a.name = a'.name ∧ a.types = a'.types ∧ a.consts = a'.consts := by
  obtain ⟨fns, key⟩ := w.key
  obtain ⟨fns', key'⟩ := w'.key
  have inst := name_injective (key.symm.trans (same.trans key'))
  have name : a.name = a'.name := Modules.DeclRef.prel.inj (congrArg Modules.Inst.fn inst)
  have tys := congrArg Modules.Inst.tys inst
  dsimp only at tys
  obtain ⟨_, chosen⟩ := w.chosen
  obtain ⟨_, chosen'⟩ := w'.chosen
  obtain ⟨h, found, count⟩ := counted chosen
  obtain ⟨h', found', count'⟩ := counted chosen'
  rw [name] at found
  cases Option.some.inj (found.symm.trans found')
  have lengths : (a.types.map (Ty.toTyRef 0)).length = (a'.types.map (Ty.toTyRef 0)).length := by
    rw [List.length_map, List.length_map, count, count']
  obtain ⟨types, consts⟩ := List.append_inj tys lengths
  have decls := (moduleVerdictSources _ _ sel _ u passed).1.declarations
  exact ⟨name, typesBack decls _ _ (w.applied passed ordinary) (w'.applied passed (name ▸ ordinary)) types,
    constsBack _ _ consts⟩

namespace Parallel

/-- The application the library keeps for a call in a reached function has
literal constants in range and types with a layout, whichever call it was
read from. -/
theorem keptArguments {g : Given} {src : SourceProgram} {e : SuccessfulEntry}
    (same : EntryOfProgram e g src) {call : OuterCall} {a kept : Prelude.Application}
    {s z : Prelude.Specialization} (mem : call ∈ (outerOf (builtOf g src)).calls)
    (named : call.called = .inl (a, s)) (caller : EntryReaches e (builtOf g src) call.caller)
    (listed : (kept, z) ∈ (outerOf (builtOf g src)).apps) (id : kept.id = a.id)
    (ordinary : Prelude.implicitHeader kept.name = false) :
    (∀ t ∈ kept.types, RootValues.Closed e t) ∧ ∀ v ∈ kept.consts, ∃ n, v = .lit n ∧ n < 2^64 := by
  obtain ⟨sel, u, passed⟩ := e.modules
  rw [same.modules, same.types, same.program] at passed
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, w, _⟩ := call_written mem named
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, k⟩ := application_written listed
  obtain ⟨name, types, consts⟩ := sameApplication passed k w id ordinary
  rw [types, consts]
  exact reachedArguments same mem named caller (name ▸ ordinary)

end Parallel

#print axioms sameApplication
#print axioms Parallel.keptArguments

end Kernel.ReadProgram
