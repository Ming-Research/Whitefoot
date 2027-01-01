module

public import Whitefoot.Prelude.LinkedSource
public import Whitefoot.SuppliedConditions
public import Whitefoot.DescribeStatements.Premises

/-!
# Reading a host boundary at the selected call

The caller and token offset select a host function before any arguments are
installed, alone or at an instance that has a name of its own. Its parameter
order and range modes come from that function and
the declaration at the same lookup.
-/

@[expose] public section


namespace Kernel

/-- A host call has the target linked at its token. Where none is linked there, it has the one
the program was read with. -/
theorem Prelude.linked_host {prm : RowParams} {tc : TypeCells Ty} {apps : List Prelude.Application}
    {fns : List (Fn Ty RelClause)} {calls : List ((String × Nat) × Prelude.CallName)}
    {caller : String} {offset : Nat} {t : CallTarget} {fn : HostFn} {names : List String}
    (target : (Prelude.linkedParams prm tc apps fns calls).target caller offset = some t)
    (host : t.kind = .host fn names false) :
    (calls.lookup (caller, offset) = none ∧ prm.target caller offset = some t) ∨
    ∃ f, ((calls.lookup (caller, offset) = some (.host f false) ∧ t = Prelude.hostTarget tc f false) ∨
        ∃ app : Prelude.HostInstance, calls.lookup (caller, offset) = some (.hostInstance app false) ∧ app.fn = f ∧
          t = { Prelude.hostTarget tc f false with name := app.id }) ∧ f.name = fn ∧
      (f.boundary.row.filter (·.cat == .writes)).map (·.root) = names := by
  simp only [Prelude.linkedParams] at target
  split at target
  · obtain ⟨_, _, _, _, _, rfl⟩ := Prelude.targetAtIndex_origin target
    cases host
  · rename_i f ends found
    cases target
    change TargetKind.host f.name ((f.boundary.row.filter (·.cat == .writes)).map (·.root)) ends =
      .host fn names false at host
    obtain ⟨name, writes, done⟩ := TargetKind.host.inj host
    subst ends
    exact .inr ⟨f, .inl ⟨found, rfl⟩, name, writes⟩
  · rename_i app ends found
    cases target
    change TargetKind.host app.fn.name ((app.fn.boundary.row.filter (·.cat == .writes)).map (·.root)) ends =
      .host fn names false at host
    obtain ⟨name, writes, done⟩ := TargetKind.host.inj host
    subst ends
    exact .inr ⟨app.fn, .inr ⟨app, found, rfl, rfl⟩, name, writes⟩
  · rename_i none_
    obtain ⟨old, read, inherited⟩ := Option.bind_eq_some_iff.mp target
    refine .inl ⟨none_, ?_⟩
    unfold Prelude.inheritedTarget at inherited
    split at inherited
    · cases inherited
      exact read
    · split at inherited
      · obtain ⟨_, found, checked⟩ := Option.bind_eq_some_iff.mp inherited
        obtain ⟨_, _, same⟩ := Option.bind_eq_some_iff.mp checked
        cases Option.some.inj same
        obtain ⟨_, _, _, _, _, rfl⟩ := Prelude.targetAtIndex_origin found
        cases host
      · cases inherited

namespace DeclarationAgrees

variable {R : Reader} {src : SourceProgram} {t : CallTarget} {sig : EntrySig (R.setting src)}
  {ty : (R.setting src).Ty} {written : List (R.setting src).Ty} {d : DeclaredFn (R.setting src)}

/-- Both reference modes erase to a reference in the body. Recover the
distinction before that erasure, directly from the target's parameters, which
pass a reference to selected entries as a run of them. -/
theorem boundary_parameters {T K : Type} {b : Boundary T K} {tyOf : T → (R.setting src).Ty}
    (decl : DeclarationAgrees R src t sig ty written d)
    (params : t.params = b.params.map fun p => (p.name, p.passed (R.setting src) tyOf)) :
    sig.params.map (·.1) = b.params.map (·.name) ∧
    sig.params.map (·.2.2) = b.params.map (·.mode != .owned) ∧
    ∀ p ∈ b.params, p.overRun (R.setting src) tyOf = (sig.ranges.lookup p.name).isSome := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [decl.params.1, params, List.map_map, Function.comp_def]
  · simp only [decl.modes, params, List.map_map, Function.comp_def, BoundaryParam.passed_owned]
  · intro p hp
    have range := decl.ranges (p.name, p.passed (R.setting src) tyOf)
      (by rw [params]; exact List.mem_map.mpr ⟨p, hp, rfl⟩)
    exact (BoundaryParam.passed_range tyOf p).symm.trans range.symm

/-- Preserve the ordinal in the signature, the declared parameter list,
the typed context, and the boundary, before erasing the reference mode. -/
theorem reference_at {T K : Type} {b : Boundary T K} {tyOf : T → (R.setting src).Ty}
    (decl : DeclarationAgrees R src t sig ty written d)
    (params : t.params = b.params.map fun p => (p.name, p.passed (R.setting src) tyOf))
    {i : Nat} {x : String} {u : (R.setting src).Ty} (atSig : sig.params[i]? = some (x, u, true)) :
    d.params[i]? = some x ∧ d.ctx.params[i]? = some (x, u) ∧
    ∃ p, b.params[i]? = some p ∧ p.name = x ∧ p.mode ≠ .owned ∧
      p.overRun (R.setting src) tyOf = (sig.ranges.lookup x).isSome := by
  obtain ⟨names, modes, ranges⟩ := decl.boundary_parameters (b := b) params
  have name : (b.params.map (·.name))[i]? = some x := by
    rw [← names, List.getElem?_map, atSig]
    rfl
  rw [List.getElem?_map] at name
  obtain ⟨p, atParam, same⟩ := Option.map_eq_some_iff.mp name
  have mode : some true = some (p.mode != .owned) := by
    have eq := congrArg (fun xs : List Bool => xs[i]?) modes
    simpa only [List.getElem?_map, atSig, atParam, Option.map_some] using eq
  refine ⟨?_, ?_, p, atParam, same, by simpa using mode.symm, ?_⟩
  · rw [decl.params.2, ← decl.params.1, List.getElem?_map, atSig]
    rfl
  · rw [decl.types, List.getElem?_map, atSig]
    rfl
  · rw [← same]
    exact ranges p (List.mem_of_getElem? atParam)

end DeclarationAgrees

private theorem selected_fn {T K : Type} {f : Fn T K} : ∀ {fs : Prog T K},
    (fs.map (·.name)).Nodup → f ∈ fs → fs.fn? f.name = some f
  | [], _, mem => by cases mem
  | g :: gs, nd, mem => by
    rw [List.map_cons, List.nodup_cons] at nd
    rcases List.mem_cons.mp mem with rfl | tail
    · simp [Prog.fn?]
    · have ne : (g.name == f.name) = false := by
        cases h : (g.name == f.name) with
        | false => rfl
        | true =>
          apply False.elim
          apply nd.1
          rw [beq_iff_eq.mp h]
          exact List.mem_map_of_mem tail
      simp only [Prog.fn?, List.find?_cons, ne]
      exact selected_fn nd.2 tail

/-- Use the declaration selected at the call token. The signature reader
copies the declared context, so filtering either list of invariant positions
preserves repetitions and order. Membership equivalence alone would not. -/
theorem DeclarationsAgree.selected_boundary {R : Reader} {src : SourceProgram}
    (declarations : DeclarationsAgree R src) {caller : String} {offset : Nat} {t : CallTarget}
    (target : (R.params src).target caller offset = some t)
    {f : Fn R.BodyTy R.Clause} (listed : f ∈ R.functions src)
    (unique : ((R.functions src).map (·.name)).Nodup)
    (name : t.name = f.name) {tyOf : R.BodyTy → (R.setting src).Ty}
    (params : t.params = f.boundary.params.map fun p => (p.name, p.passed (R.setting src) tyOf))
    {sig : EntrySig (R.setting src)} {ty : (R.setting src).Ty} {written : List (R.setting src).Ty}
    {d : DeclaredFn (R.setting src)}
    (signature : R.declaration src t.name = some (sig, ty, written))
    (declared : (R.stateParams src).declared t.name = some d) (context : sig.ctx = d.ctx) :
    boundaryOf (R.functions src) t.name = some f.boundary ∧
    DeclarationAgrees R src t sig ty written d ∧ ParameterClausesAgree sig d ∧
    ∀ p ∈ f.boundary.params, p.overRun (R.setting src) tyOf = (sig.ranges.lookup p.name).isSome := by
  obtain ⟨s, u, ws, decl, hs, hd, agree⟩ := declarations caller offset t target
  rw [signature] at hs
  rw [declared] at hd
  cases hs
  cases hd
  refine ⟨?_, agree, ?_, (agree.boundary_parameters (b := f.boundary) params).2.2⟩
  · rw [boundaryOf, name, selected_fn unique listed]
    rfl
  · intro x v _ k _
    rw [context]

end Kernel
