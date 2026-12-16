import Whitefoot.TypeProof.Calls
import Whitefoot.TypeProof.Closure
import Whitefoot.TypeProof.ConstArgs
import Whitefoot.TypeProof.Generated
import Whitefoot.TypeProof.PartTypes

/-! # Owned parts and the heap requirement of a function (L3, piece 14.3)

The queue contains encoded types. First follow the steps of the supplied
parameters on those encodings. Then use TYPE-12 to relate the steps to
owned parts, including parts of an instance whose checks fail.
-/

namespace Kernel
open Modules (Params TyRef Inst DeclRef)
open L3

namespace PartsWalk

variable {pr : Params} {start x : TyRef} {q seen done : List TyRef} {fuel more : Nat} {b : Bool}

private theorem stable (le : fuel ≤ more) (h : Modules.partsLoop pr fuel q seen = some b) :
    Modules.partsLoop pr more q seen = some b := by
  induction fuel generalizing more q seen with
  | zero =>
    cases q with
    | nil => simpa only [Modules.partsLoop] using h
    | cons => cases h
  | succ k ih =>
    cases more with
    | zero => cases le
    | succ n =>
      cases q with
      | nil => exact h
      | cons r rs =>
        rw [Modules.partsLoop] at h ⊢
        split at h <;> rename_i test
        · rw [ite_eq_left test]
          exact h
        · rw [ite_eq_right test]
          exact ih (Nat.le_of_succ_le_succ le) h

private theorem holds_stable (le : fuel ≤ more) (h : Modules.holdsHeap pr fuel x = some b) :
    Modules.holdsHeap pr more x = some b := by
  unfold Modules.holdsHeap at h ⊢
  exact stable le h

private theorem nodup_fold (xs acc : List TyRef) (nd : acc.Nodup) :
    (xs.foldl (fun ys r => if ys.contains r then ys else ys ++ [r]) acc).Nodup := by
  induction xs generalizing acc with
  | nil => exact nd
  | cons x xs ih =>
    rw [List.foldl_cons]
    apply ih
    split
    · exact nd
    · rename_i h
      have fresh : x ∉ acc := fun hx => h (List.contains_iff_mem.mpr hx)
      refine List.nodup_append.mpr ⟨nd, by simp, ?_⟩
      intro r hr y hy eq
      obtain rfl := List.mem_singleton.mp hy
      exact fresh (eq ▸ hr)

private def edge (pr : Params) (r s : TyRef) : Prop := s ∈ pr.partStep r

private def fresh (pr : Params) (x : TyRef) (seen : List TyRef) :=
  Modules.dedup ((pr.partStep x).filter (!seen.contains ·))

private theorem fresh_mem {y : TyRef} :
    y ∈ fresh pr x seen ↔ edge pr x y ∧ y ∉ seen := by
  simp [fresh, mem_dedup, edge]

/-- The processed prefix and the queue partition the discovered references.
Each processed reference has already contributed every outgoing step. -/
private structure Queue (pr : Params) (start : TyRef) (done q seen : List TyRef) : Prop where
  order : seen = done ++ q
  unique : seen.Nodup
  first : start ∈ seen
  reached : ∀ r ∈ seen, Walk (edge pr) start r
  processed : ∀ r ∈ done, pr.ownStorageOnHeap r ≠ true ∧ ∀ s, edge pr r s → s ∈ seen

private theorem Queue.advance (h : Queue pr start done (x :: q) seen)
    (miss : pr.ownStorageOnHeap x ≠ true) :
    Queue pr start (done ++ [x]) (q ++ fresh pr x seen) (seen ++ fresh pr x seen) := by
  have hx := h.reached x (by rw [h.order]; exact List.mem_append_right _ List.mem_cons_self)
  refine ⟨by simp only [h.order, List.append_assoc, List.cons_append, List.nil_append],
    List.nodup_append.mpr ⟨h.unique, ?_, ?_⟩,
    List.mem_append_left _ h.first, ?_, ?_⟩
  · exact nodup_fold ((pr.partStep x).filter (!seen.contains ·)) [] (by simp)
  · intro r hr s hs eq
    exact (fresh_mem.mp hs).2 (eq ▸ hr)
  · intro r hr
    rcases List.mem_append.mp hr with old | new
    · exact h.reached _ old
    · exact GeneratedProof.joinWalk hx (.next x r r (fresh_mem.mp new).1 (.refl r))
  · intro r hr
    rcases List.mem_append.mp hr with old | last
    · obtain ⟨noHeap, closed⟩ := h.processed r old
      exact ⟨noHeap, fun s step => List.mem_append_left _ (closed s step)⟩
    · obtain rfl := List.mem_singleton.mp last
      refine ⟨miss, fun s step => List.mem_append.mpr ?_⟩
      by_cases hs : s ∈ seen
      · exact .inl hs
      · exact .inr (fresh_mem.mpr ⟨step, hs⟩)

private theorem walk_mem {r s : TyRef} (path : Walk (edge pr) r s)
    (closed : ∀ x ∈ seen, ∀ y, edge pr x y → y ∈ seen) (hr : r ∈ seen) : s ∈ seen := by
  induction path with
  | refl => exact hr
  | next i j _ step _ ih => exact ih (closed i hr j step)

/-- Running out of fuel leaves at least one reachable reference beyond
the processed prefix, in every list covering the reachable references. -/
private def Answer (pr : Params) (start : TyRef) (used : Nat) : Option Bool → Prop
  | none => ∀ refs : List TyRef, (∀ r, Walk (edge pr) start r → r ∈ refs) → used < refs.length
  | some b => b = true ↔ ∃ r, Walk (edge pr) start r ∧ pr.ownStorageOnHeap r = true

private theorem Queue.empty (h : Queue pr start done [] seen) (used : Nat) :
    Answer pr start used (some false) := by
  have eq : seen = done := h.order.trans (List.append_nil _)
  subst done
  constructor
  · intro bad
    cases bad
  · rintro ⟨r, path, hit⟩
    have mem := walk_mem path (fun x hx => (h.processed x hx).2) h.first
    exact absurd hit (h.processed r mem).1

private theorem loop (fuel : Nat) (h : Queue pr start done q seen) :
    Answer pr start (done.length + fuel) (Modules.partsLoop pr fuel q seen) := by
  induction fuel generalizing done q seen with
  | zero =>
    cases q with
    | nil => exact h.empty _
    | cons x q =>
      intro refs cover
      have sub : seen ⊆ refs := fun r hr => cover r (h.reached r hr)
      have bound := h.unique.length_le_of_subset sub
      rw [h.order, List.length_append, List.length_cons] at bound
      omega
  | succ k ih =>
    cases q with
    | nil => exact h.empty _
    | cons x q =>
      rw [Modules.partsLoop]
      split
      · rename_i hit
        have hx : x ∈ seen := by rw [h.order]; exact List.mem_append_right _ List.mem_cons_self
        exact ⟨fun _ => ⟨x, h.reached x hx, hit⟩, fun _ => rfl⟩
      · rename_i miss
        have step := ih (h.advance miss)
        rw [List.length_append, List.length_singleton, Nat.add_assoc, Nat.add_comm 1 k] at step
        exact step

private theorem holds (pr : Params) (fuel : Nat) (start : TyRef) :
    Answer pr start fuel (Modules.holdsHeap pr fuel start) := by
  have init : Queue pr start [] [start] [start] := by
    refine ⟨rfl, by simp, List.mem_cons_self, ?_, by simp⟩
    intro r hr
    obtain rfl := List.mem_singleton.mp hr
    exact .refl _
  simpa only [List.length_nil, Nat.zero_add, Modules.holdsHeap] using loop fuel init

/-! ## Reading the two columns of TYPE-12 -/

variable {inv : Inventory} {t u : Ty}

/-- Each step from a part is queried on a complete encoding. -/
private theorem columns (proj : HeapProjection) (rows : UsesRows pr inv)
    (decls : Declarations inv) (ok : Applied inv t ∧ Scoped 0 0 t) :
    (pr.ownStorageOnHeap (t.toTyRef 0) = true ↔ OwnHeap inv t) ∧
    pr.partStep (t.toTyRef 0) = (ownedStepTys inv t).map (Ty.toTyRef 0) := by
  have read : Ty.ofTyRef inv 0 ((t.toTyRef 0).length + 1) (t.toTyRef 0) = some (t, []) := by
    simpa only [Nat.add_zero, List.append_nil] using
      constReadback.2.1 inv 0 0 t [] 0 decls ok.1 ok.2
  have decoded : L3.decode inv (t.toTyRef 0) = some t := by
    simp only [L3.decode, read]
  rw [rows.1, rows.2]
  exact proj inv pr _ _ decoded

private theorem child (decls : Declarations inv) (ok : Applied inv t ∧ Scoped 0 0 t)
    (step : u ∈ ownedStepTys inv t) : Applied inv u ∧ Scoped 0 0 u :=
  PartTypes.ownedPart_applied decls ok (Reach.step _ _ _ step (Reach.refl _))

private theorem part_of_walk (proj : HeapProjection) (rows : UsesRows pr inv)
    (decls : Declarations inv) (path : Walk (edge pr) start x)
    (ok : Applied inv t ∧ Scoped 0 0 t) (eq : t.toTyRef 0 = start) :
    ∃ u, OwnedPart inv t u ∧ u.toTyRef 0 = x := by
  induction path generalizing t with
  | refl => exact ⟨t, Reach.refl _, eq⟩
  | next r s _ step _ ih =>
    unfold edge at step
    rw [← eq, (columns proj rows decls ok).2] at step
    obtain ⟨v, hv, code⟩ := List.mem_map.mp step
    obtain ⟨w, rest, last⟩ := ih (child decls ok hv) code
    exact ⟨w, Reach.step _ _ _ hv rest, last⟩

private theorem walk_of_part (proj : HeapProjection) (rows : UsesRows pr inv)
    (decls : Declarations inv) (ok : Applied inv t ∧ Scoped 0 0 t)
    (path : OwnedPart inv t u) : Walk (edge pr) (t.toTyRef 0) (u.toTyRef 0) := by
  unfold OwnedPart at path
  induction path with
  | refl => exact .refl _
  | step a v _ step _ ih =>
    refine .next _ (v.toTyRef 0) _ ?_ (ih (child decls ok step))
    unfold edge
    rw [(columns proj rows decls ok).2]
    exact List.mem_map_of_mem step

private theorem walksParts (proj : HeapProjection) (parts : PartTypesFinite)
    (rows : UsesRows pr inv) (reg : Regular inv) (ok : Applied inv t ∧ Scoped 0 0 t)
    (fuel : Nat) : WalksParts pr fuel inv t := by
  refine ⟨?_, ?_, fun _ _ le ans => holds_stable le ans⟩
  · intro b ans
    have h := holds pr fuel (t.toTyRef 0)
    rw [ans, Answer] at h
    rw [h]
    constructor
    · rintro ⟨r, path, hit⟩
      obtain ⟨v, hv, rfl⟩ := part_of_walk proj rows reg.1 path ok rfl
      have good := PartTypes.ownedPart_applied reg.1 ok hv
      exact ⟨v, hv, (columns proj rows reg.1 good).1.mp hit⟩
    · rintro ⟨v, hv, hit⟩
      have good := PartTypes.ownedPart_applied reg.1 ok hv
      exact ⟨_, walk_of_part proj rows reg.1 ok hv, (columns proj rows reg.1 good).1.mpr hit⟩
  · obtain ⟨xs, nd, exactParts⟩ := parts inv t reg ok.1
    refine ⟨xs, nd, exactParts, ?_⟩
    cases ans : Modules.holdsHeap pr xs.length (t.toTyRef 0) with
    | some => rfl
    | none =>
      have h := holds pr xs.length (t.toTyRef 0)
      rw [ans, Answer] at h
      have longer := h (xs.map (Ty.toTyRef 0)) (by
        intro r path
        obtain ⟨v, hv, code⟩ := part_of_walk proj rows reg.1 path ok rfl
        exact List.mem_map.mpr ⟨v, (exactParts v).mpr hv, code⟩)
      rw [List.length_map] at longer
      exact (Nat.lt_irrefl _ longer).elim

/-! ## A function's own use of the heap -/

private def Allocates (pr : Params) (p : Modules.Program) (i : Inst) : Prop :=
  ∃ k result site, Modules.CallStep.op k result site ∈ Modules.callsOf pr p i ∧
    Modules.heapAllocating pr k result = true

private theorem allocates_iff (pr : Params) (p : Modules.Program) (i : Inst) :
    (Modules.callsOf pr p i).any (fun
      | .op k t _ => Modules.heapAllocating pr k t
      | _ => false) = true ↔ Allocates pr p i := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨step, mem, hit⟩
    cases step with
    | inst => cases hit
    | op k t s => exact ⟨k, t, s, mem, hit⟩
  · rintro ⟨k, t, s, mem, hit⟩
    exact ⟨.op k t s, mem, hit⟩

private theorem has_hit {refs : List TyRef} :
    (refs.map (Modules.holdsHeap pr fuel)).contains (some true) = true ↔
      ∃ r ∈ refs, Modules.holdsHeap pr fuel r = some true := by
  rw [List.contains_iff_mem, List.mem_map]

/-- One hit suffices even if other walks ran out of fuel. A negative
answer requires a completed walk for every reference. -/
private theorem uses_answer {p : Modules.Program} {i : Inst}
    (ans : Modules.usesHeapOnOwn pr fuel p i = some b) :
    (∀ more, fuel ≤ more → Modules.usesHeapOnOwn pr more p i = some b) ∧
    ((b = true ∧ (Allocates pr p i ∨
      ∃ r ∈ Modules.typesOf p i, Modules.holdsHeap pr fuel r = some true)) ∨
     (b = false ∧ ¬ Allocates pr p i ∧
      ∀ r ∈ Modules.typesOf p i, Modules.holdsHeap pr fuel r = some false)) := by
  simp only [Modules.usesHeapOnOwn] at ans ⊢
  split at ans
  · rename_i hit
    cases ans
    refine ⟨fun _ _ => ?_, .inl ⟨rfl, .inl ((allocates_iff pr p i).mp hit)⟩⟩
    rw [ite_eq_left hit]
  · rename_i noCall
    simp only [ite_eq_right noCall]
    split at ans
    · rename_i hit
      cases ans
      obtain ⟨r, mem, h⟩ := has_hit.mp hit
      refine ⟨?_, .inl ⟨rfl, .inr ⟨r, mem, h⟩⟩⟩
      intro more le
      have later : Modules.holdsHeap pr more r = some true := holds_stable le h
      rw [ite_eq_left (has_hit.mpr ⟨r, mem, later⟩)]
    · rename_i miss
      split at ans
      · rename_i all
        cases ans
        have clear : ∀ r ∈ Modules.typesOf p i, Modules.holdsHeap pr fuel r = some false := by
          intro r hr
          have mem : Modules.holdsHeap pr fuel r ∈
              (Modules.typesOf p i).map (Modules.holdsHeap pr fuel) := List.mem_map_of_mem hr
          obtain ⟨v, eq⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp all _ mem)
          cases v with
          | false => exact eq
          | true => exact (miss (has_hit.mpr ⟨r, hr, eq⟩)).elim
        refine ⟨?_, .inr ⟨rfl, fun h => noCall ((allocates_iff pr p i).mpr h), clear⟩⟩
        intro more le
        have eq : (Modules.typesOf p i).map (Modules.holdsHeap pr more) =
            (Modules.typesOf p i).map (Modules.holdsHeap pr fuel) := by
          apply List.map_congr_left
          intro r hr
          exact (holds_stable le (clear r hr)).trans (clear r hr).symm
        rw [eq, ite_eq_right miss, ite_eq_left all]
      · cases ans

end PartsWalk

open PartsWalk

theorem heapWalkDecides_of (proj : HeapProjection) (parts : PartTypesFinite)
    (verdicts : ModuleVerdictSources) (roots : SuccessfulRootsHold) : HeapWalkDecides := by
  constructor
  · intro pr fuel inv t rows reg concrete
    exact walksParts proj parts rows reg ⟨concrete.1, concrete.2.1⟩ fuel
  · intro pr l3 sel p u passed enc faithful view r entry i reach
    dsimp only
    intro fuel b ans
    obtain ⟨stableUse, result⟩ := uses_answer ans
    refine ⟨stableUse, ?_⟩
    intro rows success
    have reg := (verdicts pr l3 sel p u passed).2.2.1
    have types := (view r entry i reach).2.2.2.2.2.2.2
    have correct (t : Ty) (ht : TypeRoot pr l3 p i t) :=
      let concrete := (roots enc faithful pr l3 sel p u passed view r entry success i reach t ht).2.1
      (walksParts proj parts rows reg (t := t) ⟨concrete.1, concrete.2.1⟩ fuel).1
    rcases result with ⟨hit, call | ⟨ref, mem, found⟩⟩ | ⟨miss, noCall, clear⟩
    · exact ⟨fun _ => .inl call, fun _ => hit⟩
    · obtain ⟨t, ht, rfl⟩ := (types ref).mp mem
      exact ⟨fun _ => .inr ⟨t, ht, (correct t ht true found).mp rfl⟩, fun _ => hit⟩
    · constructor
      · intro hit
        cases miss.symm.trans hit
      · rintro (call | ⟨t, ht, holds⟩)
        · exact (noCall call).elim
        · have found := clear _ ((types _).mpr ⟨t, ht, rfl⟩)
          cases (correct t ht false found).mpr holds

namespace PartsWalk

/-! ## Roots before instance success -/

private theorem counts (xs : List Argument) :
    (typeParts xs).length = (xs.map Argument.kind).count .ty ∧
    (constants xs).length = (xs.map Argument.kind).count .const := by
  unfold constants
  induction xs with
  | nil => exact ⟨rfl, rfl⟩
  | cons x xs ih =>
    cases x <;> simp only [typeParts, typePart, Option.toList, List.singleton_append,
      List.nil_append, List.map_cons, Argument.kind, List.count_cons, List.filterMap_cons,
      List.length_cons, ih.1, ih.2] <;> exact ⟨rfl, rfl⟩

private theorem const_scoped {c : CArg} (h : c.closed = true) : ConstScoped 0 c := by
  induction c with
  | lit | named => trivial
  | param => cases h
  | op _ _ _ left right =>
    rw [CArg.closed, Bool.and_eq_true] at h
    exact ⟨left h.1, right h.2⟩

private theorem constants_scoped {xs : List Argument} (h : closedArgs xs = true) :
    ∀ c ∈ constants xs, ConstScoped 0 c := by
  induction xs with
  | nil => intro c hc; cases hc
  | cons a xs ih =>
    rw [closedArgs, Bool.and_eq_true] at h
    intro c hc
    unfold constants at hc
    rw [List.filterMap_cons] at hc
    cases a with
    | constant d =>
      rcases List.mem_cons.mp hc with rfl | mem
      · exact const_scoped h.1
      · exact ih h.2 _ mem
    | _ => exact ih h.2 _ hc

mutual
private theorem part_scoped (a : Argument) (h : a.closed = true) :
    ∀ t ∈ (typePart a).toList, Scoped 0 0 t := by
  cases a with
  | typeParam | fnParam => cases h
  | constant | function => intro t ht; cases ht
  | int | float | unit => simp [typePart, Scoped, Ty.paramsIn, Ty.withArgs]
  | nominal d xs =>
    intro t ht
    change t ∈ [Ty.named d (typeParts xs) (constants xs)] at ht
    obtain rfl := List.mem_singleton.mp ht
    exact scoped_named.mpr ⟨types_scoped xs h, constants_scoped (xs := xs) h⟩

private theorem types_scoped (xs : List Argument) (h : closedArgs xs = true) :
    ∀ t ∈ typeParts xs, Scoped 0 0 t := by
  cases xs with
  | nil => intro t ht; cases ht
  | cons a xs =>
    rw [closedArgs, Bool.and_eq_true] at h
    intro t ht
    rw [typeParts, List.mem_append] at ht
    exact ht.elim (part_scoped a h.1 t) (types_scoped xs h.2 t)
end

private theorem walk_last {α : Type} {step : α → α → Prop} {x y : α} (path : Walk step x y) :
    y = x ∨ ∃ z, Walk step x z ∧ step z y := by
  induction path with
  | refl => exact .inl rfl
  | next x y _ first _ ih =>
    rcases ih with rfl | ⟨z, path, last⟩
    · exact .inr ⟨x, .refl _, first⟩
    · exact .inr ⟨z, .next x y z first path, last⟩

variable {pr : Params} {l3 : L3Params} {sel : Modules.Select} {p : Modules.Program}
  {u : Modules.BoundUnit} {enc : Encoding} {r : DeclRef} {i : L3.Instance} {sc : NameScope}

/-- An entry has a scope in the bound unit. At every later definition,
the last call's dependency supplies the receiver's module. The definition
and the receiver need only agree on the name. -/
private theorem reached_scope (passed : ModulesPass pr l3 sel p u)
    (finite : FiniteInstances pr l3 p) (entry : Entry pr l3 p r) (reach : Reachable pr l3 p r i)
    (defined : Defined pr l3 p i.fn sc) : ScopeOf pr l3 p i.fn sc := by
  have selected : ∃ dst, ScopeOf pr l3 p i.fn dst := by
    rcases walk_last (show Walk (Calls pr l3 p) (root r) i from reach) with eq |
        ⟨caller, prev, site, request⟩
    · obtain ⟨_, bound⟩ := typedUnitOk passed.raw.bound
      obtain ⟨dst, scope, _⟩ := entry_scope bound entry
      rw [eq]
      exact ⟨dst, scope⟩
    · have dep := (finite.2 r entry).2.2.2.2.2 caller i site prev request
      obtain ⟨e, ⟨_, _, dst, _⟩, _, eq, _⟩ := dep.2 sc defined
      rw [← eq]
      exact ⟨e.receiver, dst⟩
  obtain ⟨dst, scope⟩ := selected
  obtain ⟨mem, name⟩ := GeneratedProof.scope_name scope
  refine GeneratedProof.definition_scope ?_ defined
  intro m n eq
  rw [name] at eq
  cases eq
  exact mem

private theorem root_domain (scopes : ScopeTypeSources) (passed : ModulesPass pr l3 sel p u)
    (interfaces : RowsInDomain pr l3) (targets : CallTargetsSelected pr l3 p)
    (records : DefinitionRecords pr l3 p)
    (finite : FiniteInstances pr l3 p) (view : ViewOf enc pr l3 p)
    (entry : Entry pr l3 p r) (reach : Reachable pr l3 p r i)
    {t : Ty} (ht : TypeRoot pr l3 p i t) :
    Applied (Inventory.ofProgram pr l3 p) t ∧ Scoped 0 0 t := by
  obtain ⟨sc, w, defined, value, rfl⟩ := ht
  have source : ScopeTypes sc (Inventory.ofProgram pr l3 p) := by
    have selected := reached_scope passed finite entry reach defined
    have inputs := records r entry i reach sc defined selected
    obtain ⟨m, hm, f, d, hd, _, _, rfl⟩ := selected
    exact scopes pr l3 sel p u passed interfaces targets m hm f d hd inputs
  obtain ⟨applied, inScope⟩ := source.1 w value
  obtain ⟨closed, headers, _, _, _, args, _, _⟩ := view r entry i reach
  have kinds := (headers sc (.inl defined)).1
  obtain ⟨nt, nc⟩ := counts i.args
  rw [kinds, PartTypes.header_types] at nt
  rw [kinds, PartTypes.header_consts] at nc
  have domain : Scoped (typeParts i.args).length (constants i.args).length w := by
    rw [nt, nc]
    exact inScope
  exact ⟨applied.subst args _, domain.subst (types_scoped i.args closed) (constants_scoped closed)⟩

end PartsWalk

/-- Even an unsuccessful instance supplies closed, applied roots. Its
walks therefore finish without assuming that its layouts are valid. -/
theorem rootWalksDecide_of (proj : HeapProjection) (parts : PartTypesFinite)
    (verdicts : ModuleVerdictSources) (scopes : ScopeTypeSources) : RootWalksDecide := by
  intro pr l3 sel p u passed rows domain targets records finite enc _ view r entry i reach ref mem
  have types := (view r entry i reach).2.2.2.2.2.2.2
  obtain ⟨t, ht, rfl⟩ := (types ref).mp mem
  have ok := root_domain scopes passed domain targets records finite view entry reach ht
  have reg := (verdicts pr l3 sel p u passed).2.2.1
  obtain ⟨xs, _, _, complete⟩ := (walksParts proj parts rows reg ok 0).2.1
  obtain ⟨b, ans⟩ := Option.isSome_iff_exists.mp complete
  refine ⟨xs.length, fun fuel le => ?_⟩
  exact Option.isSome_iff_exists.mpr ⟨b, holds_stable le ans⟩

end Kernel
