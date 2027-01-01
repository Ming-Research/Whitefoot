module

public import Whitefoot.ReadProgram.CallKeys
public import Whitefoot.ReadProgram.CallBoundary

/-! # The record and row select the same linked occurrence -/

@[expose] public section

namespace Kernel.ReadProgram

private theorem host_member {b : Built} {e : OuterCall} {h : Callable}
    (mem : e ∈ (outerOf b).calls) (host : e.called = .inr h) : h ∈ b.callables := by
  simp only [outerOf] at mem
  obtain ⟨z, hz, eq⟩ := List.mem_filterMap.mp mem
  obtain ⟨⟨u, tree⟩, _, hu⟩ := List.mem_flatMap.mp hz
  cases z <;> cases eq
  unfold unitCalls at hu
  split at hu <;> try contradiction
  split at hu <;> try contradiction
  obtain ⟨⟨pt, c⟩, _, got⟩ := List.mem_filterMap.mp hu
  dsimp only at got
  split at got <;> try contradiction
  · split at got <;> cases got
    contradiction
  · split at got <;> try contradiction
    split at got <;> cases got
    rename_i selected
    cases host
    exact (List.mem_filter.mp (selected.symm ▸ List.mem_singleton_self _)).1
  all_goals cases got

variable {g : Given} {src : SourceProgram}
local notation "B" => (builtOf g src)
local notation "O" => (outerOf B)

private theorem unique_callable {c h : Callable} (hc : c ∈ (B).callables)
    (hh : h ∈ (B).callables) (same : c.name = h.name) : c = h := by
  obtain ⟨i, _, left⟩ := List.mem_filterMap.mp hc
  obtain ⟨j, _, right⟩ := List.mem_filterMap.mp hh
  obtain ⟨⟨_,_,_⟩, _, ci⟩ := Option.bind_eq_some_iff.mp left
  obtain ⟨⟨_,_,_⟩, _, hj⟩ := Option.bind_eq_some_iff.mp right
  have ij := name_injective ((Declarations.keyOf ci).1.symm.trans
    (same.trans (Declarations.keyOf hj).1))
  subst j
  exact Option.some.inj (left.symm.trans right)

/-- A boundary found under a host name must have come from that callable.
In particular, no supplied specialization can fill a missing host entry. -/
theorem host_boundary {h : Callable} {bd : Boundary Ty RelClause}
    (hh : h ∈ (B).callables)
    (hit : boundaryOf (functionsOf B O (fun _ => none)) h.name = some bd) :
    (B).boundary? h = some bd := by
  obtain ⟨fn, found, value⟩ := Option.map_eq_some_iff.mp hit
  unfold Prog.fn? at found
  have test := List.find?_some found
  have name : fn.name = h.name := eq_of_beq test
  rcases List.mem_append.mp (List.mem_of_find?_eq_some found) with original | supplied
  · obtain ⟨c, hc, made⟩ := List.mem_filterMap.mp original
    unfold Built.hostFn at made
    split at made <;> obtain ⟨b, read, rfl⟩ := Option.map_eq_some_iff.mp made
    all_goals
      have same : c = h := unique_callable hc hh name
      subst c
      exact read.trans (congrArg some value)
  obtain ⟨⟨a,s⟩, mem, rfl⟩ := List.mem_map.mp supplied
  have idEq := (installed_application mem).2.trans name
  cases lookup : (O).app? h.name with
  | none =>
    unfold Outer.app? at lookup
    have miss := List.find?_eq_none.mp lookup (a,s) mem
    simp [idEq] at miss
  | some pair =>
    obtain ⟨x,y⟩ := pair
    have absent := (applicationOrigin lookup).2
    unfold Built.callable? at absent
    have miss := List.find?_eq_none.mp absent h hh
    simp at miss

/-- For the row's own site, successful node resolution excludes a
skipped earlier match. This uses neither EFF-5 nor label agreement. -/
theorem row_lookup {i : Modules.Inst} {sel : Selected} {offset : Nat}
    {target : CallTarget}
    (row : (rowInputs B O sel).target ((B).parts.name i) offset = some target) :
    ∃ c, c ∈ (O).calls ∧ c.caller = (B).parts.name i ∧ c.offset = offset ∧
      ∀ (w : Modules.CallW) (name : String) (bd : Boundary Ty RelClause),
        w.site = c.site → callTarget B O i w = some name →
        boundaryOf (functionsOf B O (fun _ => none)) name = some bd →
        (O).calls.find? (fun e => e.caller == (B).parts.name i && e.site == w.site) = some c ∧
        target.name = name := by
  obtain ⟨pre, c, post, calls, absent, caller, token, result⟩ := linked_call_origin row
  refine ⟨c, by rw [calls]; simp, caller, token, ?_⟩
  intro w name bd site resolved boundary
  unfold callTarget at resolved
  dsimp only at resolved
  rw [calls, List.find?_append, site] at resolved ⊢
  cases prior : pre.find? (fun e => e.caller == (B).parts.name i && e.site == c.site) with
  | none =>
    refine ⟨by simp [caller], ?_⟩
    cases kind : c.called with
    | inl a =>
      obtain ⟨app, spec⟩ := a
      rw [kind] at result
      exact result.trans (by simpa [prior, caller, kind] using resolved)
    | inr h =>
      rw [kind] at result
      exact result.trans (by simpa [prior, caller, kind] using resolved)
  | some e =>
    have earlier := List.mem_of_find?_eq_some prior
    have test := List.find?_some prior
    obtain ⟨eq, atSite⟩ := Bool.and_eq_true_iff.mp test
    rw [← caller, ← token] at absent
    obtain ⟨h, host, missing⟩ := skipped_host calls absent caller earlier
      ((eq_of_beq eq).trans caller.symm) (eq_of_beq atSite)
    have mem : e ∈ (O).calls := by rw [calls]; exact List.mem_append_left _ earlier
    have named : h.name = name := by simpa [prior, host] using resolved
    rw [← named] at boundary
    have read := host_boundary (host_member mem host) boundary
    simp [Built.hostFn, read] at missing

end Kernel.ReadProgram
