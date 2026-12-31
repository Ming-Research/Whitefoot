module

public import Whitefoot.Modules.CompositionProof
public import Whitefoot.TypeProof.ViewSources

/-! # The function arguments of an accepted program's calls

A call's view keeps only the identity of each function its arguments name.
The argument checks found a header for every such function, at each depth,
in the inventory of a module of the unit, so part L13 can walk the closure
of an entry through them. -/

@[expose] public section


namespace Kernel
namespace L3.CallArguments

open Modules (DeclRef FnArg FunctionDeclared)
open ViewProof (functionRefs)

variable {pr : Modules.Params} {l3 : L3Params} {p : Modules.Program} {sel : Modules.Select}
  {u : Modules.BoundUnit} {sc : NameScope} {ks : List Kind} {nt : Nat} {r : DeclRef}

/-- Each function a checked list names has a header and occurs in the list. -/
private theorem refs_full (n : Nat) (xs : List Argument) (size : sizeOf xs ≤ n)
    (full : fullList sc ks xs = true) (mem : r ∈ FnArg.refsList (functionRefs nt xs)) :
    (functionHeader sc r).isSome = true ∧ ∃ x ∈ xs, ∃ ys, Subterm x (.function r ys) := by
  induction n generalizing xs with
  | zero => cases xs <;> simp at size
  | succ n ih =>
    cases xs with
    | nil => simp [functionRefs, FnArg.refsList] at mem
    | cons a xs =>
      rw [fullList, Bool.and_eq_true] at full
      have smaller : sizeOf xs ≤ n := by simp at size; omega
      have later (h : r ∈ FnArg.refsList (functionRefs nt xs)) :
          (functionHeader sc r).isSome = true ∧ ∃ x ∈ a :: xs, ∃ ys, Subterm x (.function r ys) := by
        obtain ⟨found, x, hx, ys, sub⟩ := ih xs smaller full.2 h
        exact ⟨found, x, List.mem_cons_of_mem _ hx, ys, sub⟩
      cases a with
      | fnParam k =>
        simp only [functionRefs, FnArg.refsList, FnArg.refs, List.nil_append] at mem
        exact later mem
      | function f ys =>
        simp only [functionRefs, FnArg.refsList, FnArg.refs, List.cons_append] at mem
        have here := full.1
        rw [fullArgument, Bool.and_eq_true] at here
        rcases List.mem_cons.mp mem with rfl | mem
        · exact ⟨by simp [eq_of_beq here.1], _, List.mem_cons_self, ys, .self _⟩
        rcases List.mem_append.mp mem with inner | mem
        · have inside : sizeOf ys ≤ n := by simp at size; omega
          obtain ⟨found, x, hx, zs, sub⟩ := ih ys inside here.2 inner
          exact ⟨found, _, List.mem_cons_self, zs, .function _ _ _ _ hx sub⟩
        · exact later mem
      | _ =>
        simp only [functionRefs] at mem
        exact later mem

/-- A header is read from the inventory of the function's module. -/
private theorem header_declared (found : (functionHeader sc r).isSome = true)
    (home : ∀ m n, r = .decl m n → m ∈ sc.p.unitModules) :
    FunctionDeclared sc.p sc.p.unitModules r := by
  cases r with
  | prel => trivial
  | decl m n =>
    refine ⟨home m n rfl, ?_⟩
    cases hit : (Modules.inventory sc.p m).find? (fun x => x.2.name == n && x.2.kind == .func) with
    | none =>
      rw [functionHeader, boundaryScope] at found
      simp [inventoryScope, hit] at found
    | some x =>
      have matched := List.find?_some hit
      obtain ⟨name, kind⟩ := Bool.and_eq_true_iff.mp matched
      exact ⟨x, List.mem_of_find?_eq_some hit, GeneratedProof.func_of_beq kind, eq_of_beq name⟩

/-- Filling a record keeps each declaration's name and kind, and the typed
program's unit keeps the source's modules. -/
private theorem declared_typed (passed : ModulesPass pr l3 sel p u)
    (h : FunctionDeclared p p.unitModules r) : FunctionDeclared (p.typed pr l3) u.modules r := by
  have round := roundTrip pr l3 p passed.source
  cases r with
  | prel => trivial
  | decl n name =>
    obtain ⟨hn, x, hx, kind, named⟩ := h
    have kept := ReportModules.selected passed.raw.bound
    have same := ReportModules.inventory (p.typed pr l3) n
    rw [round] at kept same
    rw [same] at hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact ⟨kept hn, y, hy, kind, named⟩

theorem typed_calls (passed : ModulesPass pr l3 sel p u) :
    Modules.CallArgumentsDeclared (p.typed pr l3) u.modules := by
  intro m _ f hf d hd c hc q tys fns callee r hr
  obtain ⟨hm, w, hw, kind, k, call, mem, view⟩ := ViewProof.typed_call passed.source hf hd hc
  rw [callee] at view
  obtain ⟨v, bound⟩ := typedUnitOk passed.raw.bound
  have applications : UnitApplications pr l3 p := fun n hn g e he =>
    (expandedArguments.1 pr l3 p n hn ((inventorySources.2 pr l3 sel p u passed).2.2.2 n hn).1).2 g e he
  have args := ViewProof.arguments_pass passed
  have facts : ViewProof.UnitFacts pr l3 p v := ⟨bound, passed.source, args, applications⟩
  have listed : (f, w) ∈ moduleDecls p m :=
    List.mem_flatMap.mpr ⟨f, hf, List.mem_map.mpr ⟨w, hw, rfl⟩⟩
  have scope : ScopeOf pr l3 p (.decl m w.name) (NameScope.of pr l3 p m f w) :=
    ⟨m, hm, f, w, listed, .inl kind, rfl, rfl⟩
  have here := ViewProof.scope_in scope
  have reading := RootValues.readingOf passed args applications hm listed
  have templates := ViewProof.templates_of passed.source args scope mem reading.checked
    (ViewProof.reads_call passed here reading mem _)
  obtain ⟨a, target, tmpl⟩ := templates.2 _ view (fun _ _ eq => nomatch eq)
  have use : Call (NameScope.of pr l3 p m f w) call.site a := ⟨k, call, mem, rfl, target⟩
  have full := ViewProof.checked_call facts here use
  cases tmpl with
  | direct xs path =>
    rw [fullCall, Bool.and_eq_true] at full
    obtain ⟨found, x, hx, ys, sub⟩ := refs_full _ xs (Nat.le_refl _) full.2 hr
    refine declared_typed passed (header_declared (sc := NameScope.of pr l3 p m f w) found ?_)
    rintro n name rfl
    exact allCallTargetsSelected pr l3 p _ _ scope _ n name ys (.inl ⟨_, .inl use⟩)
      (.function _ _ _ _ hx sub)

/-- A selected entry is a function its module declares. -/
theorem entry_declared (passed : ModulesPass pr l3 sel p u) {e : Modules.EntryDecl}
    (selected : Selected pr l3 p e) :
    FunctionDeclared (p.typed pr l3) u.modules (Modules.entryFunction (p.typed pr l3).ownRoot e) := by
  obtain ⟨v, bound⟩ := typedUnitOk passed.raw.bound
  have clean : ∀ m ∈ p.unitModules, Modules.mod15 pr p m = [] := fun m hm =>
    ((inventorySources.2 pr l3 sel p u passed).2.2.2 m hm).2.1
  have entry : Entry pr l3 p (Modules.entryFunction (p.typed pr l3).ownRoot e) :=
    ⟨e, selected, rfl, clean⟩
  obtain ⟨_, ⟨m, hm, f, d, listed, _, eq, rfl⟩, empty⟩ := entry_scope bound entry
  rw [eq]
  obtain ⟨y, hy, ok⟩ := RootValues.inventoryHit listed
    (GeneratedProof.func_of_beq (Bool.and_eq_true_iff.mp empty).1)
  obtain ⟨name, fn⟩ := Bool.and_eq_true_iff.mp ok
  exact declared_typed passed ⟨hm, y, hy, GeneratedProof.func_of_beq fn, eq_of_beq name⟩

end L3.CallArguments

theorem callArgumentsTyped : CallArgumentsTyped :=
  fun _ _ _ _ _ passed => L3.CallArguments.typed_calls passed

theorem acceptedClosureDefined : AcceptedClosureDefined := by
  intro α pr fuel l3 sel others checks supplied p u e passed selected accepted
  exact Modules.composedClosureDefined α pr fuel sel others checks supplied (p.typed pr l3) u e
    passed.raw.selects passed.raw.bound (L3.CallArguments.entry_declared passed selected)
    (L3.CallArguments.typed_calls passed) accepted

end Kernel
