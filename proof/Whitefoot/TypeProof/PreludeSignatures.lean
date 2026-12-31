module

import all Init.Data.Repr
public import Whitefoot.TypeProof.Arguments
public import Whitefoot.TypeProof.Capabilities
public import Whitefoot.TypeProof.ScopeTypes
public import Whitefoot.TypeProof.Sources

/-!
# The types PRE-1's signatures write

Every program's inventory begins with the prelude's declarations, so a type
over them alone has the same arities and rows in all of them. `fits` decides
the domain of such a type without an inventory, and the kernel evaluates it
on each type the function fence writes.
-/

@[expose] public section


namespace Kernel.L3.PreludeSignature

def constFits (nc : Nat) : CArg → Bool
  | .param k => decide (k < nc)
  | .lit _ => true
  | _ => false

def arityFits (id : DeclId) (count : Nat) (cs : List CArg) : Bool :=
  match Prelude.decls.find? (·.1 == id) with
  | some (_, d) => count == d.tparams.length && d.fparams == 0 &&
      (cs.length == d.cparams || (cs.isEmpty && hasRuntimeCapacity id))
  | none => false

/-- A nominal the property table names, in a row with a placement. -/
def placedRow (id : DeclId) (cs : List CArg) : Bool :=
  match namedRow id cs with
  | some r => r.placement != .noPlace
  | none => false

mutual
/-- A type over the prelude's nominals, `nt` type parameters and `nc` const
parameters; `placed` asks for a placement too. -/
def fits (nt nc : Nat) (placed : Bool) : Ty → Bool
  | .unit => true
  | .int b s =>
    match primTy (Ty.int b s).text with
    | some (.int b' s') => b' == b && s' == s
    | _ => false
  | .param k => decide (k < nt)
  | .named id ts cs fs =>
    fs.isEmpty && (!placed || placedRow id cs) && arityFits id ts.length cs && cs.all (constFits nc) &&
      fitsAll nt nc ts
  | _ => false
termination_by structural t => t

def fitsAll (nt nc : Nat) : List Ty → Bool
  | [] => true
  | t :: ts => fits nt nc true t && fitsAll nt nc ts
termination_by structural ts => ts
end

variable {inv : Inventory} {ctx : List Bound} {nc : Nat}

private theorem arity_of (program : ProgramInventory inv) {id : DeclId} {ts : List Ty} {cs : List CArg}
    (h : arityFits id ts.length cs = true) : Arity inv id ts cs [] := by
  unfold arityFits at h
  split at h
  · rename_i i d found
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.isEmpty_iff] at h
    obtain ⟨⟨types, fns⟩, consts⟩ := h
    obtain ⟨own, eq⟩ := program
    refine ⟨d, ?_, types, consts.imp (fun x => x) fun x => ⟨x.1, (runtime_capacity _).mp x.2⟩, fns.symm⟩
    unfold Inventory.find?
    rw [eq, List.append_assoc, List.find?_append, found]
    rfl
  · cases h

private theorem const_of {a : CArg} (h : constFits nc a = true) : ConstScoped nc a := by
  cases a with
  | param k =>
    simp only [constFits, decide_eq_true_eq] at h
    exact h
  | lit => trivial
  | _ => cases h

mutual
private theorem fits_of (program : ProgramInventory inv) (placed : Bool) (t : Ty)
    (h : fits ctx.length nc placed t = true) :
    ArgumentType inv ctx nc t ∧ argumentForms inv t = [] ∧ (placed = true → noPlaceForms inv t = []) := by
  cases t with
  | unit => exact ⟨.unit, rfl, fun _ => rfl⟩
  | param k => exact ⟨.param (of_decide_eq_true h), rfl, fun _ => rfl⟩
  | int b s =>
    refine ⟨?_, rfl, fun _ => rfl⟩
    have prim : primTy (Ty.int b s).text = some (.int b s) := by
      unfold fits at h
      split at h
      · rename_i b' s' e
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        rw [e, h.1, h.2]
      · cases h
    simp [ArgumentType, Applied, Inventory.Applies, Scoped, Ty.paramsIn, Ty.namedIn, Ty.withArgs, Ty.fnArgs, prim]
  | float b => cases h
  | run b e => cases h
  | named id ts cs fs =>
    simp only [fits, Bool.and_eq_true, List.isEmpty_iff] at h
    obtain ⟨⟨⟨⟨rfl, row⟩, arity⟩, consts⟩, types⟩ := h
    obtain ⟨args, clear⟩ := fitsAll_of program ts types
    refine ⟨.named (arity_of program arity) args
      (fun a ha => const_of (List.all_eq_true.mp consts a ha)) (by simp), clear, fun hp => ?_⟩
    rw [hp] at row
    simp only [Bool.not_true, Bool.false_or, placedRow] at row
    split at row
    · rename_i r e
      have place : ((rowOf inv (.named id ts cs [])).placement == .noPlace) = false := by
        rw [rowOf, e]
        exact Bool.not_eq_true' _ ▸ row
      rw [noPlaceForms, place, clear]
      rfl
    · cases row

private theorem fitsAll_of (program : ProgramInventory inv) (ts : List Ty) (h : fitsAll ctx.length nc ts = true) :
    (∀ t ∈ ts, ArgumentType inv ctx nc t) ∧ noPlaceFormsList inv ts = [] := by
  cases ts with
  | nil => exact ⟨by simp, rfl⟩
  | cons t ts =>
    simp only [fitsAll, Bool.and_eq_true] at h
    have head := fits_of program true t h.1
    have tail := fitsAll_of program ts h.2
    refine ⟨fun u hu => ?_, by rw [noPlaceFormsList, head.2.2 rfl, tail.2]; rfl⟩
    rcases List.mem_cons.mp hu with rfl | hu
    · exact head.1
    · exact tail.1 u hu
end

/-- A written type elaborates to a type that fits. A run is a reference's
referent, and its element is the type written below the run. -/
def writtenFits (sc : NameScope) (ref : Bool) (w : Modules.TyW) : Bool :=
  let nt := (boundsOf sc sc.d).length
  let nc := (constBinders sc.d.header.generics).length
  match elabTy sc none default w with
  | .ok (.run _ e) => ref && fits nt nc true e &&
      (match elabTy sc none default (referentBody sc none default w) with
       | .ok e' => e' == e
       | .error _ => false)
  | .ok t => fits nt nc false t
  | .error _ => false

private theorem written_of (program : ProgramInventory inv) {sc : NameScope} {ref : Bool} {w : Modules.TyW}
    (h : writtenFits sc ref w = true) : SignatureType inv sc ref w := by
  unfold writtenFits at h
  dsimp only at h
  split at h
  · rename_i b e he
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨isRef, fit⟩, body⟩ := h
    have good := fits_of (ctx := boundsOf sc sc.d) program true e fit
    refine ⟨_, he, good.2.2 rfl, ⟨isRef, ?_⟩, ArgumentType.run.mpr good.1⟩
    split at body
    · rename_i e' he'
      rw [he', Capabilities.eq_ty _ _ body]
    · cases body
  · rename_i t notRun he
    have good := fits_of (ctx := boundsOf sc sc.d) program false t h
    refine ⟨t, he, good.2.1, ?_, good.1⟩
    cases t with
    | run b e => exact (notRun b e rfl).elim
    | _ => trivial
  · cases h

def signatureFits (n : String) (sig : Modules.Sig) : Bool :=
  let sc := preludeScope n sig
  ((sig.params ++ sig.results).all fun x => writtenFits sc (x.kind == "&") x.ty) &&
    sig.generics.all fun g => g.kind != "const" || writtenFits sc false g.ty

private theorem signatures_fit : (Prelude.functions.all fun f => signatureFits f.name f.header) = true := by
  decide +kernel

end Kernel.L3.PreludeSignature

namespace Kernel

open L3.PreludeSignature in
/-- PRE-1's signatures write types of their own scopes' domains. -/
theorem preludeSignatureTypes : PreludeSignatureTypes := by
  intro inv program n sig h
  unfold Prelude.signature Prelude.function? at h
  obtain ⟨f, found, rfl⟩ := Option.map_eq_some_iff.mp h
  have name : f.name = n := by simpa using List.find?_some found
  subst name
  have fit := List.all_eq_true.mp signatures_fit f (List.mem_of_find?_eq_some found)
  simp only [signatureFits, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true] at fit
  refine ⟨fun x hx => written_of program (fit.1 x hx), fun g hg kind => ?_⟩
  rcases fit.2 g hg with other | fits
  · simp [kind] at other
  · exact written_of program fits

end Kernel
