module

public import Whitefoot.ReadProgram.MemberContracts

/-!
# The declarations of the functions a call finds outside the source

The build runs a library or host function by its own definition, so no
judgment of a body forms its signature. A caller still relies on the parts of
that signature checked here. A program that names a declaration without them
gets no verdict, as with any other data the reader cannot use.
-/

@[expose] public section

namespace Kernel.ReadProgram

/-- The invariants of the state a close hands back are formed. No constant has
the name of the state or of the result, which both stand in the clauses the
caller adds [STATE-2]. -/
def closeFit (σ : StateSetting) (sig : EntrySig σ) (ty : σ.Ty) : Bool :=
  match σ.payloadField ty "Some" "value" with
  | none => true
  | some (_, state) => (carriedUnformed σ state).isEmpty &&
      ((σ.carries state).isEmpty ||
        ((σ.constant "closed state").isNone && (σ.constant sig.contract.result).isNone))

/-- A bound a host states: a number, its result or a field of it, or the value of
a parameter. -/
def boundTerm (result : String) (value : String → Bool) : Term → Bool
  | .lit .. => true
  | .name x => x == result || value x
  | .payload (.name x) _ _ | .field (.name x) _ => x == result
  | _ => false

/-- The postcondition compares two bounds. -/
def boundClause {σ : StateSetting} (sig : EntrySig σ) (e : Ensures) : Bool :=
  let value := fun x => sig.params.any fun q => q.1 == x && !q.2.2
  match (e.atResult sig.contract.result).1 with
  | .rel (.cmp _ a b) => boundTerm sig.contract.result value a && boundTerm sig.contract.result value b
  | _ => false

/-- A host writes the whole referent of a parameter. Only its last write may go
through a reference to a run, so the places it is given split among the
parameters in one way. No postcondition reads through a reference, so each
compares retained values alone, in one comparison [PRE-2]. -/
def hostFit (σ : StateSetting) (sig : EntrySig σ) (name : String) : Bool :=
  (σ.rowWrites name).all (fun w => decide (w.2 = { path := [] })) &&
    sig.contract.ensures.all (fun e =>
      (e.atResult sig.contract.result).1.readUses.all fun u => u.selection.isNone) &&
    sig.contract.ensures.all (fun e => (e.atResult sig.contract.result).1.stable) &&
    decide (((σ.rowWrites name).map Prod.fst).Pairwise fun x _ => (sig.ranges.lookup x).isSome = false) &&
    sig.contract.ensures.all (boundClause sig)

def declarationFit {σ : StateSetting} (t : CallTarget) (sig : EntrySig σ) (ty : σ.Ty) : Bool :=
  sig.formed && t.params.all (fun q => (sig.ranges.lookup q.1).isSome == (q.2 == .rangeRef)) &&
    (!t.closes || closeFit σ sig ty) &&
    match t.kind with
    | .host .. => hostFit σ sig t.name
    | _ => true

/-- Every call that names a function outside the source finds a declaration
that is fit for it. -/
def Parallel.declarationsFit (r : Parallel) : Bool :=
  (r.outer.names r.built).all fun x =>
    match r.code.base.params.target x.1.1 x.1.2 with
    | none => true
    | some t => (declarationOf? r.built r.outer r.input.chapterSetting some t.name).any fun d =>
        declarationFit t d.1 d.2.1

end Kernel.ReadProgram
