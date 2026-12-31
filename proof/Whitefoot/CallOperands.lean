module

public import Whitefoot.CallPlaces
public import Whitefoot.Permission

/-! # The places used while evaluating arguments (EFF-5, PAR-1, PAR-4) -/

@[expose] public section


namespace Kernel.CallPlaces

abbrev SourcePlace := String × SPath

/-- The source of a value operand, if it has one, and the places its
offsets read, including repeated reads. -/
structure Operand where
  formal : String
  move : Bool
  source : Option SourcePlace
  offsets : List SourcePlace

def Operand.accesses (v : Operand) : List ValueAccess :=
  let access := fun (move : Bool) (p : SourcePlace) =>
    ({ argument := v.formal, root := p.1, path := p.2, consumes := move } : ValueAccess)
  v.source.toList.map (access v.move) ++ v.offsets.map (access false)

variable {T K Q : Type} {σ : StateSetting}

/-- The state and argument list are projections of the same operand
evaluations. A reference argument contributes no by-value accesses. -/
structure Evaluated (b : Boundary T K) (info : CallInfo σ) (args : List CallArg)
    (code : SourcePlace → CodePath) (values : Nat → Option Operand) : Prop where
  atArg : ∀ i, match values i with
    | none => ∀ m p os v, args[i]? ≠ some (.byValue m p os v)
    | some a => b.params.findIdx? (·.name == a.formal) = some i ∧
        ∃ v, args[i]? = some (.byValue a.move (a.source.map code) (a.offsets.map code) v)
  listed : info.valueAccesses =
    (List.range args.length).flatMap fun i => (values i).toList.flatMap Operand.accesses

def valueEffect (b : Boundary T K) (code : SourcePlace → CodePath) (a : ValueAccess) : CallEffect :=
  { arg := (b.params.findIdx? (·.name == a.argument)).getD b.params.length
    declared := none
    access := { write := a.consumes, path := code (a.root, a.path) } }

variable {b : Boundary T K} {info : CallInfo σ} {args : List CallArg}
  {code : SourcePlace → CodePath} {values : Nat → Option Operand}

theorem valueAccesses_eq (h : Evaluated b info args code values) :
    info.valueAccesses.map (valueEffect b code) = byValueEffects args := by
  rw [h.listed, List.map_flatMap, byValueEffects]
  apply congrArg (List.flatMap · (List.range args.length))
  funext i
  have atI := h.atArg i
  cases he : values i with
  | none =>
    rw [he] at atI
    cases ha : args[i]? with
    | none => rfl
    | some a =>
      cases a with
      | ref => rfl
      | byValue => exact absurd ha (atI _ _ _ _)
  | some a =>
    rw [he] at atI
    obtain ⟨idx, v, arg⟩ := atI
    rw [arg]
    cases hs : a.source <;>
      simp [Operand.accesses, hs, List.map_map, Function.comp_def, valueEffect, idx]

theorem callAccesses_eq (h : Evaluated b info args code values) :
    callAccesses b args = b.substRow args ++ info.valueAccesses.map (valueEffect b code) := by
  rw [valueAccesses_eq h]
  rfl

/-- A place translated at the member's site. For a cell, place names the
whole cell. Forwarding is determined at the argument, before substitution. -/
structure Located (Q : Type) where
  place : Q
  own : Bool := false
  cell : Option Nat := none
  forwarded : Bool := false
  onlyOld : Bool := false

/-- A move out of a field consumes the owner. -/
def footprint (b : Boundary T K) (callee : String) (locate : Nat → CodePath → Option (Located Q))
    (e : CallEffect) : FootAccess Q :=
  let consumes := e.access.write && e.declared.isNone
  let use : Use := if consumes then .consume else if e.access.write then .write else .read
  let p := e.access.path
  match locate e.arg (if consumes then { p with steps := [] } else p) with
  | none => { use, place := none }
  | some q =>
    let kind := match q.cell with
      | none => use
      | some i =>
        if !e.access.write then .cellRead i q.onlyOld
        else match b.params[e.arg]? with
          | some param => if q.forwarded && !consumes then .callWrite i callee param.name else .markWrite i "" false
          | none => .markWrite i "" false
    { use := kind, place := some q.place, own := q.own }

/-- Keep the argument number so operand evaluation can be accounted for
once when merging the rest of the member's accesses. -/
def callFootprint (b : Boundary T K) (callee : String) (args : List CallArg)
    (locate : Nat → CodePath → Option (Located Q)) : List (Nat × FootAccess Q) :=
  (callAccesses b args).map fun e => (e.arg, footprint b callee locate e)

theorem callFootprint_eq (h : Evaluated b info args code values)
    (locate : Nat → CodePath → Option (Located Q)) :
    let view := fun e : CallEffect => (e.arg, footprint b info.callee locate e)
    callFootprint b info.callee args locate =
      (b.substRow args).map view ++ info.valueAccesses.map (view ∘ valueEffect b code) := by
  unfold callFootprint
  rw [callAccesses_eq h, List.map_append, List.map_map]

end Kernel.CallPlaces
