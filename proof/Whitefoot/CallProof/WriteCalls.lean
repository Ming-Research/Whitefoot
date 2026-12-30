import Whitefoot.StateProof.CallReads
import Whitefoot.CallProof.WriteSources
import Whitefoot.Effects

/-! # Keep both indices of a call's contribution [EFF-5, PAR-1] -/

namespace Kernel.CallProof

def argumentEffects (args : List CallArg) (i : Nat) : List CallEffect :=
    match (args[i]? : Option CallArg) with
    | some (.byValue move place offsets _) =>
      (place.toList.map fun p =>
          ({ arg := i, declared := none, access := { write := move, path := p } } : CallEffect)) ++
        offsets.map fun p =>
          ({ arg := i, declared := none, access := { write := false, path := p } } : CallEffect)
    | _ => []

/-- A value move precedes the offset reads contributed by this argument.
The argument number is distinct from its index among the effects. -/
theorem byValueWrite_at {args : List CallArg} {i : Nat} {p : CodePath}
    {offsets : List CodePath} {value : String}
    (atArg : args[i]? = some (.byValue true (some p) offsets value)) :
    (byValueEffects args)[(((List.range args.length).take i).flatMap (argumentEffects args)).length]? =
      some { arg := i, declared := none, access := ⟨true, p⟩ } := by
  have inRange := List.getElem?_range (List.getElem?_eq_some_iff.mp atArg).1
  apply flattened_at (argumentEffects args) inRange (h := 0)
  simp [argumentEffects, atArg]

/-- A declaration and actual path index pick the substituted access,
including its declared suffix, before the node's own accesses are added. -/
theorem substitutedWrite_at {T K : Type} {b : Boundary T K} {args : List CallArg}
    {r i h : Nat} {e : Entry} {ps : List CodePath} {path : CodePath}
    (row : b.row[r]? = some e) (write : e.cat = .writes)
    (param : b.params.findIdx? (·.name == e.root) = some i)
    (argument : args[i]? = some (.ref ps)) (chosen : ps[h]? = some path) :
    (b.substRow args)[(({ b with row := b.row.take r } : Boundary T K).substRow args).length + h]? =
      some { arg := i, declared := some e.steps,
        access := ⟨true, { path with steps := path.steps ++ e.steps.map (substStep b args) }⟩ } := by
  unfold Boundary.substRow
  apply flattened_at _ row
  simp [param, argument, List.getElem?_map, chosen, write]

def callTarget (c : MemberCtx) (p : SPos) (fn : String) (args : List (String × Tree))
    (e : EffectEntry) (t : Option ResolvedPlace) : FootAccess SitePlace :=
  let u : Use := if e.writes then .write else .read
  match t with
  | some q =>
    match c.cellOf q with
    | some i =>
      if e.writes && (args.lookup e.param).any (c.passes p) then
        { c.access p u q with use := .callWrite i fn e.param }
      else c.access p u q
    | none => c.access p u q
  | none => { use := u, place := none }

def entryAccesses (c : MemberCtx) (p : SPos) (entry : Bool) (fn : String)
    (args : List (String × Tree)) (e : EffectEntry) : List (FootAccess SitePlace) :=
  let places := if e.below then [none] else
    ((args.lookup e.param).map (c.referredPlaces p entry)).getD [none]
  places.map (callTarget c p fn args e)

variable {c : MemberCtx} {p : SPos} {entry : Bool} {fn : String} {args : List (String × Tree)}
  {d : Tree} {i : Nat} {e : EffectEntry}

private theorem entry_at_call {h : Nat} {a : FootAccess SitePlace}
    (decl : c.src.fnDecl? fn = some d) (selected : (rowEntries d)[i]? = some e)
    (hit : (entryAccesses c p entry fn args e)[h]? = some a) :
    (c.calleeRow p entry fn args)[((rowEntries d).take i |>.flatMap
      (entryAccesses c p entry fn args)).length + h]? = some a := by
  rw [MemberCtx.calleeRow, decl]
  exact flattened_at (entryAccesses c p entry fn args) selected hit

theorem belowWrite_at (decl : c.src.fnDecl? fn = some d) (selected : (rowEntries d)[i]? = some e)
    (writes : e.writes = true) (below : e.below = true) :
    (c.calleeRow p entry fn args)[((rowEntries d).take i |>.flatMap
      (entryAccesses c p entry fn args)).length]? = some { use := .write, place := none } := by
  apply entry_at_call (h := 0) decl selected
  simp [entryAccesses, below, callTarget, writes]

theorem parameterWrite_at {arg : Tree} {h : Nat} {q : Option ResolvedPlace}
    (decl : c.src.fnDecl? fn = some d) (selected : (rowEntries d)[i]? = some e)
    (writes : e.writes = true) (whole : e.below = false)
    (argument : args.lookup e.param = some arg)
    (target : (c.referredPlaces p entry arg)[h]? = some q) :
    let a := callTarget c p fn args e q
    (c.calleeRow p entry fn args)[((rowEntries d).take i |>.flatMap
      (entryAccesses c p entry fn args)).length + h]? = some a ∧
    OrdinaryContribution c p a ∧ a.use.writes = true := by
  refine ⟨entry_at_call decl selected ?_, ?_⟩
  · simp [entryAccesses, whole, argument, List.getElem?_map, target]
  · unfold callTarget
    rw [writes]
    cases q with
    | none => exact ⟨.plain .write, rfl⟩
    | some q =>
      cases cell : c.cellOf q with
      | none =>
        exact ⟨.access .write q, by simp [MemberCtx.access, cell, Use.writes]⟩
      | some idx =>
        dsimp only
        split
        · exact ⟨.called .write q idx fn e.param, rfl⟩
        · exact ⟨.access .write q, by simp [MemberCtx.access, cell, MemberCtx.otherUse, Use.writes]⟩

/-- A name lookup is justified at the supplied parameter number only
when another occurrence of the name cannot shadow the actual. -/
theorem linkedArgument_at {n arg : Tree} {decl : LinkedDecl} {param : String}
    {mode : PassMode} {ty : Ty} {label : Option String}
    (names : ((linkedArgs decl n).map (·.1)).Nodup)
    (paramAt : decl.params[i]? = some (param, mode, ty))
    (argAt : (callArgs n.kids)[i]? = some (label, arg)) :
    (linkedArgs decl n).lookup param = some arg := by
  apply StateProof.CallReads.lookup_of_mem names
  apply List.mem_of_getElem? (i := i)
  rw [linkedArgs, List.getElem?_map, List.getElem?_zip_eq_some.mpr ⟨paramAt, argAt⟩]
  rfl

theorem namedArgument_at {kids : List Tree} {g : SourceFn} {param : String}
    {arg : Tree} {label : Option String}
    (names : ((namedArgs g kids).map (·.1)).Nodup)
    (paramAt : g.params[i]? = some param)
    (argAt : (callArgs kids)[i]? = some (label, arg)) :
    (namedArgs g kids).lookup (label.getD param) = some arg := by
  apply StateProof.CallReads.lookup_of_mem names
  apply List.mem_of_getElem? (i := i)
  rw [namedArgs, List.getElem?_map, List.getElem?_zip_eq_some.mpr ⟨argAt, paramAt⟩]
  rfl

def ownCallEntries (kids : List Tree) :=
  kindsAt (ownKinds .function (.node "call" kids)) unplaced

private theorem after_own {α : Type} {a : α} {xs : List α}
    (prefixEntries suffixEntries : List α) (hit : xs[i]? = some a) :
    (prefixEntries ++ xs ++ suffixEntries)[prefixEntries.length + i]? = some a := by
  rw [List.append_assoc, List.getElem?_append_right (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hit).1]
  exact hit

theorem callTree_at {kids : List Tree} {g : SourceFn} {fuel : Nat} {a : FootAccess SitePlace}
    (resolve : resolveCall c.prm c.src (.node "call" kids) = .function fn)
    (source : c.src.fn? fn = some g)
    (effect : (c.calleeRow p entry fn (namedArgs g kids))[i]? = some a) :
    (c.treeAccesses p (fuel+1) entry (.node "call" kids))[(ownCallEntries kids).length + i]? = some a := by
  rw [MemberCtx.treeAccesses]
  simp only [show isProofNode "call" = false from rfl, show ("call" == "atom") = false from rfl,
    beq_self_eq_true, Bool.false_eq_true, if_false, if_true, resolve, calleeClass?, source]
  apply after_own
  rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.mp effect).1]

theorem linkedTree_at {kids : List Tree} {fuel : Nat} {a : FootAccess SitePlace}
    (resolve : resolveCall c.prm c.src (.node "call" kids) = .external fn)
    (effect : (c.linkedRow p entry (.node "call" kids))[i]? = some a) :
    (c.treeAccesses p (fuel+1) entry (.node "call" kids))[(ownCallEntries kids).length + i]? = some a := by
  rw [MemberCtx.treeAccesses]
  simp only [show isProofNode "call" = false from rfl, show ("call" == "atom") = false from rfl,
    beq_self_eq_true, Bool.false_eq_true, if_false, if_true, resolve, calleeClass?]
  exact after_own _ _ effect

#print axioms linkedArgument_at
#print axioms namedArgument_at
#print axioms callTree_at
#print axioms linkedTree_at
#print axioms byValueWrite_at
#print axioms substitutedWrite_at
#print axioms belowWrite_at
#print axioms parameterWrite_at

end Kernel.CallProof
