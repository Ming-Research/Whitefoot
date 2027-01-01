module

public import Whitefoot.SafetyProof.HostOperands
public import Whitefoot.StateProof.Call

/-! # Transport the bounds in a host postcondition [REL-3] -/

@[expose] public section

namespace Kernel.MemberEntry

variable {σ : StateSetting} {read passed : List (RootEntry σ.toRelSetting)}

/-- The control carries the owned subsequence. The modes recover its
positions among all operands, even beside a range of length zero. -/
theorem ownedOperandAt {τ : RelSetting} {params : List (RootEntry τ)} {hs : List Held}
    (modes : params.map (fun e => e.held.targets.isSome) = hs.map (fun h => h.targets.isSome))
    (values : HostValuesAgree params (hs.filterMap fun h => match h with
      | .owned w => some w | _ => none))
    {i : Nat} {e : RootEntry τ} {w : Owned}
    (slot : params[i]? = some e) (actual : hs[i]? = some (.owned w)) :
    e.held = .owned w := by
  unfold HostValuesAgree at values
  induction params generalizing hs i with
  | nil => simp at slot
  | cons a ps ih =>
    cases hs with
    | nil => simp at actual
    | cons h tail =>
      obtain ⟨name, root, value, ty⟩ := a
      rw [List.map_cons,List.map_cons,List.cons.injEq] at modes
      have mode := modes.1
      cases value <;> cases h <;> try cases mode <;> done
      all_goals
        simp only [List.filterMap_cons, List.cons.injEq] at values
        cases i with
        | zero =>
          cases slot
          cases actual <;> exact congrArg Held.owned values.1
        | succ j =>
          first | exact ih modes.2 values slot actual | exact ih modes.2 values.2 slot actual

/-- A bound can be read even when an unrelated moved operand is missing.
The root used to name the retained value may differ between the frames. -/
inductive HostBound (σ : StateSetting) (read passed : List (RootEntry σ.toRelSetting))
    (result : String) : Term → Prop where
  | literal b s z : HostBound σ read passed result (.lit b s z)
  | resultName : HostBound σ read passed result (.name result)
  | payload v k : HostBound σ read passed result (.payload (.name result) v k)
  | field k : HostBound σ read passed result (.field (.name result) k)
  | parameter (x : String) (a b : RootEntry σ.toRelSetting)
      (left : read.find? (·.name == x) = some a)
      (right : passed.find? (·.name == x) = some b)
      (same : a.held = b.held) : HostBound σ read passed result (.name x)

/-- Recover a named bound from the control's owned subsequence and a
successful reading at the original position in the argument list. -/
theorem hostParameterBound {sig : EntrySig σ} {t : CallTarget}
    {prm src pt act scope fuel store writes targets} {hs : List Held}
    {atoms : List Tree} {k : Nat} {x ty p atom w}
    (formed : sig.formed = true)
    (actual : HostPassed σ sig (hs.filterMap fun h => match h with
      | .owned v => some v | _ => none) writes passed targets)
    (modes : sig.params.map (·.2.2) = hs.map (fun h => h.targets.isSome))
    (decl : sig.params[k]? = some (x, ty, false))
    (param : t.params[k]? = some p)
    (arg : atoms[k]? = some atom)
    (slot : hs[k]? = some (.owned w))
    (ok : readHostAtom prm src pt act scope fuel store p atom = some (.owned w)) :
    HostBound σ (readHostEntries sig t prm src pt act scope fuel store atoms)
      passed sig.contract.result (.name x) := by
  have unique := distinctParams formed
  rw [← actual.1, List.map_map] at unique modes
  have listed := decl
  rw [← actual.1, List.getElem?_map] at listed
  obtain ⟨e, hit, eq⟩ := Option.map_eq_some_iff.mp listed
  have name : e.name = x := congrArg Prod.fst eq
  have found := FormsProof.lookup_named (e := e) unique (List.mem_of_getElem? hit)
  rw [name] at found
  exact .parameter x _ e (readHostAt (t := t) formed decl param arg ok)
    found (ownedOperandAt modes actual.2.2.1 hit slot).symm

private theorem boundValue (res : RootEntry σ.toRelSetting) (before after : Store)
    (history : σ.History) (cs ds : ArgumentCounts) {t : Term}
    (bound : HostBound σ read passed res.name t) :
    evalVal σ.toRelSetting (returnFrame σ read res before after history) (t.norm.withCounts cs) =
    evalVal σ.toRelSetting (returnFrame σ passed res before after history) (t.norm.withCounts ds) := by
  cases bound with
  | literal => rfl
  | resultName | payload | field =>
    simp only [Term.norm, Term.normAt, Bool.false_eq_true, ↓reduceIte, Term.withCounts,
      evalVal, readAt, StateProof.returnFrame_lookup_result]
    <;> rfl
  | parameter x a b left right same =>
    by_cases h : res.name = x
    · subst x
      simp only [Term.norm, Term.normAt, Bool.false_eq_true, ↓reduceIte, Term.withCounts,
        evalVal, StateProof.returnFrame_lookup_result]
      <;> rfl
    · simp [Term.norm, Term.normAt, Term.withCounts, evalVal, returnFrame,
        RelFrame.lookup, h, left, right, same]

/-- Specialize to the postconditions of this declaration. A routed bound
is owed only on its result variant, in both frames. -/
theorem hostBoundPosts {sig : EntrySig σ} (ty : σ.Ty) (root : Root) (store : Store)
    (bounds : ∀ e ∈ sig.contract.ensures, ∃ op a b,
      (e.atResult sig.contract.result).1 = .rel (.cmp op a b) ∧
      HostBound σ read passed sig.contract.result a ∧
      HostBound σ read passed sig.contract.result b) :
    HostPostsAgree σ sig ty read passed root store := by
  intro after history v meets
  refine ⟨meets.1, meets.2.1, ?_⟩
  intro _ e mem
  obtain ⟨op,a,b,shape,ha,hb⟩ := bounds e mem
  let res : RootEntry σ.toRelSetting := ⟨sig.contract.result, root, v, ty⟩
  let frame := fun ps => returnFrame σ ps res store after history
  let counts := fun ps => contractCount σ sig.contract (frame ps)
  have cmp : evalRel σ.toRelSetting (frame read)
      (.cmp op (a.norm.withCounts (counts read)) (b.norm.withCounts (counts read))) =
      evalRel σ.toRelSetting (frame passed)
      (.cmp op (a.norm.withCounts (counts passed)) (b.norm.withCounts (counts passed))) := by
    simp only [evalRel, frame]
    rw [boundValue res store after history (counts read) (counts passed) ha,
      boundValue res store after history (counts read) (counts passed) hb]
  have route (variant : String) : evalRel σ.toRelSetting (frame read)
      (.isV (.name res.name) false variant) = evalRel σ.toRelSetting (frame passed)
      (.isV (.name res.name) false variant) :=
    StateProof.isV_name_same rfl rfl (StateProof.returnFrame_lookup_result σ read res store after history)
      (StateProof.returnFrame_lookup_result σ passed res store after history) rfl rfl _ _
  have given := meets.2.2 e mem
  unfold returnClause at given ⊢
  rw [shape] at given ⊢
  cases h : (e.atResult sig.contract.result).2 with
  | none => rw [h] at given; exact cmp.symm.trans given
  | some variant =>
    rw [h] at given
    intro selected
    exact cmp.symm.trans (given ((route variant).trans selected))

end Kernel.MemberEntry

#print axioms Kernel.MemberEntry.hostBoundPosts
#print axioms Kernel.MemberEntry.ownedOperandAt
#print axioms Kernel.MemberEntry.hostParameterBound

namespace Kernel.MemberEntry

private theorem passedModes {ps : List (String × PassMode)} {hs : List Held} {xs}
    (pass : passArgs ps hs = .ok xs) :
    ps.map (·.2 != .owned) = hs.map (fun h => h.targets.isSome) := by
  induction ps generalizing hs xs with
  | nil => cases hs <;> cases pass; rfl
  | cons p ps ih =>
    obtain ⟨x,m⟩ := p
    cases hs with
    | nil => cases pass
    | cons h hs =>
      rw [passArgs] at pass
      cases tail : passArgs ps hs with
      | error => rw [tail] at pass; cases pass
      | ok ys =>
        rw [tail] at pass
        rw [List.map_cons, List.map_cons, ih tail]
        cases m <;> cases h <;> cases pass <;> rfl

/-- The names a bound uses are limited to the result and parameters
whose values survive the argument row. -/
inductive BoundFrom (result : String) (kept : String → Prop) : Term → Prop where
  | literal b s z : BoundFrom result kept (.lit b s z)
  | resultName : BoundFrom result kept (.name result)
  | payload v k : BoundFrom result kept (.payload (.name result) v k)
  | field k : BoundFrom result kept (.field (.name result) k)
  | parameter x : kept x → BoundFrom result kept (.name x)

/-- One invocation supplies both the values observed by the contract and
the ordered write targets. Neither conclusion uses any later host action. -/
theorem hostAtTarget {R : Reader} {program : SourceProgram} {Q : Type}
    {mk : SourcePt → List Passed → Q} {t : CallTarget} {hs : List Held} {dst : Place} {resume : Q}
    {reach : StrandReach} {store after : Store} {before events : List RowEvent}
    {fn names args waits dest writes next params targets sig ty written d}
    {prm src pt act scope fuel} {atoms : List Tree}
    (agrees : DeclarationAgrees R program t sig ty written d)
    (kind : t.kind = .host fn names false)
    (run : execRow reach (enterTarget mk t hs dst (some resume)) store before =
      .ok after events (.host fn args waits dest writes next))
    (passed : HostPassed (R.setting program) sig args writes params targets)
    (read : ∀ x ∈ names, ∀ (k : Nat) u, sig.params[k]? = some (x,u,true) →
      ∃ mode atom v, t.params[k]? = some (x,mode) ∧ atoms[k]? = some atom ∧
        hs[k]? = some v ∧ readHostAtom prm src pt act scope fuel after (x,mode) atom = some v)
    (shape : names.Pairwise fun x _ => (sig.ranges.lookup x).isSome = false)
    (kept : String → Prop)
    (recover : ∀ x, kept x → ∃ k : Nat, ∃ u atom w,
      sig.params[k]? = some (x,u,false) ∧ t.params[k]? = some (x,.owned) ∧
      atoms[k]? = some atom ∧ hs[k]? = some (.owned w) ∧
      readHostAtom prm src pt act scope fuel after (x,.owned) atom = some (.owned w))
    (bounds : ∀ e ∈ sig.contract.ensures, ∃ op a b,
      (e.atResult sig.contract.result).1 = .rel (.cmp op a b) ∧
      BoundFrom sig.contract.result kept a ∧ BoundFrom sig.contract.result kept b) :
    let entries := readHostEntries sig t prm src pt act scope fuel after atoms
    HostPostsAgree (R.setting program) sig ty entries params (.binding act sig.contract.result) after ∧
      hostTargets? (R.setting program) entries names = some targets := by
  refine ⟨?_, targetsOfReadAtoms agrees kind run passed read shape⟩
  have control : args = hs.filterMap (fun h => match h with
      | .owned w => some w | _ => none) ∧
      sig.params.map (·.2.2) = hs.map (fun h => h.targets.isSome) := by
    unfold enterTarget withPassed at run
    rw [kind] at run
    cases pass : passArgs t.params hs with
    | error => rw [pass] at run; cases run
    | ok actual =>
      rw [pass] at run
      cases run
      exact ⟨rfl, agrees.modes.trans (passedModes pass)⟩
  rw [control.1] at passed
  apply hostBoundPosts
  intro e mem
  obtain ⟨op,a,b,eq,ha,hb⟩ := bounds e mem
  suffices ∀ z, BoundFrom sig.contract.result kept z →
      HostBound (R.setting program) (readHostEntries sig t prm src pt act scope fuel after atoms)
        params sig.contract.result z from ⟨op,a,b,eq,this a ha,this b hb⟩
  intro z hz
  cases hz with
  | literal => exact .literal _ _ _
  | resultName => exact .resultName
  | payload => exact .payload _ _
  | field => exact .field _
  | parameter x hx =>
    obtain ⟨_,_,_,_,decl,param,arg,slot,value⟩ := recover x hx
    exact hostParameterBound agrees.formed passed control.2 decl param arg slot value

end Kernel.MemberEntry

#print axioms Kernel.MemberEntry.hostAtTarget
